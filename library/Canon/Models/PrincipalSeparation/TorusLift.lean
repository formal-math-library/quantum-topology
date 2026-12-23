import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.ShrinkingLemma

open Set Metric

namespace PrincipalSeparation

/-- The projection of `ℝⁿ` onto the torus `(ℝ/ℤ)ⁿ`, coordinate by coordinate. -/
def torusProj (n : ℕ) (x : Fin n → ℝ) : Fin n → AddCircle (1 : ℝ) :=
  fun j ↦ (x j : AddCircle (1 : ℝ))

/-- The projection onto the torus is continuous. -/
theorem continuous_torusProj (n : ℕ) : Continuous (torusProj n) :=
  continuous_pi fun j ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)

/-- The real vector with the given integer coordinates. -/
def intVec {n : ℕ} (m : Fin n → ℤ) : Fin n → ℝ := fun j ↦ (m j : ℝ)

/-- Two points of `ℝⁿ` have the same image in the torus exactly when they differ by a vector
with integer coordinates. -/
theorem torusProj_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    torusProj n x = torusProj n y ↔ ∃ m : Fin n → ℤ, y = x + intVec m := by
  constructor
  · intro h
    have hj : ∀ j, ∃ k : ℤ, k • (1 : ℝ) = -x j + y j := fun j ↦
      AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun h j))
    choose m hm using hj
    refine ⟨m, funext fun j ↦ ?_⟩
    have := hm j
    simp only [zsmul_eq_mul, mul_one] at this
    simp only [Pi.add_apply, intVec]
    linarith
  · rintro ⟨m, rfl⟩
    funext j
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m j, ?_⟩)
    simp only [Pi.add_apply, intVec, zsmul_eq_mul, mul_one]
    ring

/-- The Lebesgue covering theorem for the cube `[0, N]ⁿ`, as a statement (Hurewicz–Wallman,
Theorem IV.2): a cover of the cube by closed sets, finitely many
of them meeting it, none meeting two opposite faces of the cube, has a point that lies in `n + 1`
of them.
-/
def LebesgueCovering (n : ℕ) : Prop :=
  ∀ N : ℝ, 0 < N → ∀ (ι : Type) (F : ι → Set (Fin n → ℝ)), (∀ i, IsClosed (F i)) →
    {i | (F i ∩ Icc 0 (fun _ ↦ N)).Nonempty}.Finite → Icc 0 (fun _ ↦ N) ⊆ ⋃ i, F i →
    (∀ i j, ∀ x ∈ F i ∩ Icc 0 (fun _ ↦ N), ∀ y ∈ F i ∩ Icc 0 (fun _ ↦ N), x j = 0 → y j ≠ N) →
    ∃ x ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ N), ∃ t : Finset ι, t.card = n + 1 ∧ ∀ i ∈ t, x ∈ F i

/-- Given the Lebesgue covering theorem in dimension `n`, a cover of the torus `(ℝ/ℤ)ⁿ` by `k`
open sets, each with a continuous section of the projection from `ℝⁿ`, has `n + 1 ≤ k`. -/
theorem succ_le_of_liftable_cover {n k : ℕ} (hL : LebesgueCovering n)
    (U : Fin k → Set (Fin n → AddCircle (1 : ℝ))) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) (s : Fin k → (Fin n → AddCircle (1 : ℝ)) → Fin n → ℝ)
    (hs : ∀ i, ContinuousOn (s i) (U i)) (hsec : ∀ i, ∀ y ∈ U i, torusProj n (s i y) = y) :
    n + 1 ≤ k := by
  classical
  obtain ⟨C, hCcov, hCc, hCU⟩ := exists_subset_iUnion_closed_subset isClosed_univ hU
    (fun _ _ ↦ Set.toFinite _) hcov.ge
  let K : Fin k → Set (Fin n → ℝ) := fun i ↦ s i '' C i
  have hKc : ∀ i, IsCompact (K i) := fun i ↦
    (hCc i).isCompact.image_of_continuousOn ((hs i).mono (hCU i))
  obtain ⟨R, hR⟩ : ∃ R, ⋃ i, K i ⊆ closedBall (0 : Fin n → ℝ) R :=
    (Metric.isBounded_iff_subset_closedBall 0).1 (isCompact_iUnion hKc).isBounded
  set R' := max R 0 with hR'
  have hK : ∀ i, ∀ z ∈ K i, ∀ j, |z j| ≤ R' := fun i z hz j ↦ by
    have h1 := hR (mem_iUnion.2 ⟨i, hz⟩)
    rw [mem_closedBall] at h1
    have h2 := dist_le_pi_dist z 0 j
    rw [Real.dist_eq, Pi.zero_apply, sub_zero] at h2
    exact h2.trans (h1.trans (le_max_left _ _))
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set N : ℝ := 2 * R' + 1 with hN
  have hN0 : 0 < N := by linarith
  let F : Fin k × (Fin n → ℤ) → Set (Fin n → ℝ) := fun p ↦ (fun x ↦ x - intVec p.2) ⁻¹' K p.1
  have hFc : ∀ p, IsClosed (F p) := fun p ↦
    (hKc p.1).isClosed.preimage (continuous_id.sub continuous_const)
  set M : ℤ := ⌈N + R'⌉ with hM
  have hfin : {p | (F p ∩ Icc 0 (fun _ ↦ N)).Nonempty}.Finite := by
    refine (Finset.finite_toSet
      (Finset.univ ×ˢ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M) M)).subset ?_
    rintro ⟨i, m⟩ ⟨x, hxF, hx0, hxN⟩
    simp only [Finset.coe_product, Finset.coe_univ, mem_prod, mem_univ, true_and,
      Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have h1 := abs_le.1 (hK i _ hxF j)
    have h0 := hx0 j
    have hN' := hxN j
    simp only [Pi.sub_apply, intVec, Pi.zero_apply] at h1 h0 hN'
    have hc : N + R' ≤ (M : ℝ) := Int.le_ceil _
    constructor
    · have : (-M : ℝ) ≤ m j := by linarith
      exact_mod_cast this
    · have : (m j : ℝ) ≤ M := by linarith
      exact_mod_cast this
  have hcover : Icc 0 (fun _ ↦ N) ⊆ ⋃ p, F p := fun x _ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hCcov (mem_univ (torusProj n x)))
    obtain ⟨m, hm⟩ := torusProj_eq_iff.1 ((hsec i _ (hCU i hi)).trans rfl :
      torusProj n (s i (torusProj n x)) = torusProj n x)
    refine mem_iUnion.2 ⟨(i, m), ?_⟩
    show x - intVec m ∈ K i
    rw [hm, add_sub_cancel_right]
    exact mem_image_of_mem _ hi
  have hfaces : ∀ p j, ∀ x ∈ F p ∩ Icc 0 (fun _ ↦ N), ∀ y ∈ F p ∩ Icc 0 (fun _ ↦ N),
      x j = 0 → y j ≠ N := by
    rintro p j x ⟨hx, -⟩ y ⟨hy, -⟩ hx0 hyN
    have h1 := abs_le.1 (hK p.1 _ hx j)
    have h2 := abs_le.1 (hK p.1 _ hy j)
    simp only [Pi.sub_apply] at h1 h2
    rw [hx0] at h1
    rw [hyN] at h2
    linarith
  obtain ⟨x, -, t, ht, hmem⟩ := hL N hN0 _ F hFc hfin hcover hfaces
  have hinj : Set.InjOn Prod.fst (t : Set (Fin k × (Fin n → ℤ))) := by
    rintro ⟨i, m⟩ hp ⟨i', m'⟩ hq (hii : i = i')
    subst hii
    obtain ⟨a, ha, hax⟩ := hmem _ hp
    obtain ⟨b, hb, hbx⟩ := hmem _ hq
    have hpa : torusProj n (x - intVec m) = torusProj n x :=
      torusProj_eq_iff.2 ⟨m, (sub_add_cancel _ _).symm⟩
    have hpb : torusProj n (x - intVec m') = torusProj n x :=
      torusProj_eq_iff.2 ⟨m', (sub_add_cancel _ _).symm⟩
    have hab : a = b := by
      rw [← hsec i a (hCU i ha), ← hsec i b (hCU i hb), hax, hbx, hpa, hpb]
    have e1 : x - intVec m = s i a := hax.symm
    have e2 : x - intVec m' = s i b := hbx.symm
    have hmm : intVec m = intVec m' := by
      have h3 : x - intVec m = x - intVec m' := by rw [e1, e2, hab]
      exact sub_right_inj.1 h3
    refine Prod.ext rfl (funext fun j ↦ ?_)
    have := congrFun hmm j
    simp only [intVec, Int.cast_inj] at this
    exact this
  calc n + 1 = t.card := ht.symm
    _ = (t.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := by rw [Finset.card_univ, Fintype.card_fin]

/-- The torus `(ℝ/ℤ)ⁿ` cannot be covered by fewer than `n + 1` open sets each carrying a
continuous section of the projection from `ℝⁿ`, as a statement: a lower bound on the number of
such sets. -/
def LiftableCoverBound (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set (Fin n → AddCircle (1 : ℝ))), (∀ i, IsOpen (U i)) →
    ⋃ i, U i = univ → ∀ s : Fin k → (Fin n → AddCircle (1 : ℝ)) → Fin n → ℝ,
    (∀ i, ContinuousOn (s i) (U i)) → (∀ i, ∀ y ∈ U i, torusProj n (s i y) = y) → n + 1 ≤ k

/-- The Lebesgue covering theorem in dimension `n` bounds covers of the `n`-torus by liftable
open sets. -/
theorem liftableCoverBound_of_lebesgueCovering {n : ℕ} (hL : LebesgueCovering n) :
    LiftableCoverBound n :=
  fun _ U hU hcov s hs hsec ↦ succ_le_of_liftable_cover hL U hU hcov s hs hsec

end PrincipalSeparation
