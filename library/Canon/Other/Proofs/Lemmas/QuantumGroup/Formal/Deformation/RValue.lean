import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Roots
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.PairAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.EnvelopingHopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.QuasiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.WordRoots
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm

/-!
# The R-matrix on the tensor product with a highest weight vector

Under an isomorphism of `U_ℏ` with `U(g)[[ℏ]]` that preserves weights, every root vector of
positive root kills a highest weight vector `v`, so the quasi-R-matrix fixes every `u ⊗ v` and the
universal R-matrix acts on it by the Cartan part: by `exp (ℏ (ν, λ) / 2)` when `u` has weight `ν`
and `v` weight `λ`.

## Main statements

* `Canon.FormalQuantumGroup.lift_apply_eq_zero_of_pos`: elements of non-negative non-zero weight
  kill highest weight vectors.
* `Canon.FormalQuantumGroup.tensorAction_coeff_transport_rMatrix`: the value of the R-matrix.
* `Canon.FormalQuantumGroup.sum_gramInverse_eq_weightForm`: the pairing is the invariant form.
-/

open scoped TensorProduct
open PowerSeries CartanMatrix Canon.FiniteType Canon.FormalQuantumGroup.Classical Finsupp

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {I : Type} {k : Type u} [CommRing k]

section Weights

variable {A : Type*} [Ring A] [Algebra k A]

/-- The series whose coefficients all have the weight `γ` for the commutators with the `h l`. -/
private def weightSeries (h : I → A) (γ : I → k) : Submodule k (PowerSeries A) where
  carrier := {u | ∀ n l, ⁅h l, coeff n u⁆ = γ l • coeff n u}
  zero_mem' n l := by simp
  add_mem' hu hv n l := by rw [map_add, lie_add, hu n l, hv n l, smul_add]
  smul_mem' c u hu n l := by rw [coeff_smul, lie_smul, hu n l, smul_comm]

variable {h : I → A}

/-- Weights add under products. -/
private theorem mul_mem_weightSeries {γ δ : I → k} {u v : PowerSeries A}
    (hu : u ∈ weightSeries h γ) (hv : v ∈ weightSeries h δ) :
    u * v ∈ weightSeries h (γ + δ) := fun n l ↦ by
  rw [coeff_mul, lie_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show ∀ x y z : A, ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ from fun x y z ↦ by
      simp only [Ring.lie_def]; noncomm_ring,
    hu p.1 l, hv p.2 l, smul_mul_assoc, mul_smul_comm, Pi.add_apply, add_smul]

/-- Scalar series have weight zero. -/
private theorem scalarSeries_mem_weightSeries (c : PowerSeries k) :
    scalarSeries (A := A) c ∈ weightSeries h (0 : I → k) := fun n l ↦ by
  rw [scalarSeries, coeff_map, Pi.zero_apply, zero_smul, Ring.lie_def, sub_eq_zero]
  exact (Algebra.commutes _ _).symm

/-- Weights multiply under powers. -/
private theorem pow_mem_weightSeries {γ : I → k} {u : PowerSeries A}
    (hu : u ∈ weightSeries h γ) (m : ℕ) : u ^ m ∈ weightSeries h (m • γ) := by
  induction m with
  | zero => rw [pow_zero, zero_smul, ← map_one (scalarSeries (k := k) (A := A))]; exact
    scalarSeries_mem_weightSeries 1
  | succ m ih => rw [pow_succ, succ_nsmul]; exact mul_mem_weightSeries ih hu

/-- The exponential of an element of weight zero has weight zero. -/
private theorem expSeries_mem_weightSeries [Algebra ℚ k] {x : A} (hx : ∀ l, ⁅h l, x⁆ = 0) :
    expSeries (k := k) x ∈ weightSeries h (0 : I → k) := fun n l ↦ by
  rw [expSeries, coeff_mk, Pi.zero_apply, zero_smul, Ring.lie_def, sub_eq_zero]
  exact ((Commute.pow_right (sub_eq_zero.1 (hx l)) n).smul_right _).eq

/-- The weights after a change of the `h l`. -/
private theorem mem_weightSeries_sub {h' : I → A} {i : I} {c γ : I → k}
    (hh' : ∀ l, h' l = h l - c l • h i) {u : PowerSeries A} (hu : u ∈ weightSeries h γ) :
    u ∈ weightSeries h' fun l ↦ γ l - c l * γ i := fun n l ↦ by
  rw [hh', sub_lie, smul_lie, hu n l, hu n i, smul_smul, sub_smul]

variable [DecidableEq I] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}

/-- The symmetry `T_i` carries generators of weights `±α j` for the `h l` to generators of the
same weights for the `h l - a l i h i`. -/
private theorem extend_braidSymmetry_mem (i : I) {s : Free I k →ₐ[k] PowerSeries A}
    (hH : ∀ l, s (freeH l) = PowerSeries.C (h l)) (hh : ∀ l m, ⁅h l, h m⁆ = 0)
    (hE : ∀ j, s (freeE j) ∈ weightSeries h fun l ↦ (D.a l j : k))
    (hF : ∀ j, s (freeF j) ∈ weightSeries h fun l ↦ -(D.a l j : k)) (j : I) :
    HAdic.extend s (braidSymmetry D.a d i (freeE j)) ∈
        weightSeries (fun l ↦ h l - (D.a l i : k) • h i) (fun l ↦ (D.a l j : k)) ∧
      HAdic.extend s (braidSymmetry D.a d i (freeF j)) ∈
        weightSeries (fun l ↦ h l - (D.a l i : k) • h i) (fun l ↦ -(D.a l j : k)) := by
  rw [(braidSymmetry_generators D.a d i j).2.1, (braidSymmetry_generators D.a d i j).2.2]
  rcases eq_or_ne j i with rfl | hj
  · rw [if_pos rfl, if_pos rfl, map_neg, map_neg]
    have hK : ∀ (x : Free I k) (y : A), s x = PowerSeries.C y → (∀ l, ⁅h l, y⁆ = 0) →
        HAdic.extend s (kSeries d j x) ∈ weightSeries h (0 : I → k) := fun x y hxy hy ↦ by
      rw [kSeries, extend_expSeries_of_apply s (y := half d j • y) (by
        rw [map_smul, hxy, ← smul_constant])]
      exact expSeries_mem_weightSeries fun l ↦ by
        rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def, hy l,
          smul_zero]
    have hjj : (D.a j j : k) = 2 := by rw [D.a_self]; norm_num
    constructor <;> refine Submodule.neg_mem _ ?_ <;>
      rw [map_mul, HAdic.extend_apply_C]
    · refine (funext fun l ↦ ?_ : (fun l ↦ ((fun l ↦ -(D.a l j : k)) + 0) l -
        (D.a l j : k) * ((fun l ↦ -(D.a l j : k)) + 0) j) = fun l ↦ (D.a l j : k)) ▸
        mem_weightSeries_sub (fun l ↦ rfl)
          (mul_mem_weightSeries (hF j) (hK _ _ (hH j) fun l ↦ hh l j))
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, hjj]
      ring
    · refine (funext fun l ↦ ?_ : (fun l ↦ (0 + fun l ↦ (D.a l j : k)) l -
        (D.a l j : k) * (0 + fun l ↦ (D.a l j : k)) j) = fun l ↦ -(D.a l j : k)) ▸
        mem_weightSeries_sub (fun l ↦ rfl)
          (mul_mem_weightSeries (hK _ (-h j) (by rw [map_neg, hH, map_neg])
            fun l ↦ by rw [lie_neg, hh, neg_zero]) (hE j))
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, hjj]
      ring
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
      ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm hj); omega⟩
    have hii : (D.a i i : k) = 2 := by rw [D.a_self]; norm_num
    have hij : (D.a i j : k) = -(r : k) := by rw [hr]; push_cast; ring
    rw [if_neg hj, if_neg hj, show (-D.a i j).toNat = r by omega, map_sum, map_sum]
    constructor <;> refine Submodule.sum_mem _ fun t ht ↦ ?_ <;>
      rw [map_mul (HAdic.extend s), HAdic.extend_scalarSeries, HAdic.extend_apply_C, map_mul s,
        map_mul s, map_pow s, map_pow s] <;>
      obtain ⟨u, rfl⟩ : ∃ u, r = t + u := ⟨r - t, by simp at ht; omega⟩ <;>
      simp only [add_tsub_cancel_left]
    · refine (funext fun l ↦ ?_ : (fun l ↦ _ - (D.a l i : k) * _) = fun l ↦ (D.a l j : k)) ▸
        mem_weightSeries_sub (fun l ↦ rfl) (mul_mem_weightSeries
          (scalarSeries_mem_weightSeries _) (mul_mem_weightSeries (mul_mem_weightSeries
            (pow_mem_weightSeries (hE i) u) (hE j)) (pow_mem_weightSeries (hE i) t)))
      simp only [Pi.add_apply, Pi.zero_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul,
        hii, hij]
      push_cast
      ring
    · refine (funext fun l ↦ ?_ : (fun l ↦ _ - (D.a l i : k) * _) = fun l ↦ -(D.a l j : k)) ▸
        mem_weightSeries_sub (fun l ↦ rfl) (mul_mem_weightSeries
          (scalarSeries_mem_weightSeries _) (mul_mem_weightSeries (mul_mem_weightSeries
            (pow_mem_weightSeries (hF i) t) (hF j)) (pow_mem_weightSeries (hF i) u)))
      simp only [Pi.add_apply, Pi.zero_apply, Pi.mul_apply, Pi.natCast_apply, nsmul_eq_mul,
        hii, hij]
      push_cast
      ring

/-- The image of the root vector of a word at `E j` has the weight `s_{i₁} ⋯ s_{iₙ} α j`. -/
private theorem extend_braidWord_mem (w : List I) : ∀ {h : I → A}
    {s : Free I k →ₐ[k] PowerSeries A}, (∀ l, s (freeH l) = PowerSeries.C (h l)) →
    (∀ l m, ⁅h l, h m⁆ = 0) → (∀ j, s (freeE j) ∈ weightSeries h fun l ↦ (D.a l j : k)) →
    (∀ j, s (freeF j) ∈ weightSeries h fun l ↦ -(D.a l j : k)) → ∀ j,
    HAdic.extend s (braidWord D.a d w (freeE j)) ∈
      weightSeries h fun l ↦ (D.rootLattice.coroot l (D.wordProd w (single j 1)) : k) := by
  induction w with
  | nil =>
    intro h s _ _ hE _ j
    rw [show braidWord D.a d [] (freeE j) = PowerSeries.C (freeE j) from rfl, HAdic.extend_apply_C]
    simpa [CartanDatum.rootLattice_coroot_single] using hE j
  | cons i w ih =>
    intro h s hH hh hE hF j
    rw [show braidWord D.a d (i :: w) (freeE j) =
        HAdic.extend (braidSymmetry D.a d i) (braidWord D.a d w (freeE j)) from rfl,
      ← HAdic.extend_extend]
    have hmem := ih (h := fun l ↦ h l - (D.a l i : k) • h i)
      (s := (HAdic.extend s).comp (braidSymmetry D.a d i))
      (fun l ↦ by
        rw [AlgHom.comp_apply, (braidSymmetry_generators D.a d i l).1, HAdic.extend_apply_C,
          map_sub, map_smul, hH, hH, smul_constant, ← map_sub])
      (fun l m ↦ by
        have c : ∀ a b, Commute (h a) (h b) := fun a b ↦ sub_eq_zero.1 (hh a b)
        exact sub_eq_zero.2 (((c l m).sub_right ((c l i).smul_right _)).sub_left
          (((c i m).sub_right ((c i i).smul_right _)).smul_left _)).eq)
      (fun j ↦ (extend_braidSymmetry_mem i hH hh hE hF j).1)
      (fun j ↦ (extend_braidSymmetry_mem i hH hh hE hF j).2) j
    have hback : ∀ l, h l = (h l - (D.a l i : k) • h i) -
        (D.a l i : k) • (h i - (D.a i i : k) • h i) := fun l ↦ by
      rw [D.a_self, Int.cast_two]; module
    convert mem_weightSeries_sub hback hmem using 2
    funext l
    rw [CartanDatum.wordProd_cons, LinearEquiv.mul_apply, D.simpleReflection_eq_sub_single,
      map_sub, CartanDatum.rootLattice_coroot_single]
    push_cast
    ring

end Weights

section HighestWeight

variable [DecidableEq I] {D : CartanDatum I} [Algebra ℚ k] {V : Type*} [AddCommGroup V]
  [Module k V] [LieRingModule (D.lieAlgebra k) V] [LieModule k (D.lieAlgebra k) V]

omit [DecidableEq I] [Algebra ℚ k] in
/-- A vector with the eigenvalues `t` which is a combination of vectors with eigenvalues each
differing from `t` by a unit somewhere is zero. -/
private theorem eq_zero_of_sum_eigen {ι : Type*} (T : I → Module.End k V) {t : I → k}
    {μ : ι → I → k} (s : Finset ι) : ∀ {z : ι → V}, (∀ a ∈ s, ∀ l, T l (z a) = μ a l • z a) →
    (∀ a ∈ s, ∃ l, IsUnit (t l - μ a l)) → (∀ l, T l (∑ a ∈ s, z a) = t l • ∑ a ∈ s, z a) →
    ∑ a ∈ s, z a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro z hz hu hy
    obtain ⟨i, hi⟩ := hu a (Finset.mem_insert_self a s)
    have e : ∑ b ∈ s, (μ b i - μ a i) • z b =
        (t i - μ a i) • ∑ b ∈ insert a s, z b := by
      rw [sub_smul, ← hy i, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_insert ha, hz a (Finset.mem_insert_self a s), sub_self, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by
        rw [hz b (Finset.mem_insert_of_mem hb), sub_smul]
    have h0 := ih (z := fun b ↦ (μ b i - μ a i) • z b)
      (fun b hb l ↦ by rw [map_smul, hz b (Finset.mem_insert_of_mem hb), smul_comm])
      (fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
      fun l ↦ by rw [e, map_smul, hy l, smul_comm]
    rw [e] at h0
    exact hi.smul_eq_zero.1 h0

variable (hD : D.IsFiniteType) {lam : I → k} {v : V}
  (hev : ∀ i, ⁅serreGen D k (.E i), v⁆ = 0) (hhv : ∀ i, ⁅serreGen D k (.H i), v⁆ = lam i • v)

include hD hev hhv in
/-- An element of `U(g)` of non-zero weight with a positive coordinate kills a vector killed by
all the `e i` and of some weight. -/
theorem lift_apply_eq_zero_of_pos {β : I →₀ ℤ} (hβ : ∃ i, 0 < β i)
    {x : UniversalEnvelopingAlgebra k (D.lieAlgebra k)}
    (hx : ∀ i, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) * x -
      x * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
        (D.rootLattice.coroot i β : k) • x) :
    UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k (D.lieAlgebra k) V) x v = 0 := by
  set g := D.lieAlgebra k
  set ρ := UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k g V)
  let fv : List I → V := fun w ↦ w.foldr (fun j y ↦ ⁅serreGen D k (.F j), y⁆) v
  let deg : List I → I →₀ ℤ := fun w ↦ w.foldr (fun j y ↦ single j 1 + y) 0
  have hdeg : ∀ w, 0 ≤ deg w := fun w ↦ by
    induction w with
    | nil => exact le_rfl
    | cons j w ih =>
      exact add_nonneg (by intro l; by_cases h : l = j <;> simp [h]) ih
  have hwt : ∀ w i, ⁅serreGen D k (.H i), fv w⁆ =
      (lam i - (D.rootLattice.coroot i (deg w) : k)) • fv w := fun w ↦ by
    induction w with
    | nil => intro i; simpa [fv, deg] using hhv i
    | cons j w ih =>
      intro i
      change ⁅serreGen D k (.H i), ⁅serreGen D k (.F j), fv w⁆⁆ =
        _ • ⁅serreGen D k (.F j), fv w⁆
      rw [leibniz_lie, lie_H_F, smul_lie, ih i, lie_smul, ← add_smul,
        show deg (j :: w) = single j 1 + deg w from rfl, map_add,
        CartanDatum.rootLattice_coroot_single]
      congr 1
      push_cast
      ring
  set S : Submodule k V := Submodule.span k (Set.range fv) with hS
  have hmap : ∀ X : g, (∀ w, ⁅X, fv w⁆ ∈ S) → ∀ y ∈ S, ⁅X, y⁆ ∈ S := fun X hX y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hX w
    | zero => simp
    | add y z _ _ a b => rw [lie_add]; exact add_mem a b
    | smul c y _ a => rw [lie_smul]; exact Submodule.smul_mem _ c a
  have hmemH : ∀ i, ∀ y ∈ S, ⁅serreGen D k (.H i), y⁆ ∈ S := fun i ↦ hmap _ fun w ↦ by
    rw [hwt]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  have hmemF : ∀ i, ∀ y ∈ S, ⁅serreGen D k (.F i), y⁆ ∈ S := fun i ↦ hmap _ fun w ↦
    Submodule.subset_span ⟨i :: w, rfl⟩
  have hmemE : ∀ i, ∀ y ∈ S, ⁅serreGen D k (.E i), y⁆ ∈ S := fun i ↦ hmap _ fun w ↦ by
    induction w with
    | nil => simp [fv, hev]
    | cons j w ih =>
      change ⁅serreGen D k (.E i), ⁅serreGen D k (.F j), fv w⁆⁆ ∈ S
      rw [leibniz_lie]
      refine add_mem ?_ (hmemF j _ ih)
      rcases eq_or_ne i j with rfl | hij
      · rw [lie_E_F_self]; exact hmemH i _ (Submodule.subset_span ⟨w, rfl⟩)
      · rw [lie_E_F_ne hij, zero_lie]; exact zero_mem _
  let L : LieSubalgebra k g :=
    { carrier := {X | ∀ y ∈ S, ⁅X, y⁆ ∈ S}
      zero_mem' := fun y _ ↦ by simp
      add_mem' := fun ha hb y hy ↦ by rw [add_lie]; exact add_mem (ha y hy) (hb y hy)
      smul_mem' := fun c X hX y hy ↦ by rw [smul_lie]; exact Submodule.smul_mem _ c (hX y hy)
      lie_mem' := fun ha hb y hy ↦ by
        rw [lie_lie]; exact sub_mem (ha _ (hb y hy)) (hb _ (ha y hy)) }
  have hg : ∀ X : g, ∀ y ∈ S, ⁅X, y⁆ ∈ S :=
    Canon.SerreAlgebra.eq_top_of_genE_genF_mem (Matrix.of D.a) L hmemE hmemF
  have hU : ρ x v ∈ S := by
    obtain ⟨a, rfl⟩ : ∃ a, UniversalEnvelopingAlgebra.mkAlgHom k g a = x :=
      RingCon.mkₐ_surjective _ x
    have hv : v ∈ S := Submodule.subset_span ⟨[], rfl⟩
    suffices ∀ y ∈ S, ρ (UniversalEnvelopingAlgebra.mkAlgHom k g a) y ∈ S from this v hv
    clear hx
    induction a using TensorAlgebra.induction with
    | algebraMap r => intro y hy; simpa [Module.algebraMap_end_apply] using
      Submodule.smul_mem S r hy
    | ι X => intro y hy; simpa [ρ] using hg X y hy
    | mul a b ha hb =>
      intro y hy; rw [map_mul, map_mul, Module.End.mul_apply]; exact ha _ (hb y hy)
    | add a b ha hb =>
      intro y hy; rw [map_add, map_add, LinearMap.add_apply]; exact add_mem (ha y hy) (hb y hy)
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hU
  rw [← hc, Finsupp.sum]
  refine eq_zero_of_sum_eigen (fun i ↦ LieModule.toEnd k g V (serreGen D k (.H i)))
    (t := fun i ↦ lam i + (D.rootLattice.coroot i β : k))
    (μ := fun w i ↦ lam i - (D.rootLattice.coroot i (deg w) : k)) _
    (fun w _ i ↦ by rw [LieModule.toEnd_apply_apply, lie_smul, hwt, smul_comm])
    (fun w _ ↦ ?_) fun i ↦ ?_
  · obtain ⟨i, hi⟩ : ∃ i, D.rootLattice.coroot i (β + deg w) ≠ D.rootLattice.coroot i 0 := by
      by_contra hne
      have h0 := Canon.SerreAlgebra.eq_of_coroot_eq hD fun i ↦ not_not.1 fun h ↦ hne ⟨i, h⟩
      obtain ⟨l, hl⟩ := hβ
      have h1 := DFunLike.congr_fun h0 l
      have h2 : 0 ≤ deg w l := hdeg w l
      simp at h1
      omega
    rw [map_zero] at hi
    refine ⟨i, ?_⟩
    have := (IsUnit.mk0 ((D.rootLattice.coroot i (β + deg w) : ℤ) : ℚ)
      (Int.cast_ne_zero.2 hi)).map (algebraMap ℚ k)
    rw [map_intCast, map_add, Int.cast_add] at this
    convert this using 1
    ring
  · rw [show ∑ a ∈ c.support, c a • fv a = ρ x v from hc]
    have e := congrArg (fun T : Module.End k V ↦ T v) (congrArg ρ (hx i))
    simp only [map_sub, map_mul, map_smul, ρ, UniversalEnvelopingAlgebra.lift_ι_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      LieModule.toEnd_apply_apply, hhv, map_smul] at e
    rw [LieModule.toEnd_apply_apply, add_smul, sub_eq_iff_eq_add.1 e, add_comm]

variable {d : I → kˣ} {e : FormalQuantumGroup D.a d ≃ₐ[k]
    PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))}
  (hE : ∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
      coeff n (symbolMap e (freeE j)) -
    coeff n (symbolMap e (freeE j)) * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
      (D.a i j : k) • coeff n (symbolMap e (freeE j)))

variable {W : Type*} [AddCommGroup W] [Module k W]
  {ρ : D.lieAlgebra k →ₗ⁅k⁆ Module.End k W}

omit [Algebra ℚ k] in
/-- An element in a leg acts on its factor. -/
private theorem tensorAction_single (x : UniversalEnvelopingAlgebra k (D.lieAlgebra k)) :
    EnvelopingPower.tensorAction ρ (LieModule.toEnd k (D.lieAlgebra k) V)
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k (D.lieAlgebra k)) 1 x) =
      Module.End.lTensorAlgHom k V W
        (UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k (D.lieAlgebra k) V) x) := by
  refine DFunLike.congr_fun
    (f := (EnvelopingPower.tensorAction ρ (LieModule.toEnd k (D.lieAlgebra k) V)).comp
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 ↦ UniversalEnvelopingAlgebra k (D.lieAlgebra k)) 1))
    (g := (Module.End.lTensorAlgHom k V W).comp
      (UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k (D.lieAlgebra k) V)))
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun y ↦ ?_)) x
  simp only [LieHom.comp_apply, AlgHom.toLieHom_apply, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  exact EnvelopingPower.tensorAction_leg_one _ _ y

variable (hF : ∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
      coeff n (symbolMap e (freeF j)) -
    coeff n (symbolMap e (freeF j)) * UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
      -(D.a i j : k) • coeff n (symbolMap e (freeF j)))
  (hH : ∀ i, symbolMap e (freeH i) =
    PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))))

omit [Algebra ℚ k] in
/-- Series whose coefficients kill `w` absorb products from the left. -/
private theorem coeff_mul_apply_eq_zero {B M : Type*} [Ring B] [Algebra k B] [AddCommGroup M]
    [Module k M] (P : B →ₐ[k] Module.End k M) {w : M} (a : PowerSeries B) {b : PowerSeries B}
    (hb : ∀ N, P (coeff N b) w = 0) (N : ℕ) : P (coeff N (a * b)) w = 0 := by
  rw [coeff_mul, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [map_mul, Module.End.mul_apply, hb, map_zero]

variable [Fintype I] {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
  (he : ∀ u, e (mk D.a d u) = HAdic.extend (symbolMap e) u) (hR : IsStandardRMatrix D.a d R)
  {C : Matrix I I k} (hC : gramMatrix D.a d * C = 1) {ν : I → k} {u : W}
  (hhu : ∀ i, ρ (serreGen D k (.H i)) u = ν i • u)

include hD hev hhv hE hF hH he hR hC hhu in
/-- On `u ⊗ v`, with `v` of highest weight `λ` and `u` of weight `ν`, the image of the universal
R-matrix is `exp (ℏ ∑ C i j ν i λ j / 2)`. -/
theorem tensorAction_coeff_transport_rMatrix (N : ℕ) :
    EnvelopingPower.tensorAction ρ (LieModule.toEnd k (D.lieAlgebra k) V)
        (coeff N (HAdic.extend (powerMap (symbolMap e) 2) R)) (u ⊗ₜ v) =
      (algebraMap ℚ k ((N.factorial : ℚ)⁻¹) *
        (algebraMap ℚ k (1 / 2) * ∑ i, ∑ j, C i j * (ν i * lam j)) ^ N) • (u ⊗ₜ v) := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  set s := symbolMap e with hs
  set P := EnvelopingPower.tensorAction ρ (LieModule.toEnd k (D.lieAlgebra k) V)
  obtain ⟨C', hC', hmul⟩ := hR.mul_quasiRMatrix
  obtain rfl : C' = C := by
    calc C' = C * gramMatrix D.a d * C' := by rw [(mul_eq_one_comm).1 hC, Matrix.one_mul]
      _ = C := by rw [Matrix.mul_assoc, hC', Matrix.mul_one]
  have hT := congrArg (· * HAdic.extend (powerMap s 2) (HAdic.flip (rootExpProd D.a d w)))
    ((sub_mem_relationIdeal_iff he).1 (hmul D w rfl hw))
  simp only [← hs] at hT
  rw [← map_mul, ← map_mul, mul_assoc, quasiRMatrix_mul_flip_rootExpProd, mul_one, map_mul,
    extend_powerMap_cartanFactor s C' hH] at hT
  rw [hT]
  -- the series acting on `u ⊗ v` as the identity form a monoid
  have hfix : ∀ x ∈ (List.ofFn fun r : Fin w.length ↦
      HAdic.extend (powerMap s 2) (HAdic.flip (qExp
        (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
        (scalarSeries ((q d (w.get r) : PowerSeries k) -
            (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
          (legSeries 0 (braidWord D.a d (w.take r) (freeE (w.get r))) *
            legSeries 1 (braidWord D.a d (w.take r) (freeF (w.get r)))))))),
      ∀ M, P (coeff M (x - 1)) (u ⊗ₜ v) = 0 := by
    intro x hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    set p : PowerSeries k := (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
    set δ : PowerSeries k := (q d (w.get r) : PowerSeries k) -
      (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
    set z : PowerSeries (⨂[k] _ : Fin 2, Free I k) := scalarSeries δ *
      (legSeries 0 (braidWord D.a d (w.take r) (freeE (w.get r))) *
        legSeries 1 (braidWord D.a d (w.take r) (freeF (w.get r))))
    have hz : constantCoeff z = 0 := by
      rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, scalarSeries, coeff_map,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_q_sub_inv, map_zero, zero_mul]
    have hflip : HAdic.extend (powerMap s 2) (HAdic.flip z) = scalarSeries δ *
        legSeries 0 (HAdic.extend s (braidWord D.a d (w.take r) (freeF (w.get r)))) *
          legSeries 1 (HAdic.extend s (braidWord D.a d (w.take r) (freeE (w.get r)))) := by
      have hcomm : Commute
          (legSeries (k := k) (1 : Fin 2)
            (HAdic.extend s (braidWord D.a d (w.take r) (freeE (w.get r)))))
          (legSeries 0 (HAdic.extend s (braidWord D.a d (w.take r) (freeF (w.get r))))) :=
        HAdic.commute_of_coeff fun i j ↦ by
          simp only [legSeries, mapAlgHom_apply, coeff_map]
          exact commute_singleAlgHom (k := k) (by decide : (1 : Fin 2) ≠ 0) _ _
      simp only [z, HAdic.flip, map_mul, mapAlgHom_scalarSeries,
        HAdic.mapAlgHom_placeLegs_legSeries, HAdic.extend_scalarSeries,
        HAdic.extend_powerMap_legSeries]
      rw [mul_assoc]
      exact congrArg (_ * ·) hcomm.eq
    intro M
    rw [HAdic.flip, HAdic.extend_map_right, extend_qExp _ hz,
      ← HAdic.extend_map_right, ← HAdic.flip]
    have hy0 : constantCoeff (HAdic.extend (powerMap s 2) (HAdic.flip z)) = 0 :=
      constantCoeff_extend_eq_zero _ (by
        rw [HAdic.flip, mapAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
          coeff_zero_eq_constantCoeff_apply, hz, map_zero])
    have hkill : ∀ M, P (coeff M (HAdic.extend (powerMap s 2) (HAdic.flip z))) (u ⊗ₜ v) = 0 := by
      rw [hflip]
      refine coeff_mul_apply_eq_zero P _ fun M ↦ ?_
      rw [legSeries, mapAlgHom_apply, coeff_map]
      change P (PiTensorProduct.singleAlgHom (R := k) _ _) _ = 0
      rw [show ∀ x, P (PiTensorProduct.singleAlgHom (R := k) 1 x) = _ from tensorAction_single]
      change u ⊗ₜ[k] UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k (D.lieAlgebra k) V)
        _ v = 0
      rw [lift_apply_eq_zero_of_pos hD hev hhv (β := D.wordRoot w r) ?_ fun i ↦ ?_,
        TensorProduct.tmul_zero]
      · by_contra hne
        refine CartanDatum.wordRoot_ne_zero (D := D) w r (Finsupp.ext fun l ↦ ?_)
        exact le_antisymm (not_lt.1 fun hl ↦ hne ⟨l, hl⟩)
          (hw.1.wordRoot_nonneg hD r l)
      · exact (extend_braidWord_mem (w.take r) hH
          (fun l m ↦ by rw [← LieHom.map_lie, lie_H_H, map_zero])
          (fun j n i ↦ hE i j n) (fun j n i ↦ hF i j n) (w.get r)) M i
    rw [map_sub, coeff_qExp hy0 p M.lt_succ_self, Finset.sum_range_succ', ← map_sub,
      show scalarSeries (qExpCoeff p 0) = 1 by simp [qExpCoeff], pow_zero, mul_one,
      add_sub_cancel_right, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [pow_succ, ← mul_assoc]
      exact coeff_mul_apply_eq_zero P _ hkill M
  have hprod : ∀ M, P (coeff M (HAdic.extend (powerMap s 2)
      (HAdic.flip (rootExpProd D.a d w)) - 1)) (u ⊗ₜ v) = 0 := by
    simp only [rootExpProd, map_list_prod, List.map_ofFn, Function.comp_def]
    refine List.prod_induction (fun x ↦ ∀ M, P (coeff M (x - 1)) (u ⊗ₜ v) = 0)
      (fun a b ha hb M ↦ ?_) (by simp) hfix
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by noncomm_ring, map_add, map_add,
      LinearMap.add_apply, coeff_mul_apply_eq_zero P a hb, ha, add_zero]
  set E := expSeries (k := k) (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C' i j •
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦
        UniversalEnvelopingAlgebra k (D.lieAlgebra k)) 0
      (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))) *
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦
        UniversalEnvelopingAlgebra k (D.lieAlgebra k)) 1
      (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H j))))) with hEdef
  have hsplit : ∀ Y : PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2),
      E * Y = E * (Y - 1) + E := fun Y ↦ by rw [mul_sub, mul_one, sub_add_cancel]
  rw [hsplit, map_add, map_add, LinearMap.add_apply, coeff_mul_apply_eq_zero P _ hprod, zero_add,
    hEdef, expSeries, coeff_mk, map_smul, LinearMap.smul_apply, map_pow, mul_smul]
  congr 1
  set T := P _
  set c := algebraMap ℚ k (1 / 2) * ∑ i, ∑ j, C' i j * (ν i * lam j)
  have hTc : T (u ⊗ₜ v) = c • (u ⊗ₜ v) := by
    simp only [T, c, map_smul, map_sum, map_mul, LinearMap.smul_apply, LinearMap.sum_apply,
      Module.End.mul_apply]
    rw [mul_smul, Finset.sum_smul]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change C' i j • P (leg 0 (serreGen D k (.H i))) (P (leg 1 (serreGen D k (.H j))) (u ⊗ₜ v)) = _
    simp only [P, EnvelopingPower.tensorAction_leg_zero, EnvelopingPower.tensorAction_leg_one]
    change C' i j • (ρ (serreGen D k (.H i)) u ⊗ₜ[k] ⁅serreGen D k (.H j), v⁆) = _
    rw [hhu, hhv, TensorProduct.smul_tmul_smul, smul_smul]
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, map_smul, hTc, smul_smul,
      mul_comm]

end HighestWeight

section WeightForm

variable [Fintype I] [dI : DecidableEq I] [Algebra ℚ k] {D : CartanDatum I} (hD : D.IsFiniteType)
  {d : I → kˣ} (hdd : ∀ i, (d i : k) = (D.d i : k)) {C : Matrix I I k}
  (hC : gramMatrix D.a d * C = 1)

include hD hdd hC in
/-- With the symmetrisers of the datum the pairing of integral weights is the invariant form,
times the common divisor of the symmetrisers. -/
theorem sum_gramInverse_eq_weightForm (μ ν : I → ℤ) :
    ∑ i, ∑ j, C i j * ((μ i : k) * (ν j : k)) =
      algebraMap ℚ k ((D.symmetriserGcd : ℚ) * D.weightForm μ ν) := by
  obtain rfl : dI = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  let C₀ : Matrix I I ℚ := Matrix.of fun i j ↦ (D.d i : ℚ) * D.dotMatrix⁻¹ i j * D.d j
  have h0 : (Matrix.of fun i j ↦ (D.a j i : ℚ) * (D.d i : ℚ)⁻¹) * C₀ = 1 := by
    ext i j
    have hB := congrFun (congrFun (Matrix.mul_nonsing_inv D.dotMatrix
      ((Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix)) i) j
    rw [Matrix.mul_apply] at hB ⊢
    have hi : (D.d i : ℚ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'
    calc ∑ l, (D.a l i : ℚ) * (D.d i : ℚ)⁻¹ * ((D.d l : ℚ) * D.dotMatrix⁻¹ l j * D.d j)
        = (D.d i : ℚ)⁻¹ * (∑ l, D.dotMatrix i l * D.dotMatrix⁻¹ l j) * D.d j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [CartanDatum.dotMatrix, Matrix.of_apply, D.dot_comm i l, CartanDatum.dot]
          push_cast
          ring
      _ = (1 : Matrix I I ℚ) i j := by
          rw [hB]
          rcases eq_or_ne i j with rfl | hij
          · simp [inv_mul_cancel₀ hi]
          · simp [Matrix.one_apply_ne hij]
  have hinv : ∀ i, ((d i)⁻¹ : kˣ) = algebraMap ℚ k (D.d i : ℚ)⁻¹ := fun i ↦ by
    have hi : (D.d i : ℚ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'
    refine (d i).inv_eq_of_mul_eq_one_right ?_
    rw [hdd, ← map_natCast (algebraMap ℚ k), ← map_mul, mul_inv_cancel₀ hi, map_one]
  have hgram : gramMatrix D.a d =
      (algebraMap ℚ k).mapMatrix (Matrix.of fun i j ↦ (D.a j i : ℚ) * (D.d i : ℚ)⁻¹) := by
    ext i j
    simp [gramMatrix, hinv, map_intCast]
  have hC0 : C = (algebraMap ℚ k).mapMatrix C₀ := by
    calc C = (algebraMap ℚ k).mapMatrix C₀ * gramMatrix D.a d * C := by
          rw [hgram, ← map_mul, (mul_eq_one_comm).1 h0, map_one, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hC, Matrix.mul_one]
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [CartanDatum.weightForm]
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 := by exact_mod_cast (D.symmetriserGcd_pos).ne'
  rw [CartanDatum.weightForm, mul_div_cancel₀ _ hg]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, hC0]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [C₀, map_intCast]
  ring

end WeightForm

end Canon.FormalQuantumGroup

end
