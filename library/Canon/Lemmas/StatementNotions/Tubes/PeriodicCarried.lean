/-
Periodic homeomorphisms carried into periodic tubes in space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Homeomorphisms carried into periodic tubes

Finitely many disjoint tubes in space are given by periodic maps of `ℝ × ℂ`, the open arcs over
the parameters that are not integers, the circles over all parameters.  A periodic homeomorphism
of `ℝ × ℂ` that is the identity outside a closed part of the parameters times a smaller disc is
carried by them to a homeomorphism of space.

## Main definitions and results

* `StatementNotions.Tubes.IsPeriodicTubes`
* `StatementNotions.Tubes.IsPeriodicTubes.exists_homeomorph_carried`
-/

open Set Filter Topology Metric Function Module

noncomputable section

namespace StatementNotions.Tubes

variable {ι : Type*} {F : ι → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {T : ι → Set ℝ} {R : ℝ}

/-- The maps `F i` are tubes of radius `R` over the periodic sets of parameters `T i`, disjoint
and injective up to the period. -/
structure IsPeriodicTubes (F : ι → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (T : ι → Set ℝ) (R : ℝ) :
    Prop where
  isOpen : ∀ i, IsOpen (T i)
  add_one_mem : ∀ i t, t + 1 ∈ T i ↔ t ∈ T i
  continuousOn : ∀ i, ContinuousOn (F i) (T i ×ˢ ball 0 R)
  periodic : ∀ i, ∀ p ∈ T i ×ˢ ball (0 : ℂ) R, F i (p.1 + 1, p.2) = F i p
  inj : ∀ i j, ∀ p ∈ T i ×ˢ ball (0 : ℂ) R, ∀ q ∈ T j ×ˢ ball (0 : ℂ) R, F i p = F j q →
    i = j ∧ ∃ n : ℤ, q = p + ((n : ℝ), 0)

/-- A map that commutes with the shift by the period commutes with its multiples. -/
theorem shift_int_of_shift {Λ : ℝ × ℂ → ℝ × ℂ} (hΛ : ∀ p, Λ (p + (1, 0)) = Λ p + (1, 0))
    (n : ℤ) (p : ℝ × ℂ) : Λ (p + ((n : ℝ), 0)) = Λ p + ((n : ℝ), 0) := by
  have hper : Periodic (fun s : ℝ => Λ (p + (s, 0)) - (s, 0)) 1 := fun s => by
    simp only
    rw [show p + (s + 1, (0 : ℂ)) = p + (s, 0) + (1, 0) by simp [add_assoc], hΛ,
      show ((s + 1 : ℝ), (0 : ℂ)) = (s, 0) + (1, 0) by simp, add_sub_add_right_eq_sub]
  have h := hper.int_mul_eq n
  simp only [mul_one, Prod.mk_zero_zero, add_zero, sub_zero] at h
  exact sub_eq_iff_eq_add.1 h

/-- A periodic set of parameters contains the integral translates of its points. -/
theorem mem_add_int_iff {s : Set ℝ} (hs : ∀ t, t + 1 ∈ s ↔ t ∈ s) (t : ℝ) (n : ℤ) :
    t + n ∈ s ↔ t ∈ s := by
  have hper : Periodic (fun r => r ∈ s) 1 := fun r => propext (hs r)
  simpa using iff_of_eq (hper.int_mul n t)

namespace IsPeriodicTubes

theorem apply_add_int (h : IsPeriodicTubes F T R) (i : ι) {p : ℝ × ℂ}
    (hp : p ∈ T i ×ˢ ball (0 : ℂ) R) (n : ℤ) : F i (p + ((n : ℝ), 0)) = F i p := by
  induction n using Int.induction_on with
  | zero => rw [Int.cast_zero, Prod.mk_zero_zero, add_zero]
  | succ n ih =>
    have hn : p + (((n : ℤ) : ℝ), 0) ∈ T i ×ˢ ball (0 : ℂ) R :=
      ⟨(mem_add_int_iff (h.add_one_mem i) p.1 n).2 hp.1, by simpa using hp.2⟩
    rw [← ih, ← h.periodic i _ hn]
    congr 1
    ext <;> simp [add_assoc]
  | pred n ih =>
    have hn : p + (((-(n : ℤ) - 1 : ℤ) : ℝ), 0) ∈ T i ×ˢ ball (0 : ℂ) R :=
      ⟨(mem_add_int_iff (h.add_one_mem i) p.1 _).2 hp.1, by simpa using hp.2⟩
    rw [← ih, ← h.periodic i _ hn]
    congr 1
    ext <;> simp
    ring

/-- The image of an open set in the domain of a tube is open. -/
theorem isOpen_image (h : IsPeriodicTubes F T R) (i : ι) {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (hUT : U ⊆ T i ×ˢ ball 0 R) : IsOpen (F i '' U) := by
  have e : F i '' U = ⋃ t₀ : ℝ, F i '' (U ∩ Ioo t₀ (t₀ + 1) ×ˢ univ) := by
    rw [← image_iUnion, ← inter_iUnion, inter_eq_left.2]
    rintro ⟨t, w⟩ -
    exact mem_iUnion.2 ⟨t - 1 / 2, ⟨by linarith, by linarith⟩, trivial⟩
  rw [e]
  refine isOpen_iUnion fun t₀ => Brouwer.isOpen_image_of_injOn_of_finrank_eq ?_
    (hU.inter (isOpen_Ioo.prod isOpen_univ)) ((h.continuousOn i).mono (inter_subset_left.trans hUT))
    fun p hp q hq e => ?_
  · simp [Complex.finrank_real_complex]
  · obtain ⟨-, n, rfl⟩ := h.inj i i p (hUT hp.1) q (hUT hq.1) e
    have h1 : (n : ℝ) < 1 := by linarith [hp.2.1.1, (show p.1 + n < t₀ + 1 from hq.2.1.2)]
    have h2 : -1 < (n : ℝ) := by linarith [hp.2.1.2, (show t₀ < p.1 + n from hq.2.1.1)]
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1
      (abs_lt.2 ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩)
    simp

variable [Finite ι]

/-- **Periodic homeomorphisms are carried into the tubes.** -/
theorem exists_homeomorph_carried (h : IsPeriodicTubes F T R) {T' : ι → Set ℝ} {R' : ℝ}
    (hT' : ∀ i, IsClosed (T' i)) (hTT : ∀ i, T' i ⊆ T i)
    (hT'1 : ∀ i t, t + 1 ∈ T' i ↔ t ∈ T' i) (hR : R' < R) (Λ : ι → ℝ × ℂ ≃ₜ ℝ × ℂ)
    (hΛ : ∀ i p, Λ i (p + (1, 0)) = Λ i p + (1, 0))
    (hsupp : ∀ i, ∀ p ∉ T' i ×ˢ closedBall (0 : ℂ) R', Λ i p = p) :
    ∃ H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ i, ∀ p ∈ T i ×ˢ ball (0 : ℂ) R, H (F i p) = F i (Λ i p)) ∧
      ∀ y, (∀ i, ∀ p ∈ T' i ×ˢ closedBall (0 : ℂ) R', F i p ≠ y) → H y = y := by
  classical
  have hsub : ∀ i, T' i ×ˢ closedBall (0 : ℂ) R' ⊆ T i ×ˢ ball (0 : ℂ) R := fun i =>
    prod_mono (hTT i) (closedBall_subset_ball hR)
  -- the compact set of the points that move
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ i, F i '' ((T' i ∩ Icc 0 1) ×ˢ closedBall (0 : ℂ) R') with hCdef
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (((isCompact_Icc.inter_left (hT' i)).prod (isCompact_closedBall 0 R')).image_of_continuousOn
      ((h.continuousOn i).mono fun p hp => hsub i ⟨hp.1.1, hp.2⟩)).isClosed
  have hCmem : ∀ i, ∀ p ∈ T' i ×ˢ closedBall (0 : ℂ) R', F i p ∈ C := fun i p hp => by
    refine mem_iUnion.2 ⟨i, p + (((-⌊p.1⌋ : ℤ) : ℝ), 0), ⟨⟨?_, ?_⟩, ?_⟩,
      h.apply_add_int i (hsub i hp) _⟩
    · exact (mem_add_int_iff (hT'1 i) p.1 _).2 hp.1
    · constructor <;> simp <;> linarith [Int.floor_le p.1, Int.lt_floor_add_one p.1]
    · simpa using hp.2
  -- one homeomorphism of the parameters carried into the tubes
  let carry (Λ : ι → ℝ × ℂ ≃ₜ ℝ × ℂ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    if hy : ∃ x : ι × ℝ × ℂ, x.2 ∈ T x.1 ×ˢ ball (0 : ℂ) R ∧ F x.1 x.2 = y then
      F hy.choose.1 (Λ hy.choose.1 hy.choose.2) else y
  have key : ∀ Λ : ι → ℝ × ℂ ≃ₜ ℝ × ℂ, (∀ i p, Λ i (p + (1, 0)) = Λ i p + (1, 0)) →
      (∀ i, ∀ p ∉ T' i ×ˢ closedBall (0 : ℂ) R', Λ i p = p) →
      (∀ i, MapsTo (Λ i) (T i ×ˢ ball (0 : ℂ) R) (T i ×ˢ ball (0 : ℂ) R)) ∧
      (∀ i, ∀ p ∈ T i ×ˢ ball (0 : ℂ) R, carry Λ (F i p) = F i (Λ i p)) ∧
      (∀ y, (∀ i, ∀ p ∈ T' i ×ˢ closedBall (0 : ℂ) R', F i p ≠ y) → carry Λ y = y) ∧
      Continuous (carry Λ) := by
    intro Λ hΛ hsupp
    have hmaps : ∀ i, MapsTo (Λ i) (T i ×ˢ ball (0 : ℂ) R) (T i ×ˢ ball (0 : ℂ) R) := by
      intro i p hp
      by_cases hpS : p ∈ T' i ×ˢ closedBall (0 : ℂ) R'
      · refine hsub i ?_
        by_contra hq
        exact hq (by rw [(Λ i).injective (hsupp i _ hq)]; exact hpS)
      · rwa [hsupp i p hpS]
    have happly : ∀ i, ∀ p ∈ T i ×ˢ ball (0 : ℂ) R, carry Λ (F i p) = F i (Λ i p) := by
      intro i p hp
      have hy : ∃ x : ι × ℝ × ℂ, x.2 ∈ T x.1 ×ˢ ball (0 : ℂ) R ∧ F x.1 x.2 = F i p :=
        ⟨(i, p), hp, rfl⟩
      simp only [carry, dif_pos hy]
      obtain ⟨hq, e⟩ := hy.choose_spec
      obtain ⟨e1, n, e2⟩ := h.inj _ _ _ hq p hp e
      generalize hy.choose = x at *
      obtain ⟨j, q⟩ := x
      obtain rfl : j = i := e1
      subst e2
      rw [shift_int_of_shift (hΛ j) n q]
      exact (h.apply_add_int j (hmaps j hq) n).symm
    have hfix : ∀ y, (∀ i, ∀ p ∈ T' i ×ˢ closedBall (0 : ℂ) R', F i p ≠ y) → carry Λ y = y := by
      intro y hy
      by_cases he : ∃ x : ι × ℝ × ℂ, x.2 ∈ T x.1 ×ˢ ball (0 : ℂ) R ∧ F x.1 x.2 = y
      · obtain ⟨⟨i, p⟩, hp, rfl⟩ := he
        rw [happly i p hp, hsupp i p fun hm => hy i p hm rfl]
      · exact dif_neg he
    refine ⟨hmaps, happly, hfix, continuous_iff_continuousAt.2 fun y => ?_⟩
    by_cases hy : y ∈ C
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
      have hp' : p ∈ T i ×ˢ ball (0 : ℂ) R := hsub i ⟨hp.1.1, hp.2⟩
      have hdom : T i ×ˢ ball (0 : ℂ) R ∈ 𝓝 p := ((h.isOpen i).prod isOpen_ball).mem_nhds hp'
      -- continuity descends along an open map
      refine fun V hV => ?_
      rw [happly i p hp'] at hV
      have hc : ContinuousAt (F i ∘ Λ i) p :=
        ((h.continuousOn i).continuousAt (((h.isOpen i).prod isOpen_ball).mem_nhds
          (hmaps i hp'))).comp (Λ i).continuous.continuousAt
      obtain ⟨U, hUV, hUo, hpU⟩ := _root_.mem_nhds_iff.1 (inter_mem (hc hV) hdom)
      rw [Filter.mem_map]
      refine mem_of_superset ((h.isOpen_image i hUo fun q hq => (hUV hq).2).mem_nhds
        (mem_image_of_mem _ hpU)) ?_
      rintro _ ⟨q, hq, rfl⟩
      show carry Λ (F i q) ∈ V
      rw [happly i q (hUV hq).2]
      exact (hUV hq).1
    · refine continuousAt_id.congr ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hy] with z hz
      exact (hfix z fun i p hp e => hz (e ▸ hCmem i p hp)).symm
  have hsymm : ∀ i p, (Λ i).symm (p + (1, 0)) = (Λ i).symm p + (1, 0) := fun i p => by
    rw [Homeomorph.symm_apply_eq, hΛ, Homeomorph.apply_symm_apply]
  have hsupp' : ∀ i, ∀ p ∉ T' i ×ˢ closedBall (0 : ℂ) R', (Λ i).symm p = p := fun i p hp => by
    rw [Homeomorph.symm_apply_eq, hsupp i p hp]
  obtain ⟨hm, ha, hf, hc⟩ := key Λ hΛ hsupp
  obtain ⟨hm', ha', hf', hc'⟩ := key (fun i => (Λ i).symm) hsymm hsupp'
  have hboth : ∀ y, carry (fun i => (Λ i).symm) (carry Λ y) = y ∧
      carry Λ (carry (fun i => (Λ i).symm) y) = y := fun y => by
    by_cases he : ∃ i, ∃ p ∈ T' i ×ˢ closedBall (0 : ℂ) R', F i p = y
    · obtain ⟨i, p, hp, rfl⟩ := he
      constructor
      · rw [ha i p (hsub i hp), ha' i _ (hm i (hsub i hp)), Homeomorph.symm_apply_apply]
      · rw [ha' i p (hsub i hp), ha i _ (hm' i (hsub i hp)), Homeomorph.apply_symm_apply]
    · push Not at he
      rw [hf y he, hf' y he, hf y he]
      exact ⟨rfl, rfl⟩
  exact ⟨{ toFun := carry Λ
           invFun := carry fun i => (Λ i).symm
           left_inv := fun y => (hboth y).1
           right_inv := fun y => (hboth y).2
           continuous_toFun := hc
           continuous_invFun := hc' }, ha, hf⟩

end IsPeriodicTubes

end StatementNotions.Tubes

end
