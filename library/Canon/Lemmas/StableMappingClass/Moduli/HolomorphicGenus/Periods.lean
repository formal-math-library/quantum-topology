/-
The real dimension of the holomorphic forms is the rank of the classes of maps to the circle.
-/
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.CircleForms
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Hodge
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.SmallImage
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Holomorphic forms and classes of maps to the circle

On a compact Riemann surface on which `∂̄` is solvable against the holomorphic forms, the
holomorphic forms congruent to the forms of a maximal independent family of classes of maps to the
circle are a real basis.

## Main results

* `StableMappingClass.Moduli.finrank_H1_eq_two_mul_finrank`
-/

open Bruschlinsky Filter Module RiemannSurface Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

variable (X) in
/-- The exact real forms `∂H`. -/
def exactForms : Submodule ℝ (atlas ℂ X → ℂ → ℂ) where
  carrier := {a | ∃ H : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H ∧ a = del fun x => (H x : ℂ)}
  zero_mem' := by
    refine ⟨fun _ => 0, contMDiff_const, ?_⟩
    funext e z
    by_cases hz : z ∈ e.1.target
    · simp [del, indicator_of_mem hz, Function.comp_def,
        (wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).1]
    · simp [del, indicator_of_notMem hz]
  add_mem' {a b} := by
    rintro ⟨H, hH, rfl⟩ ⟨K, hK, rfl⟩
    refine ⟨fun x => H x + K x, hH.add hK, ?_⟩
    rw [← (dbar_add (isSmoothFunction_ofReal hH) (isSmoothFunction_ofReal hK)).2]
    congr 1
    funext x
    simp
  smul_mem' c a := by
    rintro ⟨H, hH, rfl⟩
    refine ⟨fun x => c * H x, contMDiff_const.mul hH, ?_⟩
    have h := (dbar_const_mul (c : ℂ) (isSmoothFunction_ofReal hH)).2
    simp only [← Complex.ofReal_mul] at h
    rw [h]
    funext e z
    simp [Complex.real_smul]

/-- `∂H` is exact. -/
theorem del_mem_exactForms {H : X → ℝ} (hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H) :
    (del fun x => (H x : ℂ)) ∈ exactForms X :=
  ⟨H, hH, rfl⟩

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The class of a monomial. -/
theorem cls_prod_zpow {ι : Type*} (s : Finset ι) (u : ι → C(X, Circle)) (p : ι → ℤ) :
    cls (∏ k ∈ s, u k ^ p k) = ∑ k ∈ s, p k • cls (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, cls_mul, cls_zsmul, ih]

variable [CompactSpace X]

/-- **The real dimension of the holomorphic forms is the rank of the classes of maps to the
circle**, given solvability of `∂̄` against the holomorphic forms. -/
theorem finrank_H1_eq_two_mul_finrank [Module.Finite ℤ (H1 X)]
    (hsolve : ∀ σ ∈ zeroOneForms X, (∀ θ ∈ holomorphicOneForms X, formPairing σ θ = 0) →
      ∃ v, IsSmoothFunction v ∧ dbar v = σ) :
    finrank ℤ (H1 X) = 2 * finrank ℂ (holomorphicOneForms X) := by
  classical
  set n := finrank ℤ (H1 X) with hn
  obtain ⟨α, hα⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := H1 X) (n := n) le_rfl
  choose u b hcls hb using fun k => exists_isPhaseForm_cls_eq (α k)
  choose η hη H hH hbη using fun k =>
    exists_eq_holomorphic_add_del hsolve (hb k).mem_realClosedForms
  have hind : ∀ p : Fin n → ℤ, IsNull (∏ k, u k ^ p k) → p = 0 := fun p hp => funext fun k => by
    have h := cls_eq_zero_iff.2 hp
    rw [cls_prod_zpow] at h
    simp only [hcls] at h
    exact Fintype.linearIndependent_iff.1 hα p h k
  -- independence
  have hli : LinearIndependent ℝ η := by
    refine Fintype.linearIndependent_iff.2 fun r hr k => ?_
    obtain ⟨H₀, hH₀, heq⟩ := (exactForms X).sum_mem (t := Finset.univ)
      fun k _ => (exactForms X).smul_mem (r k) (del_mem_exactForms (hH k))
    have hsum : ∑ k, r k • b k = del fun x => (H₀ x : ℂ) := by
      simp only [hbη, smul_add, Finset.sum_add_distrib, hr, zero_add, heq]
    refine congrFun (eq_zero_of_locally_sum_phase_eq u hind r
      ⟨H₀, hH₀.continuous⟩ fun x => ?_) k
    choose W F hxW hF hFu using fun k => (hb k).2 x
    have hV : IsOpen (⋂ k, W k) := isOpen_iInter_of_finite fun k => (hF k).isOpen
    have hP := isRealPrimitive_sum Finset.univ hV fun k =>
      ((hF k).mono hV (iInter_subset W k)).const_smul (r k)
    rw [hsum] at hP
    refine ⟨_, inter_mem (hV.mem_nhds (mem_iInter.2 hxW))
      (hP.eventually_sub_eq (isRealPrimitive_del hH₀) (mem_iInter.2 hxW) (mem_univ x)), F,
      fun k => (hF k).contMDiffOn.continuousOn.continuousAt ((hF k).isOpen.mem_nhds (hxW k)),
      fun k y hy => hFu k y (mem_iInter.1 hy.1 k), fun y hy => hy.2⟩
  -- spanning
  set P := Submodule.span ℝ (Set.range η) with hP
  have hPle : P ≤ (holomorphicOneForms X).restrictScalars ℝ :=
    Submodule.span_le.2 (range_subset_iff.2 hη)
  have hbM : ∀ k, b k ∈ P ⊔ exactForms X := fun k => by
    rw [hbη k]
    exact Submodule.add_mem_sup (Submodule.subset_span (mem_range_self k))
      (del_mem_exactForms (hH k))
  have hspan : P = (holomorphicOneForms X).restrictScalars ℝ := by
    refine le_antisymm hPle fun θ hθ => ?_
    obtain ⟨m, w, c, r, H₁, hw, hH₁, hθeq⟩ :=
      exists_eq_sum_phaseForms (holomorphicOneForms_le_realClosedForms hθ)
    have hc : ∀ j, c j ∈ P ⊔ exactForms X := fun j => by
      -- a multiple of the class of `w j` is a combination of the `α k`
      have hdep : ¬ LinearIndependent ℤ
          (fun o : Option (Fin n) => Option.elim o (cls (w j)) α) := fun h => by
        have := h.fintype_card_le_finrank
        rw [Fintype.card_option, Fintype.card_fin] at this
        exact this.not_gt (Nat.lt_of_succ_le le_rfl)
      obtain ⟨q, hq, o, ho⟩ := Fintype.not_linearIndependent_iff.1 hdep
      rw [Fintype.sum_option] at hq
      simp only [Option.elim] at hq
      have hq0 : q none ≠ 0 := fun h0 => by
        rw [h0, zero_smul, zero_add] at hq
        have h := Fintype.linearIndependent_iff.1 hα _ hq
        cases o with
        | none => exact ho h0
        | some k => exact ho (h k)
      have hform := (((hw j).zpow (q none)).mul
        (isPhaseForm_prod Finset.univ fun k => (hb k).zpow (q (some k))))
      obtain ⟨H₂, hH₂, hex⟩ := hform.exists_eq_del_of_isNull (cls_eq_zero_iff.1 (by
        rw [cls_mul, cls_zsmul, cls_prod_zpow]
        simpa only [hcls] using hq))
      have hmul : ((q none : ℝ) • c j) ∈ P ⊔ exactForms X := by
        rw [eq_sub_of_add_eq hex]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (del_mem_exactForms hH₂))
          (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hbM k))
      simpa [smul_smul, hq0] using Submodule.smul_mem _ ((q none : ℝ))⁻¹ hmul
    have hθM : θ ∈ P ⊔ exactForms X := by
      rw [hθeq]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hc j))
        (Submodule.mem_sup_right (del_mem_exactForms hH₁))
    obtain ⟨s, hs, d, ⟨H₃, hH₃, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hθM
    have h := eq_zero_of_del_mem_holomorphicOneForms hH₃
      (((holomorphicOneForms X).add_mem_iff_right (hPle hs)).1 hθ)
    rwa [h, add_zero]
  have hfin : finrank ℝ ((holomorphicOneForms X).restrictScalars ℝ) = n := by
    rw [← hspan, hP, finrank_span_eq_card hli, Fintype.card_fin]
  rw [← hfin, ← finrank_real_of_complex]
  rfl

end StableMappingClass.Moduli
