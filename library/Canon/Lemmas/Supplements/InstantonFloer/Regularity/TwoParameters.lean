/-
Parameters with a singular zero, for equations with further parameters in a space of finite
dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SingularZeros
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ParameterOperator

/-!
# Parameters of two kinds

An equation of class `C¹` has parameters in a Banach space and in a space of finite dimension, and a
smooth condition on the latter.  It restricts to smaller spaces, where it is smooth.  At one zero its
derivative is onto.  Then the parameters of the first kind with a singular zero nearby form a closed
set without interior.

## Main result

* `Supplements.exists_isClosed_of_restriction`: the singular parameters.
-/

open Function Set Filter
open scoped ContDiff Topology
open FurtherProofs.InstantonKnot (IsRegularRestriction)

namespace Supplements

variable {P Q X X' Y Y' Φ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {i : X' →L[ℝ] X} {j : Y' →L[ℝ] Y}
  {Ψ : (P × Q) × X → Y × Φ} {Θ : (P × Q) × X' → Y'} {f : P → Φ}

/-- The unknowns with the parameters of one kind. -/
private def regroup : (Q × P × X) ≃L[ℝ] (P × Q) × X :=
  (ContinuousLinearEquiv.prodAssoc ℝ Q P X).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ Q P).prodCongr (.refl ℝ X))

/-- The derivatives of an equation and of its restriction to smaller spaces. -/
private theorem fst_fderiv_apply (hΨ : DifferentiableAt ℝ Ψ 0) (hΘ : DifferentiableAt ℝ Θ 0)
    (h : ∀ q x, (Ψ (q, i x)).1 = j (Θ (q, x))) (q : P × Q) (x : X') :
    (fderiv ℝ Ψ 0 (q, i x)).1 = j (fderiv ℝ Θ 0 (q, x)) := by
  have h1 : HasFDerivAt (fun z : (P × Q) × X' => (Ψ (z.1, i z.2)).1)
      (.fst ℝ Y Φ ∘L fderiv ℝ Ψ 0 ∘L (ContinuousLinearMap.id ℝ (P × Q)).prodMap i) 0 :=
    (ContinuousLinearMap.fst ℝ Y Φ).hasFDerivAt.comp (0 : (P × Q) × X') (HasFDerivAt.comp
      (f := (ContinuousLinearMap.id ℝ (P × Q)).prodMap i) 0 (by rw [map_zero]; exact hΨ.hasFDerivAt)
        (ContinuousLinearMap.hasFDerivAt _))
  have h2 : HasFDerivAt (fun z : (P × Q) × X' => (Ψ (z.1, i z.2)).1) (j ∘L fderiv ℝ Θ 0) 0 :=
    (j.hasFDerivAt.comp (0 : (P × Q) × X') hΘ.hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun z => h z.1 z.2)
  exact congrArg (fun L => L (q, x)) (h1.unique h2)

variable [FiniteDimensional ℝ P] [CompleteSpace Q] [CompleteSpace X] [CompleteSpace X']
  [CompleteSpace Y] [CompleteSpace Y'] [CompleteSpace Φ]

/-- **The parameters with a singular zero** near a regular one form a closed set without interior,
for equations with further parameters. -/
theorem exists_isClosed_of_restriction (hi : Injective i) (hj : Injective j) (hj' : DenseRange j)
    (hΨ : ContDiff ℝ 1 Ψ) (hΘ : ContDiff ℝ ∞ Θ) (hf : ContDiff ℝ ∞ f)
    (h1 : ∀ q x, (Ψ (q, i x)).1 = j (Θ (q, x))) (h2 : ∀ q x, (Ψ (q, x)).2 = f q.1)
    (hr : ∀ x y, (fderiv ℝ Ψ 0 (0, x)).1 = j y → ∃ x', i x' = x)
    (hF : (fderiv ℝ Ψ 0 ∘L .inr ℝ (P × Q) X).IsFredholm) (hs : Surjective (fderiv ℝ Ψ 0)) :
    ∃ Z : Set Q, IsClosed Z ∧ interior Z = ∅ ∧ ∀ᶠ y in 𝓝 0, Ψ y = 0 → y.1.2 ∉ Z →
      DenseRange fun v : P × X => fderiv ℝ Ψ y ((v.1, 0), v.2) := by
  have hΨ' (z) : DifferentiableAt ℝ Ψ z := hΨ.differentiable one_ne_zero z
  let s : (Q × P × X) ≃L[ℝ] (P × Q) × X := regroup
  have hs' (z : Q × P × X) : fderiv ℝ (Ψ ∘ s) z = fderiv ℝ Ψ (s z) ∘L s.toContinuousLinearMap :=
    ((hΨ' _).hasFDerivAt.comp z s.hasFDerivAt).fderiv
  let D : P × X →L[ℝ] Y × Φ := fderiv ℝ Ψ 0 ∘L s.toContinuousLinearMap ∘L .inr ℝ Q (P × X)
  let g (z : Q × P × X') : Y' × Φ := (Θ ((z.2.1, z.1), z.2.2), f z.2.1)
  have hg : ContDiff ℝ ∞ g := (hΘ.comp (by fun_prop)).prodMk (hf.comp (by fun_prop))
  let i' : P × X' →L[ℝ] P × X := (ContinuousLinearMap.id ℝ P).prodMap i
  let j' : Y' × Φ →L[ℝ] Y × Φ := j.prodMap (.id ℝ Φ)
  have hgΨ (z : Q × P × X') : j' (g z) = (Ψ ∘ s) (z.1, i' z.2) :=
    Prod.ext (h1 _ _).symm (h2 (z.2.1, z.1) (i z.2.2)).symm
  have hD : HasFDerivAt (fun x => (Ψ ∘ s) (0, x)) D 0 := by
    have h3 : HasFDerivAt (Ψ ∘ s) (fderiv ℝ Ψ 0 ∘L s.toContinuousLinearMap) 0 := by
      have h3 := ((hΨ' _).hasFDerivAt.comp (0 : Q × P × X) s.hasFDerivAt)
      rwa [map_zero] at h3
    exact HasFDerivAt.comp (f := fun x => ((0 : Q), x)) 0 h3 (hasFDerivAt_prodMk_right 0 0)
  have h : IsRegularRestriction i' j' D (fderiv ℝ g 0 ∘L .inr ℝ Q (P × X')) := by
    refine ⟨injective_id.prodMap hi, hj.prodMap injective_id, hj'.prodMap denseRange_id,
      fun x => ?_, fun {x y} hxy => ?_⟩
    · have h3 : HasFDerivAt (fun x => j' (g (0, x))) (j' ∘L fderiv ℝ g 0 ∘L .inr ℝ Q (P × X')) 0 :=
        j'.hasFDerivAt.comp (0 : P × X') (HasFDerivAt.comp (f := fun x => ((0 : Q), x)) 0
          (hg.differentiable (by simp) 0).hasFDerivAt (hasFDerivAt_prodMk_right 0 0))
      have h4 : HasFDerivAt (fun x => j' (g (0, x))) (D ∘L i') 0 :=
        (HasFDerivAt.comp (f := i') 0 (by rwa [map_zero]) i'.hasFDerivAt).congr_of_eventuallyEq
          (.of_forall fun x => hgΨ (0, x))
      exact congrArg (fun L => L x) (h3.unique h4)
    · have h3 : (fderiv ℝ Ψ 0 ((x.1, 0), x.2)).1 = j y.1 := congrArg Prod.fst hxy
      have h4 := fst_fderiv_apply (hΨ' 0) (hΘ.differentiable (by simp) 0) h1 (x.1, 0) 0
      have h5 : ((x.1, (0 : Q)), x.2) = ((x.1, 0), 0) + (0, x.2) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      rw [h5, map_add, Prod.fst_add] at h3
      rw [map_zero] at h4
      obtain ⟨x', hx'⟩ := hr x.2 (y.1 - fderiv ℝ Θ 0 ((x.1, 0), 0)) (by
        rw [map_sub, ← h3, ← h4, add_sub_cancel_left])
      exact ⟨(x.1, x'), Prod.ext rfl hx'⟩
  obtain ⟨Z, hZ, hZ', h3⟩ := h.exists_isClosed_of_hasFDerivAt (hΨ.comp s.contDiff) hg hgΨ hD
    (FurtherProofs.PropertyP.isFredholm_of_comp_inr (L := D) hF).1 (by
      rw [hs', map_zero]
      exact hs.comp s.surjective)
  refine ⟨Z, hZ, hZ', ?_⟩
  have h4 : Tendsto s.symm (𝓝 0) (𝓝 0) := s.symm.continuous.tendsto' _ _ (map_zero _)
  filter_upwards [h4.eventually h3] with y hy hy0 hyZ
  have h5 := hy (by rwa [comp_apply, s.apply_symm_apply]) hyZ
  rw [hs', s.apply_symm_apply] at h5
  exact h5

end Supplements
