/-
Levi-Civita data over an algebra of functions compute the official curvature of a metric.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Surgery.Harnack.FlowAlgebra

/-!
# Levi-Civita data and metrics in coordinates

The proofs about Ricci flow compute with `TensorCalc.LeviCivita`: the components of a metric in an
algebra `A` with derivations.  Such data are realised by a metric `g` on an open set `U` when `A`
has a value at every point of `U`, the components have the values of `g` and the derivations are the
partial derivatives.  Then the curvature quantities of the data have the values of the official
ones.

## Main definitions

* `Published3.Links.LeviCivitaData.IsRealised C g U φ`: the data `C` are realised by `g` on `U`.

## Main results

* `exists_isRealised`: every metric in coordinates realises such data.
* `isRealised_flow`: the data of a Ricci flow in coordinates are realised by the metric at each
  time.
* `scalar_eq`, `ricUp_eq`, `gradScalar_eq`: the scalar curvature, the Ricci endomorphism and the
  gradient of the scalar curvature.
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.LeviCivitaData

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The data `C` are realised by the metric `g` on `U`, for the values `φ y f` of the elements `f`
of the algebra at the points `y` of `U`. -/
structure IsRealised (C : LeviCivita (Fin n) A) (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (U : Set (Space n)) (φ : U → A →ₐ[ℝ] ℝ) : Prop where
  isMetricOn : IsMetricOn g U
  metric : ∀ y a b, φ y (C.g a b) = gram g y a b
  deriv : ∀ (f : A) (F : Space n → ℝ), (∀ y : U, φ y f = F y) → ∀ i (y : U),
    φ y (C.d i f) = pd i F y

variable {C : LeviCivita (Fin n) A} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
  {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ} (h : IsRealised C g U φ)

include h

/-- The inverse metric. -/
theorem eval_G (y : U) (a b : Fin n) : φ y (C.G a b) = ginv g a b y := by
  have h1 : gram g y * Matrix.of (fun a b => φ y (C.G a b)) = 1 := by
    ext a c
    have := congrArg (φ y) (C.g_mul_G a c)
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [h.metric, apply_ite (φ y)] using this
  rw [ginv, Matrix.inv_eq_right_inv h1, Matrix.of_apply]

/-- The derivatives of the metric. -/
theorem eval_d_g (y : U) (i a b : Fin n) :
    φ y (C.d i (C.g a b)) = pd i (fun z => gram g z a b) y :=
  h.deriv _ _ (fun z => h.metric z a b) i y

/-- The Christoffel symbols. -/
theorem eval_Γ (y : U) (i j k : Fin n) : φ y (C.Γ i j k) = gamma g k i j y := by
  rw [gamma_eq h.isMetricOn y.2]
  have h1 : ∀ l, (pd i (fun z => gram g z j l) y + pd j (fun z => gram g z i l) y -
      pd l (fun z => gram g z i j) y) / 2 = ∑ m, φ y (C.Γ i j m) * gram g y m l := fun l => by
    rw [← eval_d_g h, ← eval_d_g h, ← eval_d_g h, C.compat, C.compat, C.compat]
    have e : ∑ m, φ y (C.Γ i l m) * gram g y m j = ∑ m, φ y (C.Γ i l m) * gram g y j m :=
      Finset.sum_congr rfl fun m _ => by rw [gram_symm h.isMetricOn]
    simp only [map_sum, map_add, map_mul, h.metric, Finset.sum_add_distrib, C.Γ_symm j i,
      C.Γ_symm l i, C.Γ_symm l j, gram_symm h.isMetricOn y _ l, e]
    ring
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc φ y (C.Γ i j k) = ∑ m, φ y (C.Γ i j m) * if m = k then 1 else 0 := by simp
    _ = _ := Finset.sum_congr rfl fun m _ => by
      rw [← sum_gram_mul_ginv h.isMetricOn y.2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

/-- The curvature tensor. -/
theorem eval_R (y : U) (i j k l : Fin n) : φ y (C.R i j k l) = riem g i j k l y := by
  rw [riem_eq h.isMetricOn y.2]
  simp only [LeviCivita.R, map_add, map_sub, map_sum, map_mul, eval_Γ h, Finset.sum_sub_distrib]
  rw [h.deriv _ _ (fun z => eval_Γ h z j k l), h.deriv _ _ (fun z => eval_Γ h z i k l)]
  ring

/-- **The Ricci tensor.** -/
theorem eval_ric (y : U) (j k : Fin n) :
    φ y (C.ric j k) = Riemannian.ricci g y (vec j) (vec k) := by
  simp only [LeviCivita.ric, map_sum, eval_R h]
  rfl

/-- **The scalar curvature.** -/
theorem scalar_eq (y : U) : φ y C.scalar = Published3.Riemannian.scalarCurvature g y := by
  rw [← Coordinates.scal_eq h.isMetricOn y.2]
  simp only [LeviCivita.scalar, map_sum, map_mul, eval_G h, eval_ric h]
  rfl

omit h in
/-- The components of a raised covector. -/
theorem inverse_apply_eq_sum (hg : IsMetricOn g U) {y : Space n} (hy : y ∈ U) (α : Space n →L[ℝ] ℝ)
    (l : Fin n) : ContinuousLinearMap.inverse (g y) α l = ∑ a, ginv g a l y * α (vec a) := by
  set X := ContinuousLinearMap.inverse (g y) α with hX
  have hα : ∀ a, α (vec a) = ∑ k, X k * gram g y k a := fun a => by
    rw [← (hg.isInvertible hy).self_apply_inverse α, ← hX]
    exact bilin_eq_sum (g y) X (vec a)
  simp only [hα, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc X l = ∑ k, X k * if k = l then 1 else 0 := by simp
    _ = _ := Finset.sum_congr rfl fun k _ => by
      rw [← sum_gram_mul_ginv hg hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

/-- **The Ricci endomorphism.** -/
theorem ricUp_eq (y : U) (i l : Fin n) :
    φ y (C.ricUp i l) = Published3.Riemannian.ricciEndomorphism g y (vec i) l := by
  rw [Published3.Riemannian.ricciEndomorphism, inverse_apply_eq_sum h.isMetricOn y.2]
  simp only [LeviCivita.ricUp, map_sum, map_mul, eval_G h, eval_ric h]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- **The gradient of the scalar curvature.** -/
theorem gradScalar_eq (y : U) (l : Fin n) : φ y (C.gradScalar l) =
    Published3.Riemannian.gradient g (Published3.Riemannian.scalarCurvature g) y l := by
  rw [Published3.Riemannian.gradient_eq_inverse, inverse_apply_eq_sum h.isMetricOn y.2]
  simp only [LeviCivita.gradScalar, map_sum, map_mul, eval_G h, h.deriv _ _ (scalar_eq h)]
  rfl

omit h in
/-- The derivations of the algebra of smooth functions on an open set are the partial
derivatives. -/
theorem evalAt_dirDeriv_eq (hU : IsOpen U) {f : smoothAlgebra U} {F : Space n → ℝ}
    (hF : ∀ y : U, evalAt y f = F y) (i : Fin n) (y : U) :
    evalAt y (dirDeriv hU.uniqueDiffOn (vec i) f) = pd i F y := by
  rw [evalAt_dirDeriv, fderivWithin_of_isOpen hU y.2]
  refine pd_congr ?_ i
  filter_upwards [hU.mem_nhds y.2] with z hz
  exact (extendZero_of_mem f.1 hz).trans (hF ⟨z, hz⟩)

omit h in
/-- Every metric in coordinates realises Levi-Civita data, over the algebra of the smooth functions
on its domain. -/
theorem exists_isRealised (hg : IsMetricOn g U) :
    ∃ C : LeviCivita (Fin n) (smoothAlgebra U), IsRealised C g U evalAt := by
  have hd := fun (f : smoothAlgebra U) (F : Space n → ℝ) (hF : ∀ y : U, evalAt y f = F y) =>
    evalAt_dirDeriv_eq hg.isOpen hF
  refine ⟨{
    d := fun i => dirDeriv hg.isOpen.uniqueDiffOn (vec i)
    g := fun a b => smoothFun (fun z => gram g z a b) (contDiffOn_gram hg a b)
    G := fun a b => smoothFun (ginv g a b) (contDiffOn_ginv hg a b)
    Γ := fun i j l => smoothFun (gamma g l i j) (contDiffOn_gamma hg l i j)
    d_comm := fun i j f => dirDeriv_comm _
      (subset_closure.trans_eq (congrArg closure hg.isOpen.interior_eq.symm)) _ _ f
    g_symm := fun a b => smoothAlgebra_ext fun y => gram_symm hg y a b
    g_mul_G := fun a c => smoothAlgebra_ext fun y => by
      rw [map_sum, apply_ite (evalAt y), map_one, map_zero]
      exact sum_gram_mul_ginv hg y.2 a c
    Γ_symm := fun i j l => smoothAlgebra_ext fun y => gamma_symm hg y l i j
    compat := fun i a b => smoothAlgebra_ext fun y => by
      rw [hd _ (fun z => gram g z a b) (fun _ => rfl), pd_gram hg y.2, ← Finset.sum_add_distrib,
        map_sum]
      rfl }, hg, fun _ _ _ => rfl, hd⟩

omit h in
/-- The data of a Ricci flow in coordinates are realised by the metric at each time. -/
theorem isRealised_flow (α : FlowData n) {t : ℝ} (ht : t ∈ α.I) :
    IsRealised α.leviCivita (α.G t) α.U fun y => evalAt ⟨(t, (y : Space n)), ht, y.2⟩ where
  isMetricOn := α.isFlowOn.isMetricOn t
  metric _ _ _ := rfl
  deriv f F hF i y := by
    rw [FlowData.evalAt_d (F := fun s z => extendZero f.1 (s, z))
      fun q => (extendZero_coe f.1 q).symm]
    refine pd_congr ?_ i
    filter_upwards [(α.isFlowOn.isMetricOn t).isOpen.mem_nhds y.2] with z hz
    exact (extendZero_of_mem f.1 (p := (t, z)) ⟨ht, hz⟩).trans (hF ⟨z, hz⟩)

end Published3.Links.LeviCivitaData
