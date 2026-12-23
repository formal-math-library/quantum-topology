/-
The Levi-Civita connection of a product metric.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.ProductMetric
import Canon.Riemannian.Curvature

/-!
# The Levi-Civita connection of a product metric

* `Published3.Riemannian.isInvertible_productMetric`: the product of nondegenerate metrics is
  nondegenerate.
* `Published3.Riemannian.christoffel_productMetric`: the Christoffel symbols of a product metric are
  the pairs of those of the factors.
* `Published3.Riemannian.sectionalCurvature_productMetric_eq_zero`: a plane spanned by a tangent
  vector of one factor and a tangent vector of the other has curvature zero.
-/

namespace Published3.Riemannian

open _root_.Riemannian (christoffel curvature sectionalCurvature)

set_option maxSynthPendingDepth 3

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {h : F → F →L[ℝ] F →L[ℝ] ℝ} {L : V ≃L[ℝ] E × F} {y : V}

/-- The value of a product metric on two vectors. -/
theorem productMetric_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (h : F → F →L[ℝ] F →L[ℝ] ℝ)
    (L : V ≃L[ℝ] E × F) (y u v : V) :
    productMetric g h L y u v = g (L y).1 (L u).1 (L v).1 + h (L y).2 (L u).2 (L v).2 :=
  rfl

/-- The product of nondegenerate metrics is nondegenerate. -/
theorem isInvertible_productMetric (hg : (g (L y).1).IsInvertible)
    (hh : (h (L y).2).IsInvertible) : (productMetric g h L y).IsInvertible := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  refine ⟨((L.trans (a.prodCongr b)).trans (ContinuousLinearMap.coprodEquivL ℝ)).trans
    (L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)), ?_⟩
  ext u v
  rw [productMetric_apply, ← ha, ← hb]
  simp

/-- The transposed family of bilinear maps is differentiable. -/
theorem differentiableAt_flip {B : V → E →L[ℝ] F →L[ℝ] ℝ} (hB : DifferentiableAt ℝ B y) :
    DifferentiableAt ℝ (fun z => (B z).flip) y := by
  have h := (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.differentiableAt
    (x := B y)
  exact h.comp y hB

/-- A family of bilinear forms stays differentiable when the forms and the points are pulled back by
a linear map. -/
theorem differentiableAt_bilinearComp {B : E → E →L[ℝ] E →L[ℝ] ℝ} (A : V →L[ℝ] E)
    (hB : DifferentiableAt ℝ B (A y)) :
    DifferentiableAt ℝ (fun z => (B (A z)).bilinearComp A A) y :=
  differentiableAt_flip ((differentiableAt_flip
    ((hB.comp y A.differentiableAt).clm_comp (differentiableAt_const A))).clm_comp
      (differentiableAt_const A))

/-- A product metric is differentiable where its factors are. -/
theorem differentiableAt_productMetric (hg : DifferentiableAt ℝ g (L y).1)
    (hh : DifferentiableAt ℝ h (L y).2) : DifferentiableAt ℝ (productMetric g h L) y := by
  have h1 := differentiableAt_bilinearComp (y := y)
    ((ContinuousLinearMap.fst ℝ E F).comp (L : V →L[ℝ] E × F)) hg
  have h2 := differentiableAt_bilinearComp (y := y)
    ((ContinuousLinearMap.snd ℝ E F).comp (L : V →L[ℝ] E × F)) hh
  exact h1.add h2

/-- The derivative of a product metric. -/
theorem fderiv_productMetric (hg : DifferentiableAt ℝ g (L y).1)
    (hh : DifferentiableAt ℝ h (L y).2) (w u v : V) :
    fderiv ℝ (productMetric g h L) y w u v =
      fderiv ℝ g (L y).1 (L w).1 (L u).1 (L v).1 +
        fderiv ℝ h (L y).2 (L w).2 (L u).2 (L v).2 := by
  have hL : HasFDerivAt L (L : V →L[ℝ] E × F) y := L.hasFDerivAt
  have h1 : HasFDerivAt (fun z => g (L z).1 (L u).1 (L v).1) _ y :=
    ((((hg.hasFDerivAt.comp y hL.fst).clm_apply (hasFDerivAt_const (L u).1 y)).clm_apply
      (hasFDerivAt_const (L v).1 y)))
  have h2 : HasFDerivAt (fun z => h (L z).2 (L u).2 (L v).2) _ y :=
    ((((hh.hasFDerivAt.comp y hL.snd).clm_apply (hasFDerivAt_const (L u).2 y)).clm_apply
      (hasFDerivAt_const (L v).2 y)))
  rw [← _root_.Riemannian.fderiv_bilin_apply (differentiableAt_productMetric hg hh)]
  simp only [productMetric_apply]
  rw [(h1.fun_add h2).fderiv]
  simp

/-- The Christoffel symbols of a product metric are the pairs of those of the factors. -/
theorem christoffel_productMetric (hg : DifferentiableAt ℝ g (L y).1)
    (hh : DifferentiableAt ℝ h (L y).2) (hgs : ∀ z u v, g z u v = g z v u)
    (hhs : ∀ z u v, h z u v = h z v u) (hgi : (g (L y).1).IsInvertible)
    (hhi : (h (L y).2).IsInvertible) (u v : V) :
    L (christoffel (productMetric g h L) y u v) =
      (christoffel g (L y).1 (L u).1 (L v).1, christoffel h (L y).2 (L u).2 (L v).2) := by
  rw [← L.eq_symm_apply]
  refine _root_.Riemannian.christoffel_eq_of_compatible (Γ := fun u v => L.symm
    (christoffel g (L y).1 (L u).1 (L v).1, christoffel h (L y).2 (L u).2 (L v).2))
    (fun z u v => ?_) (isInvertible_productMetric hgi hhi) (fun u v => ?_) (fun w u v => ?_) u v
  · rw [productMetric_apply, productMetric_apply, hgs, hhs]
  · rw [_root_.Riemannian.christoffel_comm hgs, _root_.Riemannian.christoffel_comm hhs]
  · rw [fderiv_productMetric hg hh, productMetric_apply, productMetric_apply,
      _root_.Riemannian.fderiv_eq_christoffel hgs hgi,
      _root_.Riemannian.fderiv_eq_christoffel hhs hhi]
    simp only [L.apply_symm_apply]
    ring

/-- The Christoffel symbols vanish if one of the two vectors does. -/
theorem christoffel_zero (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z a : E) :
    christoffel g z a 0 = 0 ∧ christoffel g z 0 a = 0 := by
  simp [christoffel, _root_.Riemannian.christoffelLower]

/-- A plane spanned by a tangent vector of one factor and a tangent vector of the other factor has
curvature zero. -/
theorem sectionalCurvature_productMetric_eq_zero (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (hgs : ∀ z u v, g z u v = g z v u)
    (hhs : ∀ z u v, h z u v = h z v u) (hgi : ∀ z, (g z).IsInvertible)
    (hhi : ∀ z, (h z).IsInvertible) {u v : V} (hu : (L u).2 = 0) (hv : (L v).1 = 0) :
    sectionalCurvature (productMetric g h L) y u v = 0 := by
  have hΓ := fun (z a b : V) => L.eq_symm_apply.2 (christoffel_productMetric (L := L) (y := z)
    (hg _) (hh _) hgs hhs (hgi _) (hhi _) a b)
  have h1 : ∀ z, christoffel (productMetric g h L) z v u = 0 := fun z => by
    rw [hΓ, hu, hv, (christoffel_zero g _ _).2, (christoffel_zero h _ _).1]
    exact map_zero L.symm
  have h2 : fderiv ℝ (fun z => christoffel (productMetric g h L) z u u) y v = 0 := by
    by_cases hd : DifferentiableAt ℝ (fun z => christoffel (productMetric g h L) z u u) y
    · have h3 : HasDerivAt (fun t : ℝ => christoffel (productMetric g h L) (y + t • v) u u)
          (fderiv ℝ (fun z => christoffel (productMetric g h L) z u u) y v) 0 := by
        have h5 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h5 (by simp)
      have h4 : (fun t : ℝ => christoffel (productMetric g h L) (y + t • v) u u) =
          fun _ => christoffel (productMetric g h L) y u u := by
        funext t
        rw [hΓ, hΓ]
        simp [hu, hv, (christoffel_zero h _ _).1]
      rw [h4] at h3
      exact h3.unique (hasDerivAt_const _ _)
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  have h3 : christoffel (productMetric g h L) y v
      (christoffel (productMetric g h L) y u u) = 0 := by
    rw [hΓ y u u, hΓ]
    simp [hu, hv, (christoffel_zero g _ _).2, (christoffel_zero h _ _).1]
  rw [sectionalCurvature, curvature, h2, h3]
  simp [h1, (christoffel_zero (productMetric g h L) _ _).1]

end Published3.Riemannian
