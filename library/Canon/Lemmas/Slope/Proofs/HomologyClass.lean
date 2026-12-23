/-
The slope of a curve on the boundary of the exterior of a knot is its class in homology.
-/
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.SlopeCurveLoop
import Canon.Lemmas.Slope.SlopeCurveOfLoop
import Canon.Models.TorusLoopHomology
import Canon.Slope.BoundarySlope

/-!
# Slope curves and homology

Let `T` be a tube of a knot `K`.  The boundary of the exterior of `T` is a torus, and its first
homology with integer coefficients has the basis `µ`, `λ` of the meridian and the parallel of `T`.
A simple closed curve of this torus has slope `p/q` if and only if its homology class is
`p µ + q λ` or the opposite class, the curve having no direction.

## Main definitions and results

* `Knot.Tube.boundaryMeridian`, `Knot.Tube.boundaryParallel`: the closed curves `µ` and `λ` on the
  boundary of the exterior.
* `Knot.Tube.isSlopeCurve_iff_homology`: the curves of slope `p/q` are those of class `p µ + q λ`.
* `Knot.Tube.hasSlopeCurves_iff_homology`: a set meets the boundary of the exterior in curves of
  slope `p/q` if and only if the components of the intersection are curves of this class.
-/

open Set TopManifold FirstHomology
open scoped Manifold

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1}

/-- The meridian `θ ↦ T 0 (0, e^{iθ})` as a closed curve on the boundary of the exterior. -/
def boundaryMeridian (T : Tube K) : C(Circle, ↥(boundary 3 ↥T.exterior)) :=
  T.boundaryCoord.comp ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle))

/-- The parallel `t ↦ T 0 (t, 1)` as a closed curve on the boundary of the exterior. -/
def boundaryParallel (T : Tube K) : C(Circle, ↥(boundary 3 ↥T.exterior)) :=
  T.boundaryCoord.comp ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1))

/-- The points of the meridian. -/
theorem boundaryMeridian_exp (T : Tube K) (θ : ℝ) :
    ((T.boundaryMeridian (Circle.exp θ) : ↥T.exterior) : M) = T.meridian 0 0 θ := by
  show T 0 (Complex.arg ((1 : Circle) : ℂ), ((Circle.exp θ : Circle) : ℂ)) =
    T 0 (0, Complex.exp (θ * Complex.I))
  rw [Circle.coe_one, Complex.arg_one, Circle.coe_exp]

/-- The points of the parallel. -/
theorem boundaryParallel_exp (T : Tube K) (t : ℝ) :
    ((T.boundaryParallel (Circle.exp t) : ↥T.exterior) : M) = T.parallel 0 0 t :=
  T.apply_arg_exp 0 t 1

/-- On first homology a closed curve in the coordinates of the boundary is the combination of the
meridian and the parallel given by the degrees of its coordinates. -/
theorem H1map_boundaryCoord_comp (T : Tube K) (γ : C(Circle, Circle × Circle)) :
    H1map ℤ (T.boundaryCoord.comp γ) =
      Circle.degree (ContinuousMap.snd.comp γ) • H1map ℤ T.boundaryMeridian +
        Circle.degree (ContinuousMap.fst.comp γ) • H1map ℤ T.boundaryParallel := by
  have h₁ : torusCurve 1 0 = (ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1) :=
    ContinuousMap.ext fun z => Prod.ext (zpow_one z) (zpow_zero z)
  have h₂ : torusCurve 0 1 = (ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle) :=
    ContinuousMap.ext fun z => Prod.ext (zpow_zero z) (zpow_one z)
  refine LinearMap.ext fun h => ?_
  rw [boundaryMeridian, boundaryParallel, ← h₁, ← h₂, H1map_comp, H1map_comp, H1map_comp,
    H1map_eq_torusCurve, H1map_torusCurve]
  rw [add_comm]
  exact (map_add (H1map ℤ T.boundaryCoord) _ _).trans
    (congrArg₂ _ (map_zsmul _ _ _) (map_zsmul _ _ _))

variable [T2Space M]

/-- The meridian and the parallel are independent in the first homology of the boundary. -/
theorem eq_of_H1map_eq (T : Tube K) {p q p' q' : ℤ}
    (h : p • H1map ℤ T.boundaryMeridian + q • H1map ℤ T.boundaryParallel =
      p' • H1map ℤ T.boundaryMeridian + q' • H1map ℤ T.boundaryParallel) : p = p' ∧ q = q' := by
  have key : ∀ a b : ℤ, a • H1map ℤ T.boundaryMeridian + b • H1map ℤ T.boundaryParallel =
      H1map ℤ (T.boundaryCoord.comp (torusCurve b a)) := fun a b => by
    rw [H1map_boundaryCoord_comp]
    exact congrArg₂ _ (congrArg (· • _) (Circle.degree_zpow a).symm)
      (congrArg (· • _) (Circle.degree_zpow b).symm)
  rw [key, key] at h
  have h' := LinearMap.congr_fun h ((circleEquiv ℤ).symm 1)
  rw [H1map_comp, H1map_comp] at h'
  have h'' := (H1equiv ℤ T.boundaryHomeomorph).injective h'
  obtain ⟨h₁, h₂⟩ := deg_H1map_torusCurve q p ((circleEquiv ℤ).symm 1)
  obtain ⟨h₁', h₂'⟩ := deg_H1map_torusCurve q' p' ((circleEquiv ℤ).symm 1)
  rw [LinearEquiv.apply_symm_apply, mul_one] at h₁ h₂ h₁' h₂'
  exact ⟨h₂.symm.trans ((congrArg _ h'').trans h₂'), h₁.symm.trans ((congrArg _ h'').trans h₁')⟩

/-- **The slope of a curve is its homology class.** -/
theorem isSlopeCurve_iff_homology (T : Tube K) {C : Set ↥(boundary 3 ↥T.exterior)} {p q : ℤ} :
    T.IsSlopeCurve 0 (Subtype.val '' (Subtype.val '' C)) p q ↔ IsCoprime p q ∧
      ∃ γ : C(Circle, ↥(boundary 3 ↥T.exterior)), Function.Injective γ ∧ range γ = C ∧
        H1map ℤ γ = p • H1map ℤ T.boundaryMeridian + q • H1map ℤ T.boundaryParallel := by
  constructor
  · intro hC
    obtain ⟨γ, hγ, hγC, hq, hp⟩ := hC.exists_loop
    refine ⟨hC.isCoprime, T.boundaryCoord.comp γ, T.injective_boundaryCoord.comp hγ,
      Subtype.val_injective.image_injective (Subtype.val_injective.image_injective ?_),
      by rw [H1map_boundaryCoord_comp, hp, hq]⟩
    rw [← hγC, ← range_comp, ← range_comp]
    rfl
  · rintro ⟨hpq, γ, hγ, rfl, h⟩
    let γ' : C(Circle, Circle × Circle) := (T.boundaryHomeomorph.symm : C(_, _)).comp γ
    have hγ' : T.boundaryCoord.comp γ' = γ :=
      ContinuousMap.ext fun z => T.boundaryHomeomorph.apply_symm_apply (γ z)
    rw [← hγ', H1map_boundaryCoord_comp] at h
    obtain ⟨hp, hq⟩ := T.eq_of_H1map_eq h
    have := T.isSlopeCurve_of_loop 0 hpq γ' (T.boundaryHomeomorph.symm.injective.comp hγ) hq hp
    convert this using 1
    rw [← range_comp, ← range_comp, ← hγ']
    rfl

/-- **Curves of slope `p/q` by their homology classes.**  A subset of the exterior meets the
boundary torus in curves of slope `p/q` if and only if it meets the boundary of the exterior and the
components of the intersection are simple closed curves of class `p µ + q λ`. -/
theorem hasSlopeCurves_iff_homology (T : Tube K) (S : Set ↥T.exterior) {p q : ℤ} :
    T.HasSlopeCurves (Subtype.val '' S) p q ↔ IsCoprime p q ∧
      (S ∩ boundary 3 ↥T.exterior).Nonempty ∧
      ∀ x ∈ S ∩ boundary 3 ↥T.exterior, ∃ γ : C(Circle, ↥(boundary 3 ↥T.exterior)),
        Function.Injective γ ∧
          Subtype.val '' range γ = connectedComponentIn (S ∩ boundary 3 ↥T.exterior) x ∧
          H1map ℤ γ = p • H1map ℤ T.boundaryMeridian + q • H1map ℤ T.boundaryParallel := by
  have hset : Subtype.val '' S ∩ T.boundaryTorus 0 =
      Subtype.val '' (S ∩ boundary 3 ↥T.exterior) := by
    rw [boundary_exterior_knot, image_inter_preimage]
  have key : ∀ x ∈ S ∩ boundary 3 ↥T.exterior,
      T.IsSlopeCurve 0 (connectedComponentIn (Subtype.val '' (S ∩ boundary 3 ↥T.exterior)) x) p q ↔
        IsCoprime p q ∧ ∃ γ : C(Circle, ↥(boundary 3 ↥T.exterior)), Function.Injective γ ∧
          Subtype.val '' range γ = connectedComponentIn (S ∩ boundary 3 ↥T.exterior) x ∧
          H1map ℤ γ = p • H1map ℤ T.boundaryMeridian + q • H1map ℤ T.boundaryParallel := by
    intro x hx
    obtain ⟨C, hC⟩ : ∃ C : Set ↥(boundary 3 ↥T.exterior),
        Subtype.val '' C = connectedComponentIn (S ∩ boundary 3 ↥T.exterior) x :=
      ⟨_, Subtype.image_preimage_coe _ _ ▸ inter_eq_right.2
        ((connectedComponentIn_subset _ _).trans inter_subset_right)⟩
    rw [← Manifold3.image_connectedComponentIn_of_isEmbedding Topology.IsEmbedding.subtypeVal hx,
      ← hC, isSlopeCurve_iff_homology]
    simp only [Subtype.val_injective.image_injective.eq_iff]
  rw [HasSlopeCurves, hset, image_nonempty, forall_mem_image]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨((key x hx).1 (h hx)).1, ⟨x, hx⟩, fun y hy => ((key y hy).1 (h hy)).2⟩
  · rintro ⟨hpq, hne, h⟩
    exact ⟨hne, fun x hx => (key x hx).2 ⟨hpq, h x hx⟩⟩

end Knot.Tube
