/-
The collar action seen through a product given by disjoint union.
-/
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.ModuleLift
import Canon.Skein.UnionAlgebra

/-!
# The collar action and disjoint union

Let a linear map of the skein module of a 3-manifold into a commutative algebra turn disjoint
unions into products, as the isomorphism with the character ring at `A = ±1` does. The collar
action of an element of the skein algebra of the boundary is then the multiplication by the
image of that element in the manifold.

## Main results

* `Skein.SkeinModule.IsUnionHom.map_collarAction`
* `Skein.SkeinModule.IsUnionHom.map_collar_mul`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinModule.IsUnionHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [T2Space M] {oF : Manifold.Orientation I F}
  {o : Manifold.Orientation I' M} {e : F × ℝ → M} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [CommRing V] [Algebra R V] {ψ : SkeinModule o R A →ₗ[R] V}

/-- Where disjoint union is the product, an element of the skein algebra of the boundary
multiplies by its image. -/
theorem map_collarAction (hψ : SkeinModule.IsUnionHom ψ) (h : IsCollarOfEnd oF o e)
    (x : SkeinAlgebra oF R A) (m : SkeinModule o R A) :
    ψ (collarAction h R A x m) =
      ψ (SkeinModule.map (thickenedOrientation oF) o R A e x) * ψ m := by
  have key : ((collarAction h R A).toLinearMap.compr₂ ψ) =
      (LinearMap.mul R V).compl₁₂ (ψ ∘ₗ SkeinModule.map (thickenedOrientation oF) o R A e) ψ := by
    refine SkeinModule.hom_ext _ R A fun L₁ => SkeinModule.hom_ext o R A fun L₂ => ?_
    have hex := fun L₁ L₂ => FramedLink.exists_coe_eq_image_union_image
      (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
      (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
      (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
      (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
      (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
      (Collar.disjoint_range_outer_shrink h.2.1) L₁ L₂
    obtain ⟨L, hL⟩ := hex L₁ L₂
    obtain ⟨La, hLa⟩ := hex L₁ ∅
    obtain ⟨Lb, hLb⟩ := hex ∅ L₂
    have ha := h.collarAction_mk_mk R A hLa
    rw [h.collarAction_mk_empty R A] at ha
    have hb := h.collarAction_mk_mk R A hLb
    rw [← SkeinAlgebra.one_def, map_one, Module.End.one_apply] at hb
    have hdisj : Disjoint (La : Set M) (Lb : Set M) := by
      rw [hLa, hLb]
      simp only [FramedLink.coe_empty, Set.image_empty, Set.union_empty, Set.empty_union]
      exact (Collar.disjoint_range_outer_shrink h.2.1).mono
        (Set.image_subset_range _ _) (Set.image_subset_range _ _)
    have hun : (L : Set M) = (La : Set M) ∪ (Lb : Set M) := by
      rw [hL, hLa, hLb]
      simp
    simp only [LinearMap.compr₂_apply, AlgHom.toLinearMap_apply, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply']
    rw [h.collarAction_mk_mk R A hL, ha, hb]
    exact hψ.2 La Lb L hdisj hun
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) m

/-- The image of the skein algebra of the boundary is multiplicative. -/
theorem map_collar_mul (hψ : SkeinModule.IsUnionHom ψ) (h : IsCollarOfEnd oF o e)
    (x y : SkeinAlgebra oF R A) :
    ψ (SkeinModule.map (thickenedOrientation oF) o R A e (x * y)) =
      ψ (SkeinModule.map (thickenedOrientation oF) o R A e x) *
        ψ (SkeinModule.map (thickenedOrientation oF) o R A e y) := by
  have hx := hψ.map_collarAction h x (collarAction h R A y (SkeinModule.mk o R A ∅))
  rw [← Module.End.mul_apply, ← map_mul, h.collarAction_mk_empty R A, h.collarAction_mk_empty R A] at hx
  exact hx

end Skein.SkeinModule.IsUnionHom

end
