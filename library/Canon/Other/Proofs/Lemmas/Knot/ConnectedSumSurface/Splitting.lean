import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SplitCurve
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image

/-!
# Exteriors split along an annulus

The exterior of a tube is split into the exteriors of two others when it is their union along the
halves `Re z ≥ 0` and `Re z ≤ 0` of their boundary tori, identified by `z ↦ -conj z`. The other
two halves then make up its boundary torus. If the two tubes are Seifert framed, so is the third.

## Main results

* `Canon.IsExteriorSplitting.image`
* `Canon.IsExteriorSplitting.isSeifertFramed`
-/

noncomputable section

open Set Topology
open scoped ComplexConjugate

namespace Canon

variable {τ₁ τ₂ τ : SolidTorus → SphereThree}

/-- The maps `i₁` and `i₂` make the exterior of `τ` the union of those of `τ₁` and `τ₂`, meeting
in the halves `Re z ≥ 0` and `Re z ≤ 0` of their boundary tori, with the boundary coordinates of
`τ` on the other halves. -/
structure IsExteriorSplitting (h₁ : IsTube τ₁) (h₂ : IsTube τ₂) (h : IsTube τ)
    (i₁ : knotExterior τ₁ → knotExterior τ) (i₂ : knotExterior τ₂ → knotExterior τ) : Prop where
  isClosedEmbedding_left : IsClosedEmbedding i₁
  isClosedEmbedding_right : IsClosedEmbedding i₂
  range_union_range : range i₁ ∪ range i₂ = univ
  eq_iff : ∀ x y, i₁ x = i₂ y ↔ ∃ z z' w : Circle, 0 ≤ (z : ℂ).re ∧ (z' : ℂ) = -conj (z : ℂ) ∧
    x = h₁.isTubeFamily.boundaryTorus () (z, w) ∧ y = h₂.isTubeFamily.boundaryTorus () (z', w)
  left_boundaryTorus : ∀ z w : Circle, (z : ℂ).re ≤ 0 →
    i₁ (h₁.isTubeFamily.boundaryTorus () (z, w)) = h.isTubeFamily.boundaryTorus () (z, w)
  right_boundaryTorus : ∀ z w : Circle, 0 ≤ (z : ℂ).re →
    i₂ (h₂.isTubeFamily.boundaryTorus () (z, w)) = h.isTubeFamily.boundaryTorus () (z, w)

namespace IsExteriorSplitting

variable {h₁ : IsTube τ₁} {h₂ : IsTube τ₂} {h : IsTube τ} {i₁ : knotExterior τ₁ → knotExterior τ}
  {i₂ : knotExterior τ₂ → knotExterior τ}

/-- A splitting is carried along by homeomorphisms of the sphere. -/
theorem image (s : IsExteriorSplitting h₁ h₂ h i₁ i₂) (g₁ g₂ g : SphereThree ≃ₜ SphereThree) :
    IsExteriorSplitting (h₁.homeomorph_comp g₁) (h₂.homeomorph_comp g₂) (h.homeomorph_comp g)
      (knotExteriorHomeomorph g τ ∘ i₁ ∘ (knotExteriorHomeomorph g₁ τ₁).symm)
      (knotExteriorHomeomorph g τ ∘ i₂ ∘ (knotExteriorHomeomorph g₂ τ₂).symm) := by
  set e := knotExteriorHomeomorph g τ
  set e₁ := knotExteriorHomeomorph g₁ τ₁
  set e₂ := knotExteriorHomeomorph g₂ τ₂
  have b : ∀ t, (h.homeomorph_comp g).isTubeFamily.boundaryTorus () t =
      e (h.isTubeFamily.boundaryTorus () t) := fun t => Subtype.ext rfl
  have b₁ : ∀ t, (h₁.homeomorph_comp g₁).isTubeFamily.boundaryTorus () t =
      e₁ (h₁.isTubeFamily.boundaryTorus () t) := fun t => Subtype.ext rfl
  have b₂ : ∀ t, (h₂.homeomorph_comp g₂).isTubeFamily.boundaryTorus () t =
      e₂ (h₂.isTubeFamily.boundaryTorus () t) := fun t => Subtype.ext rfl
  refine ⟨e.isClosedEmbedding.comp (s.isClosedEmbedding_left.comp e₁.symm.isClosedEmbedding),
    e.isClosedEmbedding.comp (s.isClosedEmbedding_right.comp e₂.symm.isClosedEmbedding), ?_,
    fun x y => ?_, fun z w hz => ?_, fun z w hz => ?_⟩
  · rw [range_comp, range_comp, e₁.symm.surjective.range_eq, range_comp, range_comp,
      e₂.symm.surjective.range_eq, image_univ, image_univ, ← image_union, s.range_union_range,
      image_univ, e.surjective.range_eq]
  · obtain ⟨x, rfl⟩ := e₁.surjective x
    obtain ⟨y, rfl⟩ := e₂.surjective y
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, e.injective.eq_iff, s.eq_iff,
      b₁, b₂, e₁.injective.eq_iff, e₂.injective.eq_iff]
  · simp only [Function.comp_apply, b₁, b, Homeomorph.symm_apply_apply,
      s.left_boundaryTorus z w hz]
  · simp only [Function.comp_apply, b₂, b, Homeomorph.symm_apply_apply,
      s.right_boundaryTorus z w hz]

/-- A tube split into two Seifert-framed ones is Seifert framed. -/
theorem isSeifertFramed (s : IsExteriorSplitting h₁ h₂ h i₁ i₂) (hs₁ : IsSeifertFramed τ₁)
    (hs₂ : IsSeifertFramed τ₂) : IsSeifertFramed τ := by
  have hex : ∀ {σ : SolidTorus → SphereThree} (hσ : IsTube σ), IsSeifertFramed σ →
      IsNullHomologousCurve (⟨fun z => hσ.isTubeFamily.boundaryTorus () (z, 1),
        hσ.continuous_boundaryTorus.comp (by fun_prop)⟩ : C(Circle, knotExterior σ)) :=
    fun hσ hs => hσ.isNullHomologousCurve_exterior hs.2
  set γ : C(Circle, knotExterior τ) :=
    ⟨fun z => h.isTubeFamily.boundaryTorus () (z, 1),
      h.continuous_boundaryTorus.comp (by fun_prop)⟩
  have hγ : IsNullHomologousCurve γ := by
    refine isNullHomologousCurve_of_split
      ((hex h₁ hs₁).comp ⟨i₁, s.isClosedEmbedding_left.continuous⟩)
      ((hex h₂ hs₂).comp ⟨i₂, s.isClosedEmbedding_right.continuous⟩)
      (fun z hz => s.left_boundaryTorus z 1 hz) (fun z hz => s.right_boundaryTorus z 1 hz)
      fun z hz => (s.eq_iff _ _).2 ⟨z, _, 1, hz, ?_, rfl, rfl⟩
    simp [Circle.coe_exp, Complex.inv_eq_conj (Circle.norm_coe z)]
  exact ⟨h, hγ.comp (knotExteriorToCompl τ)⟩

end IsExteriorSplitting

end Canon
