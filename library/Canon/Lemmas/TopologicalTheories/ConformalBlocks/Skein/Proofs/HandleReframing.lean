/-
Handles for two choices of the framing vectors.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Natural

/-!
# Handles and the framing vectors

The framing vectors of the marked points are free up to positive factors.  The cylinders of the
identities between the surfaces decorated in two ways carry the handles of the one choice to those
of the other.

## Main results

* `FarTopology.ConformalBlocks.map_handle_reframe`: the square of a handle and a change of the
  framing vectors.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  [ModularFunctor.LabelSet Λ] {col : Λ → C} {δ δ₂ : ∀ S, SurfaceDecoration S}
  {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

include hZ in
/-- **Handles and changes of the framing vectors.**  A handle for the framing vectors `δ₂` after
the cylinder of the identity is the cylinder of the identity after a handle for `δ`. -/
theorem map_handle_reframe (G : S.Glueing p q c S') {l : S'.points → Λ} {a : Λ}
    {φ : col (G.label l a p) ⟶ (col (G.label l a q))ᘁ}
    {M : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (decorationOf δ col (Labeled.mk S' l))}
    (hM : IsHandleCobordism G (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l a x))
      (col' := fun y => col (l y)) φ M)
    {M₂ : DecoratedCobordism (decorationOf δ₂ col (Labeled.mk S (G.label l a)))
      (decorationOf δ₂ col (Labeled.mk S' l))}
    (hM₂ : IsHandleCobordism G (δ := δ₂ S) (δ' := δ₂ S') (col := fun x => col (G.label l a x))
      (col' := fun y => col (l y)) φ M₂)
    {A : DecoratedCobordism (decorationOf δ col (Labeled.mk S (G.label l a)))
      (decorationOf δ₂ col (Labeled.mk S (G.label l a)))}
    (hA : A.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _))
    {B : DecoratedCobordism (decorationOf δ col (Labeled.mk S' l))
      (decorationOf δ₂ col (Labeled.mk S' l))}
    (hB : B.IsMappingCylinder (Diffeomorph.refl _ S'.surface.carrier _)) :
    map A ≫ map M₂ = map M ≫ map B := by
  obtain ⟨hw, P, Q, j, hj, hfig⟩ := id hM
  let h : Morphism.MarkedDiffeo S S :=
    ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl S⟩
  let h' : Morphism.MarkedDiffeo S' S' :=
    ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl S'⟩
  let X := decorationOf δ col (Labeled.mk S (G.label l a))
  let X' := decorationOf δ col (Labeled.mk S' l)
  let Y := decorationOf δ₂ col (Labeled.mk S (G.label l a))
  let Y' := decorationOf δ₂ col (Labeled.mk S' l)
  have rf : SameRays (MarkedPoint.map h.1 '' X.marks) Y.marks :=
    sameRays_decorate (δ := δ S) (δ₂ := δ₂ S) h (fun _ => rfl) fun _ => iff_of_true trivial trivial
  have rg : SameRays (MarkedPoint.map h'.1 '' X'.marks) Y'.marks :=
    sameRays_decorate (δ := δ S') (δ₂ := δ₂ S') h' (fun _ => rfl) fun _ =>
      iff_of_true trivial trivial
  let k₀ : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier := h.1
  let k₀' : X'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier := h'.1
  have o₀ : X.surface.orientation.Preserves Y.surface.orientation k₀ := h.2.1
  have o₀' : X'.surface.orientation.Preserves Y'.surface.orientation k₀' := h'.2.1
  obtain ⟨g, hg⟩ := Skein.exists_carriedGraph (R := X) (S := X') (R' := Y) (S' := Y')
    (f := k₀) (g := k₀') M.graph o₀ o₀' rf rg
  let M₁ : DecoratedCobordism (decorationOf δ₂ col (Labeled.mk S (G.label l a)))
      (decorationOf δ₂ col (Labeled.mk S' l)) := ⟨_, g, 0⟩
  have hj₁ := hj.of_glued h h' G rfl rfl fun _ _ => rfl
  have hM₁ : IsHandleCobordism G (δ := δ₂ S) (δ' := δ₂ S') (col := fun x => col (G.label l a x))
      (col' := fun y => col (l y)) φ M₁ := by
    refine ⟨rfl, h.1 ∘ P, h.1 ∘ Q, fun t x => j t (h.1.symm x), hj₁, ?_⟩
    refine (hg.trans hfig).trans ?_
    exact (handleFigure_of_glued (δ := δ S) (δ₂ := δ₂ S) h hj rfl rfl
      (col := fun x => col (G.label l a x)) (col₂ := fun x => col (G.label l a x))
      (fun _ => rfl) _).symm
  refine (congrArg (map A ≫ ·) (hM₁.map_eq hZ hM₂).symm).trans ?_
  obtain ⟨ψA, hψA, hfA, hwA⟩ := hA
  obtain ⟨ψB, hψB, hfB, hwB⟩ := hB
  refine Skein.map_square_of_diffeomorph hZ (M := M) (M' := M₁) (f := k₀) (g := k₀') o₀ o₀' rf rg
    (Diffeomorph.refl (𝓡∂ (2 + 1)) M.toBordismB.carrier ∞) (Manifold.Orientation.preservesAt_id _)
    ⟨1, one_pos, fun v _ => rfl⟩ ⟨1, one_pos, fun v _ => rfl⟩
    ((BordismFigure.map_id_eq _).trans hg.symm)
    ⟨ψA, hψA, hfA, rfl⟩ ⟨ψB, hψB, hfB, rfl⟩ fun X Y hX hY => ?_
  rw [(carriesLagrangians_of_isHandleMap hj).weight_isGluing_left hX,
    (carriesLagrangians_of_isHandleMap (M := M₁) hj₁).weight_isGluing_right hY, hw, hwA, hwB]

end FarTopology.ConformalBlocks

end
