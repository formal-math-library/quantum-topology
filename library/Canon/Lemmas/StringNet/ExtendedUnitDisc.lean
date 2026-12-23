import Canon.Lemmas.StringNet.CrossNull
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.StringNet.ExtendedClosedSpace

/-!
# Discs coloured by the unit of the Drinfeld centre

The unit of the Drinfeld centre of `C` is the unit object of `C` with the unitors as its
half-braiding. A disc of a combinatorial map coloured by it has the vertices of an ordinary
2-cell, and a strand that crosses the strand from its marked point does so by the unitors, that
is, not at all. This file shows that on a map whose 2-cells are all discs coloured by the unit
of the centre the relations that fill the vertices in are those of the closed surface, so that
the quotient by them is the string-net space of the closed surface, with the same classes of
coloured graphs.

## Main results

* `StringNet.crossClose_unit`: a strand laid around a vertex crosses an incoming strand
  coloured by the unit object, with the unitors as the crossing, as if there were none.
* `StringNet.extendedCrossRelations_some_unit`: the relations for discs coloured by the unit of
  the centre are those of the closed surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A strand laid around a vertex whose incoming strand is coloured by the unit object, which
it crosses by the unitors, is the strand laid around the vertex without the incoming strand. -/
theorem crossClose_unit {P W L P' Q : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (ev : P' ⊗ Q ⟶ 𝟙_ C)
    (t : P ⊗ W ⟶ L ⊗ P') (ψ : 𝟙_ C ⟶ W) :
    crossClose ((λ_ P).hom ≫ (ρ_ P).inv) cl ev t ψ =
      cl ≫ ((ρ_ P).inv ≫ P ◁ ψ ≫ t) ▷ Q ≫ (α_ L P' Q).hom ≫ L ◁ ev ≫ (ρ_ L).hom := by
  unfold crossClose
  have h : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ cl ≫ (α_ (𝟙_ C) P Q).inv ≫ (λ_ P).hom ▷ Q = cl := by
    rw [← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc]
    monoidal
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h]

end Cross

section Dress

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- In a disc coloured by the unit of the centre the loop around the marked point does not see
the strand from the marked point: the vertex with loops is that of an ordinary 2-cell. -/
theorem discCornerDress_some_unit (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    discCornerDress o base a κ X f (some (𝟙_ (Center C))) ψ = cornerDress o base a κ X f ψ := by
  change crossClose ((λ_ _).hom ≫ (ρ_ _).inv) _ _ _ ψ = _
  rw [crossClose_unit]
  rfl

end Dress

section Closed

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- When every 2-cell is a disc coloured by the unit of the centre, the relations that fill
the vertices in are those of the closed surface. Here `base f` is a side of the face `f`. -/
theorem extendedCrossRelations_some_unit (hbase : ∀ f, M.face (base f) = f) :
    extendedCrossRelations k C M o base (fun _ => some (𝟙_ (Center C))) =
      crossRelations k C M o base := by
  rw [crossRelations_eq_span_contract k o base hbase]
  rw [extendedCrossRelations_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨A, G, d₀, φ, hd, rfl⟩
    refine ⟨A, G, d₀, φ, hd, congrArg₂ (· - ·) ?_ rfl⟩
    exact congrArg (extendedMk k M o base (fun _ => some (𝟙_ (Center C))) _)
      (funext fun f => congrArg (· ≫ _) (discCornerDress_some_unit o base _ _ _ f (G.2 f)))
  · rintro ⟨A, G, d₀, φ, hd, rfl⟩
    refine ⟨A, G, d₀, φ, hd, congrArg₂ (· - ·) ?_ rfl⟩
    exact congrArg (extendedMk k M o base (fun _ => some (𝟙_ (Center C))) _)
      (funext fun f => congrArg (· ≫ _) (discCornerDress_some_unit o base _ _ _ f (G.2 f)).symm)

end Closed

end StringNet
