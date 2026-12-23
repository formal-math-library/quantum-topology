/-
The coend of `Z ↦ Z' ⊗ Z` in a monoidal category, with its half-braiding, its counit and a
central section of the counit: the data used to average over a separable tensor category.
-/
import Canon.Lemmas.Center.Mate
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Coends of `Z ↦ Z' ⊗ Z` and averaging data

Let `C` be a monoidal category. The object `∫^Z Z' ⊗ Z`, where `Z'` is a right dual of `Z`,
underlies the image of the unit object under the left adjoint of the forgetful functor from the
Drinfeld centre. For a separable tensor category the counit of this adjunction at the unit
object has a section in the centre, and composing with that section is the averaging that makes
transformations of balanced functors balanced (Douglas, Schommer-Pries and Snyder, Section 2.5).
This file fixes the data, independently of any construction.

* `TensorCat.DinaturalCoend C`: an object `pt` with morphisms `ι Z Z' : Z' ⊗ Z ⟶ pt`, one for
  every exact pairing, dinatural in `Z`, and a section `π` of the morphism `ι gen gen'` of one
  object `gen`.
* `TensorCat.DinaturalCoend.IsUniversalFor D G`: after applying the functor `G`, a dinatural
  family out of the objects `G (Z' ⊗ Z)` factors through the morphisms `G (ι Z Z')`, by the
  morphism `G π ≫ φ gen gen'`. Together with the fact that `G (ι gen gen')` is a split
  epimorphism this says that `G pt` is the coend of `Z ↦ G (Z' ⊗ Z)`.
* `TensorCat.DinaturalCoend.IsAdditivelyPresented D`: in a preadditive category, the composites
  `ι Z Z' ≫ π` are sums of tensor products of mates; then `D` is universal for every additive
  functor (`TensorCat.DinaturalCoend.IsAdditivelyPresented.isUniversalFor`).
* `TensorCat.CentralCoend C`: moreover a half-braiding `β` on `pt`, determined on the
  morphisms `ι` by inserting a coevaluation, and a counit `ε : pt ⟶ 𝟙_ C` restricting to the
  evaluations.
* `TensorCat.AveragingDatum C`: moreover a section `s` of the counit that commutes with the
  half-braidings of `𝟙_ C` and of `pt`, that is, a section in the Drinfeld centre.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Pivotal

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Insert a coevaluation of `U` on the left of `(Z' ⊗ Z) ⊗ U` and reassociate. -/
def coendPushRight (U U' Z' Z : C) [ExactPairing U U'] :
    (Z' ⊗ Z) ⊗ U ⟶ U ⊗ ((U' ⊗ Z') ⊗ (Z ⊗ U)) :=
  (λ_ ((Z' ⊗ Z) ⊗ U)).inv ≫ η_ U U' ▷ ((Z' ⊗ Z) ⊗ U) ≫ (α_ U U' ((Z' ⊗ Z) ⊗ U)).hom ≫
    U ◁ ((α_ U' (Z' ⊗ Z) U).inv ≫ (α_ U' Z' Z).inv ▷ U ≫ (α_ (U' ⊗ Z') Z U).hom)

/-- Insert a coevaluation `𝟙 ⟶ U₀ ⊗ U` on the right of `U ⊗ (Z' ⊗ Z)` and reassociate. -/
def coendPushLeft (U₀ U Z' Z : C) [ExactPairing U₀ U] :
    U ⊗ (Z' ⊗ Z) ⟶ ((U ⊗ Z') ⊗ (Z ⊗ U₀)) ⊗ U :=
  (ρ_ (U ⊗ (Z' ⊗ Z))).inv ≫ (U ⊗ (Z' ⊗ Z)) ◁ η_ U₀ U ≫ (α_ (U ⊗ (Z' ⊗ Z)) U₀ U).inv ≫
    ((α_ U (Z' ⊗ Z) U₀).hom ≫ U ◁ (α_ Z' Z U₀).hom ≫ (α_ U Z' (Z ⊗ U₀)).inv) ▷ U

variable (C) in
/-- A cowedge of the functor `Z ↦ Z' ⊗ Z`, defined on the objects `Z` with a right dual `Z'`:
an object `pt` and morphisms `ι Z Z' : Z' ⊗ Z ⟶ pt`, one for every exact pairing, such that
for `f : Z ⟶ W` the two morphisms `W' ⊗ Z ⟶ pt` through `Z' ⊗ Z` and through `W' ⊗ W` agree;
together with an object `gen` for which `ι gen gen'` has a section `π`. -/
structure DinaturalCoend where
  /-- The object `∫^Z Z' ⊗ Z`. -/
  pt : C
  /-- The structure morphism for an object `Z` with a right dual `Z'`. -/
  ι (Z Z' : C) [ExactPairing Z Z'] : Z' ⊗ Z ⟶ pt
  /-- The structure morphisms are dinatural. -/
  ι_dinatural (Z Z' W W' : C) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W) :
    rightMate Z Z' W W' f ▷ Z ≫ ι Z Z' = W' ◁ f ≫ ι W W'
  /-- An object whose structure morphism is a split epimorphism. -/
  gen : C
  /-- A right dual of `gen`. -/
  gen' : C
  /-- The pairing of `gen` and `gen'`. -/
  [pairing : ExactPairing gen gen']
  /-- A section of the structure morphism of `gen`. -/
  π : pt ⟶ gen' ⊗ gen
  /-- `π` is a section of the structure morphism of `gen`. -/
  π_ι : π ≫ ι gen gen' = 𝟙 pt

namespace DinaturalCoend

/-- The pairing of the object `gen` with its right dual `gen'`. -/
instance instExactPairing (D : DinaturalCoend C) : ExactPairing D.gen D.gen' :=
  D.pairing

attribute [reassoc (attr := simp)] DinaturalCoend.π_ι

/-- Morphisms out of the image of `pt` under any functor are determined by their restrictions
along the structure morphism of `gen`. -/
theorem map_hom_ext (D : DinaturalCoend C) {L : Type u'} [Category.{v'} L] (G : C ⥤ L) {T : L}
    {f g : G.obj D.pt ⟶ T}
    (h : G.map (D.ι D.gen D.gen') ≫ f = G.map (D.ι D.gen D.gen') ≫ g) : f = g := by
  have key : ∀ u : G.obj D.pt ⟶ T, u = G.map D.π ≫ G.map (D.ι D.gen D.gen') ≫ u := fun u => by
    rw [← Category.assoc, ← G.map_comp, D.π_ι, G.map_id, Category.id_comp]
  rw [key f, key g, h]

/-- The cowedge `D` is universal after applying the functor `G`: every dinatural family of
morphisms `φ Z Z' : G (Z' ⊗ Z) ⟶ T` factors through the morphisms `G (ι Z Z')`, by the
morphism `G π ≫ φ gen gen'`. -/
def IsUniversalFor (D : DinaturalCoend C) {L : Type u'} [Category.{v'} L] (G : C ⥤ L) : Prop :=
  ∀ (T : L) (φ : ∀ (Z Z' : C) [ExactPairing Z Z'], G.obj (Z' ⊗ Z) ⟶ T),
    (∀ (Z Z' W W' : C) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W),
      G.map (rightMate Z Z' W W' f ▷ Z) ≫ φ Z Z' = G.map (W' ◁ f) ≫ φ W W') →
    ∀ (Z Z' : C) [ExactPairing Z Z'],
      G.map (D.ι Z Z') ≫ G.map D.π ≫ φ D.gen D.gen' = φ Z Z'

section Preadditive

variable [Preadditive C]

/-- In a preadditive category: for every object `Z` with a right dual, the composite of the
structure morphism of `Z` and the section `π` is a sum of morphisms `(a t)' ⊗ b t`, for
finitely many `a t : gen ⟶ Z` and `b t : Z ⟶ gen` with `∑ b t ≫ a t = 𝟙 Z`. -/
def IsAdditivelyPresented (D : DinaturalCoend C) : Prop :=
  ∀ (Z Z' : C) [ExactPairing Z Z'], ∃ (n : ℕ) (a : Fin n → (D.gen ⟶ Z))
    (b : Fin n → (Z ⟶ D.gen)), ∑ t, b t ≫ a t = 𝟙 Z ∧
      D.ι Z Z' ≫ D.π = ∑ t, rightMate D.gen D.gen' Z Z' (a t) ⊗ₘ b t

/-- An additively presented cowedge is universal after applying any additive functor. -/
theorem IsAdditivelyPresented.isUniversalFor [MonoidalPreadditive C] {D : DinaturalCoend C}
    (h : D.IsAdditivelyPresented) {L : Type u'} [Category.{v'} L] [Preadditive L] (G : C ⥤ L)
    [G.Additive] : D.IsUniversalFor G := by
  intro T φ hφ Z Z' _
  obtain ⟨n, a, b, hab, hπ⟩ := h Z Z'
  rw [← Category.assoc, ← G.map_comp, hπ, G.map_sum, Preadditive.sum_comp]
  have step : ∀ t, G.map (rightMate D.gen D.gen' Z Z' (a t) ⊗ₘ b t) ≫ φ D.gen D.gen' =
      G.map (rightMate Z Z' Z Z' (b t ≫ a t) ▷ Z) ≫ φ Z Z' := by
    intro t
    have h2 : rightMate D.gen D.gen' Z Z' (a t) ⊗ₘ b t =
        rightMate D.gen D.gen' Z Z' (a t) ▷ Z ≫ D.gen' ◁ b t := tensorHom_def _ _
    rw [h2, G.map_comp, Category.assoc, ← hφ Z Z' D.gen D.gen' (b t), ← Category.assoc,
      ← G.map_comp, ← comp_whiskerRight,
      ← CenterInduction.rightMate_comp (Y' := D.gen')]
  rw [Finset.sum_congr rfl fun t _ => step t, ← Preadditive.sum_comp, ← G.map_sum]
  have h3 : ∑ t, rightMate Z Z' Z Z' (b t ≫ a t) ▷ Z = 𝟙 (Z' ⊗ Z) := by
    have h4 := ((tensoringRight C).obj Z).map_sum
      (fun t => rightMate Z Z' Z Z' (b t ≫ a t)) Finset.univ
    dsimp at h4
    rw [← h4, ← CenterInduction.rightMate_sum, hab, CenterInduction.rightMate_id, id_whiskerRight]
  rw [h3, G.map_id, Category.id_comp]

end Preadditive

end DinaturalCoend

variable (C) in
/-- A cowedge of `Z ↦ Z' ⊗ Z` whose point carries a half-braiding and a counit: the
half-braiding with `U`, restricted along the structure morphism of `Z`, inserts a coevaluation
of `U` and applies the structure morphism of `Z ⊗ U`; the counit restricts to the evaluations.
For a universal cowedge this is the image of the unit object under the left adjoint of the
forgetful functor from the Drinfeld centre, with the counit of the adjunction. -/
structure CentralCoend extends DinaturalCoend C where
  /-- The half-braiding of the point. -/
  β : HalfBraiding pt
  /-- The half-braiding on the structure morphisms. -/
  ι_β (U U' Z Z' : C) [ExactPairing U U'] [ExactPairing Z Z'] :
    ι Z Z' ▷ U ≫ (β.β U).hom = coendPushRight U U' Z' Z ≫ U ◁ ι (Z ⊗ U) (U' ⊗ Z')
  /-- The counit. -/
  ε : pt ⟶ 𝟙_ C
  /-- The counit restricts to the evaluations. -/
  ι_ε (Z Z' : C) [ExactPairing Z Z'] : ι Z Z' ≫ ε = ε_ Z Z'

attribute [reassoc] CentralCoend.ι_β CentralCoend.ι_ε

variable (C) in
/-- An averaging datum of a monoidal category: a cowedge of `Z ↦ Z' ⊗ Z` with its half-braiding
and its counit, and a section of the counit that is a morphism of the Drinfeld centre, from the
unit object to the point with its half-braiding. -/
structure AveragingDatum extends CentralCoend C where
  /-- The section of the counit. -/
  s : 𝟙_ C ⟶ pt
  /-- `s` is a section of the counit. -/
  s_ε : s ≫ ε = 𝟙 (𝟙_ C)
  /-- `s` commutes with the half-braidings. -/
  s_β (U : C) : s ▷ U ≫ (β.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ s

attribute [reassoc (attr := simp)] AveragingDatum.s_ε

attribute [reassoc] AveragingDatum.s_β

end TensorCat
