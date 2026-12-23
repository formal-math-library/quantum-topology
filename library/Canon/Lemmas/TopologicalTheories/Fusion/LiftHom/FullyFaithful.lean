/-
Full faithfulness of the lift from a point that sees everything.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Independence
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Span

/-!
# The lift on 1-morphisms from a point

Let `r : U a ⟶ U 1` be a point that sees all 2-morphisms to the image of the identity, let central
2-morphisms to it come from the source and let the 2-morphisms be counted by the twist by `a`.
Then the lift is fully faithful; if moreover no nontrivial conjugation fixes `r` and images
dominate, it is an equivalence.

* `FarTopology.Fusion.PointData.bijective_point`: the points see all 2-morphisms.
* `FarTopology.Fusion.PointData.faithful_lift`, `FarTopology.Fusion.PointData.full_lift`.
* `FarTopology.Fusion.PointData.isEquivalence_lift`: the equivalence.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] [Fintype G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]

/-- A point on the image of an endomorphism of the unit that sees all 2-morphisms. -/
structure PointData where
  /-- The endomorphism. -/
  a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit
  /-- A left adjoint of the endomorphism. -/
  a' : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit
  /-- The adjunction. -/
  adj : Bicategory.Adjunction a' a
  /-- Its unit. -/
  η : 𝟙 _ ⟶ a
  /-- A retraction of the unit. -/
  retr : a ⟶ 𝟙 _
  /-- The retraction splits the unit. -/
  η_retr : η ≫ retr = 𝟙 _
  /-- The identity of the unit is not zero. -/
  id_ne_zero : (𝟙 (𝟙 MZ.tensorUnit.unit) : _ ⟶ _) ≠ 0
  /-- The point. -/
  r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)
  /-- The unit followed by the point is the identity. -/
  η_r : K.map₂ η ≫ r = 𝟙 _
  /-- The point sees all 2-morphisms, once each. -/
  bijective (X : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit) :
    Function.Bijective fun φ : X ⟶ a => K.map₂ φ ≫ r
  /-- Central 2-morphisms to the image of the identity come from the source. -/
  full (f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit)
    (θ : K.map f ⟶ K.map (𝟙 MZ.tensorUnit.unit))
    (hθ : CellCompatible (K.cell f) (K.cell (𝟙 MZ.tensorUnit.unit)) θ) : ∃ π, K.map₂ π = θ
  /-- The 2-morphisms are counted by the twist. -/
  finrank_eq {b b' : Z} (f f' : b ⟶ b') :
    Module.finrank k (f ⟶ f' ≫ twist MZ a b') = Module.finrank k (K.map f ⟶ K.map f')
  /-- Images of 2-morphisms are faithful. -/
  faithful (b b' : Z) (f f' : b ⟶ b') : Function.Injective fun φ : f ⟶ f' => K.map₂ φ

variable {K} (D : PointData K) (hK : K.toPseudofunctor.IsLinear k) (hMZ : MZ.IsLinear k)
  (hG : (Fintype.card G : k) ≠ 0)

include hG in
/-- The conjugates span. -/
theorem PointData.span_eq_top :
    Submodule.span k (Set.range (pointConj K D.r)) = ⊤ :=
  span_pointConj_eq_top D.r hG (D.bijective D.a).1
    (exists_map_eq_of_adjunction K D.adj D.full)

/-- The data on the unit. -/
def PointData.unitPoint : UnitPoint K :=
  UnitPoint.ofBijective hK D.η D.retr D.r D.η_retr D.η_r (D.bijective D.a)
    (exists_map_eq_of_compatible hK D.faithful D.r (D.span_eq_top hG) hG D.η_retr D.id_ne_zero)

/-- The Galois datum on a category of 1-morphisms. -/
def PointData.galoisDatum (b b' : Z) : GaloisDatum K b b' :=
  (D.unitPoint hK hG).galoisDatum hMZ hG fun f f' =>
    have := (hMZ.toLocallyLinear.homFinite b b').finiteDimensional_hom f
      ((D.unitPoint hK hG).extension f')
    have := ((inferInstance : LocallyLinear k (GradedTwoVect k G)).homFinite (K.obj b)
      (K.obj b')).finiteDimensional_hom (K.map f) (K.map f')
    bijective_extensionPoint hK D.faithful (D.unitPoint hK hG) (D.span_eq_top hG) f f'
      (D.finrank_eq f f')

include hMZ in
/-- The points see all 2-morphisms, once each. -/
theorem PointData.bijective_point {b b' : Z} (f f' : b ⟶ b') :
    Function.Bijective fun φ : f ⟶ (D.unitPoint hK hG).extension f' =>
      K.map₂ φ ≫ (D.unitPoint hK hG).extensionPoint f' :=
  (D.galoisDatum hK hMZ hG b b').bijective f f'

include D hK hMZ hG in
/-- **The lift is faithful.** -/
theorem PointData.faithful_lift (b b' : Z) : (K.lift b b').Faithful :=
  (D.galoisDatum hK hMZ hG b b').faithful_lift

include D hK hMZ hG in
/-- **The lift is full.** -/
theorem PointData.full_lift (b b' : Z) : (K.lift b b').Full :=
  (D.galoisDatum hK hMZ hG b b').full_lift

include D hK hMZ hG in
/-- **The lift is an equivalence on 1-morphisms** when no nontrivial conjugation fixes the point
and images dominate. -/
theorem PointData.isEquivalence_lift (hfree : ∀ x, pointConj K D.r x = D.r → x = 1)
    (b b' : Z) [IsIdempotentComplete (b ⟶ b')]
    (hdom : ∀ t : K.obj b ⟶ K.obj b',
      ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t) :
    (K.lift b b').IsEquivalence :=
  isEquivalence_lift_of_basis hK D.faithful D.r
    (linearIndependent_pointConj D.r (fun X => (D.bijective X).2) D.η_r hfree) (D.span_eq_top hG)
    hMZ hG D.η D.retr D.η_retr D.id_ne_zero D.η_r (D.bijective D.a) (fun f f' => D.finrank_eq f f')
    hdom

end FarTopology.Fusion

end
