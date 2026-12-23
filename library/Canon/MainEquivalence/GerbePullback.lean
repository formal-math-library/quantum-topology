import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction

/-!
# Morphisms of gerbes of square roots

A morphism of prestacks with an isomorphism of lines gives a morphism of the gerbes of square roots,
and an element of the centre that acts trivially on a line acts on the gerbe. Both commute with
`-1`, so half-twisted crystals pull back to half-twisted ones.

## Main definitions

* `SatakeTheory.MainEquivalence.lineStabiliser`: the elements of the centre trivial on a line.
* `SatakeTheory.MainEquivalence.rootCentre`: their action on the gerbe of square roots.
* `SatakeTheory.MainEquivalence.halfTwistedPullback`: pullback of half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement SSet

namespace SatakeTheory.MainEquivalence

section Centre

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The elements of the centre of a prestack that act trivially on a line. -/
def lineStabiliser : Submonoid X.baseCenter where
  carrier := {β | ∀ a x, L.map (β.1.app a) x = x}
  one_mem' a x := L.map_id a x
  mul_mem' {β γ} hβ hγ a x := by
    refine (L.map_comp (γ.1.app a) (β.1.app a) x).trans ?_
    rw [hγ, hβ]

/-- **The elements of the centre trivial on a line act on the gerbe of its square roots**, trivially
on the roots. -/
def rootCentre : lineStabiliser L →* (squareRootGerbe L).baseCenter where
  toFun β := ⟨{ app := fun P =>
                  { point := β.1.1.app P.point
                    root := AddMonoidHom.id _
                    root_smul := fun r x => by
                      have h : X.p.map (β.1.1.app P.point) = 𝟙 _ := β.1.2 P.point
                      rw [h]
                      rfl
                    span_range_root := by simp
                    map_square := fun x y => β.2 _ _ }
                naturality := fun P Q m => SquareRootPoint.Hom.ext (β.1.1.naturality m.point) rfl },
    fun P => β.1.2 P.point⟩
  map_one' := rfl
  map_mul' β γ := rfl

end Centre

section Pullback

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : ClassicalPrestack k} {L : StackLine X}
  {M : StackLine Y}

/-- **Pullback of half-twisted crystals** along a morphism of gerbes of square roots that commutes
with `-1`. -/
def halfTwistedPullback
    (Φ : (squareRootGerbe M).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (hΦ : ∀ P, Φ.map (negHom P) = negHom (Φ.obj P)) :
    (halfTwisted L : SSet.{u + 1}) ⟶ (halfTwisted M : SSet.{u + 1}) :=
  Subcomplex.lift ((halfTwisted L).ι ≫ ClassicalPrestack.dmodPullback Φ)
    (range_dmodPullback_negatedSheaves_le Φ fun _ he => automorphismLoops_image Φ hΦ he)

omit [Algebra ℚ k] in
/-- The morphism of gerbes given by an isomorphism of lines commutes with `-1`. -/
theorem squareRootGerbeMap_negHom (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (e : StackLine.Iso M (L.pullback F)) (P : (squareRootGerbe M).obj) :
    (squareRootGerbeMap F e).map (negHom P) = negHom ((squareRootGerbeMap F e).obj P) :=
  SquareRootPoint.Hom.ext (F.map_id _) (AddMonoidHom.ext fun _ => rfl)

end Pullback

end SatakeTheory.MainEquivalence

end
