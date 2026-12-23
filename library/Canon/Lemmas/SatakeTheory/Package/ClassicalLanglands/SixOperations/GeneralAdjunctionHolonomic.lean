import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.GeneralAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.InverseImageIdentity

/-!
# The adjunctions of any map on holonomic complexes

On bounded complexes with holonomic cohomology `f_! ⊣ f^!` and `f^* ⊣ f_*` for every map of smooth
separated schemes of finite type, and direct images compose, given: the operations preserve these
complexes, direct image along a closed immersion is left adjoint to the
extraordinary inverse image and commutes with duality, `p^* ⊣ p_*` for the projections
`X × Y → Y`, and direct images compose along a graph.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_adjunctions`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holPushComp`
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- `D ∘ D` is the identity on holonomic complexes, as these are coherent. -/
def holBiduality (X : SmoothVariety k) :
    𝟭 (Hol.{w} X) ≅ (P.holDual X).rightOp ⋙ P.holDual X :=
  ((holonomicComplexes X.obj).fullyFaithfulι.whiskeringRight _).preimageIso
    (NatIso.ofComponents (fun A => @asIso _ _ _ _ ((biduality X.obj).app A.obj)
        (isIso_biduality_app X.obj A.obj ⟨A.property.1, fun i => (A.property.2 i).1⟩))
      fun f => (biduality X.obj).naturality f.hom)

/-- Extraordinary inverse images compose on holonomic complexes. -/
theorem nonempty_holPullComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (P.holPull g ⋙ P.holPull f ≅ P.holPull (f ≫ g)) :=
  ⟨((holonomicComplexes X.obj).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (inf_le_left :
      holonomicComplexes Z.obj ≤ DerivedCategory.TStructure.t.bounded))
      (shriekPullbackCompIso f.hom g.hom))⟩

/-- Extraordinary inverse image along an identity is the identity on holonomic complexes. -/
theorem nonempty_holPull_id (X : SmoothVariety k) : Nonempty (P.holPull (𝟙 X) ≅ 𝟭 (Hol.{w} X)) :=
  ⟨((holonomicComplexes X.obj).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (inf_le_left :
      holonomicComplexes X.obj ≤ DerivedCategory.TStructure.t.bounded))
      (shriekPullbackIdIso X.obj))⟩

variable (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holPush g ⊣ P.holPull g))
  (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y))

include closedAdj in
/-- Direct image along an identity is the identity on holonomic complexes. -/
theorem nonempty_holPush_id (X : SmoothVariety k) : Nonempty (P.holPush (𝟙 X) ≅ 𝟭 (Hol.{w} X)) :=
  nonempty_push_id (pull := fun f => P.holPull f) (push := fun f => P.holPush f) closedAdj X
    (P.nonempty_holPull_id X)

include closedDual in
/-- Along a closed immersion `f_!` is `f_*` on holonomic complexes. -/
theorem nonempty_holBang_iso_holPush {X Y : SmoothVariety k} (g : X ⟶ Y)
    (hg : IsClosedImmersion (toSchemeHom g)) : Nonempty (P.holBang g ≅ P.holPush g) :=
  (nonempty_conjugate_iso_of_isClosedImmersion P.holBiduality (push := fun f => P.holPush f)
    closedDual g hg).map (P.holBangIso g).trans

variable
  (projectionAdj : ∀ X Y : SmoothVariety k,
    Nonempty (P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      P.holPush (pullbackSnd (toPoint X) (toPoint Y))))
  (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
    IsClosedImmersion (toSchemeHom g) →
    Nonempty (P.holPush g ⋙ P.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
      P.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))

include closedAdj closedDual projectionAdj graphComp

/-- **`f_! ⊣ f^!` and `f^* ⊣ f_*` on holonomic complexes, for every map.** -/
theorem nonempty_adjunctions {X Y : SmoothVariety k} (f : X ⟶ Y) :
    Nonempty (P.holBang f ⊣ P.holPull f) ∧ Nonempty (P.holStar f ⊣ P.holPush f) :=
  (nonempty_conjugate_adjunctions P.holBiduality (pull := fun f => P.holPull f)
    (push := fun f => P.holPush f) P.nonempty_holPullComp closedAdj closedDual projectionAdj
    graphComp f).symm.imp (Nonempty.map fun adj => adj.ofNatIsoLeft (P.holBangIso f).symm)
    (Nonempty.map fun adj => adj.ofNatIsoLeft (P.holStarIso f).symm)

/-- **Direct images compose on holonomic complexes.** -/
theorem nonempty_holPushComp {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty (P.holPush f ⋙ P.holPush g ≅ P.holPush (f ≫ g)) :=
  nonempty_pushComp P.holBiduality (pull := fun f => P.holPull f)
    (push := fun f => P.holPush f) P.nonempty_holPullComp closedAdj closedDual projectionAdj
    graphComp f g

end SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation
