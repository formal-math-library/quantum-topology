import Canon.CobordismLurie.AnyUniverse.Proofs.Lift
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Spaces
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.Supplements.CobordismAction.LiftSpace
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Spaces of lifts in a larger universe

Spaces of lifts for a map of diagrams of small spaces, lifted to a larger universe, are the spaces
of lifts for the lifted map, naturally in the shapes.

## Main definitions

* `Supplements.liftSpaceUlift`: the comparison for one transformation.
* `Supplements.liftsUliftIso`: the same for all spaces of lifts at once.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie.AnyUniverse

universe u v w

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{0}} {p : E ⟶ D}

/-- A constant map, lifted and composed with a further map, is constant. -/
theorem map_const_comp {X Y : SSet.{0}} {Z : SSet.{u}} (y : Y _⦋0⦌)
    (φ : SSet.uliftFunctor.{u, 0}.obj Y ⟶ Z) :
    SSet.uliftFunctor.{u, 0}.map (SSet.const (X := X) y) ≫ φ =
      SSet.const (φ.app _ (ULift.up y)) :=
  SSet.const_comp (Y := SSet.uliftFunctor.{u, 0}.obj Y) (ULift.up y) φ

/-- The lifts of transformations are natural in the source. -/
theorem map_precomp_coherentNatLiftIso {A A' : K ⥤ SSet.{0}} (a : A' ⟶ A) (E : K ⥤ SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.map (coherentNat.precomp a E) ≫ (coherentNatLiftIso A' E).hom =
      (coherentNatLiftIso A E).hom ≫
        coherentNat.precomp (Functor.whiskerRight a _) (E ⋙ SSet.uliftFunctor.{u, 0}) :=
  rfl

variable (p) in
/-- The lifts of transformations are natural in the target. -/
theorem map_postcomp_coherentNatLiftIso (A : K ⥤ SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.map (coherentNat.postcomp A p) ≫ (coherentNatLiftIso A D).hom =
      (coherentNatLiftIso A E).hom ≫ coherentNat.postcomp (A ⋙ SSet.uliftFunctor.{u, 0})
        (Functor.whiskerRight p SSet.uliftFunctor.{u, 0}) :=
  rfl

section Space

variable {S A B S' A' B' : K ⥤ SSet.{0}} (i : S ⟶ A) (r : A ⟶ B)

/-- The data of a transformation, as those of its lift. -/
def liftDataUlift :
    SSet.uliftFunctor.{u, 0}.obj (hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)) ⟶
      hoPullback
        (coherentNat.postcomp (S ⋙ SSet.uliftFunctor) (Functor.whiskerRight p SSet.uliftFunctor))
        (coherentNat.precomp (Functor.whiskerRight i SSet.uliftFunctor)
          (D ⋙ SSet.uliftFunctor.{u, 0})) :=
  hoPullbackUlift _ _ ≫ hoPullback.map (coherentNatLiftIso S E).hom (coherentNatLiftIso A D).hom
    (coherentNatLiftIso S D).hom (map_postcomp_coherentNatLiftIso p S)
    (map_precomp_coherentNatLiftIso i D)

/-- Taking the data commutes with the lift. -/
theorem map_liftData_liftDataUlift :
    SSet.uliftFunctor.{u, 0}.map (liftData p i) ≫ liftDataUlift i =
      (coherentNatLiftIso A E).hom ≫ liftData (Functor.whiskerRight p SSet.uliftFunctor)
        (Functor.whiskerRight i SSet.uliftFunctor.{u, 0}) := by
  unfold liftData liftDataUlift
  rw [← Category.assoc, map_lift_hoPullbackUlift, hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (map_precomp_coherentNatLiftIso i E)
    (map_postcomp_coherentNatLiftIso p A)

variable {i r} (z : (coherentNat B E) _⦋0⦌)

/-- The lifts for `p`, as those for the lift of `p`. -/
def liftSpaceUlift : SSet.uliftFunctor.{u, 0}.obj (liftSpace p i r z) ⟶
    liftSpace (Functor.whiskerRight p SSet.uliftFunctor)
      (Functor.whiskerRight i SSet.uliftFunctor.{u, 0})
      (Functor.whiskerRight r SSet.uliftFunctor.{u, 0})
      ((coherentNatLiftIso B E).hom.app _ (ULift.up z)) :=
  hoPullbackUlift _ _ ≫ hoPullback.map (coherentNatLiftIso A E).hom (SSet.Ulift.simplexIso ⦋0⦌).hom
    (liftDataUlift i) (map_liftData_liftDataUlift i) (by
      rw [SSet.comp_const, map_const_comp]
      refine congrArg SSet.const ?_
      exact congrArg (fun f => f.app (op ⦋0⦌) (ULift.up ((coherentNat.precomp r E).app _ z)))
        (map_liftData_liftDataUlift (p := p) i))

/-- The comparison of data is an isomorphism. -/
instance : IsIso (liftDataUlift.{u} (p := p) i) :=
  have := isIso_hoPullbackUlift.{u} (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have := hoPullback.isIso_map (coherentNatLiftIso.{u} S E).hom (coherentNatLiftIso A D).hom
    (coherentNatLiftIso S D).hom (map_postcomp_coherentNatLiftIso p S)
    (map_precomp_coherentNatLiftIso i D)
  IsIso.comp_isIso

/-- The comparison of lifts is an isomorphism. -/
theorem isIso_liftSpaceUlift : IsIso (liftSpaceUlift.{u} (p := p) (i := i) (r := r) z) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_hoPullbackUlift _ _) (hoPullback.isIso_map _ _ _ _ _)

variable {i' : S' ⟶ A'} (s : S' ⟶ S) (a : A' ⟶ A) (h : i' ≫ a = s ≫ i)

/-- The data restrict compatibly with the lift. -/
theorem map_restrict_liftDataUlift :
    SSet.uliftFunctor.{u, 0}.map (liftData.restrict p s a h) ≫ liftDataUlift i' =
      liftDataUlift i ≫ liftData.restrict (Functor.whiskerRight p SSet.uliftFunctor)
        (Functor.whiskerRight s SSet.uliftFunctor.{u, 0})
        (Functor.whiskerRight a SSet.uliftFunctor.{u, 0}) (by
          rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp]) := by
  unfold liftDataUlift liftData.restrict
  rw [map_hoPullbackUlift_assoc, Category.assoc, hoPullback.map_comp, hoPullback.map_comp]
  rfl

/-- The lifts restrict compatibly with the lift to the larger universe. -/
theorem map_restrict_liftSpaceUlift {r' : A' ⟶ B'} (b : B' ⟶ B) (h' : r' ≫ b = a ≫ r)
    {z' : (coherentNat B' E) _⦋0⦌} (hz : (coherentNat.precomp b E).app _ z = z') :
    SSet.uliftFunctor.{u, 0}.map (liftSpace.restrict p s a b h h' hz) ≫ liftSpaceUlift z' =
      liftSpaceUlift z ≫ liftSpace.restrict (Functor.whiskerRight p SSet.uliftFunctor)
        (Functor.whiskerRight s SSet.uliftFunctor.{u, 0})
        (Functor.whiskerRight a SSet.uliftFunctor.{u, 0})
        (Functor.whiskerRight b SSet.uliftFunctor.{u, 0})
        (by rw [← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp])
        (by rw [← Functor.whiskerRight_comp, h', Functor.whiskerRight_comp])
        (by rw [← hz]; rfl) := by
  subst hz
  refine Eq.trans (map_hoPullbackUlift_assoc _ _ _ _ _ _) ?_
  refine Eq.trans (congrArg (_ ≫ ·) (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _)) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _)).symm
  refine congrArg (_ ≫ ·) ?_
  congr 1
  exact map_restrict_liftDataUlift s a h

end Space

section Families

variable {J : Type v} [Category.{w} J] {S A : J ⥤ K ⥤ SSet.{0}} (B : J ⥤ K ⥤ SSet.{0})

/-- Diagrams of small spaces in a larger universe. -/
abbrev liftDiagrams : (K ⥤ SSet.{0}) ⥤ K ⥤ SSet.{u} :=
  (Functor.whiskeringRight K _ _).obj SSet.uliftFunctor.{u, 0}

/-- The lifts of transformations from the values of a functor of diagrams. -/
def transformationVertices.ulift (E : K ⥤ SSet.{0}) : (transformationVertices E B).Elements ⥤
    (transformationVertices (E ⋙ SSet.uliftFunctor) (B ⋙ liftDiagrams.{u})).Elements where
  obj x := ⟨x.1, (coherentNatLiftIso (B.obj x.1.unop) E).hom.app _ (ULift.up x.2)⟩
  map {_ y} f := ⟨f.1, congrArg
    (fun z => (coherentNatLiftIso (B.obj y.1.unop) E).hom.app _ (ULift.up z)) f.2⟩

variable {B}

/-- **Spaces of lifts in a larger universe.** -/
def liftsUliftIso (i : S ⟶ A) (r : A ⟶ B) : lifts p i r ⋙ SSet.uliftFunctor.{u, 0} ≅
    transformationVertices.ulift B E ⋙ lifts (Functor.whiskerRight p SSet.uliftFunctor)
      (Functor.whiskerRight i liftDiagrams.{u}) (Functor.whiskerRight r liftDiagrams.{u}) :=
  NatIso.ofComponents (fun x => @asIso _ _ _ _ _ (isIso_liftSpaceUlift x.2)) fun f =>
    map_restrict_liftSpaceUlift _ (S.map f.1.unop) (A.map f.1.unop) (i.naturality _).symm
      (B.map f.1.unop) (r.naturality _).symm f.2

end Families

end Supplements

end
