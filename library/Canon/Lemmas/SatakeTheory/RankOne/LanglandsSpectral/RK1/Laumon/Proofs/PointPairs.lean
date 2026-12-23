import Canon.Lemmas.LanglandsSpectral.RK1.PullbackPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.StackPullbackClass
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.SchemeDeRhamPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TransportedBundle

/-!
# The points of `A × V` among the pairs

A point of `A × V` over an algebra gives the pair of its point of `V` and the restriction of its
point of `A` to the reduced quotient.  The map from the stack of `A × V` to `V̂ × A_dR` made of a
map from the stack of `A` restricting points to reduced quotients is this pairing, so pulling
classes back along it is natural in `A`.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main definitions

* `LanglandsSpectral.RankOne.pointPairs`: the pairing.
* `LanglandsSpectral.RankOne.IsReduction`: a map that restricts points to reduced quotients.

## Main results

* `LanglandsSpectral.RankOne.comp_reductionPair`: the map is the pairing.
* `LanglandsSpectral.RankOne.pullbackClass_reductionPair_natural`: naturality.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open LanglandsSpectral (SchemePoint)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] (A V : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- **The pair of a point of `A × V`.** -/
def pointPairs : SchemePoint (A ⊗ V) ⥤ PairPoints V A where
  obj c := ⟨⟨c.1, c.2 ≫ snd A V⟩,
    ((Scheme.schemePoints (CommRingCat.of k)).obj A).map ((toDiscreteReduction k).app c.1)
      (c.2 ≫ fst A V)⟩
  map {c c'} f := ⟨⟨f.1, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd A V) f.2)⟩, by
    change (algSpec (CommRingCat.of k)).map ((discreteReduction k).map f.1).op ≫
        (algSpec (CommRingCat.of k)).map ((toDiscreteReduction k).app c.1).op ≫ c.2 ≫ fst A V =
      (algSpec (CommRingCat.of k)).map ((toDiscreteReduction k).app c'.1).op ≫ c'.2 ≫ fst A V
    refine Eq.trans ?_ (congrArg (fun t => (algSpec (CommRingCat.of k)).map
      ((toDiscreteReduction k).app c'.1).op ≫ t ≫ fst A V) f.2)
    change _ = (algSpec (CommRingCat.of k)).map ((toDiscreteReduction k).app c'.1).op ≫
      ((algSpec (CommRingCat.of k)).map f.1.op ≫ c.2) ≫ fst A V
    simp only [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rw [← (toDiscreteReduction k).naturality f.1]
    rfl⟩

variable {A V} {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}

variable (η) in
/-- A map that restricts points to reduced quotients. -/
abbrev IsReduction (g : F.obj A ⟶ LanglandsStatement.schemeDeRham A) : Prop :=
  (η.app A).left ≫ Hom.points g = nerveMap (reduceElements A) ≫
    PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k)

/-- The map from the stack of `A × V`. -/
abbrev reductionPair (V : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) (g : F.obj A ⟶
    LanglandsStatement.schemeDeRham A) :
    F.obj (A ⊗ V) ⟶ Prestack.prod (F.obj V) (LanglandsStatement.schemeDeRham A) :=
  Prestack.prod.lift (F.map (snd A V)) (F.map (fst A V) ≫ g)

/-- The natural map of the points commutes with maps of schemes. -/
theorem eta_naturality {X Y : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (h : X ⟶ Y) :
    (η.app X).left ≫ Hom.points (F.map h) =
      nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map h)) ≫
        (η.app Y).left :=
  (congrArg CommaMorphism.left (η.naturality h)).symm

/-- The second component at the points. -/
theorem comp_fst_reduction {g : F.obj A ⟶ LanglandsStatement.schemeDeRham A} (hg : IsReduction η g)
    :
    (η.app (A ⊗ V)).left ≫ Hom.points (F.map (fst A V) ≫ g) =
      nerveMap (pointPairs A V) ≫ nerveMap (PairPoints.sndPoint (V := V) (A := A)) ≫
        PointedPoints.toDeRham (ofAlgebraFunctor_reducedPiZero k) := by
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Hom.points g) (eta_naturality _)).trans (Category.assoc _ _ _))).trans ?_
  rw [hg]
  have key : ∀ {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
      (P : C ⥤ D) (Q : D ⥤ E), nerveMap P ≫ nerveMap Q = nerveMap (P ⋙ Q) := fun _ _ => rfl
  have h : CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (fst A V)) ⋙
      reduceElements A = pointPairs A V ⋙ PairPoints.sndPoint (V := V) (A := A) := rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ PointedPoints.toDeRham _)
    ((key _ _).trans ((congrArg nerveMap h).trans (key _ _).symm))).trans (Category.assoc _ _ _))

/-- **The map is the pairing** on the points. -/
theorem comp_reductionPair {g : F.obj A ⟶ LanglandsStatement.schemeDeRham A} (hg : IsReduction η g)
    :
    (η.app (A ⊗ V)).left ≫ Hom.points (reductionPair V g) =
      nerveMap (pointPairs A V) ≫ (pairPointsMap (A := A) (η.app V)).left := by
  refine Limits.pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _))).symm
    exact eta_naturality _
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _))).symm
    exact comp_fst_reduction hg

/-- The pairing commutes with maps of schemes. -/
theorem map_pointPairs {A' : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (h : A' ⟶ A) :
    CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (h ▷ V)) ⋙ pointPairs A V =
      pointPairs A' V ⋙ pairMap (V := V) h := by
  refine CategoryTheory.Functor.ext (fun c => ?_) fun c c' f => ?_
  · refine Sigma.ext (congrArg (Sigma.mk c.1) ?_) ?_
    · exact (Category.assoc _ _ _).trans (congrArg (c.2 ≫ ·) (whiskerRight_snd _ _))
    · refine heq_of_eq ?_
      change (algSpec (CommRingCat.of k)).map ((toDiscreteReduction k).app c.1).op ≫
          (c.2 ≫ h ▷ V) ≫ fst A V =
        ((algSpec (CommRingCat.of k)).map ((toDiscreteReduction k).app c.1).op ≫
          c.2 ≫ fst A' V) ≫ h
      simp only [Category.assoc, whiskerRight_fst]
  · have key : ∀ {p q r s : PairPoints V A} (e : p = q) (g : q ⟶ r) (e' : r = s) (g' : p ⟶ s),
        HEq g'.1.1 g.1.1 → g' = eqToHom e ≫ g ≫ eqToHom e' := by
      intro p q r s e g e' g' hg
      subst e e'
      simpa using Subtype.ext (Subtype.ext (eq_of_heq hg))
    refine key _ _ _ _ ?_
    have e₁ : ∀ {a b : SchemePoint (A ⊗ V)} (g : a ⟶ b), ((pointPairs A V).map g).1.1 = g.1 :=
      fun _ => rfl
    have e₂ : ∀ {a b : SchemePoint (A' ⊗ V)} (g : a ⟶ b), ((pointPairs A' V).map g).1.1 = g.1 :=
      fun _ => rfl
    have e₃ : ∀ {a b : PairPoints V A'} (g : a ⟶ b), ((pairMap (V := V) h).map g).1.1 = g.1.1 :=
      fun _ => rfl
    exact heq_of_eq ((e₁ _).trans ((e₃ _).trans (e₂ f)).symm)

variable [CharZero k]

/-- **Pulling classes back along the maps is natural in the scheme.** -/
theorem pullbackClass_reductionPair_natural
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {A' : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (h : A' ⟶ A)
    {g : F.obj A ⟶ LanglandsStatement.schemeDeRham A}
    (hg : IsReduction η g) {g' : F.obj A' ⟶ LanglandsStatement.schemeDeRham A'}
    (hg' : IsReduction η g')
    (c : SheafClasses (Prestack.prod (F.obj V) (LanglandsStatement.schemeDeRham A))) :
    pullbackClass (F.map (h ▷ V)) (pullbackClass (reductionPair V g) c) =
      pullbackClass (reductionPair V g') (pullbackClass (prodDeRhamMap (F.obj V) h) c) := by
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass]
  refine DFunLike.congr_fun (pullbackClass_eq_of_comp_eq (hη _) ?_) c
  have e₁ : (η.app (A' ⊗ V)).left ≫ Hom.points (F.map (h ▷ V) ≫ reductionPair V g) =
      (nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (h ▷ V))) ≫
        nerveMap (pointPairs A V)) ≫ (pairPointsMap (A := A) (η.app V)).left :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.points (reductionPair V g))
      (eta_naturality _)).trans (Category.assoc _ _ _))).trans
      ((congrArg (_ ≫ ·) (comp_reductionPair hg)).trans (Category.assoc _ _ _).symm)
  have e₂ : (η.app (A' ⊗ V)).left ≫
        Hom.points (reductionPair V g' ≫ prodDeRhamMap (F.obj V) h) =
      (nerveMap (pointPairs A' V) ≫ nerveMap (pairMap (V := V) h)) ≫
        (pairPointsMap (A := A) (η.app V)).left :=
    ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ Hom.points (prodDeRhamMap (F.obj V) h)) (comp_reductionPair hg')).trans
        (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·)
          (pairPointsMap_prodMap (η.app V) h)).trans (Category.assoc _ _ _).symm)
  rw [e₁, e₂]
  refine congrArg (· ≫ (pairPointsMap (A := A) (η.app V)).left) ?_
  have key : ∀ {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
      (P : C ⥤ D) (Q : D ⥤ E), nerveMap P ≫ nerveMap Q = nerveMap (P ⋙ Q) := fun _ _ => rfl
  exact (key _ _).trans ((congrArg nerveMap (map_pointPairs h)).trans (key _ _).symm)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
