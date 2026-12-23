import Canon.Lemmas.MainEquivalence.Isogeny.TwistedBundles

/-!
# Twists by a torsor with a section

The twist of a bundle by a torsor with a section is the bundle.  This identification gives the
comparison of the bundles that the two induce along a homomorphism that forgets the group of the
torsor.

## Main results

* `SatakeTheory.MainEquivalence.exists_transformation_of_section`: the identification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard
  SatakeTheory.Tori
open scoped MonObj

namespace SatakeTheory.MainEquivalence

private theorem comp_eq_comp_of_inverse {𝒞 : Type*} [Category* 𝒞] {a b c d : 𝒞} {r : a ⟶ b}
    {r' : b ⟶ a} {q : c ⟶ d} {q' : d ⟶ c} {t : b ⟶ d} {m : a ⟶ c} (h : r ≫ t = m ≫ q)
    (hr : r' ≫ r = 𝟙 b) (hq : q ≫ q' = 𝟙 c) : r' ≫ m = t ≫ q' := by
  rw [← Category.comp_id m, ← hq, ← reassoc_of% h, reassoc_of% hr]

private theorem hom_eq_of_equivariant {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G']
    {Y Y' : Over B} (π : G ⟶ G') {E : SchemeTorsor G Y} {T : SchemeTorsor G' Y}
    {t : E.tot ⟶ T.tot} (hp : t ≫ T.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ T.act) {Q : SchemeTorsor G' Y'}
    {f f' : Y ⟶ Y'} (hf : f = f') (m : MapOver f T Q) (n : MapOver f' T Q)
    (h : t ≫ m.hom = t ≫ n.hom) : m.hom = n.hom := by
  subst hf
  exact congrArg MapOver.hom (mapOver_ext_of_equivariant π hp ht h)

variable {k : CommRingCat.{u}} {X F G G' : Over (Spec k)} [GrpObj F] [GrpObj G] [GrpObj G']
  {j : F ⟶ G} [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j) {π : G ⟶ G'} [IsMonHom π]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- **The twist by a torsor with a section** does not change bundles. -/
theorem exists_transformation_of_section (ξ : SchemeTorsor F X) {s : X ⟶ ξ.tot}
    (hs : s ≫ ξ.proj = 𝟙 X) :
    haveI := isMonHom_centralMul hj
    ∀ {θ : bunStackMap X π ⟶ (bunTwist (centralMul j) ξ).comp (bunStackMap X π)},
      (∀ A : BunPoint X G,
        toInducedAlong (centralMul j) (A.torsor.prod (ξ.pullback (fst X _))) ≫
            toInducedAlong π (twist (centralMul j) A.torsor (ξ.pullback (fst X _))) ≫
              (BunPoint.Hom.torsor (θ.toNatTrans.app A)).hom =
          A.torsor.prodFst (ξ.pullback (fst X _)) ≫ toInducedAlong π A.torsor) →
      ∃ σ : BasedFunctor.id (bunStack X G).toBasedCategory ⟶ bunTwist (centralMul j) ξ,
        ∀ A, (bunStackMap X π).map (σ.toNatTrans.app A) = θ.toNatTrans.app A := by
  have := isMonHom_centralMul hj
  intro θ hθ
  have hρ : lift (𝟙 G) 1 ≫ centralMul j = 𝟙 G := by
    rw [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc, MonObj.one_comp, mul_one]
  have hid (A : BunPoint X G) : X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := by simp
  let sec (S : Over (Spec k)) : X ⊗ S ⟶ (ξ.pullback (fst X S)).tot :=
    (MapOver.ofPullback ξ (fst X S)).isPullback.lift (fst X S ≫ s) (𝟙 _) (by simp [hs])
  have hsec (S) : sec S ≫ (ξ.pullback (fst X S)).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  let r (A : BunPoint X G) := toTwist hρ (.idMap A.torsor rfl) (sec _) (hsec _)
  let app (A : BunPoint X G) : A ⟶ (twistFunctor (centralMul j) ξ).obj A :=
    ⟨𝟙 A.algebra, (MapOver.ofIso ((r A).toIso rfl).symm).compOver (.idMap A.torsor (hid A))
      (Category.id_comp _)⟩
  have hr (A : BunPoint X G) : (r A).hom ≫ (BunPoint.Hom.torsor (app A)).hom = 𝟙 _ :=
    (congrArg ((r A).hom ≫ ·) (Category.comp_id _)).trans
      (congrArg SchemeTorsor.Hom.hom ((r A).toIso rfl).hom_inv_id)
  have hr' (A : BunPoint X G) : (BunPoint.Hom.torsor (app A)).hom ≫ (r A).hom = 𝟙 _ :=
    (congrArg (· ≫ (r A).hom) (Category.comp_id _)).trans
      (congrArg SchemeTorsor.Hom.hom ((r A).toIso rfl).inv_hom_id)
  have hnat {A C : BunPoint X G} (m : A ⟶ C) :
      m ≫ app C = app A ≫ (twistFunctor (centralMul j) ξ).map m := by
    refine BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change (BunPoint.Hom.torsor (app C)).hom ≫ m.torsor.hom =
      (twistMap (centralMul j) m.torsor (pullbackFstMap ξ _)).hom ≫
        (BunPoint.Hom.torsor (app A)).hom
    have h : (r C).hom ≫ (twistMap (centralMul j) m.torsor (pullbackFstMap ξ _)).hom =
        m.torsor.hom ≫ (r A).hom :=
      toTwist_twistMap hρ (hsec _) (hsec _) m.torsor (pullbackFstMap ξ _) m.torsor (by simp) (by
        refine (MapOver.ofPullback ξ (fst X _)).isPullback.hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, IsPullback.lift_fst, pullbackFstMap,
            MapOver.lift_hom_fst, IsPullback.lift_fst, whiskerLeft_fst_assoc]
        · rw [Category.assoc, Category.assoc, (pullbackFstMap ξ _).isPullback.w,
            IsPullback.lift_snd_assoc, IsPullback.lift_snd, Category.comp_id, Category.id_comp])
    exact comp_eq_comp_of_inverse h (hr' C) (hr A)
  refine ⟨⟨{ app := app
             naturality := fun A C m => hnat m },
    fun A => isHomLift_id_of_map_eq (bunStack X G) (app A) rfl rfl rfl⟩, fun A => ?_⟩
  have hmap : BunPoint.Hom.map (θ.toNatTrans.app A) = 𝟙 A.algebra :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (BunPoint.toAlgebra X G') ((inducedFunctor X π).obj A)
      ((inducedFunctor X π).obj ((twistFunctor (centralMul j) ξ).obj A)) (𝟙 A.algebra)
        (θ.toNatTrans.app A) (θ.isHomLift' A)).symm
  refine BunPoint.Hom.ext hmap.symm (hom_eq_of_equivariant π (t := (r A).hom ≫ toInducedAlong π _)
    (by simp [(r A).isPullback.w]) ?_ (congrArg (fun x : A.algebra ⟶ A.algebra =>
      X ◁ (algSpec k).map x.op) hmap.symm) (inducedMapOver π (BunPoint.Hom.torsor (app A)))
        (BunPoint.Hom.torsor (θ.toNatTrans.app A)) ?_)
  · rw [reassoc_of% (r A).act_hom, act_toInducedAlong, comp_lift_assoc]
    simp
  · have h : (r A).hom ≫ toInducedAlong π (twist (centralMul j) A.torsor _) ≫
        (BunPoint.Hom.torsor (θ.toNatTrans.app A)).hom = toInducedAlong π A.torsor := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hθ A)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toInducedAlong π A.torsor)
        (IsPullback.lift_fst _ _ _ _)).trans (Category.id_comp _))
    have h' : (r A).hom ≫ toInducedAlong π (twist (centralMul j) A.torsor _) ≫
        (inducedMapOver π (BunPoint.Hom.torsor (app A))).hom = toInducedAlong π A.torsor :=
      (congrArg (_ ≫ ·) (toInducedAlong_inducedMapOver (BunPoint.Hom.torsor (app A)))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hr A)).trans (Category.id_comp _)))
    exact (Category.assoc _ _ _).trans ((h'.trans h.symm).trans (Category.assoc _ _ _).symm)

end SatakeTheory.MainEquivalence
