import Canon.Lemmas.MainEquivalence.Hecke.OffModifications
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainRoots

/-!
# Chains by which one Hecke colour acts are pairs of bundles

A chain by which one colour acts has a first and a last bundle, with roots of a line, and a tuple of
points.  Both bundles agree off the points at which the colour acts, and every pair of bundles that
agree there comes from a chain.

## Main definitions and results

* `SatakeTheory.MainEquivalence.chainPairs`: the pair of bundles of a chain.
* `SatakeTheory.MainEquivalence.isPointEquivalence_chainPairs`: this is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

/-- A square between conjugated morphisms gives one between the morphisms. -/
theorem comp_eq_comp_of_conj {C : Type*} [Category* C] {a a' b b' p p' q q' : C} {r : a ⟶ p}
    {r' : a' ⟶ p'} {s : b ⟶ q} {s' : b' ⟶ q'} (_ : IsIso r) (_ : IsIso r') (_ : IsIso s')
    {t : a ⟶ b} {t' : a' ⟶ b'} {u : p ⟶ q} {u' : p' ⟶ q'} {β : p ⟶ p'} {γ : q ⟶ q'}
    (h : t ≫ s = r ≫ u) (h' : t' ≫ s' = r' ≫ u')
    (e : t ≫ s ≫ γ ≫ inv s' = (r ≫ β ≫ inv r') ≫ t') : u ≫ γ = β ≫ u' := by
  have e' : t ≫ s ≫ γ = r ≫ β ≫ inv r' ≫ t' ≫ s' := by
    rw [← cancel_mono (inv s')]
    simpa using e
  rw [← cancel_epi r, ← reassoc_of% h, e', h', IsIso.inv_hom_id_assoc]

/-- A square with the inverse of an isomorphism. -/
theorem comp_inv_eq_comp {C : Type*} [Category* C] {a a' b b' q q' : C} {t : a ⟶ b} {r : b ⟶ q}
    {γ : q ⟶ q'} {r' : b' ⟶ q'} (_ : IsIso r') {i : a ⟶ a'} {t' : a' ⟶ b'} {u : a ⟶ q}
    {u' : a' ⟶ q'} (h : t ≫ r = u) (h' : t' ≫ r' = u') (e : u ≫ γ = i ≫ u') :
    t ≫ r ≫ γ ≫ inv r' = i ≫ t' := by
  rw [reassoc_of% h, reassoc_of% e, ← h', Category.assoc, IsIso.hom_inv_id, Category.comp_id]

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} (l : ι → Fin ρ.tgt.size)

omit [Fintype ι] in
/-- The labels at which the colour of a step acts. -/
abbrev stepLabels (i : ι) : ULift.{u} (Fin ρ.tgt.size) :=
  ULift.up (l i)

section Cuts

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The bundle at a cut of a chain, off the points with labels `l`. -/
def cutRestriction (D : GlobalCut ρ) : (curveFibre X G ρ).toBasedCategory ⥤ᵇ
    (offPoints X G (stepLabels l)).toBasedCategory where
  obj a := OffPoint.restriction (stepLabels l) ((cutFunctor D).obj a)
    ((tupleFunctor X G ρ).obj a).2
  map φ := OffPoint.restrictionMap ((cutFunctor D).map φ)
    fun j => (congrFun ((tupleFunctor X G ρ).map φ).2 j).symm
  map_id a := OffPoint.restrictionMap_eq_id ((cutFunctor D).map_id a) _
  map_comp φ ψ := OffPoint.restrictionMap_eq_comp ((cutFunctor D).map_comp φ ψ) _ _ _
  w := rfl

variable (L : StackLine (bunStack X G))

/-- It is that of the bundle with its root and the tuple of points. -/
def cutTupleRestriction (D : GlobalCut ρ) :
    (cutTuple L D).comp (restrictRooted (stepLabels l) L) ⟶
      (forgetCurveRoots L ρ).comp (cutRestriction l D) where
  app a := OffPoint.restrictionMap (𝟙 ((cutFunctor D).obj ((forgetCurveRoots L ρ).obj a)))
    fun j => (OffPoint.eq_map_id_comp _).trans (congrArg (_ ≫ ·) (OffPoint.eq_map_id_comp
      (((tupleFunctor X G ρ).obj ((forgetCurveRoots L ρ).obj a)).2 j)))
  naturality a b φ := OffPoint.restrictionMap_square ((Category.comp_id (rootHom φ D).point).trans
    ((rootHom_point φ D).trans (Category.id_comp _).symm)) _ _ _ _
  isHomLift' a := IsHomLift.of_fac' _ _ _ rfl rfl (by simp; rfl)

/-- Points of the curve correspond under any morphism of bundles with tuples. -/
theorem points_eq_of_hom {D : GlobalCut ρ} {a b : (rootedCurveFibre L ρ).obj}
    (m : ClassicalPrestack.FiberProductPoint.Hom ((cutTuple L D).obj a) ((cutTuple L D).obj b))
    (j : ULift.{u} (Fin ρ.tgt.size)) :
    ((tupleFunctor X G ρ).obj ((forgetCurveRoots L ρ).obj b)).2 j =
      testHom (BunPoint.Hom.map (SquareRootPoint.Hom.point m.fst)) ≫
        ((tupleFunctor X G ρ).obj ((forgetCurveRoots L ρ).obj a)).2 j :=
  (OffPoint.eq_map_id_comp _).trans
    ((OffPoint.Hom.points_eq ((restrictRooted id L).map m) j).trans
      (congrArg (_ ≫ ·) (OffPoint.eq_map_id_comp _).symm))

/-- The comparison with the bundle off the points is natural in all morphisms. -/
theorem cutTupleRestriction_naturality {D : GlobalCut ρ} {a b : (rootedCurveFibre L ρ).obj}
    (m : (cutTuple L D).obj a ⟶ (cutTuple L D).obj b) :
    (restrictRooted (stepLabels l) L).map m ≫ (cutTupleRestriction l L D).toNatTrans.app b =
      (cutTupleRestriction l L D).toNatTrans.app a ≫
        OffPoint.restrictionMap (SquareRootPoint.Hom.point m.fst) (points_eq_of_hom L m) :=
  OffPoint.restrictionMap_square ((Category.comp_id (SquareRootPoint.Hom.point m.fst)).trans
    (Category.id_comp _).symm) _ _ _ _

/-- Both components of a morphism of bundles with tuples have the same map of algebras. -/
theorem snd_val_eq {D : GlobalCut ρ} {a b : (rootedCurveFibre L ρ).obj}
    (m : ClassicalPrestack.FiberProductPoint.Hom ((cutTuple L D).obj a) ((cutTuple L D).obj b)) :
    m.snd.val = BunPoint.Hom.map (SquareRootPoint.Hom.point m.fst) :=
  ((Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))).symm

omit [IsProper X.hom] in
/-- A bundle with a root and a tuple of points. -/
theorem exists_eq_tuple {σ : Type u} [Fintype σ]
    (P : ((squareRootGerbe L).prod (pointsStack X σ)).obj) :
    ∃ (γ : SquareRootPoint L) (x : σ → (testScheme γ.point.algebra ⟶ X)),
      P = ⟨γ, ⟨γ.point.algebra, x⟩, Iso.refl _, IsHomLift.id rfl⟩ := by
  obtain ⟨γ, ⟨R, y⟩, j, hj⟩ := P
  have hR : R = (SquareRootPoint.point γ).algebra := ClassicalPrestack.FiberProductPoint.base_eq
    (F := (squareRootGerbe L).toFinal) (G := (pointsStack X _).toFinal) ⟨γ, ⟨R, y⟩, j, hj⟩
  subst hR
  have e : j.hom = 𝟙 _ := LanglandsTheory.BunPicard.prod_iso_hom_eq
    (X := squareRootGerbe L) (Y := pointsStack X σ) ⟨γ, ⟨_, y⟩, j, hj⟩
  obtain rfl : j = Iso.refl _ := Iso.ext e
  exact ⟨γ, y, rfl⟩

end Cuts

section Step

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {l}

/-- **The modification of a chain** by which one colour acts. -/
def stepModification (h : IsStep l) :
    cutRestriction (X := X) (G := hopfGroup k H) l (GlobalCut.start ρ) ⟶
      cutRestriction l (finish ρ) where
  app a := OffPoint.ofIso (HeckePoint.modification ((stepFunctor X H h).obj a))
  naturality a b φ := OffPoint.restrictionMap_comp_ofIso (l := stepLabels l)
    (x := ((tupleFunctor X (hopfGroup k H) ρ).obj a).2)
    (x' := ((tupleFunctor X (hopfGroup k H) ρ).obj b).2)
    (β := HeckePoint.modification ((stepFunctor X H h).obj a))
    (β' := HeckePoint.modification ((stepFunctor X H h).obj b))
    ((stepFunctor X H h).map φ) fun j => (congrFun ((tupleFunctor X _ ρ).map φ).2 j).symm
  isHomLift' a := IsHomLift.of_fac' _ _ _ rfl rfl (by simp; rfl)

variable (L : StackLine (bunStack X (hopfGroup k H)))

/-- The first and the last bundle of a chain agree off the points at which one colour acts. -/
def chainModification (h : IsStep l) :
    (cutTuple L (GlobalCut.start ρ)).comp (restrictRooted (stepLabels l) L) ⟶
      (cutTuple L (finish ρ)).comp (restrictRooted (stepLabels l) L) :=
  cutTupleRestriction l L (GlobalCut.start ρ) ≫
    BasedCategory.whiskerLeft (forgetCurveRoots L ρ) (stepModification h) ≫
      CoarseFunctor.invTransformation (cutTupleRestriction l L (finish ρ))

/-- **The pair of bundles of a chain** by which one colour acts. -/
def chainPairs (h : IsStep l) : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (modifications (stepLabels l) L (restrictRooted (stepLabels l) L)).toBasedCategory :=
  pairLift (cutTuple L (GlobalCut.start ρ)) (cutTuple L (finish ρ)) (chainModification L h)

/-- Morphisms of chains are determined by those of the pairs. -/
theorem chainPairs_map_injective (h : IsStep l) {a b : (rootedCurveFibre L ρ).obj} {φ ψ : a ⟶ b}
    (e : (chainPairs L h).map φ = (chainPairs L h).map ψ) : φ = ψ := by
  have e' := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e
  have e'' := congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e
  have e₀ : rootHom φ (GlobalCut.start ρ) = rootHom ψ (GlobalCut.start ρ) :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e'
  have e₁ : rootHom φ (finish ρ) = rootHom ψ (finish ρ) :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.fst e''
  have h₀ : (cutFunctor (GlobalCut.start ρ)).map ((forgetCurveRoots L ρ).map φ) =
      (cutFunctor (GlobalCut.start ρ)).map ((forgetCurveRoots L ρ).map ψ) :=
    (rootHom_point φ _).symm.trans ((congrArg SquareRootPoint.Hom.point e₀).trans
      (rootHom_point ψ _))
  refine hom_ext_rootHom (Subtype.ext (chainHom_ext_cut ((hom_operation _).trans
    (hom_operation _).symm) (congrArg Subtype.val (cutAt_lift _ (GlobalCut.start ρ))).le
      (congrArg Subtype.val (cutAt_lift _ (GlobalCut.start ρ))).le h₀)) fun D => ?_
  rcases h.eq_start_or_eq_finish D with rfl | rfl
  exacts [e₀, e₁]

/-- Morphisms of the pairs come from those of chains. -/
theorem exists_chainPairs_map (h : IsStep l) {a b : (rootedCurveFibre L ρ).obj}
    (m : (chainPairs L h).obj a ⟶ (chainPairs L h).obj b) :
    ∃ φ : a ⟶ b, (chainPairs L h).map φ = m := by
  let m₀ : (cutTuple L (GlobalCut.start ρ)).obj a ⟶ (cutTuple L (GlobalCut.start ρ)).obj b := m.fst
  let m₁ : (cutTuple L (finish ρ)).obj a ⟶ (cutTuple L (finish ρ)).obj b := m.snd
  have w := comp_eq_comp_of_conj
    (CoarseFunctor.isIso_transformation_app (cutTupleRestriction l L (GlobalCut.start ρ)) a)
    (CoarseFunctor.isIso_transformation_app (cutTupleRestriction l L (finish ρ)) a)
    (CoarseFunctor.isIso_transformation_app (cutTupleRestriction l L (finish ρ)) b)
    (β := (stepModification h).toNatTrans.app ((forgetCurveRoots L ρ).obj a))
    (γ := (stepModification h).toNatTrans.app ((forgetCurveRoots L ρ).obj b))
    (cutTupleRestriction_naturality l L m₀) (cutTupleRestriction_naturality l L m₁) m.w
  obtain ⟨m₂, hs, ht⟩ := OffPoint.exists_heckeHom (l := stepLabels l)
    (x := ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj a)).2)
    (x' := ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b)).2)
    (s := SquareRootPoint.Hom.point m₀.fst) (t := SquareRootPoint.Hom.point m₁.fst)
    (hs := points_eq_of_hom L m₀) (ht := points_eq_of_hom L m₁)
    (β := HeckePoint.modification ((stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj a)))
    (β' := HeckePoint.modification ((stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj b))) w
  have hm : HeckePoint.Hom.map m₂ = m₀.snd.val :=
    (congrArg BunPoint.Hom.map hs).trans (snd_val_eq L m₀).symm
  let m' : (chainRoots L h).obj a ⟶ (chainRoots L h).obj b :=
    ⟨⟨⟨m₂, m₁.fst, (Category.comp_id _).trans (ht.trans (Category.id_comp _).symm)⟩, m₀.fst,
      (Category.comp_id _).trans (hs.trans (Category.id_comp _).symm)⟩, m₀.snd,
      (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _
        ((stepTuple X l).map m₀.snd) hm) (Category.id_comp _).symm)⟩
  obtain ⟨χ, hχ⟩ := (full_chainRoots L h).map_surjective m'
  have h₁ := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst hχ
  have e₀ : rootHom χ (GlobalCut.start ρ) = m₀.fst :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.snd h₁
  have e₁ : rootHom χ (finish ρ) = m₁.fst := congrArg ClassicalPrestack.FiberProductPoint.Hom.snd
    (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst h₁)
  have e₂ : (tupleFunctor X (hopfGroup k H) ρ).map ((forgetCurveRoots L ρ).map χ) = m₀.snd :=
    congrArg ClassicalPrestack.FiberProductPoint.Hom.snd hχ
  have e₃ : (tupleFunctor X (hopfGroup k H) ρ).map ((forgetCurveRoots L ρ).map χ) = m₁.snd :=
    CategoryOfElements.ext _ _ _ ((congrArg Subtype.val e₂).trans (hm.symm.trans
      ((congrArg BunPoint.Hom.map ht).trans (snd_val_eq L m₁).symm)))
  exact ⟨χ, ClassicalPrestack.FiberProductPoint.Hom.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext e₀ e₂)
    (ClassicalPrestack.FiberProductPoint.Hom.ext e₁ e₃)⟩

/-- **Every pair comes from a chain.** -/
theorem reachesPoints_chainPairs (h : IsStep l) :
    LanglandsTheory.BunPicard.ReachesPoints (chainPairs L h) :=
  reachesPoints_of_exists_hom fun w => by
    obtain ⟨P, Q, i, hi⟩ := w
    obtain ⟨γ, y, rfl⟩ := exists_eq_tuple L P
    obtain ⟨δ, z, rfl⟩ := exists_eq_tuple L Q
    obtain ⟨⟨R, S⟩, M, hM, q, hq⟩ := γ
    obtain ⟨⟨R', Q⟩, M', hM', q', hq'⟩ := δ
    have hR : R' = R := ClassicalPrestack.FiberProductPoint.base_eq
      (F := restrictRooted (stepLabels l) L) (G := restrictRooted (stepLabels l) L) ⟨_, _, i, hi⟩
    subst hR
    have hi' : OffPoint.Hom.map i.hom = 𝟙 R' :=
      (@IsHomLift.fac' _ _ _ _ (offPoints X (hopfGroup k H) (stepLabels l)).p _ _ _ _ (𝟙 R') i.hom
        hi).trans ((Category.id_comp _).trans (Category.id_comp _))
    obtain ⟨β, hβ, e⟩ := OffPoint.exists_eq_ofIso_comp (l := stepLabels l) i.hom hi'
    obtain ⟨b, e', g, n₀, n₁, hg, hx, hn₀, hn₁⟩ := exists_rootedChain L h
      (fun j => (algSpec (CommRingCat.of k)).map (𝟙 R').op ≫ y ⟨j⟩) β ⟨⟨R', S⟩, M, hM, q, hq⟩
      ⟨⟨R', Q⟩, M', hM', q', hq'⟩ (𝟙 _) (𝟙 _)
    have hp₀ : BunPoint.Hom.map (SquareRootPoint.Hom.point n₀) = eqToHom e' :=
      (congrArg BunPoint.Hom.map hn₀).trans ((Category.id_comp _).trans hg)
    have hp₁ : BunPoint.Hom.map (SquareRootPoint.Hom.point n₁) = eqToHom e' :=
      (congrArg BunPoint.Hom.map hn₁).trans ((Category.id_comp _).trans hg)
    have hy (j : ULift.{u} (Fin ρ.tgt.size)) :
        testHom (eqToHom e') ≫ y j =
          ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b)).2 j :=
      (congrArg (testHom (eqToHom e') ≫ ·) (OffPoint.eq_map_id_comp (y j))).trans (hx j.down).symm
    have hz (j : ULift.{u} (Fin ρ.tgt.size)) : z j = y j :=
      (OffPoint.eq_map_id_comp (z j)).trans ((hβ j).trans
        ((OffPoint.eq_map_id_comp _).symm.trans (OffPoint.eq_map_id_comp (y j)).symm))
    obtain rfl : z = y := funext hz
    let τ₀ : @Quiver.Hom (pointsStack X (ULift.{u} (Fin ρ.tgt.size))).obj _ ⟨R', z⟩
        ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b)) :=
      ⟨eqToHom e', funext hy⟩
    refine ⟨b, ⟨⟨n₀, τ₀, ?_⟩, ⟨n₁, τ₀, ?_⟩, ?_⟩, ?_⟩
    · exact (Category.comp_id _).trans (hp₀.trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans (hp₁.trans (Category.id_comp _).symm)
    · have hb (j : ULift.{u} (Fin ρ.tgt.size)) :
          ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b)).2 j =
            testHom (HeckePoint.Hom.map g) ≫ (algSpec (CommRingCat.of k)).map (𝟙 R').op ≫ z j :=
        (hx j.down).trans (congrArg (fun f => testHom f ≫ _) hg.symm)
      have e₁ : i.hom = OffPoint.ofIso β := e.trans ((congrArg (_ ≫ ·)
        (OffPoint.restrictionMap_eq_id rfl hβ)).trans (Category.comp_id _))
      refine comp_inv_eq_comp
        (CoarseFunctor.isIso_transformation_app (cutTupleRestriction l L (finish ρ)) b)
        (u := OffPoint.restrictionMap ((heckeSource X (hopfGroup k H) ι).map g) hb)
        (u' := OffPoint.restrictionMap ((heckeModified X (hopfGroup k H) ι).map g) hb)
        (OffPoint.restrictionMap_eq_comp ((Category.comp_id _).trans
          (hn₀.trans (Category.id_comp _))).symm _ _ _).symm
        (OffPoint.restrictionMap_eq_comp ((Category.comp_id _).trans
          (hn₁.trans (Category.id_comp _))).symm _ _ _).symm ?_
      exact (OffPoint.restrictionMap_comp_ofIso (l := stepLabels l) (β := β)
        (x' := ((tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b)).2)
        (β' := HeckePoint.modification ((stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj b)))
        g hb).trans (congrArg (· ≫ _) e₁.symm)
    · exact IsHomLift.of_fac' _ _ _ rfl e'.symm (hp₀.trans (by simp; rfl))

/-- **Chains by which one colour acts are pairs of bundles** that agree off the points at which it
acts. -/
theorem isPointEquivalence_chainPairs (h : IsStep l) : IsPointEquivalence (chainPairs L h) where
  bijective_map _ _ := ⟨fun _ _ => chainPairs_map_injective L h, exists_chainPairs_map L h⟩
  reachesPoints := reachesPoints_chainPairs L h

end Step

end Chains

end SatakeTheory.MainEquivalence

end
