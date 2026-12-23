import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.LanglandsTheory.Family.LocalFromGlobal
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures
import Canon.Lemmas.SatakeTheory.ChangedSheaf.EquivalentModule
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.ForgetBundlePoints
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.PartPoint

/-!
# A half-twisted sheaf over a Hecke colour

For a group without Lie algebra there is a half-twisted sheaf on the global spaces over one colour
of Hecke kind that is free of rank one at the points with free roots.

## Main definitions

* `SatakeTheory.AreEquivalentModules m n`: two modules over one algebra are equivalent.
* `SatakeTheory.freeLineModule R l`: the free module on one generator of degree `l`.
* `SatakeTheory.heckeColourChain H n x`: the trivial bundles over the points `x`, with free roots.

## Main results

* `SatakeTheory.exists_heckeColourSheaf`: the half-twisted sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement LanglandsTheory SSet
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsSpectral (localOperations localAlgebras)

noncomputable section

namespace SatakeTheory

section Values

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An equivalence of two modules over one algebra, as an edge of the family. -/
def AreEquivalentModules (m n : (moduleFamily k) _⦋0⦌) : Prop :=
  ∃ e : (moduleFamily k) _⦋1⦌, IsCoCartesianEdge (moduleFamilyProj k) e ∧
    (moduleFamilyProj k).app _ e = (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}).σ 0
      ((moduleFamilyProj k).app _ m) ∧
    (moduleFamily k).δ 1 e = m ∧ (moduleFamily k).δ 0 e = n

/-- Equivalent sheaves have equivalent values. -/
theorem areEquivalentModules_sectionMap {W : Prestack k}
    {F G : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌} (r : Edge F G)
    (hr : (Prestack.QCoh W : SSet.{u + 1}).IsInvertibleEdge r.edge)
    (z : (Prestack.dgPoints W : SSet.{u + 1}) _⦋0⦌) :
    AreEquivalentModules ((Prestack.sectionMap W F).app _ z)
      ((Prestack.sectionMap W G).app _ z) := by
  obtain ⟨R, hz⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra W).app _ z)
  have hval : ∀ K, (moduleCategoryIncl R).app _ ((Prestack.pointValue hz.symm).app _ K) =
      (Prestack.sectionMap W K).app _ z := fun K => by
    rw [← NatTrans.comp_app_apply, Prestack.pointValue_incl, Prestack.sectionMap_eq_qcohFamily]
    exact congrArg ((Prestack.qcohFamily W).app _) (Prod.ext (InfinityCat.const_app_zero z K)
      (InfinityCat.const_app_zero K z).symm)
  let e := r.map (Prestack.pointValue hz.symm)
  rw [← hval, ← hval]
  have he : (moduleCategory R).IsInvertibleEdge e.edge :=
    LocalizationExistence.isInvertibleEdge_app (Prestack.pointValue hz.symm) hr
  exact ⟨(moduleCategoryIncl R).app _ e.edge, isCoCartesianEdge_incl e he, moduleFamilyProj_incl e,
    congrArg ((moduleCategoryIncl R).app _) e.src_eq,
    congrArg ((moduleCategoryIncl R).app _) e.tgt_eq⟩

end Values

attribute [local instance] TrivialGroupChain.subsingleton_sectionsOn

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The free module on one generator of degree `l`. -/
abbrev freeLineModule (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (l : ℤ) :
    (moduleCategory R) _⦋0⦌ :=
  moduleObject R (SemifreeModule.free _ fun _ : PUnit.{u + 1} => l)

/-- For the trivial group some half-twisted sheaf on the gerbe of roots gives over a colour of Hecke
kind one that is free on one generator of degree `l` at the points with free roots. -/
theorem exists_halfTwisted_heckeSheaf (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    (n : ℕ) (l : ℤ) :
    ∃ F ∈ (halfTwisted (baseLine k)).obj (op ⦋0⦌),
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (v : (partPoints (partOperation (X := X)) (heckeTuple n)) _⦋0⦌)
        (P : ChainPoint.{u, u + 1} X (hopfGroup k k)),
        (partAlgebra X (heckeTuple n)).app _ v = algebraVertex R →
          (partChains X (heckeTuple n)).app _ v =
            ComposableArrows.mk₀ (TrivialGroupChain.rootedOf P) →
              AreEquivalentModules ((heckeSheaf X n F).2.1.app _ v) (freeLineModule R l).1.1 := by
  obtain ⟨F, G, r, hF, hr, hG⟩ := exists_halfTwisted_twist (trivialIso k)
    (s := Prestack.dgPoints.algebra _ ≫ freeSection fun _ : PUnit.{u + 1} => l)
    (by rw [Category.assoc, freeSection_toNFin, SSet.comp_const])
    (by rw [Category.assoc, freeSection_toAlgebra, Category.comp_id])
    (fun _ => isCoCartesianEdge_freeSection _ _)
    (by rw [← Category.assoc, Prestack.dgPointsHomotopy_algebra, Category.assoc])
  refine ⟨F, hF, fun R v P hv hP => ?_⟩
  obtain ⟨z, hz, hgz⟩ := exists_signedPoint n hv hP
  have hm : (heckeSheaf X n F).2.1.app _ v = (Prestack.sectionMap _
      ((Prestack.underlyingPullback (deRhamMap (signedToGerbe (trivialIso k)))).app _ F)).app _ z :=
    by
    rw [sectionMap_underlyingPullback_app, hgz]
    rfl
  have hG' : (Prestack.sectionMap _ G).app _ z = (freeLineModule R l).1.1 := by
    rw [hG]
    refine (SignTwist.twist_app_zero _ _ _ z).trans ?_
    refine (congrArg ((freeSection fun _ : PUnit.{u + 1} => l).app _) hz).trans ?_
    exact (tupleVertex_tupleOf _).symm.trans rfl
  rw [hm, ← hG']
  exact areEquivalentModules_sectionMap r hr z

/-! ## On the global spaces -/

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The chain of a point of the global spaces over the parts of a tuple. -/
abbrev partChain {σ : ComposableArrows HeckeActionOperad.{u + 1} 0}
    (z : (partPoints (globalOperations χ hχ) σ) _⦋0⦌) : HeckeChain χ hχ :=
  ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ :
    partPoints (globalOperations χ hχ) σ ⟶ _).app _ z : ComposableArrows _ 0).left

omit [CharZero k] in
/-- A point of the local spaces, as a point of the global ones, has the same chain on discs. -/
theorem exists_partChain_keep (σ : ComposableArrows HeckeActionOperad.{u + 1} 0)
    (v : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋0⦌) :
    ∃ B : RootedColourChain.{u, u + 1} k H X,
      partChain χ hχ ((partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) σ).app _ v) = .right (.inl B) ∧
      B.operation = (SubOperation.toKeptOperation algebraEmbedding σ).obj
        ((pullback.fst _ _ : partPoints (localOperations k H X) (σ ⋙ algebraPart) ⟶ _).app _ v :
          ComposableArrows _ 0).left ∧
      B.point = ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X :
        partPoints (localOperations k H X) (σ ⋙ algebraPart) ⟶ _).app _ v :
          ComposableArrows _ 0).left := by
  let T := partPoints.toKept (ω' := localOperations k H X) algebraEmbedding σ
  let l : pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
      (localOperations k H X) ⟶ pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hl₁ : l ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.fst _ _ := pullback.lift_snd _ _ _
  have hT₁ : T ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation algebraEmbedding σ) :=
    pullback.lift_fst _ _ _
  have hT₂ : T ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have h₁ := partPoints.keep_snd algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) σ
  have h₂ : keptColourDgPoints χ hχ ≫ pullback.fst _ _ =
      l ≫ globalAutomorphicPoints.keptColour χ hχ := pullback.lift_fst _ _ _
  have h₃ : globalAutomorphicPoints.keptColour χ hχ ≫ globalAutomorphicPoints.toChains χ hχ =
      keptColourChains k H X ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) :=
    pullback.lift_snd _ _ _
  let b := l.app _ (T.app _ v)
  refine ⟨((keptColourChains k H X).app _ b : ComposableArrows _ 0).left, ?_, ?_, ?_⟩
  · have h : partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
          (keptColourDgPoints_operations χ hχ) σ ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫
            globalAutomorphicPoints.toChains χ hχ = T ≫ l ≫ keptColourChains k H X ≫
              nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) := by
      rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    exact congrArg ComposableArrows.left
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)
  · have h : T ≫ l ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation algebraEmbedding σ) := by
      rw [hl₁, hT₁]
    exact congrArg ComposableArrows.left
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)
  · have h : T ≫ l ≫ pullback.snd _ _ ≫ automorphicPoints.toChains k H X =
        pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X := by
      rw [reassoc_of% hl₂, reassoc_of% hT₂]
    exact congrArg ComposableArrows.left
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v)

/-! ## Groups without Lie algebra -/

variable [Subsingleton (HopfAlgebra.PointDerivation k H)]

variable (H) in
/-- For a group without Lie algebra there is over a colour of Hecke kind a half-twisted sheaf that
is free on one generator of degree `l` at the points with free roots. -/
theorem exists_localSheaf (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ) (l : ℤ) :
    ∃ (s : partPoints (localOperations k H X) (heckeTuple n) ⟶ moduleFamily k)
      (hs : IsCorrespondenceSection (localOperations k H X) (localAlgebras k H X)
        (moduleFamilyProj k) (heckeTuple n) s),
      IsHalfTwisted (⟨heckeTuple n, s, hs⟩ : (localHeckeSheaves k H X) _⦋0⦌) ∧
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (v : (partPoints (localOperations k H X) (heckeTuple n)) _⦋0⦌)
        (P : ChainPoint.{u, u + 1} X (hopfGroup k H)),
        (pullback.snd _ _ ≫ localAlgebras k H X :
          partPoints (localOperations k H X) _ ⟶ _).app _ v = algebraVertex R →
        (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X :
          partPoints (localOperations k H X) _ ⟶ _).app _ v =
            ComposableArrows.mk₀ (TrivialGroupChain.rootedOf P) →
              AreEquivalentModules (s.app _ v) (freeLineModule R l).1.1 := by
  obtain ⟨F, hF, hfree⟩ := exists_halfTwisted_heckeSheaf X n l
  let m := partPoints.map (forgetBundleDgPoints k H X) forgetBundleDgPoints_operation (heckeTuple n)
  refine ⟨m ≫ (heckeSheaf X n F).2.1, _,
    isHalfTwisted_forgetBundles (isHalfTwisted_heckeSheaf n hF), fun R v P hv hP => ?_⟩
  have hm : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ forgetBundleDgPoints k H X :=
    pullback.lift_snd _ _ _
  refine hfree R (m.app _ v) (bareChain P) ?_ ?_
  · have h : m ≫ partAlgebra X (heckeTuple n) = pullback.snd _ _ ≫ localAlgebras k H X := by
      rw [reassoc_of% hm]
      exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v).trans hv
  · have h : m ≫ partChains X (heckeTuple n) =
        (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X) ≫
          nerveMap (forgetBundles k H X) := by
      rw [reassoc_of% hm]
      refine Eq.trans (congrArg (_ ≫ ·) ((pullback.lift_fst_assoc _ _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) forgetBundlePoints_toChains)))) ?_
      simp only [Category.assoc]
    have hQ : (forgetBundles k H X).obj (TrivialGroupChain.rootedOf P) =
        TrivialGroupChain.rootedOf (bareChain P) := bareRooted_rootedOf P
    generalize TrivialGroupChain.rootedOf (bareChain P) = Q' at hQ ⊢
    generalize TrivialGroupChain.rootedOf P = Q at hP hQ
    subst hQ
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v).trans ?_
    rw [NatTrans.comp_app_apply, hP]
    exact nerveMap_app_mk₀ _ Q

variable (H) in
/-- Trivial bundles with free roots over the identity of a colour of Hecke kind. -/
def heckeColourChain (n : ℕ) {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    RootedColourChain.{u, u + 1} k H X where
  operation := ⟨heckeObject n, heckeObject n, 𝟙 _, (0 : Fin 1)⟩
  point :=
    have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
      (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
    have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
        (RingHom.finitePresentation_algebraMap.2
          (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
    TrivialGroupChain.rootedOf (ChainPoint.Sanity.trivialPoint (heckeIdentity n) x fun _ _ h =>
      absurd trivial h)
  operation_eq := rfl

/-- **A half-twisted sheaf over a colour of Hecke kind** and the module without labels that is free
of rank one at the points over the ground field with free roots. -/
theorem exists_heckeColourSheaf (n : ℕ) {σ : ComposableArrows HeckeActionOperad.{u + 1} 0}
    (hσ : σ.left = heckeObject n) :
    ∃ (s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k)
      (hs : IsCorrespondenceSection (globalOperations χ hχ) (pullback.snd _ _) (moduleFamilyProj k)
        σ s), (⟨σ, s, hs⟩ : (globalHeckeSheaves χ hχ) _⦋0⦌) ∈
          (globalAutomorphicFamily χ hχ).obj (op ⦋0⦌) ∧
      ∀ x : Fin (n + 1) → (testScheme ((animatedAlgebras.reducedPiZero k).app _
          ((toAnimated k).app _ (algebraVertex (groundSemifreeObj k))) :
            ComposableArrows _ 0).left ⟶ X),
        ∃ z : (partPoints (globalOperations χ hχ) σ) _⦋0⦌,
          partChain χ hχ z = .right (.inl (heckeColourChain H n x)) ∧
            AreEquivalentModules (s.app _ z) (groundUnitObject k).1.1 := by
  obtain ⟨r, hr, hF, hfree⟩ := exists_localSheaf H X n 0
  obtain ⟨⟨⟨τ, t, ht⟩, hy⟩, hk, hp⟩ := exists_keepColours_eq χ hχ
    ⟨⟨heckeTuple n, r, hr⟩, (vertex_mem_fullSubcomplex_iff _).2 hF⟩
  obtain rfl : τ = heckeTuple n ⋙ withModule := hp
  obtain rfl : heckeTuple n ⋙ withModule = σ := ComposableArrows.ext₀ hσ.symm
  refine ⟨t, ht, hy, fun x => ?_⟩
  obtain rfl : partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (heckeTuple n ⋙ withModule) ≫ t = r :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val hk)).2)
  obtain ⟨v, hv, hc⟩ := exists_partPoint n (algebraVertex (groundSemifreeObj k))
    (heckeColourChain H n x).point rfl
  refine ⟨(partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (heckeTuple n ⋙ withModule)).app _ v, ?_, ?_⟩
  · obtain ⟨⟨o, C, e⟩, hB, ho, hp⟩ := exists_partChain_keep χ hχ (heckeTuple n ⋙ withModule) v
    refine hB.trans ?_
    obtain rfl : C = (heckeColourChain H n x).point :=
      hp.trans (congrArg ComposableArrows.left hc)
    obtain rfl : o = (heckeColourChain H n x).operation := by
      refine ho.trans ?_
      generalize ((pullback.fst _ _ : partPoints (localOperations k H X)
        ((heckeTuple n ⋙ withModule) ⋙ algebraPart) ⟶ _).app _ v : ComposableArrows _ 0).left = q
      obtain ⟨i, j, l, h, h', r⟩ := q
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact congrArg (fun g : heckeObject n ⟶ heckeObject n =>
        (⟨heckeObject n, heckeObject n, g, (0 : Fin 1)⟩ : ColourOperation.{u + 1}))
          ((heckeTuple n ⋙ withModule).map_id 0)
    rfl
  · exact hfree _ v _ hv hc

end SatakeTheory
