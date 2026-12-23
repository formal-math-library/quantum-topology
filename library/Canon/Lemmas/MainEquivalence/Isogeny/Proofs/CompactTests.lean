import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.ZeroSection
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointSheafMaps
import Canon.Lemmas.MainEquivalence.Separated.Proofs.IrreducibleGraph

/-!
# Compact sheaves that detect irreducible local systems

Let the dual group be semisimple.  For the sheaf `N` of an irreducible local system there is a
compact sheaf on the stack of local systems such that the maps from `N` to its shifts form finite
vector spaces, almost all zero, but not all.  It represents the maps to the direct image of `N` in a
smooth stack of connections with poles, which has a dual.

## Main results

* `SatakeTheory.MainEquivalence.exists_exactPairing_obj_pointSheaf`: the direct image has a dual.
* `SatakeTheory.MainEquivalence.exists_compact_finite_hom`: the compact sheaf.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsSpectral.PoleChart LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor HopfAlgebra
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

/-- Monoidal equivalences detect whether an object has a dual. -/
theorem CategoryTheory.Functor.exists_exactPairing_of_isEquivalence {C D : Type*} [Category* C]
    [Category* D] [MonoidalCategory C] [MonoidalCategory D] (S : C ⥤ D) [S.Monoidal]
    [S.IsEquivalence] {X : C} {E : D} (h : ExactPairing (S.obj X) E) :
    ∃ E', Nonempty (ExactPairing X E') := by
  let : S.asEquivalence.functor.Monoidal := inferInstanceAs S.Monoidal
  let : S.inv.Monoidal := S.asEquivalence.inverseMonoidal
  let := Functor.Monoidal.mapExactPairing S.inv (S.obj X) E
  let i : X ≅ S.inv.obj (S.obj X) := S.asEquivalence.unitIso.app X
  exact ⟨S.inv.obj E, ⟨exactPairingCongrLeft i⟩⟩

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y : Prestack k}

/-- Adjoint functors on the triangulated categories are adjoint on the monoidal ones. -/
abbrev toColoursAdjunction
    {F : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    {G : StableHomotopy (isStableCategory_qcoh W) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (a : F ⊣ G) : (toColours hm Y).inv ⋙ F ⋙ toColours hm W ⊣
      (toColours hm W).inv ⋙ G ⋙ toColours hm Y :=
  (toColours hm Y).asEquivalence.symm.toAdjunction.comp
    (a.comp (toColours hm W).asEquivalence.toAdjunction)

/-- Pullback on the monoidal categories is that on the triangulated ones. -/
abbrev pullColoursIso (f : W ⟶ Y) :
    (toColours hm Y).inv ⋙ hoPull f ⋙ toColours hm W ≅ pullbackColourMap hm f :=
  Functor.isoWhiskerLeft _ (toColoursPull hm f) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (toColours hm Y).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _

/-- The second projection from the product with a contractible prestack. -/
theorem isEquivalence_pullbackColourMap_prodSnd {y : Y.points _⦋0⦌}
    (hy : IsStronglyInitial (Y.proj.app _ y)) (Z : Prestack k) :
    (pullbackColourMap hm (Prestack.prod.snd (pointSlice Y y) Z)).IsEquivalence := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have := quasicategory_of_leftFibrations (Prestack.prod (pointSlice Y y) Z).property
  have := quasicategory_of_leftFibrations Z.property
  have h : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (Prestack.prod.snd (pointSlice Y y) Z)) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (DerivedPoint.isPullback_points_prod _ Z) (rlp_monomorphisms_pointSlice_proj Y y hy)
  exact isEquivalence_pullbackColourMap hm _ (isEquivalence_of_trivialFibration _ fun n =>
    h _ (MorphismProperty.monomorphisms.infer_property _))

omit [Quasicategory (DGAlgebra k)] in
/-- Direct images along affine maps of perfect stacks have right adjoints. -/
theorem exists_adjunctions_of_isAffineMorphism {f : W ⟶ Y} (hW : IsPerfectArtinStack W)
    (hY : IsPerfectArtinStack Y) (hf : IsAffineMorphism (Hom.points f)) :
    ∃ (F : StableHomotopy (isStableCategory_qcoh W) ⥤ StableHomotopy (isStableCategory_qcoh Y))
      (G : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh W))
      (_ : hoPull f ⊣ F), Nonempty (F ⊣ G) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨F, a, -⟩ := exists_adjunction_of_isAffineMorphism hf
  let C := toColours hm W
  let C' := toColours hm Y
  have : (C.inv ⋙ F ⋙ C').IsLeftAdjoint := isLeftAdjoint_pushforward hW hY
    ((toColoursAdjunction (hm := hm) a).ofNatIsoLeft (pullColoursIso _))
  have : F.IsLeftAdjoint := Functor.isLeftAdjoint_of_iso (F := C ⋙ (C.inv ⋙ F ⋙ C') ⋙ C'.inv)
    (Functor.isoWhiskerRight C.asEquivalence.unitIso.symm (F ⋙ C' ⋙ C'.inv) ≪≫
      Functor.leftUnitor _ ≪≫ Functor.isoWhiskerLeft F C'.asEquivalence.unitIso.symm ≪≫
        Functor.rightUnitor _)
  exact ⟨F, F.rightAdjoint, a, ⟨.ofIsLeftAdjoint F⟩⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd) {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
  {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
  (hN : IsPointSheaf (localSystems X BG) (localSystemPoint f A).pt N)
  [LieAlgebra.IsKilling k (PointDerivation k Hd)] (hf : IsLocalSystemDictionary η f)
  (hA' : A.IsIrreducible)

include hGd hη hA hN hf hA'

/-- **The direct image of the sheaf of an irreducible local system** has a dual. -/
theorem exists_exactPairing_obj_pointSheaf [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {R : PoleChart X} (hR : R.IsAdapted)
    {ι : Type (u + 1)} {u : ι → (R.bundleStack BG).points _⦋0⦌} (h : R.MeetsLocalSystems BG u)
    (hY : IsPerfectArtinStack (R.openPole BG u)) (hs : IsSmoothStack (R.openPole BG u))
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_qcoh (R.openPole BG u))}
    (a : hoPull (toOpenPole h) ⊣ F) :
    ∃ E, Nonempty (ExactPairing ((toColours hm _).obj (F.obj N)) E) := by
  have : Algebra.Smooth k A.toBunPoint.algebra :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId k _) hA)
  obtain ⟨G, b, ⟨i⟩⟩ := hN
  let T := pointSlice (localSystems X BG) (localSystemPoint f A).pt
  let Γ := Prestack.prod.lift (𝟙 T) (localSystemMap f A ≫ toOpenPole h)
  let S := pullbackColourMap hm (Prestack.prod.snd T (R.openPole BG u))
  have : S.IsEquivalence := isEquivalence_pullbackColourMap_prodSnd
    (isStronglyInitial_proj_app hA (𝟙 (localSystems X BG))) _
  let c := toColoursAdjunction (hm := hm) (a.comp b)
  let j : (toColours hm _).inv ⋙ (hoPull (toOpenPole h) ⋙ hoPull (localSystemMap f A)) ⋙
      toColours hm T ≅ S ⋙ pullbackColourMap hm Γ :=
    eqToIso (congrArg (fun F => (toColours hm _).inv ⋙ F ⋙ toColours hm T)
      (CoarseFunctor.hoPull_comp (Prestack.prod.lift_snd _ _).symm)) ≪≫
        pullColoursIso _ ≪≫ (pullbackColourMapComp hm Γ _).symm
  obtain ⟨E, ⟨hE⟩⟩ := exists_exactPairing_of_isIrreducible hGd hη hf hA' hR h hY hs
    ((S.asEquivalence.symm.toAdjunction.comp c).ofNatIsoLeft (Functor.isoWhiskerLeft S.inv j ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _))
  obtain ⟨E', ⟨_⟩⟩ := S.exists_exactPairing_of_isEquivalence hE
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm T
  let l : (toColours hm _).obj (F.obj N) ≅
      ((toColours hm T).inv ⋙ (G ⋙ F) ⋙ toColours hm _).obj (𝟙_ _) :=
    (F ⋙ toColours hm _).mapIso (i ≪≫ G.mapIso
      ((toColours hm T).asEquivalence.unitIso.app _ ≪≫ (toColours hm T).inv.mapIso e))
  exact ⟨E', ⟨exactPairingCongrLeft l⟩⟩

/-- **A compact sheaf with finite maps from the sheaf of an irreducible local system.** -/
theorem exists_compact_finite_hom :
    ∃ P : StableHomotopy (isStableCategory_qcoh (localSystems X BG)), factorsFiniteSums.{u} _ P ∧
      (∀ i : ℤ, Module.Finite k (N ⟶ P⟦i⟧)) ∧ Finite {i : ℤ // Nontrivial (N ⟶ P⟦i⟧)} ∧
        ∃ i : ℤ, Nontrivial (N ⟶ P⟦i⟧) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨R, hR, ι, u, h, ⟨hB, hBs⟩, ⟨hV, hVs, hq⟩, hY, hYs, hi, -⟩ :=
    exists_polarModel (X := X) hGd hη
  have hL := isPerfectArtinStack_localSystems (X := X) hGd hη
  have hz := isAffineMorphism_openZero hq
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hz
  let adjz := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm (R.openZero BG u))
  obtain ⟨P₁, ⟨_⟩⟩ := exists_exactPairing_openZero hη hBs hV.1 hVs hz adjz
  obtain ⟨F, G, a, ⟨b⟩⟩ := exists_adjunctions_of_isAffineMorphism hL hY hi
  obtain ⟨K, ⟨hK⟩⟩ := exists_exactPairing_obj_pointSheaf hGd hη hA hN hf hA' hR h hY hYs a
  obtain ⟨Q, ⟨hQ⟩⟩ := (exists_exactPairing_zeroLocus hB hV hz (R.openZero_openForget BG u)
    adjz (openRestrict_comm h) (isEquivalence_openToZeroLocus h (isEquivalence_toZeroLocus hη hR))
    ((toColoursAdjunction a).ofNatIsoLeft (pullColoursIso _)) (toColoursAdjunction b) (d := P₁)).2
      _ _ hK
  obtain ⟨p, z, hp, hpz⟩ : ∃ (p : point k ⟶ localSystems X BG) (z : (point k).points _⦋0⦌),
      IsStronglyInitial z ∧ (Hom.points p).app _ z = (localSystemPoint f A).pt :=
    exists_point_hom (isStronglyInitial_proj_app hA (𝟙 (localSystems X BG)))
  let C := toColours hm (localSystems X BG)
  let C' := toColours hm (R.openPole BG u)
  let _ : ExactPairing (C.obj (G.obj (C'.inv.obj (C'.obj (F.obj N))))) Q := hQ
  let j : G.obj (F.obj N) ≅ G.obj (C'.inv.obj (C'.obj (F.obj N))) :=
    G.mapIso (C'.asEquivalence.unitIso.app _)
  exact ⟨G.obj (F.obj N), factorsFiniteSums_of_toColours ((factorsFiniteSums.{u} _).prop_of_iso
    (C.mapIso j).symm (factorsFiniteSums_of_exactPairing hL _ Q)),
      finite_hom_rightAdjoint hp (hpz.symm ▸ hN) a b hK⟩

end SatakeTheory.MainEquivalence

end
