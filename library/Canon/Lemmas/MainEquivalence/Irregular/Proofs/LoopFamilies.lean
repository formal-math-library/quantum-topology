import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.BundleFamily
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BundleCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.GluedChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceRestrictions

/-!
# Crystals at the bundles that loops make exist

The crystals on loops over the slice of a bundle, with the values of given crystals at the changed
bundles, are crystals on the affine Grassmannian with parameters in the algebra of the bundle.

## Main definitions

* `SatakeTheory.MainEquivalence.pointsUnderBase`: the points of the algebra of `b` as points under
  `b`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isBundleFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement Opposite
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (dmodPullback deRhamMap pointFunctor prodLift ofFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LaurentSeries (mapCoeffAlgHom)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

section Slices

variable {k : Type u} [Field k] {Z : ClassicalPrestack k} {b : Z.obj} {R : CommAlgCat.{u} k}
  (u : R ⟶ Z.p.obj b) [IsIso u]

/-- The points of the algebra of `b` as points under `b`. -/
def pointsUnderBase :
    (ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme R))).toBasedCategory ⥤ᵇ
      (sliceBase b).toBasedCategory :=
  let a : (sliceBase b).obj := (⟨b, 𝟙 b⟩ : (coyoneda.obj (op b)).Elements)
  let ε : (algSpec (.of k)).obj (op ((sliceBase b).p.obj a)) ⟶ testScheme R := testHom u
  haveI : IsIso ε := inferInstanceAs (IsIso (testHom u))
  pointFunctor (sliceBase b) ε

/-- The map of algebras of a point under `b`. -/
theorem comp_map_pointsUnder {S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (h : (sliceBase b).p.obj ((pointsUnderBase u).obj
      (⟨S, testHom φ⟩ : ((Scheme.schemePoints (.of k)).obj (testScheme R)).Elements)) = S) :
    u ≫ Z.p.map ((pointsUnderBase u).obj
      (⟨S, testHom φ⟩ : ((Scheme.schemePoints (.of k)).obj (testScheme R)).Elements)).2 ≫
        eqToHom h = φ := by
  let a : (sliceBase b).obj := (⟨b, 𝟙 b⟩ : (coyoneda.obj (op b)).Elements)
  let ε : (algSpec (.of k)).obj (op ((sliceBase b).p.obj a)) ⟶ testScheme R := testHom u
  have : IsIso ε := inferInstanceAs (IsIso (testHom u))
  let z : ((Scheme.schemePoints (.of k)).obj (testScheme R)).Elements := ⟨S, testHom φ⟩
  let t := ((sliceBase b).sliceSection ε).obj z
  have ht := Functor.congr_obj (ClassicalPrestack.sliceSection_comp (sliceBase b) ε) z
  have h₂ : Z.p.map t.2.down.1 = Z.p.map t.1.2 :=
    congrArg Z.p.map ((Category.id_comp _).symm.trans t.2.down.2)
  have key (S' : CommAlgCat.{u} k) (f : Z.p.obj b ⟶ S') (hS : S' = S)
      (e : (⟨S', testHom f ≫ testHom u⟩ :
        ((Scheme.schemePoints (.of k)).obj (testScheme R)).Elements) = z) :
      u ≫ f ≫ eqToHom hS = φ := by
    subst hS
    have e' : testHom f ≫ testHom u = testHom φ := eq_of_heq (Sigma.mk.inj e).2
    rw [eqToHom_refl, Category.comp_id]
    exact Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      (((algSpec (CommRingCat.of k)).map_comp _ _).trans e'))
  exact key _ _ h (h₂ ▸ ht)

end Slices

/-- Points of a scheme over a field are points over the field as an algebra. -/
theorem exists_ratPoint_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ y : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X), ratPoint (y ⟨0⟩) = x := by
  let t : testScheme (CommAlgCat.of k k) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk (testScheme (CommAlgCat.of k k)).hom (Category.comp_id _)
  have h : (ratPoint (t ≫ x)).left = (testScheme (CommAlgCat.of k k)).hom ≫ x.left := rfl
  refine ⟨fun _ => t ≫ x, Over.OverMorphism.ext ?_⟩
  rw [h, PointFibre.testScheme_hom_self]
  exact Category.id_comp x.left

/-- Changes of the base give maps of loops with parameters. -/
theorem exists_framedLoop_hom {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {R S S' : CommAlgCat.{u} k} {φ : R ⟶ S} {g : LoopGroup k H S} (q : S ⟶ S') :
    ∃ n : framedLoop φ g ⟶ framedLoop (φ ≫ q) (pointsMap k H (mapCoeffAlgHom q.hom) g),
      (framedLoops H R).p.map n = q := by
  let y := framedLoop (φ ≫ q) (pointsMap k H (mapCoeffAlgHom q.hom) g)
  let a : (framedLoop φ g).fst ⟶ y.fst := (⟨q, fun i =>
    (congrArg (· ∈ (ArcGroup.toLoopGroup k H S').range) ((congrArg ((y.fst.loop i)⁻¹ * ·)
      (DiscChange.loops_ofUnit_one (H := H) q g)).trans (inv_mul_cancel _))).mpr (one_mem _)⟩ :
        FramedChain.Hom _ _)
  let b : (framedLoop φ g).snd ⟶ y.snd := CategoryOfElements.homMk _ _ q
    ((algSpec (CommRingCat.of k)).map_comp _ _).symm
  obtain ⟨n, hn, -⟩ := exists_prod_hom_of_isHomLift (P := framedLoop φ g) (Q := y) q a b
    (IsHomLift.map (framedChains k H 1).p a) (IsHomLift.map (ofFunctor _).p b)
  exact ⟨n, congrArg FramedChain.Hom.base hn⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

section Roots

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E E' : OffPoint (hopfGroup k H) (pointCover ht)}

/-- Loops with parameters as loops over the slice of a root. -/
def RegluedRoot.toLoops (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) :
    (framedLoops H E.algebra).toBasedCategory ⥤ᵇ
      ((framedChains k H 1).prod (sliceBase c₀.point)).toBasedCategory :=
  let u : E.algebra ⟶ (squareRootGerbe L).p.obj c₀.point := c₀.hom.map
  haveI : IsIso u := c₀.isIso
  prodLift (prodFst _ _) ((prodSnd _ _).comp (pointsUnderBase u))

omit [CharZero k] in
/-- The map of algebras of a loop with parameters. -/
theorem RegluedRoot.loopBase_toLoops
    (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) {S : CommAlgCat.{u} k}
    (φ : E.algebra ⟶ S) (g : LoopGroup k H S) :
    c₀.hom.map ≫ loopBase (c₀.toLoops.obj (framedLoop φ g)) = φ :=
  let u : E.algebra ⟶ (squareRootGerbe L).p.obj c₀.point := c₀.hom.map
  haveI : IsIso u := c₀.isIso
  comp_map_pointsUnder u φ _

/-- Roots with the values of crystals on loops, when the bundle is the restriction of another. -/
theorem exists_root_of_hom (n : E ⟶ E')
    {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (framedLoops H E.algebra).deRham)}
    {S : CommAlgCat.{u} k} {φ : E.algebra ⟶ S} {f : E'.algebra ⟶ S} {g : LoopGroup k H S}
    (h : n.map ≫ f = φ) (c : RegluedRoot L E' f (loopSection k H S g))
    (hc : Nonempty (Θ ⋙ Joint.chartRestriction (framedLoop (φ ≫ c.hom.map)
      (pointsMap k H (mapCoeffAlgHom c.hom.map.hom) g)) ≅ Joint.chartRestriction c.point)) :
    ∃ c : RegluedRoot L E φ (loopSection k H S g),
      Nonempty (Θ ⋙ Joint.chartRestriction (framedLoop (φ ≫ c.hom.map)
        (pointsMap k H (mapCoeffAlgHom c.hom.map.hom) g)) ≅ Joint.chartRestriction c.point) := by
  subst h
  exact ⟨c.ofHom n, hc⟩

end Roots

section Values

variable [Algebra.FinitePresentation k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {E : OffPoint (hopfGroup k H) (pointCover ht)}
  (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1))
  {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}
  (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _)
      (dmodPullback (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase c₀.point))) ≅
    StableHomotopy.map _ (isStableCategory_qcoh _) (dmodPullback
      (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) c₀.discSection hL)))

include i in
/-- The restrictions of crystals on loops to a loop, at some root over the changed bundle. -/
theorem exists_root_pointFunctor_iso
    (v : ((framedChains k H 1).prod (sliceBase c₀.point)).obj) [_root_.IsReduced v.fst.base] :
    ∃ c : RegluedRoot L (frameUnder c₀.glueing c₀.hom).offPoint (loopBase v)
        (loopSection k H _ (v.fst.loop 0)), ∀ (T : Over (Spec (CommRingCat.of k)))
      (ε : (algSpec (CommRingCat.of k)).obj
        (op (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj v)) ⟶ T)
      (ε' : (algSpec (CommRingCat.of k)).obj (op ((squareRootGerbe L).p.obj c.point)) ⟶ T)
      [IsIso ε] [IsIso ε'], testHom c.hom.map ≫ ε = ε' →
        Nonempty (Θ ⋙ hoPull (deRhamMap (pointFunctor _ ε)) ≅
          hoPull (deRhamMap (pointFunctor (squareRootGerbe L) ε'))) := by
  obtain ⟨F₀⟩ := Glueing.nonempty (((frameUnder c₀.glueing c₀.hom).offPoint.push (loopBase v)).move
    (loopSection k H _ (v.fst.loop 0)))
  obtain ⟨s, hs⟩ := exists_isSliceCone_glueing hH 𝒜 F hG hL (frameUnder c₀.glueing c₀.hom) v F₀
  have hv : _root_.IsReduced (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj v) :=
    ‹_root_.IsReduced v.fst.base›
  obtain ⟨P, j, hj, h⟩ := hs.exists_root_restriction
    (fun P P' => bijective_timesMap_map (canonicalLoops hH 𝒜 F ht) (sliceBase c₀.point) P P'
      (bijective_canonicalLoops_map hH 𝒜 F ht P.fst P'.fst))
    (exists_timesMap_hom (sliceBase c₀.point) (exists_canonicalLoops_hom hH 𝒜 F ht))
    (i ≪≫ (Functor.leftUnitor _).symm) (inferInstanceAs (IsIso (𝟙 v.fst.base)))
  refine ⟨⟨P, F₀, j, @Functor.map_isIso _ _ _ _ _ _ (bunStack X (hopfGroup k H)).p j hj⟩,
    fun T ε ε' _ _ hε => ?_⟩
  obtain ⟨e⟩ := h T ε ε' ((congrArg (fun f => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op f) ≫
    ε) (Category.id_comp _)).trans hε)
  exact ⟨e ≪≫ Functor.leftUnitor _⟩

include i in
/-- The values of crystals on loops with parameters, at some root over the changed bundle. -/
theorem exists_root_framedLoop {S : CommAlgCat.{u} k} [hS : _root_.IsReduced S] (φ : E.algebra ⟶ S)
    (g : LoopGroup k H S) : ∃ c : RegluedRoot L E φ (loopSection k H S g),
      Nonempty ((Θ ⋙ hoPull (deRhamMap c₀.toLoops)) ⋙ Joint.chartRestriction (framedLoop
        (φ ≫ c.hom.map) (pointsMap k H (mapCoeffAlgHom c.hom.map.hom) g)) ≅
          Joint.chartRestriction c.point) := by
  let v := c₀.toLoops.obj (framedLoop φ g)
  have hv : _root_.IsReduced v.fst.base := hS
  obtain ⟨c, h⟩ := exists_root_pointFunctor_iso hH 𝒜 F hG hL c₀ i v
  refine exists_root_of_hom c₀.toFrame (c₀.loopBase_toLoops φ g) c ?_
  let q : S ⟶ (squareRootGerbe L).p.obj c.point := c.hom.map
  have hq : IsIso q := c.isIso
  have hn := exists_framedLoop_hom (k := k) (H := H) (φ := φ) (g := g) q
  obtain ⟨n, hn⟩ := hn
  let T := testScheme ((squareRootGerbe L).p.obj c.point)
  let ε₀ : testScheme S ⟶ T := inv (testHom q)
  let w := framedLoop (φ ≫ q) (pointsMap k H (mapCoeffAlgHom q.hom) g)
  let ε : (algSpec (CommRingCat.of k)).obj
    (op (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj v)) ⟶ T := ε₀
  have hε : IsIso ε := inferInstanceAs (IsIso ε₀)
  let ε₂ : (algSpec (CommRingCat.of k)).obj (op ((framedLoops H E.algebra).p.obj w)) ⟶ T := 𝟙 T
  have hε₂ : IsIso ε₂ := inferInstanceAs (IsIso (𝟙 T))
  have e₁ := h T ε (𝟙 T) (IsIso.hom_inv_id (testHom q))
  have e₂ := nonempty_hoPull_pointFunctor_iso c₀.toLoops n ε₂ ε
    ((congrArg (fun f => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op f) ≫ ε)
      ((Category.id_comp _).trans hn)).trans (IsIso.hom_inv_id (testHom q)))
  have e₃ : Nonempty ((Θ ⋙ hoPull (deRhamMap c₀.toLoops)) ⋙
      hoPull (deRhamMap (pointFunctor (framedLoops H E.algebra) ε₂)) ≅
        hoPull (deRhamMap (pointFunctor (squareRootGerbe L) (𝟙 T)))) :=
    ⟨Functor.isoWhiskerLeft Θ e₂.some ≪≫ e₁.some⟩
  exact e₃

include i in
/-- Crystals on loops with the values of crystals on bundles are linear in these. -/
theorem isBundleFamily_toLoops [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] :
    IsBundleFamily E (Θ ⋙ hoPull (deRhamMap c₀.toLoops)) := by
  have := Prestack.quasicategory_qcoh ((framedChains k H 1).prod (sliceBase c₀.point)).deRham
  have := Prestack.quasicategory_qcoh
    ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase c₀.point)).deRham
  let P := hoPull (deRhamMap (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase c₀.point)))
  have hP : P.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_dmodPullback_canonicalLoops hH 𝒜 F ht (sliceBase c₀.point))
  let i' : Θ ⋙ P ≅ hoPull (deRhamMap (modifiedRoot hH 𝒜 F hG
    (e := (id : Fin (0 + 1) → Fin (0 + 1))) c₀.discSection hL)) := i
  have hΘ : Θ.Additive :=
    have : (Θ ⋙ P).Additive := Functor.additive_of_iso i'.symm
    Functor.additive_of_comp_faithful Θ P
  have hΘ' : Functor.Linear k Θ := linear_of_comp_iso i'
  exact ⟨inferInstance, inferInstance, fun S _ φ g =>
    exists_root_framedLoop hH 𝒜 F hG hL c₀ i φ g⟩

end Values

/-- **Crystals at the bundles that loops make** of a bundle with a root exist. -/
theorem exists_isBundleFamily [Algebra.FinitePresentation k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (θ : CanonicalSquareRoot X.hom) (hG : HopfAlgebra.IsReductive k H) (hL : IsDetLine L)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
    {ht : IsUniformizerAt x t} {E : OffPoint (hopfGroup k H) (pointCover ht)}
    (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) :
    ∃ Θ, IsBundleFamily (L := L) E Θ := by
  obtain ⟨y, rfl⟩ := exists_ratPoint_eq x
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hG
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨h₁, h₂⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨Θ, ⟨i⟩, -⟩ := exists_loopCrystal hG 𝒜 F (h₂ L χ hχ) ht c₀.discSection h₁
  exact ⟨_, isBundleFamily_toLoops hG 𝒜 F (h₂ L χ hχ) h₁ c₀ i⟩

end SatakeTheory.MainEquivalence

end
