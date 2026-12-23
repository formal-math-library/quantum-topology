import Canon.Lemmas.CategoryTheory.Adjunction.BundleSplitting
import Canon.Lemmas.CategoryTheory.Adjunction.SplitCounitTransport
import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.InfinityCat.Operators.ColourExact
import Canon.Lemmas.InfinityCat.Operators.TensorShift
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Stable.CofiberFunctor

/-!
# The comonad of the atlas of a bundle with a section

Let `π : P ⟶ B` be a bundle that is a product with `G` over slices, `i : Y ⟶ P` a map along which
pullback is an equivalence, with `i ≫ π` split by `B ⟶ Y` and base change `Z = Y × G`, and
`r : B ⟶ X` one along which pullback is an equivalence.  If the unit of `G` at the unit object is
the inclusion of a summand with complement the desuspended unit, then the counit of pullback and
pushforward along `i ≫ π ≫ r` is naturally split with kernel desuspension: the comonad of the
atlas `Y ⟶ Y × BG` is `M ↦ M ⊕ M[-1]`.

See more: Lurie, *Higher algebra*, Section 4.7.4; Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `DerivedGeometry.Prestack.IsSliceProduct.of_isPullback_toPoint`: products are slice products;
* `DerivedGeometry.Prestack.exists_splitting_counit_of_bundle`: the statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
open MonoidalCategory Opposite InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.Operators
  InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A product with `G` is a product over slices. -/
theorem IsSliceProduct.of_isPullback_toPoint {G Y Z : Prestack k} {pr : Z ⟶ Y}
    (hpr : SSet.leftFibrations (Hom.points pr)) {c : Z ⟶ G}
    (hC : IsPullback (dgPointsMap c) (dgPointsMap pr) (dgPointsMap (toPoint G))
      (dgPointsMap (toPoint Y))) : IsSliceProduct G pr hpr := fun z => by
  refine ⟨strictPullback.snd (pointSlice.toBase Y z.1.1) pr hpr ≫ c, ?_⟩
  have h := ((strictPullback.isPullback_dgPointsMap (pointSlice.toBase Y z.1.1) pr hpr).flip
    |>.paste_horiz hC)
  rw [← dgPointsMap_comp, ← dgPointsMap_comp] at h
  rwa [toPoint_ext (toPoint (pointSlice Y z.1.1)) (pointSlice.toBase Y z.1.1 ≫ toPoint Y)]

omit [CharZero k] in
/-- A functor commuting with shifts carries a shift of `x` to a shift of the value at `x`. -/
theorem nonempty_iso_obj_shift {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] (n : ℤ) {x y : C} {z : D} (a : y ≅ x⟦n⟧)
    (b : F.obj x ≅ z) : Nonempty (F.obj y ≅ z⟦n⟧) :=
  ⟨F.mapIso a ≪≫ (F.commShiftIso n).app x ≪≫ (shiftFunctor D n).mapIso b⟩

section

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {B P Y Z : Prestack k}

include hq in
/-- Base change along a cartesian square over a left fibration, in homotopy categories. -/
theorem exists_colourSquare_isIso_exchangeMap {p : P ⟶ B}
    (hp : SSet.leftFibrations (Hom.points p)) (hP : HasPointwisePushforward p)
    {g : Y ⟶ B} {a : Z ⟶ P} {p' : Z ⟶ Y} (hsq : a ≫ p = p' ≫ g)
    (hA : IsPullback (dgPointsMap a) (dgPointsMap p') (dgPointsMap p) (dgPointsMap g))
    {Gp : underlyingQCat (qcohMonoidal hq P) ⟶ underlyingQCat (qcohMonoidal hq B)}
    (adjp : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B)
      (D := qcohMonoidal hq P) (isSymMonFunctor_pullback hq p)) Gp)
    {Gp' : underlyingQCat (qcohMonoidal hq Z) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adjp' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq Y)
      (D := qcohMonoidal hq Z) (isSymMonFunctor_pullback hq p')) Gp')
    {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq P)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq B))}
    (adjC : pullbackColourMap hq p ⊣ Γ)
    {Γ' : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Z)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))}
    (adjD : pullbackColourMap hq p' ⊣ Γ') :
    ∃ e : pullbackColourMap hq g ⋙ pullbackColourMap hq p' ≅
        pullbackColourMap hq p ⋙ pullbackColourMap hq a,
      ∀ N, IsIso (Adjunction.exchangeMap adjC adjD e.hom N) := by
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  have hw : Prestack.pullback g ≫ Prestack.pullback p' = Prestack.pullback p ≫
    Prestack.pullback a := by
    rw [← pullback_comp, ← pullback_comp, hsq]
  have hQ : underlyingPullback p ≫ underlyingPullback a =
      underlyingPullback g ≫ underlyingPullback p' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hsq]
  obtain ⟨e, -, he⟩ := exists_strictColourSquare (Y := qcohMonoidal hq B)
    (X₁ := qcohMonoidal hq P) (X₂ := qcohMonoidal hq Y) (X := qcohMonoidal hq Z)
    (isSymMonFunctor_pullback hq p) (isSymMonFunctor_pullback hq g)
    (isSymMonFunctor_pullback hq a) (isSymMonFunctor_pullback hq p') hw
  exact ⟨e, isIso_exchangeMap_of_isExchangeEquivalence (Y := qcohMonoidal hq B)
    (X₁ := qcohMonoidal hq P) (X₂ := qcohMonoidal hq Y) (X := qcohMonoidal hq Z)
    (isSymMonFunctor_pullback hq p) (isSymMonFunctor_pullback hq g)
    (isSymMonFunctor_pullback hq a) (isSymMonFunctor_pullback hq p') hw
    (Adjunction.isExchangeEquivalence_of_isStronglyFinal adjp adjp'
      (ObjectProperty.homMk (underlyingPullback g))
      (ObjectProperty.homMk (underlyingPullback a)) hQ
      fun d => isStronglyFinal_mapSquare_of_leftFibration hq.1 hq₁ p hp hP adjp g hA hQ d)
    adjC adjD e he⟩

include hq in
/-- Pullback along a map with a left inverse has a section in homotopy categories. -/
theorem nonempty_pullbackColourMap_section {f : Y ⟶ B} {v : B ⟶ Y} (h : f ≫ v = 𝟙 Y) :
    Nonempty (pullbackColourMap hq v ⋙ pullbackColourMap hq f ≅ 𝟭 _) := by
  have := (underlyingQCat (qcohMonoidal hq Y)).property
  let K := pullbackColourMap hq (𝟙 Y)
  have : K.IsEquivalence := by
    refine isEquivalence_colourMap (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Y)
      (isSymMonFunctor_pullback hq (𝟙 Y)) ?_
    change InfinityCat.IsEquivalence (underlyingPullback (𝟙 Y))
    rw [underlyingPullback_id]
    exact _root_.InfinityCat.isEquivalence_identity _
  let e : K ⋙ K ≅ K := colourMapComp (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Y)
    (E := qcohMonoidal hq Y) (isSymMonFunctor_pullback hq (𝟙 Y))
    (isSymMonFunctor_pullback hq (𝟙 Y)) (isSymMonFunctor_pullback hq (𝟙 Y))
    (by rw [← pullback_comp, Category.id_comp])
  let c : pullbackColourMap hq v ⋙ pullbackColourMap hq f ≅ K :=
    colourMapComp (C := qcohMonoidal hq Y) (D := qcohMonoidal hq B) (E := qcohMonoidal hq Y)
      (isSymMonFunctor_pullback hq v) (isSymMonFunctor_pullback hq f)
      (isSymMonFunctor_pullback hq (𝟙 Y)) (by rw [← pullback_comp, h])
  exact ⟨c ≪≫ (Functor.leftUnitor K).symm ≪≫
    Functor.isoWhiskerRight K.asEquivalence.counitIso.symm K ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e ≪≫ K.asEquivalence.counitIso⟩

end

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {G B P Y Z X : Prestack k} {π : P ⟶ B} (hπ : SSet.leftFibrations (Hom.points π))
  {pr : Z ⟶ Y} (hpr : SSet.leftFibrations (Hom.points pr)) {i : Y ⟶ P} {vB : B ⟶ Y}
  {r : B ⟶ X} {u : Y ⟶ X} {a : Z ⟶ P} {c : Z ⟶ G}
  (hu : i ≫ π ≫ r = u) (hvB : i ≫ π ≫ vB = 𝟙 Y) (hsq : a ≫ π = pr ≫ i ≫ π)
  (hA : IsPullback (dgPointsMap a) (dgPointsMap pr) (dgPointsMap π) (dgPointsMap (i ≫ π)))
  (hC : IsPullback (dgPointsMap c) (dgPointsMap pr) (dgPointsMap (toPoint G))
    (dgPointsMap (toPoint Y)))
  (hloc : IsSliceProduct G π hπ)
  (hi : InfinityCat.IsEquivalence (underlyingPullback i))
  (hr : InfinityCat.IsEquivalence (underlyingPullback r))
  {Gq : underlyingQCat (qcohMonoidal hq G) ⟶ underlyingQCat (qcohMonoidal hq (Prestack.point k))}
  (adjq : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
    (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))) Gq)
  (hGq : SSet.PreservesSmallColimits.{u} Gq.hom)

section

variable [Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)))]
  [MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.point k))))]

include hq hπ hpr hvB hsq hA hC hloc hi adjq hGq in
/-- The statement in monoidal homotopy categories. -/
theorem exists_splitting_colourCounit_of_bundle [(pullbackColourMap hq (toPoint Y)).Additive]
    {ΓG : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq G)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.point k)))}
    (adjG : pullbackColourMap hq (toPoint G) ⊣ ΓG)
    {N₀ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.point k)))}
    {M' : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y))}
    (τ : MonoidalCategory.tensorRight ((pullbackColourMap hq (toPoint Y)).obj N₀) ≅ M')
    (h : ∃ (p : ΓG.obj ((pullbackColourMap hq (toPoint G)).obj (𝟙_ _)) ⟶ 𝟙_ _)
      (s : ΓG.obj ((pullbackColourMap hq (toPoint G)).obj (𝟙_ _)) ⟶ N₀)
      (j : N₀ ⟶ ΓG.obj ((pullbackColourMap hq (toPoint G)).obj (𝟙_ _))),
      adjG.unit.app _ ≫ p = 𝟙 _ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adjG.unit.app _ : _ ⟶ ΓG.obj ((pullbackColourMap hq (toPoint G)).obj (𝟙_ _))) +
          s ≫ j = 𝟙 _)
    {Γu : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Y)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq B))}
    (adjQ : pullbackColourMap hq (i ≫ π) ⊣ Γu) :
    ∃ (ι : M' ⟶ Γu ⋙ pullbackColourMap hq (i ≫ π)) (w : ∀ x, ι.app x ≫ adjQ.counit.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  -- pushforward along the bundle and the product
  have hlocpr := IsSliceProduct.of_isPullback_toPoint hpr hC
  have hGl : SSet.leftFibrations (Hom.points (toPoint G)) := G.property
  have hlocG : IsSliceProduct G (toPoint G) hGl := fun z => by
    refine ⟨strictPullback.snd (pointSlice.toBase (Prestack.point k) z.1.1) (toPoint G) hGl, ?_⟩
    rw [toPoint_ext (toPoint (pointSlice (Prestack.point k) z.1.1))
      (pointSlice.toBase (Prestack.point k) z.1.1)]
    exact (strictPullback.isPullback_dgPointsMap _ _ _).flip
  obtain ⟨Gπ, adjπ, -⟩ := exists_pushforward_of_isSliceProduct hq hloc adjq hGq
  obtain ⟨Gpr, adjpr, hpf⟩ := exists_pushforward_of_isSliceProduct hq hlocpr adjq hGq
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq B) (D := qcohMonoidal hq P)
    (isSymMonFunctor_pullback hq π) adjπ
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Z)
    (isSymMonFunctor_pullback hq pr) adjpr
  let adjF := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq π)
  let adjP := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq pr)
  -- the two squares
  obtain ⟨eA, hβA⟩ := exists_colourSquare_isIso_exchangeMap hq hπ
    (hasPointwisePushforward_of_isSliceProduct hq hloc adjq hGq) hsq hA adjπ adjpr adjF adjP
  obtain ⟨eC, hβC⟩ := exists_colourSquare_isIso_exchangeMap hq hGl
    (hasPointwisePushforward_of_isSliceProduct hq hlocG adjq hGq)
    (toPoint_ext (c ≫ toPoint G) (pr ≫ toPoint Y)) hC adjq adjpr adjG adjP
  obtain ⟨iS⟩ := nonempty_pullbackColourMap_section hq (f := i ≫ π) (v := vB)
    (by rw [Category.assoc, hvB])
  have : (pullbackColourMap hq i).IsEquivalence :=
    isEquivalence_colourMap (C := qcohMonoidal hq P) (D := qcohMonoidal hq Y)
      (isSymMonFunctor_pullback hq i) hi
  let j : pullbackColourMap hq π ⋙ pullbackColourMap hq i ≅ pullbackColourMap hq (i ≫ π) :=
    colourMapComp (C := qcohMonoidal hq B) (D := qcohMonoidal hq P) (E := qcohMonoidal hq Y)
      (isSymMonFunctor_pullback hq π) (isSymMonFunctor_pullback hq i)
      (isSymMonFunctor_pullback hq (i ≫ π)) (pullback_comp i π).symm
  have hproj := fun M => isIso_projectionMap (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Z)
    (isSymMonFunctor_pullback hq pr) adjpr hpf adjP M ((pullbackColourMap hq pr).obj (𝟙_ _))
  exact Adjunction.exists_splitting_counit_of_bundle adjF adjQ adjP adjG eA hβA iS j hproj eC
    (hβC _) (Functor.Monoidal.εIso (pullbackColourMap hq (toPoint Y))).symm τ h

end

variable
  [HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))]
  [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))
    n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))]
  (φ₀ : SuspensionIso (underlyingSSet (qcohMonoidal hq (Prestack.point k)))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) (1 : ℤ)))
  (hd₀ : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ₀ T)
  [HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y)))]
  [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y)))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y)))]
  (φ : SuspensionIso (underlyingSSet (qcohMonoidal hq Y))
    (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) (1 : ℤ)))
  (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hq hπ hpr hu hvB hsq hA hC hloc hi hr adjq hGq hd₀ hd in
/-- **The counit of the atlas of a bundle with a section is split with kernel desuspension.** -/
theorem exists_splitting_counit_of_bundle
    {e₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (he₀ : Nonempty ((underlyingToColours (qcohMonoidal hq (Prestack.point k))).obj e₀ ≅ 𝟙_ _))
    {F₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq G))}
    (hF₀ : F₀ = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq (Prestack.point k))
      (D := qcohMonoidal hq G) (isSymMonFunctor_pullback hq (toPoint G))))
    {R₀ : hoFunctor.obj (underlyingSSet (qcohMonoidal hq G)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))}
    (adj₀ : F₀ ⊣ R₀)
    (h : ∃ (p : R₀.obj (F₀.obj e₀) ⟶ e₀) (s : R₀.obj (F₀.obj e₀) ⟶ e₀⟦(-1 : ℤ)⟧)
      (j : e₀⟦(-1 : ℤ)⟧ ⟶ R₀.obj (F₀.obj e₀)),
      adj₀.unit.app e₀ ≫ p = 𝟙 e₀ ∧ j ≫ s = 𝟙 _ ∧
        (p ≫ adj₀.unit.app e₀ : _ ⟶ R₀.obj (F₀.obj e₀)) + s ≫ j = 𝟙 _)
    {f : hoFunctor.obj (underlyingSSet (qcohMonoidal hq X)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))}
    (hf : f = HoCat.functor (underlyingFunctor (C := qcohMonoidal hq X)
      (D := qcohMonoidal hq Y) (isSymMonFunctor_pullback hq u)))
    {g : hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y)) ⥤
      hoFunctor.obj (underlyingSSet (qcohMonoidal hq X))} (adj : f ⊣ g) :
    ∃ (ι : shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) (-1 : ℤ) ⟶ g ⋙ f)
      (w : ∀ x, ι.app x ≫ adj.counit.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  let DY := qcohMonoidal hq Y
  have sm : ∀ {S T : Prestack k} (g : S ⟶ T),
      SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor (qcohMonoidal hq T)
        (qcohMonoidal hq S) (Prestack.pullback g) :=
    fun g => isSymMonFunctor_pullback hq g
  let D₀ := qcohMonoidal hq (Prestack.point k)
  -- the stable monoidal homotopy categories
  have hstY : IsStableCategory (underlyingSSet DY) := isStableCategory_qcoh Y
  have hst₀ : IsStableCategory (underlyingSSet D₀) := isStableCategory_qcoh (Prestack.point k)
  have := hstY.quasicategory
  have := hst₀.quasicategory
  have hTY : ∀ T, DY.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T :=
    fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hq Y hT
  have hcoY : SSet.IsCocomplete.{u} (underlyingSSet DY) := isCocomplete_qcoh Y
  have hco₀ : SSet.IsCocomplete.{u} (underlyingSSet D₀) := isCocomplete_qcoh (Prestack.point k)
  obtain ⟨_, _, _, _, _, _, _, LY, _, hLY, hLYt, -, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoY hTY hstY.exists_zero φ hd
  obtain ⟨_, _, _, _, _, _, _, L₀, _, hL₀, hL₀t, -, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hco₀
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hq (Prestack.point k) hT)
      hst₀.exists_zero φ₀ hd₀
  have := hLYt
  have := hL₀t
  have hLYe : LY.IsEquivalence := hLY ▸ isEquivalence_underlyingToColours DY
  have hL₀e : L₀.IsEquivalence := hL₀ ▸ isEquivalence_underlyingToColours D₀
  obtain ⟨hc, ht, -⟩ := exists_isTriangulated_colourMap (C := D₀) (D := DY) L₀ hL₀ LY hLY
    (sm (toPoint Y)) φ₀ hd₀ φ hd hst₀.exists_zero hstY.exists_zero hco₀
    (preservesSmallColimits_underlyingPullback_field (toPoint Y))
  let tY : Colours (isOperatorCategory_homotopyIndex D₀) ⥤
    Colours (isOperatorCategory_homotopyIndex DY) := colourMap (sm (toPoint Y))
  let : tY.CommShift ℤ := hc
  have : tY.IsTriangulated := ht
  have : (pullbackColourMap hq (toPoint Y)).Additive := show tY.Additive from inferInstance
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (Prestack.point k)) (D :=
    qcohMonoidal hq G)
    (sm (toPoint G)) adjq
  let adjG := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (toPoint G))
  have : (pullbackColourMap hq r).IsEquivalence :=
    isEquivalence_colourMap (C := qcohMonoidal hq X) (D := qcohMonoidal hq B) (sm r) hr
  -- the complement of the unit of the point, tensored
  obtain ⟨ν₀⟩ := he₀
  have hL₀L : (underlyingToColours D₀).obj e₀ = L₀.obj e₀ := by rw [hL₀]
  let ξ : (pullbackColourMap hq (toPoint Y)).obj (𝟙_ _) ≅ 𝟙_ _ :=
    (Functor.Monoidal.εIso (pullbackColourMap hq (toPoint Y))).symm
  let ψ₀ : L₀.obj (e₀⟦(-1 : ℤ)⟧) ≅
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex D₀)))⟦(-1 : ℤ)⟧ :=
    (L₀.commShiftIso (-1 : ℤ)).app e₀ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (eqToIso hL₀L.symm ≪≫ ν₀)
  obtain ⟨ψ⟩ := nonempty_iso_obj_shift tY (-1 : ℤ) ψ₀ ξ
  obtain ⟨τ⟩ := nonempty_tensorRight_unit_shift_iso.{u} LY hLY φ hTY hstY.exists_zero
    (hasColimitsOfShape_of_isCocomplete hcoY fun _ => inferInstance)
  let UG : hoFunctor.obj (underlyingSSet (qcohMonoidal hq G)) ⥤
    Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq G)) :=
      underlyingToColours (qcohMonoidal hq G)
  have : UG.IsEquivalence := isEquivalence_underlyingToColours _
  let UX : hoFunctor.obj (underlyingSSet (qcohMonoidal hq X)) ⥤
    Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) :=
      underlyingToColours (qcohMonoidal hq X)
  have : UX.IsEquivalence := isEquivalence_underlyingToColours _
  let α₀ : L₀ ⋙ pullbackColourMap hq (toPoint G) ≅ F₀ ⋙ UG :=
    Functor.isoWhiskerRight (eqToIso hL₀) _ ≪≫
      underlyingToColoursIso (sm (toPoint G)) ≪≫ Functor.isoWhiskerRight (eqToIso hF₀.symm) _
  have hunit := Adjunction.exists_splitting_unit_of_iso adjG (eqToIso hL₀L.symm ≪≫ ν₀)
    (Iso.refl (L₀.obj (e₀⟦(-1 : ℤ)⟧)))
    (Adjunction.exists_splitting_unit_of_transport adj₀ adjG α₀ h)
  let α : (UX ⋙ pullbackColourMap hq r) ⋙ pullbackColourMap hq (i ≫ π) ≅ f ⋙ LY :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft UX (colourMapComp (sm r) (sm (i ≫ π)) (sm u)
        (by rw [← pullback_comp, Category.assoc, hu])) ≪≫
      underlyingToColoursIso (sm u) ≪≫ Functor.isoWhiskerRight (eqToIso hf.symm) _ ≪≫
      Functor.isoWhiskerLeft f (eqToIso hLY.symm)
  have := isLeftAdjoint_of_transport adj α
  let adjQ := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (i ≫ π))
  have hcol := exists_splitting_colourCounit_of_bundle hq hπ hpr hvB hsq hA hC hloc hi adjq hGq
    adjG ((curriedTensor _).flip.mapIso ψ ≪≫ τ) hunit adjQ
  exact Adjunction.exists_splitting_counit_of_transport adj adjQ α (-1) hcol

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
