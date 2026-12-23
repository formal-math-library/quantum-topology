import Canon.Lemmas.LanglandsStatement.SatakeTorus.FusionSection
import Canon.Lemmas.MainEquivalence.Hecke.ModifiedPoints
import Canon.Lemmas.MainEquivalence.Hecke.RelativeClasses

/-!
# Expansions at framed points

A framed point of a bundle on a curve gives a place of the field of rational functions, with the
expansion in the coordinate there. If a modification has the class of a loop at the point, then
sections of the bundles on a chart differ by the loop times arcs, in terms of expansions.

## Main definitions

* `SatakeTheory.MainEquivalence.seriesPoint`: the disc of series in a curve.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.exists_expansion`: the expansion at a framed point.
* `SatakeTheory.MainEquivalence.FramedPoint.HasClass.exists_expansion_eq`: sections on a chart.
* `SatakeTheory.MainEquivalence.AreApart.place_injective`: points that do not meet have different
  places.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands CurveField
open ClassicalLanglands.FunctionField (fromOverlap ofChart)
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsStatement LanglandsStatement.Modification SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (pointMap puncture ratPoint)
open scoped LaurentSeries PowerSeries MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

theorem ratPoint_injective {x y : testScheme (.of k k) ⟶ X} (h : ratPoint x = ratPoint y) :
    x = y :=
  have h : pointMap x = pointMap y := congrArg (fun q => q.left) h
  Over.OverMorphism.ext h

/-- The image of a point over the ground field. -/
theorem left_eq_ratPointImage {A : CommAlgCat.{u} k} (hA : Function.Bijective (algebraMap k A))
    (y : testScheme A ⟶ X) (z : A ⟶ .of k k) (s : (testScheme A).left) :
    y.left s = ratPointImage (ratPoint (testHom z ≫ y)) := by
  have : Subsingleton (PrimeSpectrum A) :=
    (PrimeSpectrum.comapEquiv (RingEquiv.ofBijective _ hA)).symm.injective.subsingleton
  have : Subsingleton (testScheme A).left := this
  exact congrArg y.left (Subsingleton.elim _ _)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

section Places

/-- Rational points have the same place exactly if they have the same image. -/
theorem place_eq_iff {x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} :
    FunctionField.place x = FunctionField.place y ↔ ratPointImage x = ratPointImage y :=
  have := CurveBridge.isIntegral X.hom
  ⟨fun h => congrArg Subtype.val (CurveBridge.toPlace_injective X.hom h),
    fun h => congrArg (CurveBridge.toPlace X.hom) (Subtype.ext h)⟩

/-- **Points whose graphs do not meet** have different places. -/
theorem AreApart.place_injective {J : Type u} {y : J → (testScheme (.of k k) ⟶ X)}
    (hy : AreApart y) : Function.Injective fun j => FunctionField.place (ratPoint (y j)) := by
  intro i j h
  by_contra hij
  have e := ratPoint_injective (ratPointImage_injective (place_eq_iff.1 h))
  obtain ⟨t⟩ : Nonempty (testScheme (.of k k)).left := ⟨pointMap (𝟙 _) (IsLocalRing.closedPoint k)⟩
  exact hy hij t PUnit.unit (by rw [e, Category.id_comp])

/-- The open set of the points of the curve that are none of finitely many given ones. -/
theorem exists_opens_avoiding {J : Type u} [Finite J] {R A : CommAlgCat.{u} k}
    (hA : Function.Bijective (algebraMap k A)) (y : J → (testScheme R ⟶ X)) (f : R ⟶ A)
    (z : A ⟶ .of k k) :
    ∃ V : X.left.Opens, (∀ j s, (testHom f ≫ y j).left s ∉ V) ∧
      (∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, FunctionField.place x ∉ Set.range
        (fun j => FunctionField.place (ratPoint (testHom (f ≫ z) ≫ y j))) → ratPointImage x ∈ V) ∧
      ∀ x, ¬ IsClosed {x} → x ∈ V := by
  let p (j : J) := ratPointImage (ratPoint (testHom (f ≫ z) ≫ y j))
  have hc : IsClosed (Set.range p) := Set.iUnion_singleton_eq_range p ▸
    isClosed_iUnion_of_finite fun _ => isClosed_singleton_ratPointImage _
  refine ⟨⟨_, hc.isOpen_compl⟩, fun j s => not_not.2 ⟨j, ?_⟩, fun x hx h => hx ?_,
    fun x hx h => hx ?_⟩
  · have h : testHom (f ≫ z) = testHom z ≫ testHom f := (algSpec (.of k)).map_comp z.op f.op
    rw [left_eq_ratPointImage hA _ z, ← Category.assoc, ← h]
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, place_eq_iff.2 hj⟩
  · obtain ⟨j, rfl⟩ := h
    exact isClosed_singleton_ratPointImage _

theorem not_isClosed_genericPoint [AlgebraicGeometry.IsIntegral X.left] :
    ¬ IsClosed {genericPoint X.left} := fun h => by
  have := CurveBridge.nontrivial_space X.hom
  obtain ⟨y, hy⟩ := exists_ne (genericPoint X.left)
  refine hy (Set.mem_singleton_iff.1 ?_)
  rw [← h.closure_eq, genericPoint_spec X.left]
  trivial

end Places

section Series

variable {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {D E : PuncturedDiscData X} (hD : IsDiscIn V D) (hE : IsDiscIn V E)

/-- The disc of series in the curve. -/
def seriesPoint : testScheme (.of k (PowerSeries D.algebra)) ⟶ X :=
  seriesOn hV hs hD ≫ discCurvePoint D

/-- The coordinate on the disc of series. -/
theorem curveValue_seriesPoint (h : ⊤ ≤ (seriesPoint hV hs hD).left ⁻¹ᵁ V) :
    curveValue (seriesPoint hV hs hD) h s =
      (PowerSeries.X + PowerSeries.C (curveValue hD.point hD.le_preimage_point s) :
        PowerSeries D.algebra) := by
  have h₁ := le_preimage_discCurvePoint hD.le_preimage
  let φ : functionsFunctor.obj D ⟶ .of k (PowerSeries D.algebra) :=
    CommAlgCat.ofHom (X := functionsFunctor.obj D) (openSeries hD hV hs).toAlgHom
  have h₂ := map_curveValue (φ := φ) (q := discCurvePoint D) (q' := seriesPoint hV hs hD) rfl h₁ h s
  refine h₂.symm.trans ?_
  have h₃ := openSeries_openCoordinate hD hV hs
  rw [openCoordinate, map_sub, openSeries_baseHom, sub_eq_iff_eq_add] at h₃
  exact h₃

theorem le_preimage_seriesPoint {U : X.left.Opens} (h : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ U) :
    ⊤ ≤ (seriesPoint hV hs hD).left ⁻¹ᵁ U := fun _ _ => le_preimage_discCurvePoint h trivial

theorem discOverMap_seriesPoint (f : D ⟶ E) :
    discOverMap f.map ≫ seriesPoint hV hs hD = seriesPoint hV hs hE := by
  have h := seriesOn_naturality hV hs hD hE f
  rw [seriesPoint, seriesPoint, ← testHom_discCurvePoint f]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ discCurvePoint D) h.symm).trans
    (Category.assoc _ _ _))

end Series

namespace FramedPoint

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {P : BunPoint X (hopfGroup k H)}
  {F : FramedPoint P}

variable (F) in
theorem seriesFrame_proj : F.seriesFrame ≫ P.torsor.proj ≫ fst _ _ =
    seriesPoint F.isAffineOpen F.isCoordinate (D := pointDisc F.point)
      (isDiscIn_pointDisc fun _ _ => F.le_preimage trivial) := by
  have h := LanglandsSpectral.discToCurve_eq F.frame.isDiscToCurve
    (exists_isDiscToCurve (pointDisc F.point)).choose_spec
  rw [FramedPoint.seriesFrame, Category.assoc, seriesPoint, discCurvePoint, ← h, Category.assoc]

variable (F) in
/-- **The expansion of rational functions at a framed point.** -/
theorem exists_expansion (z : P.algebra →ₐ[k] k) {C : TwoChartCover X.hom}
    {φ : C.toTwoChartCurve.A₁ →ₐ[k] k⟦X⟧} (hφ : Function.Injective φ)
    (h : algHomEquivSpec φ ≫ C.ι₁ = algHomEquivSpec (PowerSeries.mapAlgHom z) ≫
      F.seriesFrame ≫ P.torsor.proj ≫ fst _ _) :
    ∃ (e : FunctionField X →ₐ[k] k⸨X⸩) (π : FunctionField X),
      (∀ a, e (ofChart C a) = (φ a : k⟦X⟧)) ∧
        (∀ f, f ∈ (FunctionField.place (ratPoint (movedPoint (A := .of k k) F.point z))).ring ↔
          ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f) ∧
        e π = HahnSeries.single 1 1 ∧
        ord (FunctionField.place (ratPoint (movedPoint (A := .of k k) F.point z))) π = 1 := by
  have hD := F.isDiscIn (A := .of k k) z
  have hq : algHomEquivSpec φ ≫ C.ι₁ = seriesPoint F.isAffineOpen F.isCoordinate hD := by
    rw [h, F.seriesFrame_proj]
    exact discOverMap_seriesPoint F.isAffineOpen F.isCoordinate _ hD
      (PointSection.discMap (CommAlgCat.ofHom z : P.algebra ⟶ .of k k) rfl)
  obtain ⟨e, Q, π, he, hQ, heπ, hπ, hx⟩ := exists_discPlace hφ hq
    (le_preimage_seriesPoint F.isAffineOpen F.isCoordinate hD hD.le_preimage)
    (curveValue_seriesPoint F.isAffineOpen F.isCoordinate hD _)
  obtain rfl := hx (ratPoint (movedPoint (A := .of k k) F.point z)) fun U hU =>
    le_preimage_seriesPoint F.isAffineOpen F.isCoordinate hD fun q hq y _ => by
      obtain rfl := Finset.mem_singleton.1 hq
      exact Subsingleton.elim (α := PrimeSpectrum k) _ y ▸ hU
  exact ⟨e, π, he, hQ, heπ, hπ⟩

theorem seriesOff_band {A : CommAlgCat.{u} k} (φ : P.algebra →ₐ[k] A) :
    seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫ F.band φ =
      puncturedDiscInclusion k A ≫ discOverMap (CommAlgCat.ofHom φ) ≫ F.seriesFrame := by
  have h₁ := seriesOff_comp F.isAffineOpen F.isCoordinate (F.isDiscIn φ)
  have h₂ := seriesOn_naturality F.isAffineOpen F.isCoordinate (D := pointDisc F.point)
    (isDiscIn_pointDisc fun _ _ => F.le_preimage trivial) (F.isDiscIn φ)
    (PointSection.discMap (CommAlgCat.ofHom φ) rfl)
  rw [band, reassoc_of% h₁, reassoc_of% h₂]
  rfl

variable [Algebra.FinitePresentation k H] {I : Type u} [Fintype I]
  {y : I → (testScheme P.algebra ⟶ X)} {A S : CommAlgCat.{u} k} {M : Modification A y P.torsor}
  {g : LoopGroup k H A}

/-- A modification with the class of a loop has a frame on the disc that comes from the given one by
the loop. -/
theorem HasClass.exists_isMovedBy (hM : F.HasClass M (loopTorsorClass k H A g)) (i : A ⟶ S) :
    ∃ τ : discOver k S ⟶ M.source.tot, M.IsMovedBy
      (puncturedDiscInclusion k S ≫ discOverMap (CommAlgCat.ofHom M.map ≫ i) ≫ F.seriesFrame)
      (puncturedDiscInclusion k S ≫ τ) (loopSection k H S ((loopGroupPresheaf k H).map i g)) := by
  obtain ⟨τ, t, ht, hτ⟩ := hasClass_loopTorsorClass_iff_isMoved.1 hM
  let q := seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn M.map)
  have e₁ : puncturedDiscOverMap i ≫ q ≫ F.band M.map =
      puncturedDiscInclusion k S ≫ discOverMap (CommAlgCat.ofHom M.map ≫ i) ≫ F.seriesFrame := by
    have h := puncturedDiscOverMap_comp i
    rw [seriesOff_band, reassoc_of% h, discOverMap_comp]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  have e₂ : puncturedDiscOverMap i ≫ q ≫
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫ τ.hom =
        puncturedDiscInclusion k S ≫ discOverMap i ≫
          seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) ≫ τ.hom := by
    have h₁ := seriesOff_comp F.isAffineOpen F.isCoordinate (F.isDiscIn M.map)
    have h₂ := puncturedDiscOverMap_comp i
    rw [reassoc_of% h₁, reassoc_of% h₂]
  have e₃ : puncturedDiscOverMap i ≫ q ≫
      discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) g =
        loopSection k H S ((loopGroupPresheaf k H).map i g) := by
    rw [discLoop, IsIso.hom_inv_id_assoc, puncturedDiscOverMap_loopSection]
  refine ⟨discOverMap i ≫ seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) ≫ τ.hom, ?_⟩
  rw [← e₁, ← e₂, ← e₃]
  have h : M.IsMovedBy (F.band M.map)
    (functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫ τ.hom)
    (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) g) := ⟨t, ht, hτ⟩
  exact (h.comp q).comp (puncturedDiscOverMap i)

/-- **Sections on a chart before and after a modification** differ at a framed point by the loop of
the modification, times arcs. The first arc is that between the section and the frame. -/
theorem HasClass.exists_expansion_eq (hA : Function.Bijective (algebraMap k A))
    (hM : F.HasClass M (loopTorsorClass k H A g)) (i : A →ₐ[k] k) {C : TwoChartCover X.hom}
    {φ : C.toTwoChartCurve.A₁ →ₐ[k] k⟦X⟧} (hφ : Function.Injective φ)
    (hφF : algHomEquivSpec φ ≫ C.ι₁ = algHomEquivSpec (PowerSeries.mapAlgHom (i.comp M.map)) ≫
      F.seriesFrame ≫ P.torsor.proj ≫ fst _ _)
    {s : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ P.torsor.tot}
    {s' : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ M.source.tot}
    (hs : s ≫ P.torsor.proj = s' ≫ M.source.proj ≫ X ◁ algHomEquivSpec M.map)
    (hs' : s' ≫ M.source.proj ≫ fst _ _ = C.ι₁)
    {m : (Spec (.of (FunctionField X))).asOver (Spec (.of k)) ⟶ hopfGroup k H}
    (hm : M.IsMovedBy (algHomEquivSpec (fromOverlap C) ≫ algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s)
      (algHomEquivSpec (fromOverlap C) ≫ algHomEquivSpec C.toTwoChartCurve.i₁ ≫ s') m) :
    ∃ (e : FunctionField X →ₐ[k] k⸨X⸩) (π : FunctionField X)
      (b b' : (Spec (.of k⟦X⟧)).asOver (Spec (.of k)) ⟶ hopfGroup k H),
      (∀ a, e (ofChart C a) = (φ a : k⟦X⟧)) ∧
        (∀ f, f ∈ (FunctionField.place (ratPoint (movedPoint (A := .of k k) F.point
          (i.comp M.map)))).ring ↔ ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f) ∧
        e π = HahnSeries.single 1 1 ∧
        ord (FunctionField.place (ratPoint (movedPoint (A := .of k k) F.point
          (i.comp M.map)))) π = 1 ∧
        algHomEquivSpec (PowerSeries.mapAlgHom (i.comp M.map)) ≫ F.seriesFrame =
          lift (algHomEquivSpec φ ≫ s) b ≫ P.torsor.act ∧
        algHomEquivSpec e ≫ m = (algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k k) ≫ b) *
          algHomEquivSpec ((LaurentSeries.mapCoeffAlgHom i).comp g.val.ofConv) *
            (algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k k) ≫ b') := by
  obtain ⟨e, π, he, hP, heπ, hπ⟩ := F.exists_expansion (i.comp M.map) hφ hφF
  obtain ⟨τ, hτ⟩ := hM.exists_isMovedBy (CommAlgCat.ofHom i : A ⟶ .of k k)
  let σ : (Spec (.of k⟦X⟧)).asOver (Spec (.of k)) ⟶ P.torsor.tot :=
    algHomEquivSpec (PowerSeries.mapAlgHom (i.comp M.map)) ≫ F.seriesFrame
  let l : (Spec (.of k⸨X⸩)).asOver (Spec (.of k)) ⟶ hopfGroup k H :=
    algHomEquivSpec ((LaurentSeries.mapCoeffAlgHom i).comp g.val.ofConv)
  have hτ' : M.IsMovedBy (algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k k) ≫ σ)
      (algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k k) ≫ τ) l := hτ
  obtain ⟨b, b', hb, hb'⟩ := IsMovedBy.exists_eq_mul hA
    (i := LaurentSeries.ofPowerSeriesAlgHom k k) HahnSeries.ofPowerSeries_injective hτ' hs
    (φ := algHomEquivSpec φ) (((congrArg (algHomEquivSpec φ ≫ ·) hs').trans hφF).trans
      (Category.assoc _ _ _).symm)
  have h : algHomEquivSpec e ≫ algHomEquivSpec (fromOverlap C) ≫
      algHomEquivSpec C.toTwoChartCurve.i₁ =
        algHomEquivSpec (LaurentSeries.ofPowerSeriesAlgHom k k) ≫ algHomEquivSpec φ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg algHomEquivSpec (AlgHom.ext he)
  refine ⟨e, π, b, b', he, hP, heπ, hπ, hb, hb' _ ?_⟩
  rw [← reassoc_of% h, ← reassoc_of% h]
  exact hm.comp (algHomEquivSpec e)

end FramedPoint

end SatakeTheory.MainEquivalence

end
