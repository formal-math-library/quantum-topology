import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.PartReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ValueSquares

/-!
# Universal readings of families on a part

A functor carries objects with their images to such objects. An arrow of a family that has a
universal reading at the latter has a universal reading at a part of the former if the part is an
embedded part of the 2-fibre product off which the tensor product of the source vanishes.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalOver_of_strictSquare`: universal arrows out of tuples of
  values over strict squares.
* `SatakeTheory.MainEquivalence.readsUniversallyOn_ofFamily`: universal readings of families.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry LanglandsSpectral
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst)
open InfinityCat.Operators (IsUniversalArrow)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.HeckeKernel (pairLift)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Positions

/-- An arrow selects the positions that the map under it keeps. -/
theorem selection_ne_none {E : Type*} [Category* E] {P : E ⥤ FinPtd.{u}} {a : E}
    {x : Operators.Colour P} {f : a ⟶ x.1} {c d : FinPtd.{u}} {φ : c ⟶ d} (h : P.IsHomLift φ f)
    (hφ : ∀ i, φ i ≠ none) (i) : Operators.selection f i ≠ none := by
  have key : ∀ {m n n' : FinPtd.{u}} (g : m ⟶ n) (e : n = n') (i), g i ≠ none →
      (g ≫ eqToHom e) i ≠ none := by
    rintro m n _ g rfl i hi
    rwa [eqToHom_refl, Category.comp_id]
  subst_hom_lift P φ f
  exact key _ _ i (hφ i)

namespace RootTuple

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} (ρ : Operation π)

/-- The output of an operation is one position. -/
theorem part_output : (part ρ).obj (output ρ) = FinPtd.of 1 := by
  classical
  exact congrArg FinPtd.of (Finset.card_eq_one.2 ⟨ρ.root, by ext; simp⟩)

/-- All inputs go to the output. -/
theorem part_operation_ne_none (i) : (part ρ).map (operation ρ) i ≠ none := by
  have h : InfinityCat.positionMap π ρ.hom ((inputs ρ).tuple.position i) = some ρ.root :=
    PartTuple.position_mem_ofSet i
  exact fun e => (PartTuple.select_ofSet (F := π) (s := {ρ.root}) (i := ρ.root)).1
    (Option.bind_eq_none_iff.1 e ρ.root h) rfl

end RootTuple

end Positions

open LanglandsStatement _root_.MainEquivalence

/-- **Universal arrows out of tuples of values restrict along strict squares** that are an embedded
part of the 2-fibre product off which the tensor product of the tuple vanishes. -/
theorem isUniversalOver_of_strictSquare {k : Type u} [Field k] [CharZero k]
    {W V Q Z : ClassicalPrestack k}
    {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {a : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {q : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory} {h : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {x : ((SSet.truncation 2).obj (valueTensor W.deRham).total).HomotopyCategory}
    {y : ((SSet.truncation 2).obj (valueTensor V.deRham).total).HomotopyCategory}
    {t : x ⟶ (mapHo (pullValues (deRhamMap b))).obj y} {c d : FinPtd.{u + 1}} {φ : c ⟶ d}
    {x' : ((SSet.truncation 2).obj (valueTensor Z.deRham).total).HomotopyCategory}
    {y' : ((SSet.truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
    {t' : x' ⟶ (mapHo (pullValues (deRhamMap q))).obj y'} (w : a.comp b = q.comp h)
    (hE : IsEmbeddedPart (pairLift a q (eqToHom w))) (hP : IsSeenAtFields (fiberProduct b h))
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap b)) (hd : d = FinPtd.of 1)
    (hφ : (valuePositions W.deRham).IsHomLift φ t)
    (ht : LanglandsSpectral.IsUniversalOver (valuePositions W.deRham) (valuePositions V.deRham)
      (mapHo (pullValues (deRhamMap b))) φ (𝟙 _) t)
    (hx : ∀ {M : sheafColours W.deRham} (m : x ⟶ ((valueColours W.deRham).obj M).1),
      IsUniversalArrow (valuePositions W.deRham) m → (valuePositions W.deRham).IsHomLift φ m →
        ∀ z ∈ pointsOff (pairLift a q (eqToHom w)), IsField ((fiberProduct b h).p.obj z) →
          VanishesAt (toSkeleton M) z.fst)
    (hx' : x' = (mapHo (pullValues (deRhamMap a))).obj x)
    (hy' : y' = (mapHo (pullValues (deRhamMap h))).obj y)
    (ht' : t' ≍ (mapHo (pullValues (deRhamMap a))).map t) :
    LanglandsSpectral.IsUniversalOver (valuePositions Z.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap q))) φ (𝟙 _) t' := by
  subst hd
  exact isUniversalOver_of_bijective_pairLift w hb hφ ht (fun {M} m hm hm' _ =>
    hE.bijective_colourPullback_map hP (fun z hz hf =>
      SatakeTheory.Tori.toSkeleton_colourPullback (deRhamMap (fiberProductFst b h)) M ▸
        (vanishesAt_pullbackClass_iff (fiberProductFst b h)).2 (hx m hm hm' z hz hf)) _) hx' hy' ht'

open SSet Limits LanglandsTheory.Sections MonoidalCategory Simplicial

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ : Operation π} {S T : ClassicalPrestack k}
  {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
  {t : T.toBasedCategory ⥤ᵇ
    (imagedPrestack q hlift hfac (Operation.identity ρ.tgt ρ.root)).toBasedCategory}
  {r : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
  (w : j.comp (imagedAlong (toOutput ρ.hom ρ.root)) = r.comp t)
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift' : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (CartesianMonoidalCategory.lift ω a)
    (CartesianMonoidalCategory.lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {F : Q ⥤ C} (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- **Universal readings of families on a part**: the reading of an arrow at objects that a functor
carries to `C` is universal on a part when that at `C` is universal and the tensor product of the
source vanishes off the part. -/
theorem readsUniversallyOn_ofFamily
    (w' : (j.comp (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac')
        hF ρ)).comp (imagedAlong (toOutput ρ.hom ρ.root)) =
      r.comp (t.comp (imagedMap hF (Operation.identity ρ.tgt ρ.root))))
    {x z : ((truncation 2).obj A).HomotopyCategory} {φ : x ⟶ z}
    (hu : (ImagedReadings.ofFamily (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl hα m
      hm).ReadsUniversally ρ φ)
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap (imagedAlong (p := p) (hlift := hlift')
      (hfac := hfac') (toOutput ρ.hom ρ.root))))
    (hE : IsEmbeddedPart (pairLift (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF ρ)) r
      (eqToHom w')))
    (hP : IsSeenAtFields (fiberProduct (imagedAlong (p := p) (hlift := hlift')
      (hfac := hfac') (toOutput ρ.hom ρ.root)) (t.comp (imagedMap hF _))))
    (hM : ∀ hx {M : sheafColours (imagedPrestack p hlift' hfac' ρ).deRham}
      (m' : ((ImagedReadings.ofFamily (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl hα m
        hm).read ρ).obj ⟨RootTuple.inputs ρ, x, hx⟩ ⟶ ((valueColours _).obj M).1),
      IsUniversalArrow (valuePositions _) m' → (∀ i, Operators.selection m' i ≠ none) →
        ∀ y ∈ pointsOff (pairLift (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF ρ)) r
          (eqToHom w')), IsField ((fiberProduct _ _).p.obj y) → VanishesAt (toSkeleton M) y.fst) :
    (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).ReadsUniversallyOn
      w φ := by
  intro hx hz h
  let R₀ : ImagedReadings hlift' hfac' (indexFunctor α) := .ofFamily (F := 𝟭 C) hc rfl hα m hm
  let R : ImagedReadings hlift hfac (indexFunctor α) := .ofFamily hc hF hα m hm
  let f : (⟨RootTuple.inputs ρ, x, hx⟩ : BaseChange (RootTuple.operator ρ) (indexFunctor α)) ⟶
    ⟨RootTuple.output ρ, z, hz⟩ := ⟨RootTuple.operation ρ, φ, h⟩
  have e (σ : Operation π) :
      R₀.read σ ⋙ mapHo (pullValues (deRhamMap (imagedMap hF σ))) = R.read σ :=
    homotopyReading_imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac')
      hc hF σ hα m hm
  have hR {σ : Operation π} {Y : ClassicalPrestack k}
      (y : Y.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac σ).toBasedCategory) :
      R.read σ ⋙ restrictImaged y = R₀.read σ ⋙ mapHo (pullValues (deRhamMap
        (y.comp (imagedMap (hlift' := hlift') (hfac' := hfac') hF σ)))) := by
    have h : mapHo (pullValues (deRhamMap (imagedMap (hlift' := hlift') (hfac' := hfac') hF σ))) ⋙
        restrictImaged y = mapHo (pullValues (deRhamMap (y.comp (imagedMap hF σ)))) :=
      pullValues_comp (deRhamMap_comp' y _).symm
    rw [← e, Functor.assoc, h]
  have hφ : (valuePositions _).IsHomLift ((RootTuple.part ρ).map (RootTuple.operation ρ))
      ((R₀.read ρ).map f ≫ eqToHom (R₀.read_output ρ hz)) :=
    (IsHomLift.eqToHom_comp_lift_iff _ _ _ _).2 (isHomLift_of_comp_eq (R₀.read_index ρ) f)
  have hu' : LanglandsSpectral.IsUniversalOver (valuePositions _) (valuePositions _)
      (mapHo (pullValues (deRhamMap (imagedAlong (toOutput ρ.hom ρ.root)))))
      ((RootTuple.part ρ).map (RootTuple.operation ρ)) (𝟙 _)
      ((R₀.read ρ).map f ≫ eqToHom (R₀.read_output ρ hz)) := hu hx hz h
  have hx' := Functor.congr_obj (hR j) ⟨RootTuple.inputs ρ, x, hx⟩
  have hy' := Functor.congr_obj (hR t) ⟨RootTuple.output _, z, hz⟩
  have ht' : (restrictImaged j).map ((R.read ρ).map f) ≫ eqToHom (R.restrict_read_output w hz) ≍
      (mapHo (pullValues (deRhamMap (j.comp (imagedMap (hlift' := hlift') (hfac' := hfac')
        hF ρ))))).map ((R₀.read ρ).map f ≫ eqToHom (R₀.read_output ρ hz)) := by
    refine (CategoryTheory.comp_eqToHom_heq _ _).trans ((Functor.hcongr_hom (hR j) f).trans ?_)
    rw [Functor.map_comp, eqToHom_map]
    exact (CategoryTheory.comp_eqToHom_heq _ _).symm
  exact isUniversalOver_of_strictSquare w' hE hP hb (RootTuple.part_output ρ) hφ hu'
    (fun m' hm' h' => hM hx m' hm' (selection_ne_none h' (RootTuple.part_operation_ne_none ρ)))
    hx' hy' ht'

end SatakeTheory.MainEquivalence

end
