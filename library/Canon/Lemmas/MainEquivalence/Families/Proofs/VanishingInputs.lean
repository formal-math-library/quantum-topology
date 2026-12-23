import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentityReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.Families.Proofs.KeptSelections
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SelectedValues
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues

/-!
# Tensor products of inputs that vanish at a point

An object of a family is read at an operation as a tuple of crystals, one for each input that goes
to the output.  The tensor product of the tuple vanishes at a point if the crystal of one of the
inputs vanishes at the image of the point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.RootTuple.selectInput`: the map from the inputs to one of them.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrow_read`: selections of single crystals.
* `SatakeTheory.MainEquivalence.vanishesAt_of_read_input`: the tensor product.
-/

universe u

open CategoryTheory DerivedGeometry InfinityCat InfinityCat.Operators LanglandsSpectral Limits
  MonoidalCategory SSet Simplicial SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory (toPoints)
open LanglandsTheory.Hecke (fibreSpaceIso)
open SSet.Truncated (HomotopyCategory)
open _root_.MainEquivalence (VanishesAt imagedArrows vanishesAt_of_selection
  vanishesAt_pullbackClass_iff)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **The inputs of an operation map to one of them.** -/
def RootTuple.selectInput {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {ρ : Operation π} {r : Fin (π.obj ρ.src).card}
    (hr : InfinityCat.positionMap π ρ.hom r = some ρ.root) :
    inputs ρ ⟶ (along (toInputAt hr)).obj (output (Operation.identity ρ.src r)) where
  map := PartTuple.homMk (𝟙 ρ.src) fun i hi => Option.bind_eq_none_iff.2 fun j hj =>
    PartTuple.select_ofSet.2 fun h => PartTuple.select_ofSet.1 hi (by
      obtain rfl : i = j := Option.some_inj.1 ((congrFun (positionMap_id π ρ.src) i).symm.trans hj)
      obtain rfl : i = r := h
      exact hr)
  pre_map := rfl
  map_post := (Category.id_comp _).trans (Category.id_comp _)

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g} {ρ σ : Operation π}

/-- **Selections of single crystals**: the readings at a selection of one position map universally
to the inverse image of the crystal there. -/
theorem exists_isUniversalArrow_read {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O}
    {R : ImagedReadings hlift hfac P} (hR : R.KeepsSelections) {u : ρ ⟶ σ} {Y : RootTuple ρ}
    {Y' : RootTuple σ} (f : Y ⟶ (RootTuple.along u).obj Y') {x : 𝒴}
    {hx : P.obj x = Y.tuple.whole} {hx' : P.obj x = Y'.tuple.whole}
    (h : P.IsHomLift ((RootTuple.operator ρ).map f) (𝟙 x))
    {N : sheafColours (imagedPrestack p hlift hfac σ).deRham}
    (i : (R.read σ).obj ⟨Y', x, hx'⟩ ≅ ((valueColours _).obj N).1) :
    ∃ n : (R.read ρ).obj ⟨Y, x, hx⟩ ⟶
        ((valueColours _).obj ((colourPullback (deRhamMap (imagedAlong u))).obj N)).1,
      IsUniversalArrow (valuePositions _) n := by
  have h₁ := isUniversalArrow_of_isStronglyCocartesian (hR f hx hx' h)
  have h₂ : (R.read ρ).obj ⟨(RootTuple.along u).obj Y', x, hx'⟩ =
      (pullImaged (hfac := hfac) u).obj ((R.read σ).obj ⟨Y', x, hx'⟩) :=
    Functor.congr_obj (R.moveBase_read u) ⟨Y', x, hx'⟩
  have h₃ : (pullImaged (hfac := hfac) u).obj ((valueColours _).obj N).1 =
      ((valueColours _).obj ((colourPullback (deRhamMap (imagedAlong u))).obj N)).1 :=
    (Functor.congr_obj (sheafValues_pull _) N).symm
  exact ⟨_, h₁.comp (isUniversalArrow_of_isIso
    (eqToHom h₂ ≫ (pullImaged (hfac := hfac) u).map i.hom ≫ eqToHom h₃))⟩

/-- Crystals at images of objects with chosen images. -/
theorem vanishesAt_imagedAlong (o : ρ ⟶ σ)
    {N : (Prestack.QCoh (operationFibre p hlift hfac σ).deRham : SSet.{u + 1}) _⦋0⦌}
    {y : (imagedPrestack p hlift hfac ρ).obj} (hy : VanishesAt (Prestack.sheafClass N)
      ((operationTransport p hlift hfac o).obj ((forgetImages p hlift hfac ρ).obj y))) :
    VanishesAt (toSkeleton ((colourPullback (deRhamMap (imagedAlong o))).obj
      ((colourPullback (deRhamMap (forgetImages p hlift hfac σ))).obj
        ((toSheafColours _).obj (hoObj N))))) y := by
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback]
  exact (vanishesAt_pullbackClass_iff _).2 ((vanishesAt_pullbackClass_iff _).2
    (hy.of_hom ((invTransformation (imagedArrows o).toTransport).toNatTrans.app y)))

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (CartesianMonoidalCategory.lift ω a)
    (CartesianMonoidalCategory.lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (CartesianMonoidalCategory.lift ω a))
  {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- **The tensor product of the inputs of an operation vanishes** where the value at one of them
does. -/
theorem vanishesAt_of_read_input {x : A _⦋0⦌}
    {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ ρ.src) ⟶
      moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k) (ComposableArrows.mk₀ ρ.src) s)
    (h : m.app _ x = ⟨ComposableArrows.mk₀ ρ.src, s, hs⟩) {r : Fin (π.obj ρ.src).card}
    (hr : InfinityCat.positionMap π ρ.hom r = some ρ.root)
    {N : (Prestack.QCoh (operationFibre p hlift hfac (Operation.identity ρ.src r)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hN : Prestack.sectionMap _ N =
      (fibreSpaceIso hlift hfac hc hW (Operation.identity ρ.src r)).hom ≫
        toPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ ρ.src) (tuplePart r) ≫ s)
    (hx : (indexFunctor α).obj (HomotopyCategory.mk x) = ρ.src)
    {M : sheafColours (imagedPrestack p hlift hfac ρ).deRham}
    {m' : ((ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl hα m hm).read
      ρ).obj ⟨RootTuple.inputs ρ, HomotopyCategory.mk x, hx⟩ ⟶ ((valueColours _).obj M).1}
    (hm' : IsUniversalArrow (valuePositions _) m') (h₀ : ∀ i, selection m' i ≠ none)
    {y : (imagedPrestack p hlift hfac ρ).obj} (hy : VanishesAt (Prestack.sheafClass N)
      ((operationTransport p hlift hfac (toInputAt hr)).obj
        ((forgetImages p hlift hfac ρ).obj y))) :
    VanishesAt (toSkeleton M) y := by
  obtain ⟨i, -⟩ := exists_iso_read_identity hc hW hα m hm hs h r hN hx
  obtain ⟨n, hn⟩ := exists_isUniversalArrow_read (ImagedReadings.keepsSelections_ofFamily
    (F := 𝟭 C) (hlift := hlift) (hfac := hfac) hc rfl hα m hm) (RootTuple.selectInput hr)
      (IsHomLift.id hx) i
  exact vanishesAt_of_selection hm' hn (fun i h => absurd h (h₀ i)) (vanishesAt_imagedAlong _ hy)

end SatakeTheory.MainEquivalence

end
