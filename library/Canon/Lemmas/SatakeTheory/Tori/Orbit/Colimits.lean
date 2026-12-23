import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreValues

/-!
# Colimits tested on values

A map of quasicategories preserves the small colimits that its composites with a jointly
conservative family of functors preserve, if these functors preserve them too.  For maps of
families into the sections along a fibred category it is enough to test the values at the objects
above the given one.

## Main results

* `SatakeTheory.preservesSmallColimits_of_jointlyConservative`
* `SatakeTheory.preservesSmallColimits_comp_right`: composites of right adjoints.
* `SatakeTheory.preservesSmallColimits_fibreMap_of_values`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

/-- **Colimits are tested by a jointly conservative family** of functors that preserve them. -/
theorem preservesSmallColimits_of_jointlyConservative {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {ι : Type v} {Z : ι → SSet.{u}} [∀ i, Quasicategory (Z i)] {f : C ⟶ D}
    (W : ∀ i, D ⟶ Z i) (hW : ∀ {x y : D _⦋0⦌} (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (W i))) → IsInvertibleEdge e)
    (hD : SSet.IsCocomplete.{w} D) (hWc : ∀ i, SSet.PreservesSmallColimits.{w} (W i))
    (hfW : ∀ i, SSet.PreservesSmallColimits.{w} (f ≫ W i)) : SSet.PreservesSmallColimits.{w} f :=
  (preservesSmallColimits_iff f).2 fun K hK =>
    TwoCells.preservesColimitsOfShape_of_jointlyConservative (C := ⟨C, ‹_›⟩) (D := ⟨D, ‹_›⟩)
      (E := fun i => ⟨Z i, inferInstance⟩) (f := ⟨f⟩) (fun i => ⟨W i⟩) (fun _ _ e => hW e)
      (hasColimitsOfShape_of_isCocomplete hD hK)
      (fun i => (preservesSmallColimits_iff _).1 (hWc i) K hK)
      fun i => (preservesSmallColimits_iff _).1 (hfW i) K hK

/-- **A composite of right adjoints preserves small colimits** if the composite of the left adjoints
is, up to an equivalence of the target, a functor whose right adjoint does. -/
theorem preservesSmallColimits_comp_right {A B C Z : SSet.QCat.{u}} {b : A ⟶ B} {g : B ⟶ A}
    (adj : InfinityCat.Adjunction b g) {P : B ⟶ C} {ρ : C ⟶ B} (adj' : InfinityCat.Adjunction P ρ)
    {k : A ⟶ Z} {κ : Z ⟶ A} (adjk : InfinityCat.Adjunction k κ) {M : C ⟶ Z}
    (hM : IsEquivalence M.hom) (h : AreNaturallyEquivalent ((b.hom ≫ P.hom) ≫ M.hom) k.hom)
    (hκ : SSet.PreservesSmallColimits.{w} κ.hom) :
    SSet.PreservesSmallColimits.{w} (ρ.hom ≫ g.hom) := by
  have := A.property
  have := C.property
  have := Z.property
  obtain ⟨a⟩ := adj.nonempty_comp adj'
  obtain ⟨G, ⟨c⟩, e⟩ := exists_rightAdjoint_square (b ≫ P) adjk (ΦC := 𝟙 A)
    (isEquivalence_of_isIso (𝟙 A.obj)) hM h
  have e' : AreNaturallyEquivalent (ρ.hom ≫ g.hom) (M.hom ≫ κ.hom) :=
    (a.areNaturallyEquivalent_right c (areNaturallyEquivalent_refl _)).trans e
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e').2
    (PresentableObj.preservesSmallColimits_comp hM.preservesSmallColimits hκ)

open SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {A B R : SSet.{u}}
  {t : A ⟶ nerve O} {p : B ⟶ nerve O} {r : R ⟶ nerve D} {Φ : A ⟶ B}
  {a : A ⟶ sectionFamily (nerveMap π) r} {b : B ⟶ sectionFamily (nerveMap π) r}

/-- **Colimits tested on values**: let two families have maps into the sections along a fibred
category, conservative on a fibre of the second one, and let functors be jointly conservative on
the values.  A map of the families over these sections preserves small colimits in the fibre if the
functors do so on the values of both families. -/
theorem preservesSmallColimits_fibreMap_of_values [π.IsFibered] (hr : IsCoCartesianFibration r)
    [InnerFibration p] [InnerFibration t] (hΦ : Φ ≫ p = t) (hb : b ≫ proj _ r = p)
    (ha : a ≫ proj _ r = t) (e : AreNaturallyEquivalentOver (proj _ r) (Φ ≫ b) a)
    {s : (nerve O) _⦋0⦌} (hB : SSet.IsCocomplete.{w} (fibre p s : SSet.{u}))
    (hbs : ∀ {x y : (fibre p s : SSet.{u}) _⦋0⦌} (f : Edge x y),
      IsInvertibleEdge (f.map (fibreMap b hb s)) → IsInvertibleEdge f)
    {ι : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌ → Type v} {Z : ∀ d, ι d → SSet.{u}}
    [∀ d i, Quasicategory (Z d i)]
    (W : ∀ d i, (fibre r ((fibre (nerveMap π) s).ι.app _ d) : SSet.{u}) ⟶ Z d i)
    (hW : ∀ d {x y : (fibre r ((fibre (nerveMap π) s).ι.app _ d) : SSet.{u}) _⦋0⦌}
      (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (W d i))) → IsInvertibleEdge f)
    (hbW : ∀ d i, SSet.PreservesSmallColimits.{w} (fibreMap b hb s ≫ fibreValue d ≫ W d i))
    (haW : ∀ d i, SSet.PreservesSmallColimits.{w} (fibreMap a ha s ≫ fibreValue d ≫ W d i)) :
    SSet.PreservesSmallColimits.{w} (fibreMap Φ hΦ s) := by
  have := e.innerFibration
  have := quasicategory_fibre p s
  have := quasicategory_fibre t s
  have := quasicategory_fibre (proj (nerveMap π) r) s
  refine preservesSmallColimits_of_jointlyConservative
    (W := fun i : Σ d : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌, ι d =>
      fibreMap b hb s ≫ fibreValue i.1 ≫ W i.1 i.2) (fun f hf => hbs f ?_) hB
    (fun i => hbW i.1 i.2) fun i => ?_
  · exact isInvertibleEdge_of_fibreValue hr _ fun d => hW d _ fun i => hf ⟨d, i⟩
  · have h := AreNaturallyEquivalentOver.fibreMap (hF := by rw [Category.assoc, hb, hΦ])
      (hG := ha) e s
    exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (h.comp_right (fibreValue i.1 ≫ W i.1 i.2))).2 (haW i.1 i.2)

end SatakeTheory
