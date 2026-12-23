import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CarriedColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Colimits of colours of a module

The colours that act on a module with labels have small colimits, and these are preserved by their
transports along changes of the labels, which are pullbacks of sheaves along diagonals.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.isCocomplete_newColours`
* `SatakeTheory.exists_transport_newColours`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsSpectral (isCoCartesianFibration_representationFamily)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

variable {X W} in
/-- **Transports of one Hecke colour preserve small colimits.** -/
theorem preservesSmallColimits_of_carries_colour {m n : ℕ} {P Q : FactorisationOperad.{u + 1}}
    (hP : P = oneColour.{u} m true) (hQ : Q = oneColour.{u} n true) {f : P ⟶ Q}
    (hf : ∀ i, f.index i ≠ none) {K : SSet.{u + 1}}
    {a : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm P) : SSet.{u + 1})}
    {b : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Q) : SSet.{u + 1})}
    (h : Carries (representationFamily.proj X W) f a b) (ha : SSet.PreservesSmallColimits.{u} a) :
    SSet.PreservesSmallColimits.{u} b := by
  subst hP hQ
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf (0 : Fin 1))
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let φ (j : Labels.{u} m) : Labels.{u} n :=
    oneLabels n true (f.label (0 : Fin 1) (0 : Fin 1) hj ((oneLabels m true).symm j))
  refine h.preservesSmallColimits (isCoCartesianFibration_representationFamily X W)
    (isEquivalence_fromSpreadSheaves X W m) (isEquivalence_fromSpreadSheaves X W n)
    (Prestack.preservesSmallColimits_underlyingPullback_field (spreadDiagonal X W φ)) ?_ ha
  have h := carries_spreadDiagonal (X := X) (W := W) (f := f) hj (φ := φ)
    (fun j => congrArg (fun i => oneLabels n true (f.label (0 : Fin 1) (0 : Fin 1) hj i))
      ((oneLabels m true).symm_apply_apply j).symm) (V := 𝟙 _) (areNaturallyEquivalent_refl _)
  rwa [Category.id_comp, Category.id_comp] at h

variable (s : ℕ)

/-- Over a module with labels the colours have small colimits. -/
theorem isCocomplete_newColours
    (d : (fibre (nerveMap LabelledOperator.proj)
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} s)) : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCocomplete.{u} (fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours)) ((fibre _ _).ι.app _ d) : SSet.{u + 1}) := by
  obtain ⟨t, ht⟩ := d
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨O, m, l⟩ := T
  obtain rfl : O = PlainOperator.moduleObject s :=
    nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans (app_fibre_vertex ⟨_, ht⟩))
  obtain ⟨E, hE, -⟩ := exists_newColours_of_spreadSheaves X W l
  have := hE.2.1
  exact FurtherTheory.hasSmallColimits_of_isEquivalence hE (Prestack.isCocomplete_qcoh _)

/-- **Transports of colours along changes of the labels preserve small colimits.** -/
theorem exists_transport_newColours
    {a b : (fibre (nerveMap LabelledOperator.proj)
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} s)) : SSet.{u + 1}) _⦋0⦌}
    (f : Edge a b) :
    ∃ F, IsAssociatedFunctor (pullback.snd (representationFamily.proj X W)
      (nerveMap LabelledOperator.colours)) (f.map (fibre _ _).ι) F ∧
        SSet.PreservesSmallColimits.{u} F := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨T, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨O, m, l⟩ := S
  obtain ⟨O', m', l'⟩ := T
  obtain rfl : O = PlainOperator.moduleObject s :=
    nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans (app_fibre_vertex ⟨_, hx⟩))
  obtain rfl : O' = PlainOperator.moduleObject s :=
    nerveEquiv.symm.injective ((ComposableArrows.ext₀ rfl).trans (app_fibre_vertex ⟨_, hy⟩))
  have hr := isCoCartesianFibration_representationFamily X W
  have sq := IsPullback.of_hasPullback (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours.{u + 1})
  have := hr.1
  have := (IsCoCartesianFibration.of_isPullback sq hr).1
  obtain ⟨φ, hφ⟩ := nerve.edgeMk_surjective (f.map (fibre (nerveMap LabelledOperator.proj)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} s))).ι)
  obtain ⟨F, hF⟩ := (IsCoCartesianFibration.of_isPullback sq hr).exists_isAssociatedFunctor
    (nerve.edgeMk φ)
  refine ⟨F, hφ ▸ hF, ?_⟩
  have hs (X' : LabelledOperator.{u + 1}) := exists_fibre_iso_of_isPullback sq
    (ComposableArrows.ext₀ rfl : (nerveMap LabelledOperator.colours).app (op ⦋0⦌)
      (nerveEquiv.symm X') = nerveEquiv.symm (LabelledOperator.colours.obj X'))
  obtain ⟨θ, hθ⟩ := hs ⟨PlainOperator.moduleObject s, m, l⟩
  obtain ⟨η, hη⟩ := hs ⟨PlainOperator.moduleObject s, m', l'⟩
  have h := (carries_comp hF (𝟙 _)).comp_nerveMap sq.w
    (fun _ => hr.isCoCartesianEdge_app_of_isPullback sq) hθ hη
  rw [Category.id_comp, Category.id_comp] at h
  have := quasicategory_fibre (pullback.snd (representationFamily.proj X W)
    (nerveMap LabelledOperator.colours)) (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)
  have (Y : LabelledOperator.{u + 1}) := quasicategory_fibre (representationFamily.proj X W)
    (nerveEquiv.symm (LabelledOperator.colours.obj Y))
  refine preservesSmallColimits_of_comp_iso η (preservesSmallColimits_of_carries_colour
    (LabelledOperator.colours_moduleObject l) (LabelledOperator.colours_moduleObject l')
    (fun i => ?_) h (isEquivalence_of_isIso θ.hom).preservesSmallColimits)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact Option.some_ne_none _

end SatakeTheory

end
