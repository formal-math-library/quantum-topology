import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingColour

/-!
# Colours with the labels of a module

Sheaves on the spread prestack over one power of the curve give a tuple of Hecke colours with the
same labels.  An operation to one colour that keeps the labels takes it to the tensor product of
those that it does not forget.  Over the labels of a module this gives the values of two colours,
one of which acts, is convolved with the other, or is forgotten.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_coloursWithLabels`: several colours with the same labels.
* `SatakeTheory.exists_twoColours`: two colours.
* `SatakeTheory.exists_twoColours_labelled`: two colours over the labels of a module.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}} {m : ℕ}

/-- The labels of a colour with one cluster. -/
theorem cluster_of_eq_whole {c : FactorisationColour} (h : c = .whole m true) (j j' : c.Label) :
    c.cluster j j' := by
  subst h
  trivial

/-- **Hecke colours with the same labels**: every operation to one colour that keeps the labels
takes them to the tensor product of those that it does not forget. -/
theorem exists_coloursWithLabels {Y Z : FactorisationOperad.{u + 1}}
    (hY : ∀ i, Y.colour i = FactorisationColour.whole m true) (hZ : wholeObj.{u} m = Z)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W) (nerveEquiv.symm Z)}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    (V : Fin Y.index.card → (K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) :
      SSet.{u + 1}))) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}),
      ∀ {f : Y ⟶ Z}, (∀ i b h j, (FactorisationOperad.Hom.label f i b h j).val = j.val) →
        ∀ {r : ℕ} {i₀ : Fin r → Fin Y.index.card}, StrictMono i₀ →
        (∀ i, (FactorisationOperad.Hom.index f i).isSome ↔ i ∈ Set.range i₀) → ∀ {N},
          IsTensorOfSheaves (fun j => V (i₀ j)) N →
            Carries (representationFamily.proj X W) f w (N ≫ E) := by
  subst hZ
  obtain rfl := (cancel_mono (fibre (representationFamily.proj X W)
    (nerveEquiv.symm (wholeObj.{u} m))).ι).1 hE
  have hs (i) : (Y.colour i).size + 1 = m + 1 := congrArg (fun c => c.size + 1) (hY i)
  obtain ⟨w, hw⟩ := exists_heckeColours (X := X) (W := W) (Y := Y)
    (fun i => cluster_of_eq_whole (hY i)) (fun i => congrArg (·.isHecke) (hY i))
    (fun i => (finCongr (hs i)).trans Equiv.ulift.symm) V
  refine ⟨w, fun {f} hf r i₀ hi₀ hi N hN => hw (φ := fun _ => id) (fun i h j => ?_) hi₀
    (fun i => ?_) ?_⟩
  · exact congrArg ULift.up (Fin.ext (hf i (0 : Fin 1) h j))
  · refine Iff.trans ⟨fun h => Option.isSome_iff_exists.2 ⟨_, h⟩, fun h => ?_⟩ (hi i)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
    exact hb.trans (congrArg some (Subsingleton.elim (α := Fin 1) b 0))
  · simp only [spreadDiagonal_id, Prestack.underlyingPullback_id, Category.comp_id]
    exact hN

/-- **Two Hecke colours with the same labels**: every operation to one colour that keeps the labels
takes them to one of them or to their tensor product. -/
theorem exists_twoColours
    {V V' N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves ![V, V'] N)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W)
        (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm
        (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) : SSet.{u + 1}),
      ∀ f : withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m ⟶
          withModule ⟨FinPtd.of 0, Fin.elim0⟩ m,
        (∀ (h : f.index (0 : Fin 2) = some (0 : Fin 1)) (j : Fin (m + 1)),
          f.label (0 : Fin 2) (0 : Fin 1) h j = j) →
        (∀ (h : f.index (1 : Fin 2) = some (0 : Fin 1)) (j : Fin (m + 1)),
          f.label (1 : Fin 2) (0 : Fin 1) h j = j) →
        (f.index (0 : Fin 2) = some (0 : Fin 1) → f.index (1 : Fin 2) = none →
          Carries (representationFamily.proj X W) f w (V ≫ E)) ∧
        (f.index (0 : Fin 2) = none → f.index (1 : Fin 2) = some (0 : Fin 1) →
          Carries (representationFamily.proj X W) f w (V' ≫ E)) ∧
        (f.index (0 : Fin 2) = some (0 : Fin 1) → f.index (1 : Fin 2) = some (0 : Fin 1) →
          Carries (representationFamily.proj X W) f w (N ≫ E)) := by
  obtain ⟨w, hw⟩ := exists_coloursWithLabels (X := X) (W := W) (K := K) (m := m)
    (Y := withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)
    (Z := withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) (fun (i : Fin 2) => by
      match i with
      | 0 => rfl
      | 1 => rfl) (LabelledOperator.colours_moduleObject.{u} (Fin.elim0 : Fin 0 → _)).symm hE
        ![V, V']
  refine ⟨w, fun f h₀ h₁ => ?_⟩
  have hf : ∀ i b h j, (FactorisationOperad.Hom.label f i b h j).val = j.val :=
    fun (i : Fin 2) (b : Fin 1) h j => by
      obtain rfl : b = 0 := Subsingleton.elim _ _
      match i with
      | 0 => exact congrArg Fin.val (h₀ h j)
      | 1 => exact congrArg Fin.val (h₁ h j)
  have hn {i : Fin 2} (e : FactorisationOperad.Hom.index f i = none) :
      ¬(FactorisationOperad.Hom.index f i).isSome := fun h => nomatch (congrArg _ e).symm.trans h
  refine ⟨fun e₀ e₁ => hw hf (i₀ := fun _ : Fin 1 => (0 : Fin 2)) (Subsingleton.strictMono _)
      (fun (i : Fin 2) => ?_) (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)),
    fun e₀ e₁ => hw hf (i₀ := fun _ : Fin 1 => (1 : Fin 2)) (Subsingleton.strictMono _)
      (fun (i : Fin 2) => ?_) (isTensorOfSheaves_one (areNaturallyEquivalent_refl _)),
    fun e₀ e₁ => hw hf (i₀ := id) strictMono_id (fun (i : Fin 2) => ?_) h⟩
  · match i with
    | 0 => exact iff_of_true (congrArg Option.isSome e₀) ⟨0, rfl⟩
    | 1 => exact iff_of_false (hn e₁) fun ⟨_, h⟩ => nomatch h
  · match i with
    | 0 => exact iff_of_false (hn e₀) fun ⟨_, h⟩ => nomatch h
    | 1 => exact iff_of_true (congrArg Option.isSome e₁) ⟨0, rfl⟩
  · refine iff_of_true ?_ ⟨i, rfl⟩
    match i with
    | 0 => exact congrArg Option.isSome e₀
    | 1 => exact congrArg Option.isSome e₁

open LabelledOperator in
/-- **Two Hecke colours over the labels of a module**: the first or the second one is forgotten, or
the second one is convolved with the first. -/
theorem exists_twoColours_labelled
    {V V' N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves ![V, V'] N)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W)
        (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hE : E ≫ (fibre _ _).ι = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm
        (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) : SSet.{u + 1}),
      Carries (representationFamily.proj X W) ((relabel ⋙ PlainOperator.colours).map
        (actOn (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) w (V' ≫ E) ∧
      Carries (representationFamily.proj X W) ((relabel ⋙ PlainOperator.colours).map
        (absorb (toModuleAlone (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))) w (V ≫ E) ∧
      Carries (representationFamily.proj X W) ((relabel ⋙ PlainOperator.colours).map
        (absorb (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m))) w (N ≫ E) ∧
      Carries (representationFamily.proj X W)
        (LabelledOperator.colours.map (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m)) w (N ≫ E) ∧
      Carries (representationFamily.proj X W) (LabelledOperator.colours.map
        (toModuleAlone (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))) w (V ≫ E) ∧
      Carries (representationFamily.proj X W) (PlainOperator.colours.map
        (LabelledOperator.act.app (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))) w
          (V' ≫ E) := by
  obtain ⟨w, hw⟩ := exists_twoColours h hE
  refine ⟨w, (hw _ ?_ fun _ _ => rfl).2.1 rfl rfl, (hw _ (fun _ _ => rfl) ?_).1 rfl rfl,
    (hw _ (fun _ _ => rfl) fun _ _ => rfl).2.2 rfl rfl,
    (hw _ (fun _ _ => rfl) fun _ _ => rfl).2.2 rfl rfl, (hw _ (fun _ _ => rfl) ?_).1 rfl rfl,
    (hw _ ?_ fun _ _ => rfl).2.1 rfl rfl⟩
  all_goals exact fun h => nomatch h

end SatakeTheory

end
