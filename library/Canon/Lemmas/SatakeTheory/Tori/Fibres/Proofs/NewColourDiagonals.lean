import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ActionOrbit

/-!
# Identifying new labels

Over a module, new labels give one Hecke colour with these labels, whose sheaves live on the spread
prestack.  Transport along a map that identifies new labels is restriction to a diagonal.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Carries.of_isPullback_of_heq`: transport in the pullback of a family.
* `SatakeTheory.carries_newLabels`: new labels.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.RanTuples (Labels wholeObj diagonal)

noncomputable section

namespace SatakeTheory

/-- Maps between equal tuples of colours. -/
theorem factorisation_hom_heq {J K : FinPtd} {c c' : Fin J.card → FactorisationColour.{w}}
    {d d' : Fin K.card → FactorisationColour.{w}} (hc : c = c') (hd : d = d')
    {f : (⟨J, c⟩ : FactorisationOperad.{w}) ⟶ ⟨K, d⟩}
    {g : (⟨J, c'⟩ : FactorisationOperad.{w}) ⟶ ⟨K, d'⟩}
    (hi : FactorisationOperad.Hom.index f = FactorisationOperad.Hom.index g)
    (hl : HEq (FactorisationOperad.Hom.label f) (FactorisationOperad.Hom.label g))
    (hb : HEq (FactorisationOperad.Hom.before f) (FactorisationOperad.Hom.before g)) : HEq f g := by
  subst hc hd
  exact heq_of_eq (FactorisationOperad.Hom.ext hi hl (eq_of_heq hb))

variable {s t m n : ℕ} {a : Fin s → Fin (m + 1)} {b : Fin t → Fin (n + 1)}
  (f : (⟨PlainOperator.moduleObject s, m, a⟩ : LabelledOperator.{u + 1}) ⟶
    ⟨PlainOperator.moduleObject t, n, b⟩)

/-- Over the module, a map of the new labels is a map of the labels of the only colour. -/
theorem LabelledOperator.colours_map_moduleObject :
    HEq (LabelledOperator.colours.map f)
      (diagonal.{u} (LabelledOperator.Hom.label f) (LabelledOperator.Hom.surjective f)) := by
  refine factorisation_hom_heq (J := FinPtd.of 1) (K := FinPtd.of 1)
    (funext fun i => by fin_cases i; rfl) (funext fun i => by fin_cases i; rfl)
    (funext fun i => by fin_cases i; rfl) ?_ ?_
  · refine Function.hfunext rfl fun i i' hi => ?_
    obtain rfl := eq_of_heq hi
    fin_cases i
    refine Function.hfunext rfl fun j j' hj => ?_
    obtain rfl := eq_of_heq hj
    fin_cases j
    exact heq_of_eq rfl
  · refine Function.hfunext rfl fun i i' hi => ?_
    obtain rfl := eq_of_heq hi
    fin_cases i
    refine heq_of_eq (funext fun j => funext fun a => funext fun a' => ?_)
    fin_cases a
    fin_cases a'
    rfl

/-- What is carried in a family is carried in its pullback. -/
theorem Carries.of_isPullback_of_heq {C D : Type u} [Category.{0} C] [Category.{0} D] {F : C ⥤ D}
    {A B K : SSet.{u}} {a : A ⟶ B} {p : A ⟶ nerve C} {q : B ⟶ nerve D}
    (sq : IsPullback a p q (nerveMap F)) (hq : IsCoCartesianFibration q) {x y : C} {f : x ⟶ y}
    {x' y' : D} {g : x' ⟶ y'} (hx : F.obj x = x') (hy : F.obj y = y') (hg : HEq (F.map f) g)
    {v : K ⟶ (fibre p (nerveEquiv.symm x) : SSet.{u})} {v' : K ⟶ fibre q (nerveEquiv.symm x')}
    (hv : v ≫ (fibre _ _).ι ≫ a = v' ≫ (fibre _ _).ι)
    {w : K ⟶ (fibre p (nerveEquiv.symm y) : SSet.{u})} {w' : K ⟶ fibre q (nerveEquiv.symm y')}
    (hw : w ≫ (fibre _ _).ι ≫ a = w' ≫ (fibre _ _).ι) (h : Carries q g v' w') :
    Carries p f v w := by
  subst hx hy
  obtain rfl := eq_of_heq hg
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm x)
    (v := nerveEquiv.symm (F.obj x)) (ComposableArrows.ext₀ rfl)
  obtain ⟨η, hη⟩ := exists_fibre_iso_of_isPullback sq (s := nerveEquiv.symm y)
    (v := nerveEquiv.symm (F.obj y)) (ComposableArrows.ext₀ rfl)
  have hv' : v ≫ θ.hom = v' := (cancel_mono (fibre _ _).ι).1 (by rw [Category.assoc, hθ, hv])
  have hw' : w ≫ η.hom = w' := (cancel_mono (fibre _ _).ι).1 (by rw [Category.assoc, hη, hw])
  exact .of_isPullback sq hq hθ hη inferInstance (by rwa [hv', hw'])

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Identifying new labels** restricts sheaves on the spread prestack to a diagonal. -/
theorem carries_newLabels {V : (Prestack.QCoh (spreadPrestack X W (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, a⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {V' : (Prestack.QCoh (spreadPrestack X W (Labels n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject t, n, b⟩)}
    (hV' : V' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι) :
    Carries (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours)) f V
      (Prestack.underlyingPullback (spreadDiagonal X W fun i : Labels.{u} m =>
        (⟨LabelledOperator.Hom.label f i.down⟩ : Labels.{u} n)) ≫ V') := by
  have h := carries_spreadDiagonal (X := X) (W := W)
    (f := diagonal.{u} (LabelledOperator.Hom.label f) (LabelledOperator.Hom.surjective f))
    (φ := fun i => ⟨LabelledOperator.Hom.label f i.down⟩) rfl (fun _ => rfl) (V := 𝟙 _)
    (areNaturallyEquivalent_refl _)
  rw [Category.id_comp, Category.id_comp] at h
  exact .of_isPullback_of_heq (IsPullback.of_hasPullback _ _)
    (isCoCartesianFibration_representationFamily X W) (LabelledOperator.colours_moduleObject a)
    (LabelledOperator.colours_moduleObject b) (LabelledOperator.colours_map_moduleObject f)
    hV ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hV').trans (Category.assoc _ _ _).symm)) h

end SatakeTheory

end
