import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# The values of one colour on local systems

Over a module alone with further labels, the orbit of the spectral family by evaluation restricts
the local systems to the formal neighbourhoods of the tuples with these labels.  There is only one
colour, so putting it last changes nothing.

## Main results

* `SatakeTheory.coloursIso_hom_aloneOver`: the order of one colour.
* `SatakeTheory.areNaturallyEquivalentOver_labelColours`: sheaves as one new colour.
* `SatakeTheory.areNaturallyEquivalent_evaluationOrbit`: the values of one colour.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

/-- Colours in the same order. -/
theorem reorderMap_eq_eqToHom {P Q : FactorisationOperad.{w}} (hPQ : P = Q)
    (e : Fin P.index.card ≃ Fin Q.index.card) (h : ∀ a, P.colour a = Q.colour (e a))
    (he : ∀ a, (e a).val = a.val) : reorderMap e h = eqToHom hPQ := by
  subst hPQ
  obtain rfl : e = Equiv.refl _ := Equiv.ext fun a => Fin.ext (he a)
  refine factorisation_hom_ext rfl (fun a b hab hab' i => ?_) fun b j a a' _ _ hlt => ?_
  · obtain rfl : a = b := Option.some_injective _ hab
    rfl
  · exact hlt.elim

/-- There is only one colour, so its order does not matter. -/
theorem coloursIso_hom_aloneOver {s m : ℕ} (l : Fin s → Fin (m + 1)) :
    LabelledOperator.coloursIso.hom.app (aloneOver.{u} l) =
      eqToHom ((LabelledOperator.colours_moduleObject l).trans (coloursLast_aloneOver l).symm) :=
  reorderMap_eq_eqToHom _ _ (fun a => (withLast_firstLast a).symm) fun a => by
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

/-- **Transport along an identity of two names of one object does nothing.** -/
theorem IsTransportOf.equivalent_of_app_eq {O D : Type w} [Category.{0} O] [Category.{0} D]
    {K Y : SSet.{w}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {s e : K ⟶ Y} {d : D}
    (hq : IsCoCartesianFibration q) (h : IsTransportOf q α (SSet.const (nerveEquiv.symm d)) s e)
    (hd : F.obj d = G.obj d) (hα : α.app d = eqToHom hd) : AreNaturallyEquivalentOver q s e := by
  obtain ⟨H, hH, rfl, rfl, hc⟩ := h
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨H, ⟨?_, hc⟩, rfl, rfl⟩
  have e : ∀ {x y : O} (h : x = y), (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (eqToHom h)) :
      Δ[1] ⟶ nerve O) = SSet.const (nerveEquiv.symm x) := by
    rintro x _ rfl
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp (𝟙 x)).symm.trans (congrArg (𝟙 x ≫ ·) (Category.comp_id (𝟙 x)).symm))
  rw [const_whiskerRight_nerveHomotopy, hα, e] at hH
  have hH' := hH.trans (SSet.comp_const _ _)
  rw [Category.assoc, hH']
  rfl

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k}
  {t : newColours (representationFamily.proj X W) ⟶ representationFamily X W}
  (ht : t ≫ representationFamily.proj X W =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X W) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)

include ht' in
/-- **Sheaves on the spread prestack as new colours**, with this colour last. -/
theorem areNaturallyEquivalentOver_labelColours {s m : ℕ} (l : Fin s → Fin (m + 1))
    {v : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      newColours (representationFamily.proj X W)}
    (hv : v ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm (aloneOver l)))
    (hv' : v ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι) :
    AreNaturallyEquivalentOver (pullback.fst _ _) (labelColours l X W)
      (v ≫ pullback.lift (pullback.snd _ _) t ht.symm) := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have h := ((ht'.comp_left v).of_eq hv (hv'.trans (labelColours_eq l X W).symm)
    rfl).equivalent_of_app_eq hr _ (coloursIso_hom_aloneOver l)
  refine areNaturallyEquivalentOver_of_isPullback (IsPullback.of_hasPullback
    (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W)).flip hr ?_ ?_
  · rw [labelColours_fst, Category.assoc, pullback.lift_fst, hv]
  · rwa [Category.assoc, pullback.lift_snd]

include ht' in
/-- **The values of one colour on local systems** are restrictions to the formal neighbourhoods of
the tuples. -/
theorem areNaturallyEquivalent_evaluationOrbit {s m : ℕ} (l : Fin s → Fin (m + 1))
    {E : (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm (aloneOver.{u} l))}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {N : (Prestack.QCoh (localSystemsWithTuples X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (spectralFamily.proj X W)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm (aloneOver.{u} l))}
    (hN : N ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      LanglandsTheory.ModuleLabels.fromTupleSheaves X W (m + 1) ≫ (fibre _ _).ι) :
    AreNaturallyEquivalent (Prestack.underlyingPullback (restrictToTuple X W (Labels m)) ≫ N)
      (E ≫ InfinityCat.fibreMap (evaluationOrbit x₀ ht) (evaluationOrbit_snd x₀ ht) _) := by
  obtain ⟨E', -, hι⟩ := exists_isEquivalence_labelColours l X W
  rw [← comp_fibreMap_relabelledEvaluation x₀ hι (hN.trans (labelModules_eq l X W).symm)]
  let L : newColours (representationFamily.proj X W) ⟶ pullback
    (nerveMap LabelledOperator.coloursLast.{u + 1}) (representationFamily.proj X W) :=
      pullback.lift (pullback.snd _ _) t ht.symm
  have hL : L ≫ pullback.fst _ _ = pullback.snd _ _ := pullback.lift_fst _ _ _
  have hc : InfinityCat.fibreMap (evaluationOrbit x₀ ht) (evaluationOrbit_snd x₀ ht)
      (nerveEquiv.symm (aloneOver.{u} l)) = InfinityCat.fibreMap L hL _ ≫
        InfinityCat.fibreMap (relabelledEvaluation x₀ W) (relabelledEvaluation_snd x₀ W) _ := rfl
  have h := areNaturallyEquivalentOver_labelColours ht ht' l ((Category.assoc _ _ _).trans
    ((congrArg (E ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)))
      ((Category.assoc _ _ _).trans hE)
  have e : (E ≫ InfinityCat.fibreMap L hL _) ≫ (fibre _ _).ι = (E ≫ (fibre _ _).ι) ≫ L :=
    (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
      (Category.assoc _ _ _).symm)
  have h' : AreNaturallyEquivalent E' (E ≫ InfinityCat.fibreMap L hL _) :=
    areNaturallyEquivalent_of_fibre ((congrArg₂ (AreNaturallyEquivalentOver _) hι e).mpr h)
  rw [hc, ← Category.assoc]
  exact h'.comp_right _

end SatakeTheory

end
