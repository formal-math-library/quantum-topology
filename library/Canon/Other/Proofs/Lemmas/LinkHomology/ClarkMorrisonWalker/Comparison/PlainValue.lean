import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FullyFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ValueFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedCoeffRelations
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor

/-!
# Cobordisms as disoriented surfaces keep their values

The matrix entries of a cobordism seen as a surface without seams are those of Khovanov's TQFT.
So dotted cobordisms between circles embed, and the functor on cobordisms without dots forgets no
value.

## Main results

* `ClarkMorrisonWalker.localCoeff_plainHom`, `ClarkMorrisonWalker.plainHom_injective`;
* `ClarkMorrisonWalker.isValueFaithful_plainFunctor`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

/-- The entries of a dotted cobordism between circles are those of the TQFT. -/
theorem localCoeff_plainHom [IsEmpty S.Mark] [IsEmpty T.Mark]
    (z : LocalHom (dottedRelations R) (Smoothing.ofCircles S.Circle)
      (Smoothing.ofCircles T.Circle))
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    localCoeff ω subset_rfl x y (plainHom R ω z) =
      dottedHomMap R (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle) z
        (Pi.single x 1) y := by
  classical
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Submodule.Quotient.mk_add, _root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
    rfl
  | single f c =>
    have e : (Submodule.Quotient.mk (Finsupp.single f c) : LocalHom (dottedRelations R)
        (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) =
        c • localClass (dottedRelations R) f := by
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
      rfl
    rw [e, map_smul (plainHom R ω), localCoeff_smul, plainHom_localClass, localCoeff_ofSurface,
      seamedCoeff_plainSurface, map_smul, LinearMap.smul_apply, Pi.smul_apply,
      dottedHomMap_localClass, smul_eq_mul]
    simp only [cobordismMap, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.of_apply]

/-- Dotted cobordisms between circles embed among disoriented surfaces. -/
theorem plainHom_injective [IsEmpty S.Mark] [IsEmpty T.Mark] :
    Function.Injective (plainHom R ω (S := S) (T := T)) := by
  intro u v h
  refine dottedHomMap_injective (LinearMap.ext fun a => funext fun y => ?_)
  classical
  rw [← Finset.univ_sum_single a]
  simp only [_root_.map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show Pi.single x (a x) = a x • Pi.single (M := fun _ => R) x (1 : R) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
    ← localCoeff_plainHom (ω := ω), ← localCoeff_plainHom (ω := ω), h]

/-- The dotted relations contain those of undotted surfaces. -/
theorem dottedNeckRelations_subset :
    dottedNeckRelations R ω ⊆ dottedDisorientedRelations R ω :=
  Set.subset_insert _ _

/-- The entries of an undotted cobordism under the functor are those of the TQFT. -/
theorem localCoeff_plainLocalHom {X Y : Smoothing 0} (z : LocalHom (localRelations R) X Y)
    (x : X.Circle → KhovanovLabel) (y : Y.Circle → KhovanovLabel) :
    localCoeff (S := DisorientedSmoothing.ofCircles X.Circle)
      (T := DisorientedSmoothing.ofCircles Y.Circle) ω
      dottedNeckRelations_subset x y (plainLocalHom R ω X Y z) =
      BarNatan.localValue R X Y z (Pi.single x 1) y := by
  classical
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Submodule.Quotient.mk_add, _root_.map_add, _root_.map_add, _root_.map_add, ha, hb]
    rfl
  | single f c =>
    have e : (Submodule.Quotient.mk (Finsupp.single f c) : LocalHom (localRelations R) X Y) =
        c • localClass (localRelations R) f := by
      rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
      rfl
    rw [e, map_smul (plainLocalHom R ω X Y), localCoeff_smul, plainLocalHom_localClass,
      localCoeff_ofSurface, map_smul (BarNatan.localValue R X Y), LinearMap.smul_apply,
      Pi.smul_apply, localValue_single, smul_eq_mul]
    exact congrArg (c * ·) (seamedCoeff_plainSurface (S := DisorientedSmoothing.ofCircles X.Circle)
      (T := DisorientedSmoothing.ofCircles Y.Circle) ω (circlesCobordism f) x y)

/-- The functor on cobordisms without dots forgets no value. -/
instance isValueFaithful_plainFunctor : IsValueFaithful (plainFunctor R ω) where
  localValue_eq_zero {X Y} z hz := by
    classical
    refine LinearMap.ext fun a => funext fun y => ?_
    rw [← Finset.univ_sum_single a]
    simp only [_root_.map_sum, Finset.sum_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show Pi.single x (a x) = a x • Pi.single (M := fun _ => R) x (1 : R) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Pi.smul_apply,
      ← localCoeff_plainLocalHom (ω := ω) z.1,
      show plainLocalHom R ω X.smoothing Y.smoothing z.1 = 0 from congrArg Subtype.val hz]
    simp

end Canon.ClarkMorrisonWalker

end
