/-
Turns of frames and the isometries of square integrable sections.
-/
import Canon.Lemmas.MonopoleFloer.Copies.Sections
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

/-!
# Turns of frames and square integrable sections

An isometry of pairs in the opposite frames is a turn of the frames.  The isometry of the square
integrable sections carries test fields to the turned test fields, also if both are read in turned
coordinates.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.opposite`: turns of the opposite frames.
* `FurtherProofs.MonopoleKnot.PairIso.compLpL_oppositePath`: **test fields which correspond to
  each other.**
* `SeibergWitten.VortexSurface.exists_frameTurn`: isometric copies are turns of the opposite frames.
-/

open MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten SeibergWitten.VortexSurface Set UniformSpace
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' f f' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ}
  {u u' v v' : (y : Y) → TangentSpace (𝓡 3) y}
  {q q' p p' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Turns of the opposite frames**: the difference of the connections has the opposite
components. -/
theorem FrameTurn.Carries.opposite {T : FrameTurn Y} (hT : T.Carries he u he' u')
    (h : AreOpposite e f u v q p) (h' : AreOpposite e' f' u' v' q' p') :
    FrameTurn.Carries { T with base := -T.base } hf v hf' v' where
  contMDiff_matrix := hT.contMDiff_matrix
  contMDiff_unit := hT.contMDiff_unit
  contMDiff_base := hT.contMDiff_base.neg
  mul_transpose := hT.mul_transpose
  det_eq_one := hT.det_eq_one
  norm_unit := hT.norm_unit
  mfderiv_frame y i := by
    rw [h.frame, h'.frame]
    simp only [map_neg, hT.mfderiv_frame, smul_neg, Finset.sum_neg_distrib]
  imQ_direction y := by
    rw [h.direction he hf, h'.direction he' hf']
    exact hT.imQ_direction y
  dirac_eq {φ} hφ y := by
    have h1 := congrFun (h.diracOperator he hf 0 φ) (T.map y)
    have h2 := congrFun (h'.diracOperator he' hf' T.base fun y => T.turn y (φ (T.map y))) y
    rw [neg_zero] at h1
    exact (neg_injective h2).trans ((congrArg Neg.neg (hT.dirac_eq hφ y)).trans
      ((map_neg (T.turn y) _).symm.trans (congrArg (T.turn y) (neg_injective h1).symm)))

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.PairIso

open FarTopology.InstantonClosed (FrameFields)

variable {D D' : SliceDatum} {F : PairIso D.Slice D'.Slice}
  (h : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation D'.isLocalFrameOn D'.field
  D'.perturbation) (hF : F.IsIsometry) {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)

include h hF hV in
/-- Test fields which correspond to each other. -/
private theorem isTestField_value : IsTestField univ fun t y => F.value y (V t (F.map y)) := by
  let f : D'.Slice ≃ₜ D.Slice :=
    ⟨F.map, hF.contMDiff_map.continuous, hF.contMDiff_map_symm.continuous⟩
  have h1 : IsTestField univ fun t y => V t (F.map y) :=
    ⟨hV.1.comp (contMDiff_fst.prodMk (hF.contMDiff_map.comp contMDiff_snd)),
      hV.2.1.comp_homeomorph ((Homeomorph.refl ℝ).prodCongr f), subset_univ _⟩
  exact h1.of_eq_zero (((contMDiff_value h hF).comp contMDiff_snd).clm_apply h1.1) fun t y h2 => by
    rw [h2, map_zero]

include hV in
/-- Paths of sections to which an operator carries each other. -/
private theorem compLpL_squarePath {B : Completion (SmoothSection D.pairs) →L[ℝ]
    Completion (SmoothSection D'.pairs)} {W : ℝ → D'.Slice → SpinorPair} (hW : IsTestField univ W)
    (hB : ∀ t (v : FrameFields D.isLocalFrameOn SpinorPair)
      (w : FrameFields D'.isLocalFrameOn SpinorPair), (∀ y, v y = V t y) → (∀ y, w y = W t y) →
        B (D.sectionEquiv v : Completion (SmoothSection D.pairs)) =
          (D'.sectionEquiv w : Completion (SmoothSection D'.pairs))) :
    B.compLpL 2 volume (D.squarePath V) = D'.squarePath W := by
  refine (SliceDatum.exists_frameFields (D := D) hV).elim fun v hv =>
    (SliceDatum.exists_frameFields (D := D') hW).elim fun w hw => Lp.ext ?_
  filter_upwards [B.coeFn_compLpL (D.squarePath V), SliceDatum.coeFn_squarePath hV hv,
    SliceDatum.coeFn_squarePath hW hw] with t h1 h2 h3
  rw [h1, h2, h3]
  exact hB t _ _ (hv t) (hw t)

/-- Opposite paths in turned coordinates. -/
private theorem oppositePath_turnBack {v w : D.Slice → Fin 3 → ℝ} (V : ℝ → D.Slice → SpinorPair) :
    D.oppositePath 1 (turnBack (fun _ => v) w 1 V) = D.squarePath fun t y =>
      formMul (star (VortexSurface.turnPath (v y) (w y) 1)) (flipPair (V t y)) := by
  refine congrArg D.squarePath (funext₂ fun t y => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · exact (neg_mul _ _).symm
  · simp [gaugePair, turnBack, spinorSMul, flipPair]

/-- Values which correspond to each other, in the opposite frames. -/
private theorem value_flipPair (y : D'.Slice) (p : SpinorPair) :
    F.value y (flipPair p) = flipPair (F.value y p) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
  have h1 (q : ℍ[ℝ]) : ((-q).re : ℍ[ℝ]) + imQ (F.form y (imVec (-q))) =
      -((q.re : ℍ[ℝ]) + imQ (F.form y (imVec q))) := by
    have h2 : imVec (-q) = -imVec q := map_neg imVecCLM q
    have h3 (a : Fin 3 → ℝ) : imQ (-a) = -imQ a := map_neg imQCLM a
    rw [h2, map_neg, h3, Quaternion.re_neg, Quaternion.coe_neg, neg_add]
  exact h1 p.fst

include hV in
/-- **Test fields which correspond to each other** in turned coordinates. -/
theorem compLpL_oppositePath {v w : D.Slice → Fin 3 → ℝ} {v' w' : D'.Slice → Fin 3 → ℝ}
    {A : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} {A' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A)
    (hA' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A')
    (h1 : ∀ y, A y = formMul (star (VortexSurface.turnPath (v y) (w y) 1)))
    (h2 : ∀ y, A' y = formMul (star (VortexSurface.turnPath (v' y) (w' y) 1)))
    {B : Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs)}
    (hB : ∀ x, B (D.fieldTerm A x) = D'.fieldTerm A' (sectionIso h hF x)) :
    B.compLpL 2 volume (D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) =
      D'.oppositePath 1 (turnBack (fun _ => v') w' 1 fun t y => F.value y (V t (F.map y))) := by
  have h3 : IsTestField univ fun t y => flipPair (V t y) :=
    ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV.1,
      hV.2.1.comp_left (map_zero flipPair), subset_univ _⟩
  have h4 := isTestField_value h hF h3
  have h5 := SliceDatum.isTestField_clm_apply h3 (A := fun _ => A) (hA.comp contMDiff_snd)
  have h6 := SliceDatum.isTestField_clm_apply h4 (A := fun _ => A') (hA'.comp contMDiff_snd)
  have h7 : D.oppositePath 1 (turnBack (fun _ => v) w 1 V) =
      D.squarePath fun t y => A y (flipPair (V t y)) :=
    (oppositePath_turnBack V).trans (congrArg D.squarePath (funext₂ fun t y => by rw [h1]))
  have h8 : D'.oppositePath 1 (turnBack (fun _ => v') w' 1 fun t y => F.value y (V t (F.map y))) =
      D'.squarePath fun t y => A' y (F.value y (flipPair (V t (F.map y)))) :=
    (oppositePath_turnBack _).trans (congrArg D'.squarePath (funext₂ fun t y => by
      rw [h2, value_flipPair]))
  refine (SliceDatum.exists_frameFields (D := D) h3).elim fun v₁ hv₁ =>
    (SliceDatum.exists_frameFields (D := D') h4).elim fun w₁ hw₁ =>
    (congrArg (B.compLpL 2 volume) h7).trans
      ((compLpL_squarePath h5 h6 fun t a b ha hb => ?_).trans h8.symm)
  have h9 : D.fieldTerm A (D.sectionEquiv (v₁ t)) =
      (D.sectionEquiv a : Completion (SmoothSection D.pairs)) :=
    SliceDatum.fieldTerm_coe fun y => by rw [ha, hv₁]
  have h10 : D'.fieldTerm A' (D'.sectionEquiv (w₁ t)) =
      (D'.sectionEquiv b : Completion (SmoothSection D'.pairs)) :=
    SliceDatum.fieldTerm_coe fun y => by rw [hb, hw₁]
  exact (congrArg B h9.symm).trans ((hB _).trans ((congrArg (D'.fieldTerm A')
    (sectionIso_coe h hF (w := w₁ t) fun y => by rw [hw₁, hv₁])).trans h10))

end FurtherProofs.MonopoleKnot.PairIso

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {W : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {P : DataPath Y W} {s t : W} {F : PairIso Y Y}
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}

/-- **Isometric copies** of data are turns of the opposite frames. -/
theorem exists_frameTurn (h : F.CarriesGradient (P.isLocalFrameOn s) (P.datum s).field
      (P.datum s).perturbation (P.isLocalFrameOn t) (P.datum t).field (P.datum t).perturbation)
    {j : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (hj : F.map = j.toEquiv) {R : Y → Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ y, R y * (R y)ᵀ = 1)
    (hframe : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (P.frame t i y) = ∑ k, R y i k • P.frame s k (j y))
    (hF : ∀ y a, F.form y a = R y *ᵥ a) (hn : ∀ y p, ‖F.spinor y p‖ = ‖p‖)
    (hs : P.frame s = fun k y => -e k y) (ht : P.frame t = fun k y => -e' k y) :
    ∃ T : FrameTurn Y, T.map = j ∧ T.matrix = R ∧
      T.Carries he (fun y => ∑ k, P.direction y k • e k y)
        he' (fun y => ∑ k, P.direction y k • e' k y) ∧
      (∀ (V : ℝ → Y → SpinorPair) r, T.pair V r = fun y => F.value y (V r (F.map y))) ∧
      ∀ (z : MonopoleFloer.Field Y) y,
        imQ ((oppositeField (F.pair z)).1 y) =
          T.form (fun _ y => imQ ((oppositeField z).1 y)) 0 y ∧
        (oppositeField (F.pair z)).2 y = T.spinor (fun _ => (oppositeField z).2) 0 y := by
  obtain ⟨h1, h2⟩ := FrameTurn.carries_of_carriesGradient h (fun _ => rfl) (fun _ => rfl)
    (P.datum t).field_ne_zero hj hR hframe hF hn
  have h3 {r : W} {f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (hr : P.frame r = fun k y => -f k y) : AreOpposite (P.frame r) f (P.datum r).field
        (fun y => ∑ k, P.direction y k • f k y) 0 0 := by
    refine ⟨by simp [hr], funext fun y => ?_, fun x => ?_⟩
    · change _ = -∑ k, P.direction y k • P.frame r k y
      simp [hr]
    · exact Prod.ext (by simp [oppositeField]) (by simp [oppositeField])
  have h4 (y : Y) : F.map y = j y := congrFun (congrArg _ hj) y
  refine ⟨_, rfl, rfl, h1.opposite (h3 hs) (h3 ht), fun V r => funext fun y =>
    WithLp.ofLp_injective 2 (Prod.ext ?_ ?_), fun z y => ⟨?_, ?_⟩⟩
  · refine (rotQ_eq_coe_add_imQ _ _).trans ?_
    rw [PairIso.value_apply, hF, h4]
  · refine (h2 y _).trans ?_
    rw [PairIso.value_apply, h4]
  · show imQCLM (-(F.form y (z.1 (F.map y)) + F.base y)) =
      rotQ (R y) (imQ (-z.1 (j y))) + imQCLM (-F.base y)
    rw [rotQ_imQ, hF, h4, neg_add, map_add, Matrix.mulVec_neg]
    rfl
  · refine Eq.trans ?_ (h2 y _).symm
    show F.spinor y (z.2 (F.map y)) + 0 = F.spinor y (z.2 (j y))
    rw [h4, add_zero]

end SeibergWitten.VortexSurface
