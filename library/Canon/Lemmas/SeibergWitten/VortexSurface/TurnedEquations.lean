/-
The linearised monopole equations with turned one-forms, as operators on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.UnitaryTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositePaths

/-!
# The linearised equations in turned coordinates

Paths of values of variations may be read in other coordinates, which are turned by isometries of
the values.  The linearised monopole equations at a pair are then given by the turned operators.  In
particular the one-forms are turned from a moving unit field to a static one.

## Main definition

* `SeibergWitten.VortexSurface.turnBack`: variations with turned one-forms.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.turned`: **the equations in turned coordinates.**
* `SeibergWitten.VortexSurface.exists_isUnitaryPath_turnBack`: **the turns of the one-forms** are
  isometries which come to rest.
-/

open Filter MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open FurtherProofs.MonopoleKnot.SliceDatum SeibergWitten.VortexLine Set
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion Topology
open private isSteady_formMul from Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The variation `V` with its one-forms turned back from the direction of `w` to that of `v`. -/
def turnBack {Y : Type*} (v : ℝ → Y → Fin 3 → ℝ) (w : Y → Fin 3 → ℝ) (r : ℝ)
    (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  formMul (star (turnPath (v t y) (w y) r)) (V t y)

section Pair

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι ι' : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {γ c b : ℝ →ᵇ H →L[ℝ] H} {A φ : ℝ → Y → ℍ[ℝ]}

omit [CompleteSpace H] [IsManifold (𝓡 3) ∞ Y] in
/-- Test fields in turned coordinates. -/
private theorem dense_turned (hγ : IsTurn R γ c)
    (hι : ∀ V, IsTestField univ V → fibreMul volume 2 γ (ι' V) = ι V)
    (h : Dense {f | ∃ V, IsTestField univ V ∧ R f = ι V}) :
    Dense {f | ∃ V, IsTestField univ V ∧ R f = ι' V} := by
  obtain ⟨a, ha⟩ := hγ.isInvertible_turnUnknowns
  refine (h.preimage a.isOpenMap).mono ?_
  rintro f ⟨V, hV, hf⟩
  refine ⟨V, hV, hγ.isInvertible_fibreMul.injective ?_⟩
  rw [hι V hV, ← hf, ← hγ.apply_turnUnknowns, ← ha]
  rfl

/-- **The linearised equations in turned coordinates.** -/
theorem IsPairOperator.turned (h : IsPairOperator he u ι R b A φ) (hγ : IsTurn R γ c)
    (hγ1 : ∀ t x, ‖γ t x‖ = ‖x‖)
    (hι : ∀ V, IsTestField univ V → fibreMul volume 2 γ (ι' V) = ι V)
    (hP : ∀ s V, IsTestField univ V → IsTestField univ (pathHessian he u s A φ V)) :
    IsPairOperator he u ι' R (unitaryTerm γ c b) A φ where
  dense := dense_turned hγ hι h.dense
  apply_eq {f V} hV hf := hγ.greenOperator_unitaryTerm hγ1 hf (hι V hV) (fun _ => h.apply_eq hV)
    (hι _ (hP 1 V hV))
  dense_adjoint := dense_turned (hγ.adjoint_of_norm_eq hγ1) hι h.dense_adjoint
  adjoint_apply_eq {f V} hV hf := by
    rw [adjointTerm_unitaryTerm hγ1]
    exact (hγ.adjoint_of_norm_eq hγ1).greenOperator_unitaryTerm hγ1 hf (hι V hV)
      (fun _ => h.adjoint_apply_eq hV) (hι _ (hP (-1) V hV))

end Pair

section Opposite

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u u' : (y : Y) → TangentSpace (𝓡 3) y}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

private theorem pathDeriv_neg (f : ℝ → Y → F) (t : ℝ) (y : Y) (k : Fin 4) :
    pathDeriv e (-f) t y (unit k) = -pathDeriv e f t y (unit k) := by
  revert k
  refine Fin.cases ?_ fun k => ?_
  · rw [pathDeriv_unit_zero, pathDeriv_unit_zero]
    exact deriv.neg
  · rw [pathDeriv_unit_succ, pathDeriv_unit_succ]
    exact frameDeriv_neg k (f t) y

/-- Derivatives along the opposite frame. -/
private theorem norm_pathDerivs_opposite (h : AreOpposite e e' u u' q q') (f : ℝ → Y → F)
    (l : List (Fin 4)) (t : ℝ) (y : Y) : ‖pathDerivs e' f l t y‖ = ‖pathDerivs e f l t y‖ := by
  have h1 : pathDerivs e' f l = pathDerivs e f l ∨ pathDerivs e' f l = -pathDerivs e f l := by
    induction l with
    | nil => exact .inl rfl
    | cons k l ih =>
      have h2 : pathDerivs e' f (k :: l) = pathDerivs e (pathDerivs e' f l) [k] ∨
          pathDerivs e' f (k :: l) = -pathDerivs e (pathDerivs e' f l) [k] := by
        revert k
        refine Fin.cases (.inl ?_) fun k => .inr ?_
        · funext t y
          simp only [pathDerivs, pathDeriv_unit_zero]
        · funext t y
          simp only [pathDerivs, pathDeriv_unit_succ, h.frameDeriv, Pi.neg_apply]
      have h3 : pathDerivs e (-pathDerivs e f l) [k] = -pathDerivs e (pathDerivs e f l) [k] :=
        funext₂ fun t y => pathDeriv_neg _ t y k
      rcases ih with ih | ih <;> rcases h2 with h2 | h2 <;> rw [ih] at h2 <;> rw [h2]
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr h3
      · exact .inl ((congrArg Neg.neg h3).trans (neg_neg _))
  rcases h1 with h1 | h1 <;> rw [h1]
  exact norm_neg _

/-- Paths come to rest in the opposite frame, too. -/
theorem IsSteady.opposite (h : AreOpposite e e' u u' q q') {f : ℝ → Y → F} (hf : IsSteady e f) :
    IsSteady e' f := by
  refine ⟨⟨hf.contMDiff, fun l => (hf.exists_norm_le l).imp fun C hC t y => ?_⟩,
    hf.exists_velocity.imp fun δ hδ => ⟨hδ.1, fun l => (hδ.2 l).imp fun C hC p hp => ?_⟩⟩
  · rw [norm_pathDerivs_opposite h]
    exact hC t y
  · have h1 : (fun t y => VortexSurface.pathDeriv e' f t y (unit 0)) =
        fun t y => VortexSurface.pathDeriv e f t y (unit 0) := by
      simp only [pathDeriv_unit_zero]
    rw [h1, norm_pathDerivs_opposite h]
    exact hC p hp

end Opposite

/-- Unit quaternions act by isometries. -/
theorem norm_formMul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (V : SpinorPair) : ‖formMul q V‖ = ‖V‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, formMul_apply, WithLp.toLp_fst,
    norm_mul, hq, mul_one]
  rfl

variable {D : SliceDatum}

/-- Fields of isometries. -/
theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.norm_fieldTerm
    {A : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} (hA : ∀ y W, ‖A y W‖ = ‖W‖)
    (x : UniformSpace.Completion (SmoothSection D.pairs)) : ‖D.fieldTerm A x‖ = ‖x‖ := by
  obtain ⟨f, rfl⟩ := D.sliceLp.surjective x
  have := isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := secondCountableTopology_of_compact D.isLocalFrameOn
  have h1 := FarTopology.InstantonClosed.coeFn_fieldOp (Manifold.frameVolume D.frame) A f
  rw [fieldTerm_sliceLp h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, Lp.norm_def,
    Lp.norm_def]
  refine congrArg _ (eLpNorm_congr_norm_ae ?_)
  filter_upwards [h1] with y h1
  rw [h1, hA]

/-- Multiplication of the spinors by complex numbers, in coordinates. -/
private theorem exists_gaugePair_eq : ∃ (P Q : SpinorPair →ₗ[ℝ] SpinorPair)
    (L : Fin 3 → SpinorPair →ₗ[ℝ] SpinorPair), ∀ (n : Fin 3 → ℝ) (c : ℂ) (X : SpinorPair),
      gaugePair n c X =
        P X + c.re • Q X + c.im • (n 0 • L 0 X + n 1 • L 1 X + n 2 • L 2 X) := by
  refine ⟨gaugePair 0 0, gaugePair 0 1 - gaugePair 0 0,
    fun i => gaugePair (Pi.single i 1) Complex.I - gaugePair 0 0, fun n c X => pair_ext ?_ ?_⟩
  · change X.fst = X.fst + c.re • (X.fst - X.fst) + c.im • (n 0 • (X.fst - X.fst) +
      n 1 • (X.fst - X.fst) + n 2 • (X.fst - X.fst))
    simp
  · change spinorSMul n c X.snd = spinorSMul 0 0 X.snd +
      c.re • (spinorSMul 0 1 X.snd - spinorSMul 0 0 X.snd) +
      c.im • (n 0 • (spinorSMul (Pi.single 0 1) Complex.I X.snd - spinorSMul 0 0 X.snd) +
        n 1 • (spinorSMul (Pi.single 1 1) Complex.I X.snd - spinorSMul 0 0 X.snd) +
        n 2 • (spinorSMul (Pi.single 2 1) Complex.I X.snd - spinorSMul 0 0 X.snd))
    have h1 (m : Fin 3 → ℝ) : (imQ m).re = 0 ∧ (imQ m).imI = m 0 ∧ (imQ m).imJ = m 1 ∧
        (imQ m).imK = m 2 := ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp [spinorSMul, h1, Pi.single_apply] <;> ring

/-- Turns of variations in the opposite frame. -/
private theorem fibreMul_oppositePath {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {v : ℝ → D.Slice → Fin 3 → ℝ} {w : D.Slice → Fin 3 → ℝ} {r : ℝ}
    (h : IsSteady D.frame (turnForms v w r)) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) :
    fibreMul volume 2 (D.fieldPath (turnForms v w r)) (D.oppositePath g V) =
      D.oppositePath g fun t y => turnForms v w r t y (V t y) := by
  have h1 : IsTestField univ fun t y => flipPair (V t y) :=
    ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV.1,
      hV.2.1.comp_left (map_zero flipPair), subset_univ _⟩
  have h2 : IsTestField univ fun t y =>
      gaugePair (direction D.isLocalFrameOn D.field y) (g y) (flipPair (V t y)) := by
    obtain ⟨P, Q, L, hL⟩ := exists_gaugePair_eq
    have h3 (i : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × D.Slice => direction D.isLocalFrameOn D.field p.2 i :=
      (contMDiff_pi_space.1 (contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field
        D.field_ne_zero) i).comp contMDiff_snd
    have h4 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => (g p.2).re :=
      Complex.reCLM.contMDiff.comp (hg.1.comp contMDiff_snd)
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => (g p.2).im :=
      Complex.imCLM.contMDiff.comp (hg.1.comp contMDiff_snd)
    have h6 (T : SpinorPair →ₗ[ℝ] SpinorPair) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
        fun p : ℝ × D.Slice => T (flipPair (V p.1 p.2)) :=
      (LinearMap.toContinuousLinearMap T).contMDiff.comp h1.1
    refine ⟨?_, h1.2.1.mono fun p hp h0 => hp ?_, subset_univ _⟩
    · exact (((h6 P).add (h4.smul (h6 Q))).add (h5.smul ((((h3 0).smul (h6 (L 0))).add
        ((h3 1).smul (h6 (L 1)))).add ((h3 2).smul (h6 (L 2)))))).congr fun p => hL _ _ _
    · exact (congrArg (gaugePair (direction D.isLocalFrameOn D.field p.2) (g p.2)) h0).trans
        (map_zero _)
  refine (congrArg (fun E => fibreMul volume 2 E (D.oppositePath g V)) (fieldPath_eq h)).trans
    ((fibreMul_squarePath h2 h.contMDiff h.boundedPath_apply).trans
      (congrArg D.squarePath (funext₂ fun t y => pair_ext ?_ rfl)))
  exact neg_mul _ _

section Turn

variable {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
  {w : D.Slice → Fin 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
  {v : ℝ → D.Slice → Fin 3 → ℝ} (hv : IsSteady D.frame v) (h : ∀ t y, c ≤ 1 + w y ⬝ᵥ v t y)
include hw hc hv h

private theorem fieldPath_neg_time (r : unitInterval) (t : ℝ) : D.fieldPath (turnForms v w r) t =
    D.fieldPath (turnForms (fun t => v (-t)) w r) (-t) := by
  have h1 := (continuous_turnForms D.isLocalFrameOn hv hw hc h).choose r
  have h2 := (continuous_turnForms D.isLocalFrameOn (hv.neg_time D.isLocalFrameOn) hw hc
    fun t => h (-t)).choose r
  rw [fieldPath_eq h1, fieldPath_eq h2]
  refine congrArg D.fieldTerm (ContinuousMap.ext fun y => ?_)
  change turnForms v w r t y = turnForms (fun t => v (-t)) w r (-t) y
  rw [turnForms, turnForms, neg_neg]

/-- Turns are isometries. -/
private theorem norm_fieldPath (r : unitInterval) (t : ℝ)
    (x : UniformSpace.Completion (SmoothSection D.pairs)) :
    ‖D.fieldPath (turnForms v w r) t x‖ = ‖x‖ := by
  have h1 := (continuous_turnForms D.isLocalFrameOn hv hw hc h).choose r
  have h2 (y : D.Slice) (W : SpinorPair) : ‖h1.boundedPath t y W‖ = ‖W‖ :=
    norm_formMul (norm_turnPath (hc.trans_le (h t y)) r.2) W
  have h3 : D.fieldPath (turnForms v w r) t = D.fieldTerm (h1.boundedPath t) := by
    rw [fieldPath_eq h1]
    rfl
  exact (congrArg (fun A : D.ZeroTerm => ‖A x‖) h3).trans (norm_fieldTerm h2 x)

/-- Variations are turned back by the turns. -/
private theorem isTestField_turnBack (r : unitInterval) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) : IsTestField univ (turnBack v w r V) ∧
      (fun t y => turnForms v w r t y (turnBack v w r V t y)) = V := by
  obtain ⟨h1, -⟩ := hv.turnPath D.isLocalFrameOn hw hc h
    (g := fun r t y => turnPath (v t y) (w y) r) fun _ _ _ => rfl
  have h2 : IsSteady D.frame fun t y => star (turnPath (v t y) (w y) r) :=
    (h1 r r.2).clm D.isLocalFrameOn starQuaternionCLM
  refine ⟨isTestField_clm_apply hV (isSteady_formMul D.isLocalFrameOn h2).contMDiff,
    funext₂ fun t y => pair_ext ?_ rfl⟩
  change (V t y).fst * star (turnPath (v t y) (w y) r) * turnPath (v t y) (w y) r = (V t y).fst
  rw [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    norm_turnPath (hc.trans_le (h t y)) r.2, mul_one, Quaternion.coe_one,
    mul_one]

private theorem fibreMul_turnBack {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) (r : unitInterval)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    fibreMul volume 2 (D.fieldPath (turnForms v w r)) (D.oppositePath g (turnBack v w r V)) =
      D.oppositePath g V :=
  (fibreMul_oppositePath hg ((continuous_turnForms D.isLocalFrameOn hv hw hc h).choose r)
    (isTestField_turnBack hw hc hv h r hV).1).trans
      (congrArg (D.oppositePath g) (isTestField_turnBack hw hc hv h r hV).2)

include hβ

/-- The turns for the opposite equations. -/
private theorem exists_isTurnPath {x x' : D.Slice → Fin 3 → ℝ}
    (hx : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y)))
    (hx' : ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y))) :
    ∃ d, IsTurnPath 1 (oppositeOperator (D.green β)) (fun r => D.fieldPath (turnForms v w r)) d
      (fun r => ((turnEnd D β x w r).1, -(turnEnd D β x w r).2))
        fun r => ((turnEnd D β x' w r).1, -(turnEnd D β x' w r).2) := by
  refine ⟨fun r => -(D.fieldCommutator β (turnForms (fun t => v (-t)) w r)).compContinuous
    ⟨Neg.neg, continuous_neg⟩, (isTurnPath_turnForms hβ (hv.neg_time D.isLocalFrameOn) hw hc
      (fun t => h (-t)) (σ := -1) (by norm_num) (x := x) (y := x') ?_
        ?_).backward (neg_neg _).symm (fieldPath_neg_time hw hc hv h) fun _ _ => rfl⟩
  · simpa using hx
  · simpa using hx'

omit hv h in
/-- The static turns for the opposite equations. -/
private theorem isTurnPath_const {x : D.Slice → Fin 3 → ℝ}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x) (h : ∀ y, c ≤ 1 + w y ⬝ᵥ x y) :
    IsTurnPath 1 (oppositeOperator (D.green β)) (fun r => .const ℝ (turnEnd D β x w r).1)
      (fun r => .const ℝ (-(turnEnd D β x w r).2))
        (fun r => ((turnEnd D β x w r).1, -(turnEnd D β x w r).2))
          fun r => ((turnEnd D β x w r).1, -(turnEnd D β x w r).2) :=
  (isTurnPath_turnEnd hβ hw hc (σ := -1) (by norm_num) hx h).backward (neg_neg _).symm
    (fun _ _ => rfl) fun _ _ => rfl

omit hβ hw hc in
/-- The limits of a moving field. -/
private theorem limit_spec {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) {x : D.Slice → Fin 3 → ℝ}
    (hx : ∀ y, Tendsto (fun t => v t y) l (𝓝 (x y))) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x ∧
      ∀ y, c ≤ 1 + w y ⬝ᵥ x y := by
  have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
  exact ⟨(hv.tendsSmoothly D.isLocalFrameOn hl hx).1, fun y => ge_of_tendsto
    ((((continuous_const.dotProduct continuous_id).const_add 1).tendsto (x y)).comp (hx y))
      (.of_forall fun t => h t y)⟩

omit hβ hw hc hv h in
private theorem fibreMul_eq_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {E E' : ℝ →ᵇ H →L[ℝ] H} (hE : E = E') {f f' : SquarePaths H} (h : fibreMul volume 2 E f = f') :
    fibreMul volume 2 E' f = f' := hE ▸ h

omit hβ in
/-- Static variations are turned back by the static turns. -/
private theorem fibreMul_turnEnd {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)
    {x : D.Slice → Fin 3 → ℝ} (hx : ∀ y, Tendsto (fun t => v t y) l (𝓝 (x y))) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (r : unitInterval) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) : fibreMul volume 2 (.const ℝ (turnEnd D β x w r).1)
      (D.oppositePath g (turnBack (fun _ => x) w r V)) = D.oppositePath g V := by
  have h1 := limit_spec hv h hl hx
  exact fibreMul_eq_of_eq (fieldPath_const _) (fibreMul_turnBack hw hc
    (.const D.isLocalFrameOn h1.1) (fun _ => h1.2) hg r hV)

/-- **The turns of the one-forms** from the moving unit field `v` to the static one `w` are
isometries of the values, which come to rest at the turns from the limits of `v`. -/
theorem exists_isUnitaryPath_turnBack {x x' : D.Slice → Fin 3 → ℝ}
    (hx : ∀ y, Tendsto (fun t => v t y) atBot (𝓝 (x y)))
    (hx' : ∀ y, Tendsto (fun t => v t y) atTop (𝓝 (x' y))) :
    ∃ γ d g₀ g₁, IsUnitaryPath (oppositeOperator (D.green β)) γ d g₀ g₁ ∧
      ∀ g ∈ gaugeGroup D.Slice, ∀ (r : unitInterval) V, IsTestField univ V →
        fibreMul volume 2 (γ r) (D.oppositePath g (turnBack v w r V)) = D.oppositePath g V ∧
        fibreMul volume 2 (.const ℝ (g₀ r).1) (D.oppositePath g (turnBack (fun _ => x) w r V)) =
          D.oppositePath g V ∧
        fibreMul volume 2 (.const ℝ (g₁ r).1) (D.oppositePath g (turnBack (fun _ => x') w r V)) =
          D.oppositePath g V := by
  have h1 := limit_spec hv h (.inr rfl) hx
  have h2 := limit_spec hv h (.inl rfl) hx'
  exact (exists_isTurnPath hβ hw hc hv h hx hx').elim fun d hd => ⟨_, d, _, _,
    ⟨hd, isTurnPath_const hβ hw hc h1.1 h1.2,
      isTurnPath_const hβ hw hc h2.1 h2.2, norm_fieldPath hw hc hv h⟩,
    fun g hg r V hV => ⟨fibreMul_turnBack hw hc hv h hg r hV,
      fibreMul_turnEnd (β := β) hw hc hv h (.inr rfl) hx hg r hV,
      fibreMul_turnEnd (β := β) hw hc hv h (.inl rfl) hx' hg r hV⟩⟩

end Turn

end SeibergWitten.VortexSurface
