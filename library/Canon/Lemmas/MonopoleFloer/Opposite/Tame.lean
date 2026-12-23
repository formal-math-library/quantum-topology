/-
Tame perturbations and the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.MonopoleFloer.Opposite.Flow

/-!
# Tame perturbations for the opposite orientation

The norms of monopole Floer theory do not change if the frame is turned into the opposite one.  So
the opposite of a tame perturbation is tame.

## Main result

* `MonopoleFloer.AreOpposite.isTame`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (frameVolume_neg_frame)

noncomputable section

namespace MonopoleFloer

section Turn

variable {Y : Type*}

/-- The path of pairs read in the opposite frame. -/
def turnPath (z : ℝ → Field Y) (t : ℝ) : Field Y := oppositeField (z t)

/-- Reading a path in the opposite frame twice changes nothing. -/
@[simp]
theorem turnPath_turnPath (z : ℝ → Field Y) : turnPath (turnPath z) = z := by
  funext t
  simp [turnPath]

/-- Differences of pairs. -/
theorem oppositeField_sub (x y : Field Y) :
    oppositeField (x - y) = oppositeField x - oppositeField y :=
  Prod.ext (neg_sub' _ _) rfl

/-- Derivatives in time. -/
theorem timeDeriv_turnPath (j : ℕ) (z : ℝ → Field Y) :
    timeDeriv j (turnPath z) = turnPath (timeDeriv j z) := by
  funext t
  refine Prod.ext (funext fun y => ?_) rfl
  exact iteratedDeriv_fun_neg j (fun s => (z s).1 y) t

/-- Derivatives in time of the opposite path. -/
theorem timeDeriv_neg (j : ℕ) (z : ℝ → Field Y) : timeDeriv j (-z) = -timeDeriv j z := by
  funext t
  exact Prod.ext (funext fun y => iteratedDeriv_fun_neg j (fun s => (z s).1 y) t)
    (funext fun y => iteratedDeriv_fun_neg j (fun s => (z s).2 y) t)

end Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {q q' : Field Y → Field Y}

/-- Derivatives of the opposite function. -/
theorem derivNormSq_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : ℕ) (f : Y → V) :
    derivNormSq e l (-f) = derivNormSq e l f := by
  induction l generalizing f with
  | zero =>
    funext y
    exact congrArg (· ^ 2) (norm_neg (f y))
  | succ l ih =>
    funext y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ih (frameDeriv e i f)]
    refine congrArg (fun g => derivNormSq e l g y) (funext fun x => ?_)
    rw [frameDeriv, mfderiv_neg]
    rfl

section Norms

variable [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y]

/-- The norm of the opposite pair. -/
theorem fieldNorm_neg (k : ℕ) (x : Field Y) : fieldNorm e k (-x) = fieldNorm e k x := by
  have h1 (l : ℕ) (i : Fin 3) : derivNormSq e l (fun p => (-x.1) p i) =
      derivNormSq e l fun p => x.1 p i := derivNormSq_neg l fun p => x.1 p i
  simp only [fieldNorm, Prod.fst_neg, Prod.snd_neg, derivNormSq_neg, h1]

/-- The norm of the opposite path. -/
theorem pathNormNat_neg (k : ℕ) (z : ℝ → Field Y) : pathNormNat e k (-z) = pathNormNat e k z := by
  simp only [pathNormNat, timeDeriv_neg, Pi.neg_apply, fieldNorm_neg]

/-- The dual norm of the opposite path. -/
theorem dualPathNorm_neg (k : ℕ) (z : ℝ → Field Y) :
    dualPathNorm e k (-z) = dualPathNorm e k z := by
  have h1 (w : ℝ → Field Y) : tsupport (-w) = tsupport w := by
    simp only [tsupport, Function.support_neg]
  have h2 (z w : ℝ → Field Y) : pathPairing e (-z) (-w) = pathPairing e z w := by
    simp [pathPairing, fieldInner]
  refine congrArg sSup (ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨w, hw, hs, hn, rfl⟩
    exact ⟨-w, ⟨hw.1.neg, hw.2.neg⟩, by rwa [h1], by rwa [pathNormNat_neg], by
      rw [← h2, neg_neg]⟩
  · rintro ⟨w, hw, hs, hn, rfl⟩
    exact ⟨-w, ⟨hw.1.neg, hw.2.neg⟩, by rwa [h1], by rwa [pathNormNat_neg], (h2 z w).symm⟩

/-- The covariant norm of the opposite path. -/
theorem covariantNormSq_neg (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → Field Y) :
    covariantNormSq he u c a (-w) = covariantNormSq he u c a w := by
  have h1 (t : ℝ) (y : Y) (i : Fin 3) : SeibergWitten.spinorDeriv he u y (a t y) (-(w t).2 y)
      (fun j => frameDeriv e j (-(w t).2) y) i =
        -SeibergWitten.spinorDeriv he u y (a t y) ((w t).2 y)
          (fun j => frameDeriv e j (w t).2 y) i := by
    have h2 (j : Fin 3) : frameDeriv e j (-(w t).2) y = -frameDeriv e j (w t).2 y := by
      rw [frameDeriv, mfderiv_neg]
      rfl
    simp only [SeibergWitten.spinorDeriv, h2, mul_neg, neg_mul, smul_neg]
    abel
  have h2 (t : ℝ) (y : Y) : deriv (fun s => -(w s).2 y) t + (c t y / 2) •
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I (-(w t).2 y) =
        -(deriv (fun s => (w s).2 y) t + (c t y / 2) •
          SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I ((w t).2 y)) := by
    rw [deriv.fun_neg, SeibergWitten.spinorSMul, neg_mul, smul_neg, ← neg_add]
    rfl
  have h3 (t : ℝ) (y : Y) (i j : Fin 3) : frameDeriv e j (fun p => -(w t).1 p i) y =
      -frameDeriv e j (fun p => (w t).1 p i) y := by
    rw [frameDeriv, show (fun p => -(w t).1 p i) = -fun p => (w t).1 p i from rfl, mfderiv_neg]
    rfl
  have h4 (t : ℝ) (y : Y) (i : Fin 3) : deriv (fun s => -(w s).1 y i) t =
      -deriv (fun s => (w s).1 y i) t := deriv.fun_neg
  simp only [covariantNormSq, Pi.neg_apply, Prod.fst_neg, Prod.snd_neg, h1, h2, h3, h4, neg_sq,
    norm_neg]

end Norms

/-- Smooth families read in the opposite frame. -/
theorem IsSmoothFamily.turn [IsManifold (𝓡 3) ∞ Y] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {z : P → Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFamily fun p => oppositeField (z p) :=
  ⟨hz.1.neg, hz.2⟩

namespace AreOpposite

variable (h : AreOpposite e e' u u' q q')
include h

/-- The values of the opposite perturbation. -/
theorem apply_eq (x : Field Y) : q' x = -oppositeField (q (oppositeField x)) := by
  rw [← h.perturbation, oppositeField_oppositeField]

/-- Squares of derivatives along the frames. -/
theorem derivNormSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : ℕ) (f : Y → V) :
    MonopoleFloer.derivNormSq e' l f = MonopoleFloer.derivNormSq e l f := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    funext y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, show Manifold.frameDeriv e' i f = -Manifold.frameDeriv e i f from
      funext (h.frameDeriv i f), derivNormSq_neg]

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)

include he in
/-- The volumes of the frames. -/
theorem frameVolume : Manifold.frameVolume e' = Manifold.frameVolume e := by
  obtain rfl := h.frame
  exact frameVolume_neg_frame he

include he in
/-- The scalar product of pairs. -/
theorem fieldInner (x y : Field Y) :
    MonopoleFloer.fieldInner e' (oppositeField x) (oppositeField y) =
      MonopoleFloer.fieldInner e x y := by
  simp only [MonopoleFloer.fieldInner, h.frameVolume he, oppositeField, Pi.neg_apply, neg_mul_neg]

include he in
/-- The norms of pairs. -/
theorem fieldNorm (k : ℕ) (x : Field Y) :
    MonopoleFloer.fieldNorm e' k (oppositeField x) = MonopoleFloer.fieldNorm e k x := by
  have h1 (l : ℕ) (i : Fin 3) : MonopoleFloer.derivNormSq e l (fun p => (-x.1) p i) =
      MonopoleFloer.derivNormSq e l fun p => x.1 p i := derivNormSq_neg l fun p => x.1 p i
  simp only [MonopoleFloer.fieldNorm, h.frameVolume he, oppositeField, h.derivNormSq, h1]

include he in
/-- The norms of paths. -/
theorem pathNormNat (k : ℕ) (z : ℝ → Field Y) :
    MonopoleFloer.pathNormNat e' k (turnPath z) = MonopoleFloer.pathNormNat e k z := by
  simp only [MonopoleFloer.pathNormNat, timeDeriv_turnPath, turnPath, h.fieldNorm he]

include he in
/-- The pairing of paths. -/
theorem pathPairing (z w : ℝ → Field Y) :
    MonopoleFloer.pathPairing e' (turnPath z) (turnPath w) = MonopoleFloer.pathPairing e z w := by
  simp only [MonopoleFloer.pathPairing, turnPath, h.fieldInner he]

include he in
/-- The dual norms of paths. -/
theorem dualPathNorm (k : ℕ) (z : ℝ → Field Y) :
    MonopoleFloer.dualPathNorm e' k (turnPath z) = MonopoleFloer.dualPathNorm e k z := by
  have h1 (w : ℝ → Field Y) : tsupport (turnPath w) = tsupport w := by
    refine congrArg closure (ext fun t => not_congr ⟨fun h2 => ?_, fun h2 => ?_⟩)
    · rw [← oppositeField_oppositeField (w t)]
      exact (congrArg oppositeField h2).trans (by simp [oppositeField])
    · exact (congrArg oppositeField h2).trans (by simp [oppositeField])
  refine congrArg sSup (ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨w, hw, hs, hn, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w', w = turnPath w' := ⟨_, (turnPath_turnPath w).symm⟩
    rw [h1] at hs
    rw [h.pathNormNat he] at hn
    have hw' := hw.turn
    simp only [turnPath, oppositeField_oppositeField] at hw'
    exact ⟨w, hw', hs, hn, h.pathPairing he z w⟩
  · rintro ⟨w, hw, hs, hn, rfl⟩
    exact ⟨turnPath w, hw.turn, by rwa [h1], by rwa [h.pathNormNat he], (h.pathPairing he z w).symm⟩

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Derivatives of the perturbations. -/
theorem fieldDerivative {m : ℕ} (hs : Fin m → Field Y) (x : Field Y) :
    MonopoleFloer.fieldDerivative q' (fun i => oppositeField (hs i)) (oppositeField x) =
      -oppositeField (MonopoleFloer.fieldDerivative q hs x) := by
  induction m generalizing x with
  | zero => exact h.perturbation x
  | succ m ih =>
    have h1 (s : ℝ) : MonopoleFloer.fieldDerivative q' (Fin.tail fun i => oppositeField (hs i))
        (oppositeField x + s • oppositeField (hs 0)) =
          -oppositeField (MonopoleFloer.fieldDerivative q (Fin.tail hs) (x + s • hs 0)) := by
      rw [← ih]
      refine congrArg _ (Prod.ext ?_ rfl)
      show -x.1 + s • -(hs 0).1 = -(x.1 + s • (hs 0).1)
      rw [smul_neg, neg_add]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp only [fieldDerivative_succ, h1]
      simp [oppositeField]
    · simp only [fieldDerivative_succ, h1]
      simp [oppositeField]

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Derivatives of the perturbations on paths. -/
theorem slicewiseDerivative {m : ℕ} (hs : Fin m → ℝ → Field Y) (z : ℝ → Field Y) :
    MonopoleFloer.slicewiseDerivative q' (fun i => turnPath (hs i)) (turnPath z) =
      -turnPath (MonopoleFloer.slicewiseDerivative q hs z) :=
  funext fun t => h.fieldDerivative (fun i => hs i t) (z t)

include he' in
/-- **Smooth maps of Sobolev spaces.** -/
theorem extendsContinuously {k m : ℕ} {σ σ' : Fin m → (ℝ → Field Y) → ℝ}
    {l l' : (ℝ → Field Y) → ℝ} (hσ : ∀ i z, σ' i (turnPath z) = σ i z)
    (hl : ∀ z, l' (-turnPath z) = l z) (hq : ExtendsContinuously e q k σ l) :
    ExtendsContinuously e' q' k σ' l' := by
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := hq.1 (turnPath z) hz.turn
    refine ⟨C, fun hs hhs => ?_⟩
    have h1 := hC (fun i => turnPath (hs i)) fun i => (hhs i).turn
    rw [← hl, ← h.slicewiseDerivative] at h1
    simpa only [turnPath_turnPath, ← hσ] using h1
  · have h1 := hq.2 (fun i => turnPath (z i)) (fun i => (hz i).turn) ?_ ε hε
    · filter_upwards [h1] with p hp hs hhs
      have h2 := hp (fun i => turnPath (hs i)) fun i => (hhs i).turn
      have h3 (A B : ℝ → Field Y) : -turnPath (A - B) = -turnPath A - -turnPath B := by
        funext t
        show -oppositeField (A t - B t) = -oppositeField (A t) - -oppositeField (B t)
        rw [oppositeField_sub, neg_sub']
      rw [← hl, h3, ← h.slicewiseDerivative, ← h.slicewiseDerivative] at h2
      simpa only [turnPath_turnPath, ← hσ] using h2
    · refine hc.congr fun p => ?_
      rw [← h.symm.pathNormNat he']
      exact congrArg _ (funext fun t => oppositeField_sub _ _)

include he in
/-- The norms of functions on the cylinder. -/
theorem functionNormSq (c : ℝ → Y → ℝ) :
    MonopoleFloer.functionNormSq e' c = MonopoleFloer.functionNormSq e c := by
  simp only [MonopoleFloer.functionNormSq, h.frameVolume he, h.frameDeriv, neg_sq]

/-- The covariant norms of paths. -/
theorem covariantNormSq (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → Field Y) :
    MonopoleFloer.covariantNormSq he' u' c (fun t => -a t) (turnPath w) =
      MonopoleFloer.covariantNormSq he u c a w := by
  have h1 (t : ℝ) (y : Y) (i : Fin 3) : SeibergWitten.spinorDeriv he' u' y (-a t y) ((w t).2 y)
      (fun j => Manifold.frameDeriv e' j (w t).2 y) i =
        -SeibergWitten.spinorDeriv he u y (a t y) ((w t).2 y)
          (fun j => Manifold.frameDeriv e j (w t).2 y) i := by
    rw [← h.spinorDeriv he he']
    exact congrArg (fun d => SeibergWitten.spinorDeriv he' u' y (-a t y) ((w t).2 y) d i)
      (funext fun j => h.frameDeriv j _ y)
  have h2 (t : ℝ) (y : Y) (i : Fin 3) : deriv (fun s => -(w s).1 y i) t =
      -deriv (fun s => (w s).1 y i) t := deriv.fun_neg
  have h3 (t : ℝ) (y : Y) (i j : Fin 3) : Manifold.frameDeriv e' j (fun p => -(w t).1 p i) y =
      Manifold.frameDeriv e j (fun p => (w t).1 p i) y := by
    rw [h.frameDeriv, Manifold.frameDeriv, show (fun p => -(w t).1 p i) = -fun p => (w t).1 p i
      from rfl, mfderiv_neg]
    exact neg_neg _
  simp only [MonopoleFloer.covariantNormSq, h.frameVolume he, turnPath, oppositeField, Pi.neg_apply,
    h.direction he he', h1, h2, h3, neg_sq, norm_neg]

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- First derivatives of the perturbations. -/
theorem fieldDerivative_one (x w : Field Y) : MonopoleFloer.fieldDerivative q' ![w] x =
    -oppositeField (MonopoleFloer.fieldDerivative q ![oppositeField w] (oppositeField x)) := by
  rw [← h.fieldDerivative, oppositeField_oppositeField]
  refine congrArg (fun v => MonopoleFloer.fieldDerivative q' v x) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  exact (oppositeField_oppositeField w).symm

/-- **The opposite of a tame perturbation is tame.** -/
theorem isTame [T2Space Y] [CompactSpace Y] (hq : IsTame he u q) : IsTame he' u' q' where
  exists_gradient := by
    obtain ⟨f, hf, hf'⟩ := hq.exists_gradient
    refine ⟨fun x => -f (oppositeField x), fun g hg x hx => ?_, fun x w hx hw => ?_⟩
    · have h1 := hf g hg (oppositeField x) ⟨hx.1.neg, hx.2⟩
      rw [h.symm.gaugeField he' he] at h1
      exact congrArg Neg.neg h1
    · have h1 := (hf' (oppositeField x) (oppositeField w) ⟨hx.1.neg, hx.2⟩ ⟨hw.1.neg, hw.2⟩).neg
      have h2 : MonopoleFloer.fieldInner e' (q' x) w =
          -MonopoleFloer.fieldInner e (q (oppositeField x)) (oppositeField w) := by
        rw [← h.fieldInner he, oppositeField_oppositeField, h.apply_eq]
        simp only [MonopoleFloer.fieldInner, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
          inner_neg_left, neg_mul, Finset.sum_neg_distrib, mul_neg, ← neg_add, integral_neg]
      rw [h2]
      refine h1.congr_of_eventuallyEq
        (.of_forall fun s => congrArg (fun y => -f y) (Prod.ext ?_ rfl))
      show -(x.1 + s • w.1) = -x.1 + s • -w.1
      rw [smul_neg, neg_add]
  smooth n z hz := by
    have h1 := (hq.smooth n _ hz.turn).turn
    simp only [h.apply_eq]
    exact ⟨h1.1.neg, h1.2.neg⟩
  smooth_sobolev k hk m := h.extendsContinuously he' (fun _ _ => h.pathNormNat he _ _)
    (fun z => by rw [pathNormNat_neg, h.pathNormNat he]) (hq.smooth_sobolev k hk m)
  continuous_sobolev k hk := h.extendsContinuously he' (fun _ _ => h.pathNormNat he _ _)
    (fun z => by rw [pathNormNat_neg, h.pathNormNat he]) (hq.continuous_sobolev k hk)
  derivative_sobolev k hk j hj m := h.extendsContinuously he'
    (fun i z => by refine Fin.cases ?_ (fun i => ?_) i <;> exact h.pathNormNat he _ _)
    (fun z => by rw [pathNormNat_neg, h.pathNormNat he]) (hq.derivative_sobolev k hk j hj m)
  derivative_sobolev_dual k hk j hj m := h.extendsContinuously he'
    (fun i z => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact h.dualPathNorm he _ _
      · exact h.pathNormNat he _ _)
    (fun z => by rw [dualPathNorm_neg, h.dualPathNorm he]) (hq.derivative_sobolev_dual k hk j hj m)
  linear_bound := by
    obtain ⟨C, hC⟩ := hq.linear_bound
    refine ⟨C, fun x hx => ?_⟩
    have h1 := hC (oppositeField x) ⟨hx.1.neg, hx.2⟩
    rw [h.apply_eq, fieldNorm_neg, h.fieldNorm he, h.frameVolume he]
    exact h1
  covariant_bound c₀ a₀ hc₀ ha₀ := by
    obtain ⟨μ, hμ⟩ := hq.covariant_bound c₀ (fun t => -a₀ t) hc₀ ha₀.neg
    refine ⟨μ, fun c z hc hz => ?_⟩
    have h1 := hμ c (turnPath z) hc hz.turn
    have h2 : (fun t => -(turnPath z t).1) = fun t => (z t).1 := funext fun t => neg_neg _
    have h3 : (-turnPath fun t => q (turnPath z t)) = fun t => q' (z t) :=
      funext fun t => (h.apply_eq (z t)).symm
    have h4 : (turnPath fun t => ((turnPath z t).1 - -a₀ t, (turnPath z t).2)) =
        fun t => ((z t).1 - a₀ t, (z t).2) := funext fun t => Prod.ext (by
      show -(-(z t).1 - -a₀ t) = (z t).1 - a₀ t
      abel) rfl
    rw [← h.functionNormSq he, ← h.covariantNormSq he he', ← h.covariantNormSq he he',
      ← covariantNormSq_neg, h2, h3, h4] at h1
    simpa only [neg_neg] using h1
  continuous_slice x hx hc := by
    have h1 := hq.continuous_slice (fun i => oppositeField (x i))
      (fun i => ⟨(hx i).1.neg, (hx i).2⟩) (hc.congr fun p => by
        rw [← h.symm.fieldNorm he', oppositeField_sub])
    refine h1.congr fun p => ?_
    rw [← h.fieldNorm he, oppositeField_sub, h.apply_eq, h.apply_eq, ← fieldNorm_neg, neg_sub']
  derivative_slice x hx := by
    obtain ⟨C, hC⟩ := hq.derivative_slice (oppositeField x) ⟨hx.1.neg, hx.2⟩
    refine ⟨C, fun w hw => ?_⟩
    have h1 := hC (oppositeField w) ⟨hw.1.neg, hw.2⟩
    rwa [← h.fieldNorm he, ← fieldNorm_neg, ← h.fieldDerivative_one, ← h.fieldNorm he 1,
      oppositeField_oppositeField] at h1
  derivative_slice_continuous x hx hc ε hε := by
    filter_upwards [hq.derivative_slice_continuous (fun i => oppositeField (x i))
      (fun i => ⟨(hx i).1.neg, (hx i).2⟩) (hc.congr fun p => by
        rw [← h.symm.fieldNorm he', oppositeField_sub]) ε hε] with p hp w hw
    have h1 := hp (oppositeField w) ⟨hw.1.neg, hw.2⟩
    rwa [← h.fieldNorm he, ← fieldNorm_neg, oppositeField_sub, neg_sub', ← h.fieldDerivative_one,
      ← h.fieldDerivative_one, ← h.fieldNorm he 1, oppositeField_oppositeField] at h1

end AreOpposite

end MonopoleFloer
