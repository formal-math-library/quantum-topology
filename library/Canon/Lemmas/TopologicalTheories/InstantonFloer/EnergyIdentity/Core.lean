/-
The perturbed Chern-Simons functional along paths of connections.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.InstantonFloer.Closed.ChernSimonsGauge
import Canon.Lemmas.InstantonFloer.ClosedConnection.Core

/-!
# Paths of connections and their velocities

* `FarTopology.InstantonClosed.IsSmoothPath`: a path of one-forms is smooth in time and point
  together.
* `FarTopology.InstantonClosed.formVelocity`: the derivative in time of a path of one-forms.
* `FarTopology.InstantonClosed.starCovCurl_self`: a connection enters its covariant rotation through
  curvature and bracket.
* `FarTopology.InstantonClosed.l2Inner_starCovCurl_comm`: the covariant rotation is symmetric.
* `FarTopology.InstantonClosed.integrable_inner_forms`: the inner product of two continuous forms is
  integrable.
* `FarTopology.InstantonClosed.hasDerivAt_chernSimons`: the first variation of the Chern-Simons
  functional along a path.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A path of one-forms is smooth in time and point together. -/
abbrev IsSmoothPath (A : ℝ → Form M) : Prop :=
  ∀ a, IsSmoothFamily fun t => A t a

/-- The derivative in time of a path of one-forms. -/
def formVelocity (A : ℝ → Form M) (t : ℝ) : Form M :=
  fun a x => deriv (fun s => A s a x) t

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth path has at each point the velocity as derivative in time. -/
theorem hasDerivAt_formVelocity {A : ℝ → Form M} (hA : IsSmoothPath A) (t : ℝ) (a : Fin 3)
    (x : M) : HasDerivAt (fun s => A s a x) (formVelocity A t a x) t :=
  ((contDiff_time (hA a) x).differentiable (by simp) t).hasDerivAt

/-- The velocity of a smooth path is a smooth path. -/
theorem isSmoothPath_formVelocity {A : ℝ → Form M} (hA : IsSmoothPath A) :
    IsSmoothPath (formVelocity A) :=
  fun a => contMDiff_timeDeriv (hA a)

/-- The velocity of a smooth path of connections is imaginary. -/
theorem isConnection_formVelocity {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (t : ℝ) : IsConnection (formVelocity A t) := fun a => by
  refine ⟨contMDiff_slice (isSmoothPath_formVelocity hA a) t, fun x => ?_⟩
  have h := (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_formVelocity hA t a x)
  have h' := h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s => by simp [Quaternion.inner_def, (hA' s a).2 x]))
  simpa [Quaternion.inner_def] using h'

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative in time of the curvature is the covariant rotation of the velocity. -/
theorem hasDerivAt_starCurvature {A : ℝ → Form M} (hA : IsSmoothPath A) (t : ℝ) (a : Fin 3)
    (x : M) :
    HasDerivAt (fun s => starCurvature e (A s) a x)
      (starCovCurl e (A t) (formVelocity A t) a x) t := by
  have hd : ∀ i j, HasDerivAt (fun s => e.deriv i (A s j) x)
      (e.deriv i (formVelocity A t j) x) t := fun i j => hasDerivAt_deriv_family e (hA j) i t x
  have hv : ∀ j, HasDerivAt (fun s => A s j x) (formVelocity A t j x) t :=
    fun j => hasDerivAt_formVelocity hA t j x
  have h := (((hd (a + 1) (a + 2)).sub (hd (a + 2) (a + 1))).sub
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
      (hv k).const_smul (Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x))).add
      (((hv (a + 1)).fun_mul (hv (a + 2))).sub ((hv (a + 2)).fun_mul (hv (a + 1))))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp only [starCovCurl, Ring.lie_def]
    abel
  · simp [starCurvature, Ring.lie_def]

/-- The curvature of a smooth path is a smooth path. -/
theorem isSmoothPath_starCurvature {A : ℝ → Form M} (hA : IsSmoothPath A) :
    IsSmoothPath fun t => starCurvature e (A t) := by
  intro a
  have hd : ∀ i j, IsSmoothFamily fun t x => e.deriv i (A t j) x :=
    fun i j => contMDiff_deriv_family e (hA j) i
  have hc : ∀ i j k, IsSmoothFamily fun (_ : ℝ) (x : M) =>
      Manifold.structureFunction e.isFrame i j k x := fun i j k =>
    (Manifold.contMDiff_structureFunction e.isFrame i j k).comp contMDiff_snd
  have hm : ∀ {f g : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → IsSmoothFamily g →
      IsSmoothFamily fun t x => f t x * g t x := fun hf hg =>
    contDiff_mul.comp_contMDiff (hf.prodMk_space hg)
  exact (((hd (a + 1) (a + 2)).sub (hd (a + 2) (a + 1))).sub
    (ContMDiff.sum fun k _ => (hc (a + 1) (a + 2) k).smul (hA k))).add
      ((hm (hA (a + 1)) (hA (a + 2))).sub (hm (hA (a + 2)) (hA (a + 1))))

/-- The invariance of the bracket behind the first variation, pointwise. -/
theorem sum_inner_variation (A b : Fin 3 → ℍ[ℝ]) (hA : ∀ a, (A a).re = 0)
    (hb : ∀ a, (b a).re = 0) :
    ∑ a, ⟪A a, ⁅b (a + 1), A (a + 2)⁆ + ⁅A (a + 1), b (a + 2)⁆⟫ =
      2 * ∑ a, ⟪b a, ⁅A (a + 1), A (a + 2)⁆⟫ := by
  simp only [Fin.sum_univ_three, Ring.lie_def, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
  simp [Quaternion.inner_def, hA, hb]
  ring

/-- A connection enters its covariant rotation through curvature and bracket. -/
theorem starCovCurl_self (A : Form M) (a : Fin 3) (x : M) :
    starCovCurl e A A a x = starCurvature e A a x + ⁅A (a + 1) x, A (a + 2) x⁆ := by
  simp only [starCovCurl, starCurvature, Ring.lie_def]
  abel

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- The covariant rotation is symmetric. -/
theorem l2Inner_starCovCurl_comm {A b c : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (hc : IsConnection c) :
    l2Inner e (starCovCurl e A b) c = l2Inner e b (starCovCurl e A c) := by
  have h := integral_inner_extendedHessian e A hA (0, b) (0, c) contMDiff_const
    (fun a => (hb a).1) contMDiff_const (fun a => (hc a).1)
  have h0 : ∀ i x, covDeriv e A 0 i x = 0 := fun i x => by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  simpa [pairInner, extendedHessian, h0, l2Inner] using h

omit [T2Space M] in
/-- The inner product of two continuous forms is integrable. -/
theorem integrable_inner_forms {f g : Form M} (hf : ∀ a, Continuous (f a))
    (hg : ∀ a, Continuous (g a)) :
    Integrable (fun x => ∑ a, ⟪f a x, g a x⟫) (Manifold.frameVolume e.toFun) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  exact (continuous_finsetSum _ fun a _ => (hf a).inner (hg a)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **The first variation of the Chern-Simons functional along a path.** -/
theorem hasDerivAt_chernSimons {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (t : ℝ) :
    HasDerivAt (fun s => chernSimons e (A s))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (starCurvature e (A t)) (formVelocity A t)) t := by
  set b := formVelocity A
  have hb := isSmoothPath_formVelocity hA
  set G : ℝ → Form M := fun s =>
    starCurvature e (A s) - (1 / 3 : ℝ) • fun a x => ⁅A s (a + 1) x, A s (a + 2) x⁆
  set G' : ℝ → Form M := fun s => starCovCurl e (A s) (b s) - (1 / 3 : ℝ) • fun a x =>
    ⁅b s (a + 1) x, A s (a + 2) x⁆ + ⁅A s (a + 1) x, b s (a + 2) x⁆
  have hcA : ∀ a, Continuous fun p : ℝ × M => A p.1 a p.2 := fun a => (hA a).continuous
  have hcb : ∀ a, Continuous fun p : ℝ × M => b p.1 a p.2 := fun a => (hb a).continuous
  have hcG : ∀ a, Continuous fun p : ℝ × M => G p.1 a p.2 := fun a => by
    refine (isSmoothPath_starCurvature e hA a).continuous.sub (Continuous.const_smul ?_ (1 / 3 : ℝ))
    simp only [Ring.lie_def]
    fun_prop
  have hcdb : ∀ i j, Continuous fun p : ℝ × M => e.deriv i (b p.1 j) p.2 :=
    fun i j => (contMDiff_deriv_family e (hb j) i).continuous
  have hcs : ∀ i j k, Continuous (Manifold.structureFunction e.isFrame i j k) := fun i j k =>
    (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous
  have hcG' : ∀ a, Continuous fun p : ℝ × M => G' p.1 a p.2 := fun a => by
    refine Continuous.sub ?_ (Continuous.const_smul ?_ (1 / 3 : ℝ))
    · simp only [starCovCurl, Ring.lie_def]
      fun_prop
    · simp only [Ring.lie_def]
      fun_prop
  have hpt : ∀ s a x, HasDerivAt (fun r => ⟪A r a x, G r a x⟫)
      (⟪A s a x, G' s a x⟫ + ⟪b s a x, G s a x⟫) s := fun s a x => by
    have hv : ∀ j, HasDerivAt (fun r => A r j x) (b s j x) s :=
      fun j => hasDerivAt_formVelocity hA s j x
    have hG : HasDerivAt (fun r => G r a x) (G' s a x) s := by
      refine ((hasDerivAt_starCurvature e hA s a x).sub
        ((((hv (a + 1)).fun_mul (hv (a + 2))).sub
          ((hv (a + 2)).fun_mul (hv (a + 1)))).const_smul (1 / 3 : ℝ))).congr_deriv ?_
        |>.congr_of_eventuallyEq (.of_forall fun r => ?_)
      · simp only [G', Pi.sub_apply, Pi.smul_apply, Ring.lie_def]
        congr 2
        abel
      · simp [G, Ring.lie_def]
    exact (hv a).inner ℝ hG
  have hint : HasDerivAt (fun s => ∫ x, ∑ a, ⟪A s a x, G s a x⟫ ∂Manifold.frameVolume e.toFun)
      (∫ x, ∑ a, (⟪A t a x, G' t a x⟫ + ⟪b t a x, G t a x⟫) ∂Manifold.frameVolume e.toFun) t :=
    hasDerivAt_integral_family e
      (fun s => continuous_finsetSum _ fun a _ => ((hcA a).comp (continuous_const.prodMk
        continuous_id)).inner ((hcG a).comp (continuous_const.prodMk continuous_id)))
      (f' := fun s x => ∑ a, (⟪A s a x, G' s a x⟫ + ⟪b s a x, G s a x⟫))
      (continuous_finsetSum _ fun a _ => ((hcA a).inner (hcG' a)).add ((hcb a).inner (hcG a)))
      (fun s x => HasDerivAt.fun_sum fun a _ => hpt s a x) t
  have hcslice : ∀ {f : ℝ → Form M}, (∀ a, Continuous fun p : ℝ × M => f p.1 a p.2) →
      ∀ a, Continuous (f t a) := fun hf a => (hf a).comp (continuous_const.prodMk continuous_id)
  have hb' := isConnection_formVelocity hA hA' t
  -- the pointwise algebra
  have halg : ∀ x, ∑ a, (⟪A t a x, G' t a x⟫ + ⟪b t a x, G t a x⟫) =
      2 * (∑ a, ⟪starCurvature e (A t) a x, b t a x⟫) +
        ((∑ a, ⟪starCovCurl e (A t) (b t) a x, A t a x⟫) -
          ∑ a, ⟪b t a x, starCovCurl e (A t) (A t) a x⟫) := by
    intro x
    have h := sum_inner_variation (fun a => A t a x) (fun a => b t a x)
      (fun a => (hA' t a).2 x) fun a => (hb' a).2 x
    simp only [G', G, Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right,
      starCovCurl_self, inner_add_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h ⊢
    simp only [real_inner_comm (b t _ x) (starCurvature e (A t) _ x),
      real_inner_comm (A t _ x) (starCovCurl e (A t) (b t) _ x)]
    linarith
  have hcurv : ∀ a, Continuous (starCurvature e (A t) a) := continuous_starCurvature e (hA' t)
  have hcurl : ∀ {B : Form M}, IsConnection B → ∀ a, Continuous (starCovCurl e (A t) B a) := by
    intro B hB a
    have h : ∀ i, Continuous (A t i) := fun i => (hA' t i).1.continuous
    have h' : ∀ i, Continuous (B i) := fun i => (hB i).1.continuous
    have h'' : ∀ i j, Continuous (e.deriv i (B j)) :=
      fun i j => (e.contMDiff_deriv i (hB j).1).continuous
    unfold starCovCurl
    simp only [Ring.lie_def]
    fun_prop
  have i1 := integrable_inner_forms e hcurv (hcslice (f := b) hcb)
  have i2 := integrable_inner_forms e (hcurl hb') (hcslice (f := A) hcA)
  have i3 := integrable_inner_forms e (hcslice (f := b) hcb) (hcurl (hA' t))
  have hsym : ∫ x, ∑ a, ⟪starCovCurl e (A t) (b t) a x, A t a x⟫ ∂Manifold.frameVolume e.toFun =
      ∫ x, ∑ a, ⟪b t a x, starCovCurl e (A t) (A t) a x⟫ ∂Manifold.frameVolume e.toFun :=
    l2Inner_starCovCurl_comm e (hA' t) hb' (hA' t)
  refine ((hint.const_mul (-(1 / (4 * Real.pi ^ 2)))).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun s => rfl)
  simp only [halg]
  have i23 : Integrable (fun x => (∑ a, ⟪starCovCurl e (A t) (b t) a x, A t a x⟫) -
      ∑ a, ⟪b t a x, starCovCurl e (A t) (A t) a x⟫) (Manifold.frameVolume e.toFun) := i2.sub i3
  rw [integral_add (i1.const_mul 2) i23, integral_const_mul, integral_sub i2 i3, hsym,
    sub_self, add_zero]
  unfold l2Inner
  ring

end FarTopology.InstantonClosed
