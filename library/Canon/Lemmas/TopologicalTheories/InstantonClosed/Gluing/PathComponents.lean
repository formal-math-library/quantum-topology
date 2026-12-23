/-
Solutions of paths of frames and gradients in the components of the first frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationFlowField
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingVelocity

/-!
# Paths of frames and gradients in fixed components

In the components of the first frame the equation of a path of frames and gradients is a field
of connections depending on time.  If the frames are the first one and the gradients those of one
perturbation outside an interval of times, a solution of the field whose velocities decay
exponentially with all derivatives is a solution between critical points, and the velocity in
fixed components of every solution decays exponentially.

## Main definitions

* `FarTopology.InstantonClosed.componentsField`: the field.

## Main results

* `FarTopology.InstantonClosed.formVelocity_eq_componentsField_iff`: the equations agree.
* `FarTopology.InstantonClosed.tendsto_componentsField`: limits of the field.
* `FarTopology.InstantonClosed.exists_isPathSolution_of_decay`: the solution.
* `FarTopology.InstantonClosed.exists_norm_velocity_fixedComponents_le`: decay of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

variable (e F G) in
/-- The field of a path of frames and gradients in the components of the first frame. -/
def componentsField (t : ℝ) (B : Form M) : Form M :=
  matForm (symmMatrix e F t) (matForm (cofactorField e (F t)) (starCurvature e B + G t B))

/-- For interpolating data it is the field of their equation. -/
theorem componentsField_homotopy [MeasurableSpace M] [BorelSpace M] {e' : OrientedFrame o}
    {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
    (H : Homotopy P π P' π') :
    componentsField e H.frame H.baseGradient = continuationField H :=
  rfl

/-- The field is gauge covariant if the gradients are. -/
theorem componentsField_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (t : ℝ) {B : Form M}
    (hB : IsConnection B)
    (hG : G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x) :
    componentsField e F G t (gaugeTransform e g B) =
      fun a x => star (g x) * componentsField e F G t B a x * g x := by
  have h : starCurvature e (gaugeTransform e g B) + G t (gaugeTransform e g B) =
      fun a x => star (g x) * (starCurvature e B + G t B) a x * g x :=
    funext fun a => funext fun x => by
      simp only [Pi.add_apply, starCurvature_gaugeTransform e hg hB, hG, mul_add, add_mul]
  rw [componentsField, h, matForm_conj, matForm_conj]
  rfl

/-- **The equation in fixed components is that of the path of frames and gradients.** -/
theorem formVelocity_eq_componentsField_iff (hF : IsSmoothFramePath e F) {A : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (t : ℝ) :
    formVelocity (fixedComponents e F A) t = componentsField e F G t (fixedComponents e F A t) ↔
      formVelocity A t = pathField e F G t (A t) := by
  set c := fixedComponents e F A
  have hc : IsSmoothPath c := isSmoothPath_fixedComponents hF hA
  have hAc : ∀ s, A s = matForm (pathMatrix e F s) (c s) := fun s =>
    (fixedComponents_symm A s).symm
  have hvel : formVelocity A t = matForm (pathVelocity e F t) (A t) +
      matForm (pathMatrix e F t) (formVelocity c t) := by
    funext a x
    rw [show formVelocity A t a x = _ from
      ((hasDerivAt_matForm hF.smooth hc t a x).congr_of_eventuallyEq (f₁ := fun s => A s a x)
        (.of_forall fun s => congrFun (congrFun (hAc s) a) x)).deriv,
      Pi.add_apply, Pi.add_apply, hAc t, matForm_matForm]
    congr 1
    exact congrArg (fun T => matForm T (c t) a x) (funext fun y => by
      rw [pathVelocity, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
        (det_transition_pos e (F t) y).ne'.isUnit, Matrix.mul_one]
      rfl)
  have hfield : pathField e F G t (A t) = matForm (pathVelocity e F t) (A t) +
      matForm (pathMatrix e F t) (componentsField e F G t (c t)) := by
    rw [componentsField, matForm_transition_symm, matForm_add]
    have h := starCurvature_matForm_transition e (F t) (isConnection_matForm (F t) e (hA' t))
    rw [matForm_transition_symm] at h
    rw [pathField, add_assoc, h, pathGradient, inv_transition]
    rfl
  rw [hvel, hfield, add_right_inj]
  exact ⟨congrArg _, fun h => by
    simpa only [matForm_transition_symm] using congrArg (matForm (symmMatrix e F t)) h⟩

/-- **The field passes to limits** of connections converging with one derivative at a point, if
the gradients and the matrices of the frames do there. -/
theorem tendsto_componentsField_frames {ι : Type*} {l : Filter ι} {G₀ : ℝ → Form M → Form M}
    {Fₙ : ι → ℝ → OrientedFrame o} {Gₙ : ι → ℝ → Form M → Form M} (t : ℝ) (x : M)
    (hC : ∀ b c, Tendsto (fun n => cofactorField e (Fₙ n t) x b c) l
      (𝓝 (cofactorField e (F t) x b c)))
    (hS : ∀ a b, Tendsto (fun n => symmMatrix e (Fₙ n) t x a b) l (𝓝 (symmMatrix e F t x a b)))
    {B : ι → Form M} {L : Form M}
    (h0 : ∀ a, Tendsto (fun n => B n a x) l (𝓝 (L a x)))
    (h1 : ∀ k a, Tendsto (fun n => e.deriv k (B n a) x) l (𝓝 (e.deriv k (L a) x)))
    (hG : ∀ a, Tendsto (fun n => Gₙ n t (B n) a x) l (𝓝 (G₀ t L a x))) (a : Fin 3) :
    Tendsto (fun n => componentsField e (Fₙ n) (Gₙ n) t (B n) a x) l
      (𝓝 (componentsField e F G₀ t L a x)) := by
  have hcurv : ∀ c, Tendsto (fun n => starCurvature e (B n) c x) l
      (𝓝 (starCurvature e L c x)) := fun c => by
    simp only [starCurvature, Ring.lie_def]
    exact (((h1 _ _).sub (h1 _ _)).sub (tendsto_finsetSum _ fun k _ => (h0 k).const_smul _)).add
      (((h0 _).mul (h0 _)).sub ((h0 _).mul (h0 _)))
  simp only [componentsField, matForm, Pi.add_apply]
  exact tendsto_finsetSum _ fun b _ => (hS a b).smul
    (tendsto_finsetSum _ fun c _ => (hC b c).smul ((hcurv c).add (hG c)))

/-- The field of one path of frames passes to limits. -/
theorem tendsto_componentsField {ι : Type*} {l : Filter ι} {G₀ : ℝ → Form M → Form M}
    {Gₙ : ι → ℝ → Form M → Form M} (t : ℝ) (x : M) {B : ι → Form M} {L : Form M}
    (h0 : ∀ a, Tendsto (fun n => B n a x) l (𝓝 (L a x)))
    (h1 : ∀ k a, Tendsto (fun n => e.deriv k (B n a) x) l (𝓝 (e.deriv k (L a) x)))
    (hG : ∀ a, Tendsto (fun n => Gₙ n t (B n) a x) l (𝓝 (G₀ t L a x))) (a : Fin 3) :
    Tendsto (fun n => componentsField e F (Gₙ n) t (B n) a x) l
      (𝓝 (componentsField e F G₀ t L a x)) :=
  tendsto_componentsField_frames t x (fun _ _ => tendsto_const_nhds)
    (fun _ _ => tendsto_const_nhds) h0 h1 hG a

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element} {R : ℝ}
  (hFe : ∀ t, R ≤ |t| → F t = e) (hGe : ∀ t, R < |t| → G t = P.gradient π)

include hFe hGe in
/-- Outside the interval the field is that of the perturbation. -/
theorem pathField_of_lt_abs {t : ℝ} (ht : R < |t|) (A : Form M) :
    pathField e F G t A = vectorField P π A := by
  rw [pathField_congr (F' := fun _ => e) (G' := fun _ => P.gradient π)
    ((continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun s hs => hFe s hs.le)
    (hGe t ht), pathField, pathVelocity_const, matForm_zero, zero_add, vectorField]
  simp [pathGradient, transition_self_eq_one, matForm_one]

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

include hFe hGe in
/-- **A decaying path of fixed components is a solution between critical points.** -/
theorem exists_isPathSolution_of_decay (hF : IsSmoothFramePath e F) {L : ℝ → Form M}
    (hL : IsSmoothPath L) (hL' : ∀ t, IsConnection (L t))
    (hflow : ∀ t, formVelocity L t = componentsField e F G t (L t)) {δ : ℝ} (hδ : 0 < δ)
    {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P π,
      IsPathSolution e F G α β fun t => matForm (pathMatrix e F t) (L t) := by
  set A := fun t => matForm (pathMatrix e F t) (L t)
  have hA : IsSmoothPath A := isSmoothPath_matForm hF.smooth hL
  have hA' : ∀ t, IsConnection (A t) := fun t => isConnection_matForm e (F t) (hL' t)
  have hcomp : fixedComponents e F A = L := funext fun t =>
    matForm_transition_symm e (F t) (L t)
  have hmove : ∀ t, formVelocity A t = pathField e F G t (A t) := fun t =>
    (formVelocity_eq_componentsField_iff hF hA hA' t).1 (by rw [hcomp]; exact hflow t)
  have hC : ∀ j w, 0 ≤ C j w := fun j w => by
    obtain ⟨x⟩ : Nonempty M := inferInstance
    simpa using (norm_nonneg _).trans (hdec j w 0 0 x)
  have hout : ∀ j t, |R| + 1 ≤ |t| →
      formVelocity^[j] A t = formVelocity^[j] L t := fun j t ht =>
    have hev : ∀ᶠ s in 𝓝 t, A s = L s :=
      (continuous_abs.continuousAt.eventually
        (lt_mem_nhds (show R < |t| by linarith [le_abs_self R]))).mono fun s hs => by
          simp only [A, pathMatrix, hFe s hs.le, transition_self_eq_one, matForm_one]
    (eventually_formVelocity_iterate_eq hev j).self_of_nhds
  obtain ⟨α, hα, hαs⟩ := exists_end_atBot_of_decay (P := P) (π := π) hA hA'
    (b := -(|R| + 1)) hδ (fun t ht => (hmove t).trans (pathField_of_lt_abs hFe hGe
      (by linarith [le_abs_self R, neg_le_abs t]) _))
    fun j w => ⟨C j w, fun t ht i x => by
      rw [hout _ t (by linarith [neg_le_abs t])]
      refine (hdec j w t i x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC j w))
      nlinarith [neg_le_abs t, abs_nonneg R]⟩
  obtain ⟨β, hβ, hβs⟩ := exists_end_atTop_of_decay (P := P) (π := π) hA hA'
    (a := |R| + 1) hδ (fun t ht => (hmove t).trans (pathField_of_lt_abs hFe hGe
      (by linarith [le_abs_self R, le_abs_self t]) _))
    fun j w => ⟨C j w, fun t ht i x => by
      rw [hout _ t (by linarith [le_abs_self t])]
      refine (hdec j w t i x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC j w))
      nlinarith [le_abs_self t, abs_nonneg R]⟩
  exact ⟨α, hα, β, hβ, hA', hA, fun t a x => congrFun (congrFun (hmove t) a) x, hαs, hβs⟩

include hFe in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- **The velocity in fixed components of a solution decays exponentially.** -/
theorem exists_norm_velocity_fixedComponents_le (hF : IsSmoothFramePath e F) {α β : Form M}
    {A : ℝ → Form M} (h : IsPathSolution e F G α β A) :
    ∃ δ > 0, ∃ C : ℝ, ∀ t i x, ‖formVelocity (fixedComponents e F A) t i x‖ ≤
      C * Real.exp (-δ * |t|) := by
  have hc := isSmoothPath_formVelocity (isSmoothPath_fixedComponents hF h.2.1)
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.2.2.2.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.2.2.2.2
  obtain ⟨C₁, hC₁⟩ := h₁ 1 []
  obtain ⟨C₂, hC₂⟩ := h₂ 1 []
  have hv : ∀ (γ : Form M) t i x,
      e.iteratedDeriv [] ((timeDeriv^[1] (fun s => ((0 : M → ℍ[ℝ]), A s - γ)) t).2 i) x =
        formVelocity A t i x := fun γ t i x => by
    show deriv (fun s => A s i x - γ i x) t = _
    rw [deriv_sub_const]
    rfl
  set S := |R| + 1
  choose D hD using fun i => (isCompact_Icc (a := -S) (b := S)).prod
    (isCompact_univ (X := M)) |>.exists_bound_of_continuousOn (hc i).continuous.continuousOn
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, |C₁| + |C₂| + (∑ i, |D i|) * Real.exp (δ * S), fun t i x => ?_⟩
  have hE := (Real.exp_pos (-δ * |t|)).le
  have hD0 : 0 ≤ (∑ i, |D i|) * Real.exp (δ * S) := by positivity
  rcases le_or_gt |t| S with ht | ht
  · refine ((hD i (t, x) ⟨abs_le.1 ht, trivial⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |D i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))
  · have hev : ∀ᶠ s in 𝓝 t, fixedComponents e F A s = A s :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun s hs => by
        rw [fixedComponents, symmMatrix, hFe s (by linarith [le_abs_self R]),
          transition_self_eq_one]
        exact matForm_one _
    rw [show formVelocity (fixedComponents e F A) t = formVelocity A t from
      (eventually_formVelocity_iterate_eq hev 1).self_of_nhds]
    have hmono : ∀ {C d : ℝ}, δ ≤ d → C * Real.exp (-d * |t|) ≤ |C| * Real.exp (-δ * |t|) :=
      fun hd => mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg hd) (abs_nonneg _))) (Real.exp_pos _).le
        (abs_nonneg _)
    rcases le_total t 0 with h0 | h0
    · refine (hv α t i x ▸ (hC₁ t h0 x).2 i).trans ((hmono (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_right ?_ hE))
      linarith [abs_nonneg C₂]
    · refine (hv β t i x ▸ (hC₂ t h0 x).2 i).trans ((hmono (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_right ?_ hE))
      linarith [abs_nonneg C₁]

end FarTopology.InstantonClosed

end
