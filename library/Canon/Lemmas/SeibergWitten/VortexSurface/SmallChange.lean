/-
Moving one-forms with small further terms are tame perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FormFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Moving one-forms with small further terms

The perturbations of the equations for a moving one-form, with small further terms, are tame all at
once. They tend to the one-form, and after the one-form has come to rest they do not change.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.isTameFamily_smallChange`: the perturbations
  are tame.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_fieldNorm_smallChange_sub_le`,
  `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_smallChange`: they tend to the form.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.smallChange_eq_left`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.smallChange_eq_right`: the ends.
-/

open Filter Manifold MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Products of tame families with functions of the time that are constant for large times. -/
theorem IsTameFamily.smul_of_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {m : ℕ∞}
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u m p)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {R a b : ℝ} (ha : ∀ t ≤ -R, β t = a) (hb : ∀ t ≥ R, β t = b) :
    IsTameFamily he u m fun n t x => β t • p n t x := by
  refine hp.smul hu hu0 (β := fun _ => β) (β₀ := β) (fun _ => hβ) (fun k => ?_) fun k v hv _ =>
    ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hv⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)).exists_bound_of_continuousOn
    (hβ.continuous_iteratedDeriv k (mod_cast le_top)).continuousOn
  have key {s t c : ℝ} (hs : β =ᶠ[𝓝 s] fun _ => c) (ht : β =ᶠ[𝓝 t] fun _ => c) :
      iteratedDeriv k β t = iteratedDeriv k β s := by
    rw [hs.iteratedDeriv_eq, ht.iteratedDeriv_eq, iteratedDeriv_const, iteratedDeriv_const]
  have hl {s : ℝ} (hs : s < -R) : β =ᶠ[𝓝 s] fun _ => a :=
    (eventually_lt_nhds hs).mono fun t ht => ha t ht.le
  have hr {s : ℝ} (hs : R < s) : β =ᶠ[𝓝 s] fun _ => b :=
    (eventually_gt_nhds hs).mono fun t ht => hb t ht.le
  have hR := le_abs_self R
  have hR0 := abs_nonneg R
  refine ⟨C, fun _ t => ?_⟩
  rcases lt_or_ge t (-(|R| + 1)) with h | h
  · rw [key (s := -(|R| + 1)) (hl (by linarith)) (hl (by linarith))]
    exact hC _ ⟨le_rfl, by linarith⟩
  rcases lt_or_ge (|R| + 1) t with h' | h'
  · rw [key (s := |R| + 1) (hr (by linarith)) (hr (by linarith))]
    exact hC _ ⟨by linarith, le_rfl⟩
  exact hC t ⟨h, h'⟩

namespace SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} (h : D.IsRigidLine w S b η x y z)
  (Q : TameFamily D.isLocalFrameOn D.field E)
include h

omit [CompleteSpace E] in
/-- Before the one-form moves the perturbation does not change. -/
theorem IsRigidLine.smallChange_eq_left {ε : E × E} {θ : ℝ → D.Slice → Fin 3 → ℝ}
    (hθS : ∀ t, S ≤ |t| → θ t = 0) {t : ℝ} (ht : t ≤ -(S + 1)) : smallChange Q w θ S ε t =
      ((D.perturb (h.isTame (-S))).change Q ε.1).perturbation := by
  have hS := h.neg_half_le
  funext x
  rw [smallChange, h.eq_left (by linarith), hθS t (by rw [abs_of_neg] <;> linarith), add_zero,
    Real.smoothTransition.one_of_one_le (by linarith), one_smul,
    Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  rfl

omit [CompleteSpace E] in
/-- After the one-form moves the perturbation does not change. -/
theorem IsRigidLine.smallChange_eq_right {ε : E × E} {θ : ℝ → D.Slice → Fin 3 → ℝ}
    (hθS : ∀ t, S ≤ |t| → θ t = 0) {t : ℝ} (ht : S + 1 ≤ t) : smallChange Q w θ S ε t =
      ((D.perturb (h.isTame S)).change Q ε.2).perturbation := by
  have hS := h.neg_half_le
  funext x
  rw [smallChange, h.eq_right (by linarith), hθS t (by rw [abs_of_nonneg] <;> linarith), add_zero,
    Real.smoothTransition.one_of_one_le (x := t - S) (by linarith), one_smul,
    Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, zero_add]
  rfl

omit h in
/-- **The distance of the perturbations** from the moving one-form. -/
theorem exists_fieldNorm_smallChange_sub_le : ∃ C, 0 ≤ C ∧ ∀ {w θ : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
    {ε : E × E} {t : ℝ} {x' : MonopoleFloer.Field D.Slice},
    IsSmoothField ((θ t, 0) : MonopoleFloer.Field D.Slice) → IsSmoothField x' →
      fieldNorm D.frame 0 (smallChange Q w θ S ε t x' - (w t, 0)) ≤ fieldNorm D.frame 0 (θ t, 0) +
        C * ‖ε‖ * (√(∫ y, ‖x'.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) := by
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  refine ⟨|C| * 2, by positivity, fun {w θ S ε t x'} hθ hx' => ?_⟩
  set v := smoothTransition (-t - S) • ε.1 + smoothTransition (t - S) • ε.2 with hv
  have h1 : smallChange Q w θ S ε t x' - (w t, 0) = (θ t, 0) + Q.map v x' := by
    rw [smallChange, ← hv, add_sub_right_comm, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
  have h2 : ‖v‖ ≤ 2 * ‖ε‖ := by
    have h2 (s : ℝ) (ε' : E) : ‖smoothTransition s • ε'‖ ≤ ‖ε'‖ := by
      rw [norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg s)]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one s)
    linarith [norm_add_le (smoothTransition (-t - S) • ε.1) (smoothTransition (t - S) • ε.2),
      h2 (-t - S) ε.1, h2 (t - S) ε.2, norm_fst_le ε, norm_snd_le ε]
  rw [h1, mul_assoc |C|]
  refine (fieldNorm_add_le D.isLocalFrameOn 0 hθ (Q.isSmoothField v hx')).trans
    (add_le_add_right ((hC v x' hx').trans ?_) _)
  gcongr
  exact le_abs_self C

variable {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
  (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => θ n p.1 p.2)
  (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
  (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0)
include hε hθ hθ0

omit h in
/-- **The perturbations tend to the moving one-form.** -/
theorem tendsto_smallChange (t : ℝ) {x' : MonopoleFloer.Field D.Slice}
    (hx' : IsSmoothField x') : Tendsto (fun n => fieldNorm D.frame 0
      (smallChange Q w (θ n) S (ε n) t x' - (w t, 0))) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_fieldNorm_smallChange_sub_le Q
  have hθs (n : ℕ) : IsSmoothFamily fun t => ((θ n t, 0) : MonopoleFloer.Field D.Slice) :=
    ⟨hθ n, contMDiff_const⟩
  have h1 : Tendsto (fun n => fieldNorm D.frame 0 (θ n t, 0)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun r hr => .of_forall fun n => hr.trans_le (Real.sqrt_nonneg _),
      fun r hr => ?_⟩
    filter_upwards [hθ0.eventually_fieldNorm_le D.isLocalFrameOn hθs
      ⟨contMDiff_const, contMDiff_const⟩ (mem_univ t) (mem_univ (t + 1)) le_rfl 0 (half_pos hr)]
      with n hn
    simpa using (hn t ⟨le_rfl, by linarith⟩).trans_lt (half_lt_self hr)
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => hC (isSmoothField_slice (hθs n) t) hx') ?_
  simpa using h1.add ((hε.norm.const_mul C).mul_const
    (√(∫ y, ‖x'.2 y‖ ^ 2 ∂frameVolume D.frame) + 1))

include hθS

/-- **The moving one-forms with small further terms** are tame all at once. -/
theorem IsRigidLine.isTameFamily_smallChange : IsTameFamily D.isLocalFrameOn D.field ⊤
    fun n => smallChange Q w (θ n) S (ε n) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hS := h.neg_half_le
  have h0 {t : ℝ} (ht : t ≤ 0) := smoothTransition.zero_of_nonpos ht
  have h1 {t : ℝ} (ht : 1 ≤ t) := smoothTransition.one_of_one_le ht
  -- the part of the moving one-form that vanishes for large times
  let v (t : ℝ) : D.Slice → Fin 3 → ℝ :=
    w t - ((1 - smoothTransition t) • w (-S) + smoothTransition t • w S)
  have hw (t : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × D.Slice => w t p.2 := h.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_snd)
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × D.Slice => smoothTransition p.1 :=
    smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => v p.1 p.2 :=
    h.contMDiff_form.sub (((contMDiff_const.sub hχ).smul (hw (-S))).add (hχ.smul (hw S)))
  have h2 : IsTameFamily D.isLocalFrameOn D.field ⊤ fun _ t _ => (v t, 0) := by
    refine isTameFamily_form (Λ := ℝ) (isCompact_Icc (a := -(S + 2)) (b := S + 2))
      (tendsto_const_nhds (x := 0)) (b := fun _ => v) (hv.comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) fun _ t ht => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · simp [v, h0 (t := t) (by linarith), h.eq_left (t := t) (by linarith)]
    · simp [v, h1 (t := t) (by linarith), h.eq_right (t := t) (by linarith)]
  have h3 := ((isTameFamily_const (m := ⊤) he hu hu0 (h.isTame (-S))).smul_of_eq hu hu0
    (β := fun t => 1 - smoothTransition t) (R := 1) (a := 1) (b := 0)
      (contDiff_const.sub smoothTransition.contDiff)
        (fun t ht => by simp [h0 (t := t) (by linarith)]) fun t ht => by simp [h1 ht]).add hu hu0
          ((isTameFamily_const (m := ⊤) he hu hu0 (h.isTame S)).smul_of_eq hu hu0
            (β := smoothTransition) (R := 1) (a := 0) (b := 1) smoothTransition.contDiff
              (fun t ht => h0 (by linarith)) fun t ht => h1 ht)
  have h4 := ((Q.isTameFamily (m := ⊤) hu hu0 hε.fst_nhds).smul_of_eq hu hu0
    (β := fun t => smoothTransition (-t - S)) (R := S + 1) (a := 1) (b := 0)
      (smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))
        (fun t ht => h1 (by linarith)) fun t ht => h0 (by linarith)).add hu hu0
          ((Q.isTameFamily (m := ⊤) hu hu0 hε.snd_nhds).smul_of_eq hu hu0
            (β := fun t => smoothTransition (t - S)) (R := S + 1) (a := 0) (b := 1)
              (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
                (fun t ht => h0 (by linarith)) fun t ht => h1 (by linarith))
  convert ((h3.add hu hu0 h2).add hu hu0 (isTameFamily_form_of_tendsToPath hθ hθS hθ0)).add hu hu0
    h4 using 1
  funext n t x
  rw [smallChange, map_add, map_smul, map_smul]
  refine congrArg (· + _) (Prod.ext (funext fun y => ?_) ?_)
  · simp [v]
  · simp

end SliceDatum

end FurtherProofs.MonopoleKnot
