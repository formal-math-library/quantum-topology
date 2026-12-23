/-
Trajectories for the opposite orientation are solutions for a plug where its field does not move.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Tame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.Zeros

/-!
# Trajectories for a plug with a moving field

Let the field of a plug move in a small set. A trajectory for the opposite frame, read backwards,
solves the equations of the plug off this set. There the spinor is bounded, and so is the energy.

## Main definition and results

* `SeibergWitten.HeegaardPlug.derivSize_comp_neg`: the derivatives of a path read backwards.
* `SeibergWitten.HeegaardPlug.PlugField.IsPathOff`: solutions off a set.
* `SeibergWitten.HeegaardPlug.PlugField.eventually_isPathAt`: trajectories.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.MovingPath (derivSize)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Reverse

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivatives of a path read backwards, along the opposite frame. -/
theorem derivSize_comp_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ)
    (g : ℝ → Y → V) (t : ℝ) (y : Y) :
    derivSize (fun i x => -f i x) k (fun t => g (-t)) t y = derivSize f k g (-t) y := by
  have h1 (k : ℕ) (g : ℝ → Y → V) (t : ℝ) (y : Y) :
      derivSize f k (fun t y => -g t y) t y = derivSize f k g t y := by
    induction k generalizing g with
    | zero => exact norm_neg _
    | succ k ih =>
      have h2 (i : Option (Fin 3)) :
          pathDeriv f i (fun t y => -g t y) = fun t y => -pathDeriv f i g t y := by
        cases i with
        | none => exact funext₂ fun t y => deriv.fun_neg
        | some i =>
          funext t y
          change frameDeriv f i (-g t) y = _
          rw [frameDeriv, mfderiv_neg]
          rfl
      simp only [derivSize, h2, ih, norm_neg]
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have h2 (i : Option (Fin 3)) : pathDeriv (fun i x => -f i x) i (fun t => g (-t)) =
        fun t y => -pathDeriv f i g (-t) y := by
      cases i with
      | none => exact funext₂ fun t y => deriv_comp_neg (fun s => g s y) t
      | some i => exact funext₂ fun t y => map_neg (mfderiv (𝓡 3) 𝓘(ℝ, V) (g (-t)) y) (f i y)
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [h2]
    exact (ih fun t y => -pathDeriv f i g t y).trans (h1 k _ _ y)

end Reverse

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {d : M → Fin 3 → ℝ} {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A frame and the opposite one. -/
private theorem areOpposite_neg (w : M → Fin 3 → ℝ) : AreOpposite f (fun k x => -f k x)
    (fun x => ∑ k, d x k • f k x) (fun x => ∑ k, d x k • -f k x) (fun _ => (w, 0))
      fun _ => (w, 0) :=
  ⟨rfl, funext fun x => by simp, fun _ => Prod.ext (neg_neg _).symm neg_zero.symm⟩

/-- **Trajectories read backwards** solve the equations for the opposite frame. -/
theorem isPathAt_of_isFlowOn
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {r : ℝ} (hr : 0 < r)
    {v : ℝ → M → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field M}
    (hz : IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z) (t : ℝ)
    (y : M) : MovingPath.IsPathAt (FurtherProofs.PropertyP.isLocalFrameOn_neg_fun hf)
      (fun x => ∑ k, d x k • -f k x) (fun _ _ => 1) (fun t => v (-t)) r
        (fun t => (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2)) t y := by
  have hf' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun hf
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h1 : IsSmoothFamily fun t => oppositeField (z (-t)) :=
    ⟨(hz.1.1.comp hneg).neg, hz.1.2.comp hneg⟩
  have h2 (t : ℝ) : timeDeriv 1 (fun t => oppositeField (z (-t))) t =
      -oppositeField (timeDeriv 1 z (-t)) := by
    refine (congrFun (timeDeriv_turnPath 1 fun s => z (-s)) t).trans ?_
    simp only [MonopoleFloer.turnPath, timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) (funext fun y => deriv_comp_neg (fun s => (z s).2 y) t)
    exact congrArg Neg.neg (deriv_comp_neg (fun s => (z s).1 y) t)
  refine MovingPath.isPathAt_of_timeDeriv_eq (w := fun t => r • v (-t)) hr h1 (fun t => ?_)
    (.of_forall fun p => by simp)
  rw [h2, hz.2 (-t) trivial, (areOpposite_neg _).gradient hf hf', neg_neg]
  exact Prod.ext (neg_neg _) (neg_neg _)

/-- A stationary pair is a trajectory that does not move. -/
theorem isFlowOn_const {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    {u : (x : M) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field M → MonopoleFloer.Field M}
    {x : MonopoleFloer.Field M} (hx : IsStationary hf u q x) :
    IsFlowOn hf u (fun _ => q) univ fun _ => x := by
  refine ⟨⟨hx.smooth.1.comp contMDiff_snd, hx.smooth.2.comp contMDiff_snd⟩, fun t _ => ?_⟩
  rw [hx.gradient_eq_zero, neg_zero, timeDeriv_one]
  simp only [deriv_const]
  rfl

variable {S : Type*} [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  (F : PlugField o ι a b c thin T L) {A : Set M}

/-- The path `w` solves the equations of the plug off the set `A`, for the multiple `r` of its
field. Its spinor is bounded there, and its energy is at most `D * r`. -/
def PlugField.IsPathOff (A : Set M) (d : M → Fin 3 → ℝ) (D r : ℝ)
    (w : ℝ → MonopoleFloer.Field M) : Prop :=
  IsSmoothFamily w ∧ (∀ t, ∀ y ∉ A, LargeField.IsPathAt F.isFrame (fun y => F.vector (d y) y)
    F.field 0 r w t y ∧ ‖(w t).2 y‖ ≤ 2) ∧
      ∀ S, ∫ t in (-S)..S, ∫ y in Aᶜ, (‖imQ fun k => deriv (fun s => (w s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (w s).2 y) t‖ ^ 2) ∂frameVolume F.frame ≤ D * r

variable {F}

omit [T2Space M] in
/-- **Trajectories** for an opposite frame, read backwards, solve the equations of the plug where
frame and field are those of the plug. -/
theorem PlugField.isPathOff_of_isFlowOn (hA : IsClosed A) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfF : ∀ k, ∀ x ∉ A, f k x = -F.frame k x) {v : ℝ → M → Fin 3 → ℝ}
    (hv : ∀ t, ∀ x ∉ A, v t x = F.field x) {D r : ℝ} (hr : 0 < r) {z : ℝ → MonopoleFloer.Field M}
    (hz : IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z)
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r)
    (hB : ∀ t, ∀ y ∉ A, ‖(√r)⁻¹ • (z t).2 y‖ ≤ 2) :
    F.IsPathOff A d D r fun t => (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2) := by
  -- the opposite frame
  set f' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x := fun k x => -f k x
  have hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ :=
    FurtherProofs.PropertyP.isLocalFrameOn_neg_fun hf
  set u' : (x : M) → TangentSpace (𝓡 3) x := fun x => ∑ k, d x k • f' k x
  have hdd (x : M) : ∑ k, d x k ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hd1 x
  have hu' : direction hf' u' = d := funext fun x => direction_sum_smul hf' (hdd x)
  have hF : direction F.isFrame (fun y => F.vector (d y) y) = d :=
    funext fun x => direction_sum_smul F.isFrame (hdd x)
  have hzd := contDiff_of_isSmoothFamily hz.1
  set w : ℝ → MonopoleFloer.Field M := fun t => (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2)
  have h4 (t : ℝ) (y : M) : MovingPath.IsPathAt hf' u' (fun _ _ => 1) (fun t => v (-t)) r w t y :=
    isPathAt_of_isFlowOn hf hr hz t y
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  -- the plug
  have h6 : LargeField.IsSameOn hf' F.isFrame u' (fun y => F.vector (d y) y) F.field F.field Aᶜ :=
    ⟨hA.isOpen_compl, fun y hy k => by simp [f', hfF k y hy], fun y _ => by rw [hu', hF],
      fun _ _ => rfl⟩
  refine ⟨⟨(hz.1.1.comp hneg).neg,
    ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hz.1.2.comp hneg)⟩,
    fun t y hy => ⟨h6.isPathAt hy ⟨(h4 t y).smooth, ?_, (h4 t y).deriv_spinor⟩, hB _ y hy⟩,
    fun S => ?_⟩
  · filter_upwards [(h4 t y).deriv_form, (continuous_snd.tendsto (t, y)).eventually
      (hA.isOpen_compl.mem_nhds hy)] with p hp hpA k
    simp [hp, hv _ _ hpA]
  · have h7 (t : ℝ) (y : M) : ‖imQ fun k => deriv (fun s => (w s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (w s).2 y) t‖ ^ 2 =
          ‖(timeDeriv 1 z (-t)).2 y‖ ^ 2 + ∑ i, (timeDeriv 1 z (-t)).1 y i ^ 2 := by
      have h8 (k : Fin 3) : deriv (fun s => (w s).1 y k) t = (timeDeriv 1 z (-t)).1 y k := by
        have h9 := (hasDerivAt_pi.1 (((hzd y).1.differentiable (by simp)) (-t)).hasDerivAt k).deriv
        rw [timeDeriv_one]
        refine ((deriv_comp_neg (fun s => -(z s).1 y k) t).trans ?_).trans h9
        rw [deriv.fun_neg, neg_neg]
      have h9 : deriv (fun s => (w s).2 y) t = -((√r)⁻¹ • (timeDeriv 1 z (-t)).2 y) := by
        rw [timeDeriv_one]
        exact (deriv_comp_neg (fun s => (√r)⁻¹ • (z s).2 y) t).trans (congrArg _
          (deriv_fun_const_smul _ (((hzd y).2.differentiable (by simp)) (-t))))
      simp only [h8, h9, norm_neg, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hr.le, mul_inv_cancel_left₀ hr.ne', norm_sq_imQ]
      ring
    let J (t : ℝ) : ℝ := ∫ y in Aᶜ,
      (‖(timeDeriv 1 z t).2 y‖ ^ 2 + ∑ i, (timeDeriv 1 z t).1 y i ^ 2) ∂frameVolume f
    have h8 (t : ℝ) : 0 ≤ J t := integral_nonneg fun y => by positivity
    have h9 (t : ℝ) : J t ≤ fieldNorm f 0 (timeDeriv 1 z t) ^ 2 := by
      have h10 := isSmoothField_slice (isSmoothFamily_timeDeriv hz.1 1) t
      rw [fieldNorm_zero_sq]
      exact setIntegral_le_integral (integrable_frameVolume hf ((h10.2.continuous.norm.pow 2).add
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h10.1.continuous).pow 2)))
          (.of_forall fun y => by positivity)
    have h11 : frameVolume f' = frameVolume f := (areOpposite_neg (d := d) 0).frameVolume hf
    simp only [h7, ← h6.restrict_eq subset_rfl, h11]
    refine (intervalIntegral.integral_comp_neg J).trans_le ?_
    rw [neg_neg]
    rcases le_total 0 S with h10 | h10
    · have h11 : -S ≤ S := by linarith
      refine le_trans ?_ (hE _ _ h11)
      rw [intervalIntegral.integral_of_le h11, intervalIntegral.integral_of_le h11]
      exact integral_mono_of_nonneg (.of_forall h8) ((continuous_fieldNorm_sq hf
        (isSmoothFamily_timeDeriv hz.1 1) 0).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (.of_forall h9)
    · rw [intervalIntegral.integral_symm]
      have h11 : 0 ≤ D * r := by simpa using hE 0 0 le_rfl
      refine (neg_nonpos.2 ?_).trans h11
      exact intervalIntegral.integral_nonneg (h10.trans (neg_nonneg.2 h10)) fun t _ => h8 t

omit [T2Space M] in
/-- **Stationary pairs** for an opposite frame solve the equations of the plug where frame and field
are those of the plug. -/
theorem PlugField.isPathOff_of_isStationary (hA : IsClosed A) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfF : ∀ k, ∀ x ∉ A, f k x = -F.frame k x) {v : M → Fin 3 → ℝ}
    (hv : ∀ x ∉ A, v x = F.field x) {r : ℝ} (hr : 0 < r) {x : MonopoleFloer.Field M}
    (hx : IsStationary hf (fun x => ∑ k, d x k • f k x) (fun _ => (r • v, 0)) x)
    (hB : ∀ y ∉ A, ‖(√r)⁻¹ • x.2 y‖ ≤ 2) :
    F.IsPathOff A d 0 r fun _ => (-x.1, (√r)⁻¹ • x.2) := by
  have h0 (t : ℝ) : timeDeriv 1 (fun _ => x) t = 0 := by
    rw [timeDeriv_one]
    simp only [deriv_const]
    rfl
  exact isPathOff_of_isFlowOn hA hd1 hf hfF (fun _ => hv) hr (isFlowOn_const hx)
    (fun a b _ => by simp [h0, fieldNorm_zero_sq]) fun _ => hB

variable (F)

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The spinors of trajectories** for the opposite orientation are bounded where the field does
not move. -/
theorem PlugField.eventually_norm_spinor_le (hFA : F.handles ⊆ A)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ) :
    ∀ᶠ r in atTop, ∀ v, F.IsMotion A f κ v → ∀ z : ℝ → MonopoleFloer.Field M,
      IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
        ∀ t, ∀ y ∉ A, ‖(√r)⁻¹ • (z t).2 y‖ ≤ 2 := by
  have hf' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun hf
  have hu' : direction hf' (fun x => ∑ k, d x k • -f k x) = d :=
    funext fun x => direction_sum_smul hf' (by simpa only [dotProduct, ← sq] using hd1 x)
  obtain ⟨K, hK⟩ := MovingPath.exists_norm_sq_spinor_le_sqrt_of_moving (he := hf')
    (u := fun x => ∑ k, d x k • -f k x) (by rwa [hu']) (by rwa [hu']) κ
  have hr3 : Tendsto (fun r : ℝ => K * r ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K
  filter_upwards [eventually_ge_atTop 1, hr3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3))]
    with r hr hKr v hv z hz t y hy
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × M => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h7 := hK r hr (fun t => v (-t)) (hv.smooth.comp hneg)
    (fun t y => (derivSize_comp_neg 2 v t y).trans_le (hv.derivSize_le _ y)) _
      (isPathAt_of_isFlowOn hf (one_pos.trans_le hr) hz) (-t) y
  rw [neg_neg, hv.eq_field _ _ hy, F.dotProduct_self y fun h => hy (hFA h), Real.sqrt_one] at h7
  exact abs_le_of_sq_le_sq' (h7.trans (by linarith)) two_pos.le |>.2

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The spinors of trajectories** are bounded where frame and field are those of the plug, for all
members of a smooth family at once. -/
theorem PlugField.eventually_forall_norm_spinor_le (hFA : F.handles ⊆ A)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {G : ℝ → ExactField o}
    (hG : LargeField.IsFrameFamily fun s => (G s).frame)
    (hG' : IsSmoothFunctionFamily fun s => (G s).field) {Ω : Set ℝ} (hΩ : IsCompact Ω)
    (hv : ∀ s ∈ Ω, ∀ x ∉ A, (G s).field x = F.field x) :
    ∀ᶠ r in atTop, ∀ s ∈ Ω, ∀ (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun k x => -(G s).frame k x) univ) (z : ℝ → MonopoleFloer.Field M),
        IsFlowOn hf (fun x => ∑ k, d x k • -(G s).frame k x) (fun _ _ => (r • (G s).field, 0))
          univ z → ∀ t, ∀ y ∉ A, ‖(√r)⁻¹ • (z t).2 y‖ ≤ 2 := by
  have hdd (x : M) : ∑ k, d x k ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hd1 x
  have hdir (s : ℝ) : direction (G s).isFrame (fun x => (G s).vector (d x) x) = d :=
    funext fun x => direction_sum_smul (G s).isFrame (hdd x)
  obtain ⟨K, -, hK⟩ := LargeField.exists_norm_sq_spinor_le_sqrt_family (Λ := ℝ)
    (he := fun s => (G s).isFrame) (u := fun s x => (G s).vector (d x) x) (b := fun _ _ => 0) hG
    (fun s => by rwa [hdir s]) (fun s => by rwa [hdir s]) hΩ hG'
    (LargeField.isSmoothFunctionFamily_const contMDiff_const)
  have hr3 : Tendsto (fun r : ℝ => K * r ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K
  filter_upwards [eventually_ge_atTop 1, hr3.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3))]
    with r hr hKr s hs hf z hz t y hy
  have hf' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun hf
  have hu' : direction hf' (fun x => ∑ k, d x k • - -(G s).frame k x) = d :=
    funext fun x => direction_sum_smul hf' (hdd x)
  have h1 := isPathAt_of_isFlowOn (v := fun _ => (G s).field) hf (one_pos.trans_le hr) hz
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x =>
    √((G s).field x ⬝ᵥ (G s).field x)) (by
      have := (G s).contMDiff.continuous
      exact (this.dotProduct this).sqrt.continuousOn)
  obtain ⟨B, hB⟩ := MovingPath.exists_norm_sq_spinor_le_of_moving (he := hf')
    (u := fun x => ∑ k, d x k • - -(G s).frame k x) (by rwa [hu']) (by rwa [hu']) C
  have h2 := hB r hr (fun _ => (G s).field) (fun _ x => (le_abs_self _).trans (hC x trivial)) _ h1
  have h3 : LargeField.IsSameOn hf' (G s).isFrame (fun x => ∑ k, d x k • - -(G s).frame k x)
      (fun x => (G s).vector (d x) x) (G s).field (G s).field univ :=
    ⟨isOpen_univ, fun y _ k => by simp, fun y _ => by rw [hu', hdir], fun _ _ => rfl⟩
  have h4 (t : ℝ) (y : M) := h3.isPathAt (t := t) (mem_univ y) (r := r) (b := fun _ => 0)
    ⟨(h1 t y).smooth, by simpa using (h1 t y).deriv_form, (h1 t y).deriv_spinor⟩
  have h5 := hK s hs r hr _ (√B) ⟨(h4 0 y).smooth, fun t y k =>
    (h4 t y).deriv_form.self_of_nhds k, fun t y => (h4 t y).deriv_spinor.self_of_nhds⟩
      (fun t y => Real.le_sqrt_of_sq_le (h2 t y)) (-t) y
  rw [hv s hs y hy, F.dotProduct_self y fun h => hy (hFA h), Real.sqrt_one, neg_neg] at h5
  exact abs_le_of_sq_le_sq' (h5.trans (by linarith)) two_pos.le |>.2

/-- **Trajectories** for the opposite orientation, read backwards, solve the equations of the plug
where the field does not move. -/
theorem PlugField.eventually_isPathAt (hA : IsClosed A) (hFA : F.handles ⊆ A)
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ D : ℝ) :
    ∀ᶠ r in atTop, ∀ v, F.IsMotion A f κ v → ∀ z : ℝ → MonopoleFloer.Field M,
      IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * r) →
          F.IsPathOff A d D r fun t => (-(z (-t)).1, (√r)⁻¹ • (z (-t)).2) := by
  filter_upwards [F.eventually_norm_spinor_le hFA hd hd1 hf κ, eventually_gt_atTop 0]
    with r h hr v hv z hz hE
  exact isPathOff_of_isFlowOn hA hd1 hf hv.frame_eq hv.eq_field hr hz hE (h v hv z hz)

end SeibergWitten.HeegaardPlug
