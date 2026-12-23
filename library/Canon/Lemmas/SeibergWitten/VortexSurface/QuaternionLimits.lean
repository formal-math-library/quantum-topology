/-
Square integrable quaternionic fields over a cylinder which are moved, and their limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedTrajectories
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionField

/-!
# Limits of quaternionic fields

Quaternionic fields with compact support converge in mean square if they converge locally uniformly
and if their supports lie in one interval. We apply this to the further unknowns and equations of
the linearised monopole equations over a cylinder, which are concentrated at vortices.

## Main definition

* `SeibergWitten.VortexSurface.FunctionBorder.IsCompact`: functions with compact support.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.moveLp_quaternionLp`: moved fields.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_quaternionLp`: limits of fields.
* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_moveLp_borderField`,
  `FurtherProofs.MonopoleKnot.SliceDatum.continuous_quaternionLp_borderField`: unknowns and
  equations which are moved.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y]

namespace IsCompactPath

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → Y → E} (hf : IsCompactPath f)
include hf

/-- Moved fields. -/
theorem comp_add (c : ℝ) : IsCompactPath fun t => f (t + c) :=
  ⟨hf.1.comp ((continuous_fst.add_const c).prodMk continuous_snd),
    hf.2.comp_homeomorph ((Homeomorph.addRight c).prodCongr (.refl Y))⟩

theorem comp_sub (c : ℝ) : IsCompactPath fun t => f (t - c) := by
  simpa only [sub_eq_add_neg] using hf.comp_add (-c)

theorem exists_forall_eq_zero : ∃ L : ℝ, ∀ t, L < |t| → ∀ y, f t y = 0 := by
  obtain ⟨L, hL⟩ := hf.2.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  exact ⟨L, fun t ht y => image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2)
    (x := (t, y)) fun h => ht.not_ge (hL (t, y) h)⟩

end IsCompactPath

/-- Fields which are concentrated at vortices. -/
theorem IsCompactPath.borderField {φ h : ℝ → Y → ℍ[ℝ]} (hh : IsCompactPath h)
    (hφ : Continuous fun p : ℝ × Y => ‖φ p.1 p.2‖) (r : ℝ) :
    IsCompactPath (VortexSurface.borderField r φ h) :=
  hh.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
    (((((hφ.pow 2).sub continuous_const).div_const _).smul hh.1).prodMk continuous_const))
      fun t y h0 => by simp [VortexSurface.borderField, h0]

namespace FunctionBorder

variable {b c : FunctionBorder Y}

omit [TopologicalSpace Y] in
theorem move_zero : b.move 0 = b := by
  simp only [FunctionBorder.move, sub_zero]

omit [TopologicalSpace Y] in
theorem forall_equation_append {P : (ℝ → Y → ℍ[ℝ]) → Prop} (hb : ∀ j, P (b.equation j))
    (hc : ∀ j, P (c.equation j)) (j : Fin (b.append c).n) : P ((b.append c).equation j) := by
  refine j.addCases (fun j => ?_) fun j => ?_ <;>
    simp only [append, Fin.append_left, Fin.append_right]
  exacts [hb j, hc j]

variable (b) in
/-- The functions of `b` are continuous and have compact support. -/
def IsCompact : Prop := (∀ i, IsCompactPath (b.unknown i)) ∧ ∀ j, IsCompactPath (b.equation j)

theorem IsBounded.isCompact [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {K : ℝ}
    (hb : b.IsBounded e Ω K) : b.IsCompact :=
  ⟨fun i => (hb _ (.inl ⟨i, rfl⟩)).1.isCompactPath, fun j => (hb _ (.inr ⟨j, rfl⟩)).1.isCompactPath⟩

namespace IsCompact

theorem append (hb : b.IsCompact) (hc : c.IsCompact) : (b.append c).IsCompact := by
  constructor <;> refine fun i => i.addCases (fun i => ?_) fun i => ?_ <;>
    simp only [FunctionBorder.append, Fin.append_left, Fin.append_right]
  exacts [hb.1 i, hc.1 i, hb.2 i, hc.2 i]

theorem move (hb : b.IsCompact) (a : ℝ) : (b.move a).IsCompact :=
  ⟨fun i => (hb.1 i).comp_sub a, fun j => (hb.2 j).comp_sub a⟩

theorem double (hb : b.IsCompact) {w : Y → Fin 3 → ℝ} (hw : Continuous w) :
    (b.double w).IsCompact := by
  have h (i : Fin 2) {f : ℝ → Y → ℍ[ℝ]} (hf : IsCompactPath f) :
      IsCompactPath fun t y => if i = 0 then f t y else f t y * imQ (w y) := by
    split_ifs
    · exact hf
    · exact hf.of_eq_zero (hf.1.mul (continuous_imQ.comp (hw.comp continuous_snd)))
        fun t y h0 => by rw [h0, zero_mul]
  exact ⟨fun i => h _ (hb.1 i.divNat), fun j => h _ (hb.2 j.divNat)⟩

theorem exists_forall_eq_zero (hb : b.IsCompact) :
    ∃ L : ℝ, ∀ t, L < |t| → ∀ j y, b.equation j t y = 0 := by
  choose L hL using fun j => (hb.2 j).exists_forall_eq_zero
  obtain ⟨M, hM⟩ := (finite_range L).bddAbove
  exact ⟨M, fun t ht j => hL j t ((hM ⟨j, rfl⟩).trans_lt ht)⟩

end IsCompact

end FunctionBorder

end SeibergWitten.VortexSurface

namespace FurtherProofs.InstantonKnot.MetricFrame.End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Ψ : T.End J}

/-- The values of moved functions. -/
theorem moveLp_ae_eq (c : ℝ) {f : Lp W 2 Ψ.frame.cylinder.volume} {g : ℝ × Ψ.Slice → W}
    (hf : f =ᵐ[Ψ.frame.cylinder.volume] g) :
    Ψ.moveLp W c f =ᵐ[Ψ.frame.cylinder.volume] fun p => g (p.1 + c, p.2) := by
  have h := Ψ.frame.isIdentification_translate c
  filter_upwards [h.coeFn_lpEquiv rfl rfl f, h.ae_comp hf] with p h1 h2
  exact h1.trans (h2 (mem_univ p))

end FurtherProofs.InstantonKnot.MetricFrame.End

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {V W : ℝ → D.Slice → SpinorPair}

/-- **Moved fields** as square integrable fields. -/
theorem moveLp_quaternionLp (hV : IsCompactPath V) (c : ℝ) :
    D.moveLp c (D.quaternionLp V) = D.quaternionLp fun t => V (t + c) := by
  choose A hA using D.exists_isometry
  have hU : ∀ k κ q, D.pathEquiv (k, κ) q = A q.2 (extendedSection (k q.1, κ q.1) q.2) :=
    fun k κ q => hA q.2 q.1 k κ
  exact Lp.ext ((MetricFrame.End.moveLp_ae_eq (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) c
    (coeFn_quaternionLp hU hV)).trans (coeFn_quaternionLp hU (hV.comp_add c)).symm)

theorem quaternionLp_sub (hV : IsCompactPath V) (hW : IsCompactPath W) :
    D.quaternionLp (fun t y => V t y - W t y) = D.quaternionLp V - D.quaternionLp W := by
  rw [eq_sub_iff_add_eq, ← quaternionLp_add (hV.sub hW) hW]
  simp only [sub_add_cancel]

variable {ι : Type*} {l : Filter ι} {L r : ℝ}

/-- **Limits of fields** whose supports lie in one interval. -/
theorem tendsto_quaternionLp {V : ι → ℝ → D.Slice → SpinorPair} (hV : ∀ i, IsCompactPath (V i))
    (hW : IsCompactPath W) (hL : ∀ᶠ i in l, ∀ t y, L < |t| → V i t y = W t y)
    (h : ∀ p : ℝ × D.Slice, Tendsto (fun z : ι × (ℝ × D.Slice) => V z.1 z.2.1 z.2.2) (l ×ˢ 𝓝 p)
      (𝓝 (W p.1 p.2))) :
    Tendsto (fun i => D.quaternionLp (V i)) l (𝓝 (D.quaternionLp W)) := by
  let g (t : ℝ) (_ : D.Slice) : ℝ := max 0 (L + 1 - |t|)
  have hg : IsCompactPath g := by
    refine ⟨by fun_prop, HasCompactSupport.intro
      ((isCompact_Icc (a := -(L + 1)) (b := L + 1)).prod isCompact_univ) fun p hp => ?_⟩
    refine max_eq_left (sub_nonpos.2 (not_lt.1 fun h1 => hp ⟨?_, mem_univ _⟩))
    exact ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩
  have h1 : TendstoLocallyUniformly (fun i (p : ℝ × D.Slice) => V i p.1 p.2)
      (fun p => W p.1 p.2) l := tendstoLocallyUniformly_iff_forall_tendsto.2 fun p =>
    (((hW.1.tendsto p).comp tendsto_snd).prodMk_nhds (h p)).mono_right (nhds_le_uniformity _)
  have h2 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    ((isCompact_Icc (a := -L) (b := L)).prod isCompact_univ)).1 h1.tendstoLocallyUniformlyOn
  have hg0 : 0 ≤ pathMean D.frame g := Real.sqrt_nonneg _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hL, Metric.tendstoUniformlyOn_iff.1 h2 (ε / (pathMean D.frame g + 1))
    (by positivity)] with i h3 h4
  rw [dist_eq_norm, ← quaternionLp_sub (hV i) hW, norm_quaternionLp ((hV i).sub hW)]
  refine (hg.pathMean_le_mul D.isLocalFrameOn (c := ε / (pathMean D.frame g + 1)) (by positivity)
    fun t y => ?_).trans_lt ?_
  · rcases lt_or_ge L |t| with ht | ht
    · rw [h3 t y ht, sub_self, norm_zero]
      positivity
    · have h5 : 1 ≤ ‖g t y‖ := (by linarith : 1 ≤ L + 1 - |t|).trans
        ((le_max_right _ _).trans (le_abs_self _))
      rw [norm_sub_rev, ← dist_eq_norm]
      exact (h4 (t, y) ⟨abs_le.1 ht, mem_univ _⟩).le.trans
        (le_mul_of_one_le_right (by positivity) h5)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

/-- **Limits of fields which are concentrated at vortices.** -/
theorem tendsto_quaternionLp_borderField {φ h : ι → ℝ → D.Slice → ℍ[ℝ]}
    {φ' h' : ℝ → D.Slice → ℍ[ℝ]} (hφ : ∀ i, Continuous fun p : ℝ × D.Slice => ‖φ i p.1 p.2‖)
    (hφ' : Continuous fun p : ℝ × D.Slice => ‖φ' p.1 p.2‖) (hh : ∀ i, IsCompactPath (h i))
    (hh' : IsCompactPath h') (hL : ∀ᶠ i in l, ∀ t y, L < |t| → h i t y = 0 ∧ h' t y = 0)
    (h1 : ∀ p : ℝ × D.Slice, Tendsto (fun z : ι × (ℝ × D.Slice) => ‖φ z.1 z.2.1 z.2.2‖)
      (l ×ˢ 𝓝 p) (𝓝 ‖φ' p.1 p.2‖))
    (h2 : ∀ p : ℝ × D.Slice, Tendsto (fun z : ι × (ℝ × D.Slice) => h z.1 z.2.1 z.2.2)
      (l ×ˢ 𝓝 p) (𝓝 (h' p.1 p.2))) :
    Tendsto (fun i => D.quaternionLp (borderField r (φ i) (h i))) l
      (𝓝 (D.quaternionLp (borderField r φ' h'))) := by
  refine tendsto_quaternionLp (L := L) (fun i => (hh i).borderField (hφ i) r)
    (hh'.borderField hφ' r) (hL.mono fun i h3 t y ht => ?_) fun p => ?_
  · simp [borderField, h3 t y ht]
  · exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.tendsto _).comp
      ((((((h1 p).pow 2).sub_const r).div_const √r).smul (h2 p)).prodMk_nhds tendsto_const_nhds)

variable {φ φ' h : ℝ → D.Slice → ℍ[ℝ]} (hh : IsCompactPath h)
  (hφ : Continuous fun p : ℝ × D.Slice => ‖φ p.1 p.2‖)
include hh hφ

/-- **Moved unknowns and equations** in the limit. -/
theorem tendsto_moveLp_borderField (hφ' : Continuous fun p : ℝ × D.Slice => ‖φ' p.1 p.2‖)
    {e : ι → ℝ} (H : ∀ p : ℝ × D.Slice, Tendsto
      (fun z : ι × (ℝ × D.Slice) => ‖φ (z.2.1 + e z.1) z.2.2‖) (l ×ˢ 𝓝 p) (𝓝 ‖φ' p.1 p.2‖)) :
    Tendsto (fun i => D.moveLp (e i) (D.quaternionLp (borderField r φ fun t => h (t - e i)))) l
      (𝓝 (D.quaternionLp (borderField r φ' h))) := by
  obtain ⟨L, hL⟩ := hh.exists_forall_eq_zero
  have h1 (i : ι) : Continuous fun p : ℝ × D.Slice => ‖φ (p.1 + e i) p.2‖ :=
    hφ.comp ((continuous_fst.add_const (e i)).prodMk continuous_snd)
  have h2 := tendsto_quaternionLp_borderField (φ := fun i t => φ (t + e i)) (h := fun _ => h)
    (r := r) h1 hφ' (fun _ => hh) hh (.of_forall fun _ t y ht => ⟨hL t ht y, hL t ht y⟩) H
      fun p => (hh.1.tendsto p).comp tendsto_snd
  refine h2.congr fun i => ?_
  rw [moveLp_quaternionLp ((hh.comp_sub _).borderField hφ r)]
  refine congrArg D.quaternionLp (funext₂ fun t y => ?_)
  rw [borderField, borderField, add_sub_cancel_right]

theorem continuous_quaternionLp_borderField :
    Continuous fun s => D.quaternionLp (borderField r φ fun t => h (t - s)) := by
  obtain ⟨L, hL⟩ := hh.exists_forall_eq_zero
  refine continuous_iff_continuousAt.2 fun s => ?_
  refine tendsto_quaternionLp_borderField (L := L + |s| + 1) (fun _ => hφ) hφ hh.comp_sub
    (hh.comp_sub s) ?_ (fun p => (hφ.tendsto p).comp tendsto_snd) fun p => ?_
  · filter_upwards [Metric.ball_mem_nhds s one_pos] with s' hs' t y ht
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    exact ⟨hL _ (by linarith [abs_sub_abs_le_abs_sub t s', abs_sub_abs_le_abs_sub s' s]) y,
      hL _ (by linarith [abs_sub_abs_le_abs_sub t s]) y⟩
  · rw [← nhds_prod_eq]
    exact (hh.1.comp (by fun_prop : Continuous fun z : ℝ × (ℝ × D.Slice) =>
      (z.2.1 - z.1, z.2.2))).tendsto (s, p)

end FurtherProofs.MonopoleKnot.SliceDatum
