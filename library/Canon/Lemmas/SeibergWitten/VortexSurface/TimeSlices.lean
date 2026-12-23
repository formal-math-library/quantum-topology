/-
Two solutions near a rigid line are in a common slice at each time.
-/
import Canon.Lemmas.Analysis.PeriodicPhase
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TimePrimitive
import Canon.Lemmas.MonopoleFloer.Push.CoclosedFamilies
import Canon.Lemmas.MonopoleFloer.Push.CommonSlice
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions

/-!
# Slices at each time

Two solutions for small changes of a moving one-form are near the exact solution, up to gauge
transformations that depend slowly on the time.  There is a gauge transformation of the second one
after which the two solutions are in a common slice at each time: their difference is co-closed and
the scalar product of the spinors is real.  Then both are near the exact solution with their
derivatives, after one gauge transformation at each time.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_exists_slices`
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Set
open FarTopology.InstantonClosed (contMDiff_timeDeriv)
open SeibergWitten.VortexSurface
open SeibergWitten (direction spinorSMul)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- A map to the circle that moves with the time is a fixed one times a phase. -/
private theorem exists_eq_mul_exp {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {γ : ℝ × Y → ℂ}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ) (hγ1 : ∀ p, ‖γ p‖ = 1) :
    ∃ α : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => α p.1 p.2) ∧
      ∀ t q, γ (t, q) = γ (0, q) * exp (α t q * I) ∧
        |deriv (fun s => α s q) t| ≤ ‖deriv (fun s => γ (s, q)) t‖ := by
  have hm : ContDiff ℝ ∞ fun z : ℂ × ℂ => (starRingEnd ℂ z.1 * z.2).im :=
    imCLM.contDiff.comp ((conjCLE.contDiff.comp contDiff_fst).mul contDiff_snd)
  obtain ⟨α, hα, hα0, hαd⟩ := FarTopology.InstantonClosed.exists_timePrimitive
    (f := fun t q => (starRingEnd ℂ (γ (t, q)) * deriv (fun s => γ (s, q)) t).im) (g := 0)
      (hm.comp_contMDiff (hγ.prodMk_space (contMDiff_timeDeriv (F := fun t q => γ (t, q)) hγ)))
        contMDiff_const
  refine ⟨α, hα, fun t q => ⟨?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun s => γ (s, q) :=
      (hγ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    obtain ⟨θ, hθ, hθγ, hθd⟩ := PeriodicPhase.exists_phase isOpen_univ convex_univ h1.contDiffOn
      fun s _ => hγ1 (s, q)
    have h2 (s : ℝ) : HasDerivAt (fun s => θ s - α s q) 0 s := by
      have h3 := (((contDiffOn_univ.1 hθ).differentiable (by simp) s).hasDerivAt).sub (hαd s q)
      rwa [← fderiv_apply_one_eq_deriv, hθd s trivial 1, fderiv_apply_one_eq_deriv, sub_self] at h3
    have h3 := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
      (fun s => (h2 s).deriv) t 0
    rw [hα0, Pi.zero_apply, sub_zero, sub_eq_iff_eq_add] at h3
    rw [hθγ t trivial, hθγ 0 trivial, ← exp_add, h3]
    push_cast
    ring_nf
  · rw [(hαd t q).deriv]
    refine (abs_im_le_norm _).trans_eq ?_
    rw [norm_mul, RCLike.norm_conj, hγ1, one_mul]

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} (h : D.IsRigidLine w S b η x y z)
include h

/-- On the exact solution every sequence of times has a subsequence on which the pairs converge to
one with a spinor. -/
private theorem IsRigidLine.exists_subseq (t : ℕ → ℝ) : ∃ (x₀ : MonopoleFloer.Field D.Slice)
    (φ : ℕ → ℕ), IsSmoothField x₀ ∧ x₀.2 ≠ 0 ∧ StrictMono φ ∧
      ∀ k, Tendsto (fun n => fieldNorm D.frame k (z (t (φ n)) - x₀)) atTop (𝓝 0) := by
  have he := D.isLocalFrameOn
  have hz := h.isMovingLine.smooth
  have hzs := isSmoothField_slice hz
  have hx := h.isNondegenerate_left.1
  have hy := h.isNondegenerate_right.1
  obtain ⟨τ, φ, hφ, hτ⟩ := CompactSpace.tendsto_subseq fun n => (t n : EReal)
  induction τ with
  | bot => exact ⟨x, φ, hx.smooth, hx.spinor_ne_zero, hφ, fun k => ((tendsToField_iff he hzs
      hx.smooth).1 h.isMovingLine.tendsto_atBot k).comp (EReal.tendsto_coe_nhds_bot_iff.1 hτ)⟩
  | top => exact ⟨y, φ, hy.smooth, hy.spinor_ne_zero, hφ, fun k => ((tendsToField_iff he hzs
      hy.smooth).1 h.tendsto_atTop k).comp (EReal.tendsto_coe_nhds_top_iff.1 hτ)⟩
  | coe t₀ =>
    obtain ⟨c, hc, K, hK⟩ := h.exists_spinor_bounds
    refine ⟨z t₀, φ, hzs t₀, fun h0 => ?_, hφ, fun k => ?_⟩
    · obtain ⟨q, hq⟩ := (hK t₀).1
      rw [h0] at hq
      exact hc.not_ge (by simpa using hq)
    · have h1 : IsSmoothFamily fun t => z t - z t₀ :=
        ⟨hz.1.sub ((hzs t₀).1.comp contMDiff_snd), hz.2.sub ((hzs t₀).2.comp contMDiff_snd)⟩
      have h2 := ((continuous_fieldNorm_family he h1 k).tendsto t₀).comp (EReal.tendsto_coe.1 hτ)
      rwa [sub_self, fieldNorm_zero_right] at h2

/-- **Pairs in a common slice** near the exact solution, after one phase for each, are near it after
the first phase. -/
private theorem IsRigidLine.exists_fieldNorm_gaugeField_le {r : ℝ} (hr : 0 < r) : ∃ δ > 0,
    ∀ (t : ℝ) (v v' : MonopoleFloer.Field D.Slice) (f f' : D.Slice → ℝ),
      IsSmoothField v ∧ IsSmoothField v' → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' → fieldNorm D.frame 2
        (gaugeField D.isLocalFrameOn D.field (fun q => exp (f q * I)) v - z t) ≤ δ →
      fieldNorm D.frame 2
        (gaugeField D.isLocalFrameOn D.field (fun q => exp (f' q * I)) v' - z t) ≤ δ →
      orbitAdjoint D.isLocalFrameOn D.field 0 (v'.1 - v.1, 0) = 0 →
      spinorProduct D.isLocalFrameOn D.field v.2 v'.2 =
        ‖spinorProduct D.isLocalFrameOn D.field v.2 v'.2‖ →
      spinorProduct D.isLocalFrameOn D.field v.2 v'.2 ≠ 0 ∧ fieldNorm D.frame 2
        (gaugeField D.isLocalFrameOn D.field (fun q => exp (f q * I)) v' - z t) ≤ r := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  by_contra! H
  choose t v v' f f' hv hf hf' hvf hvf' hc hs hr' using fun n : ℕ =>
    H _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  obtain ⟨x₀, φ, hx₀, hx₀', hφ, hlim⟩ := h.exists_subseq t
  have hs' {v : MonopoleFloer.Field D.Slice} {f : D.Slice → ℝ} (hv : IsSmoothField v)
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      IsSmoothField (gaugeField he D.field (fun q => exp (f q * I)) v) := by
    simpa only [one_mul] using isSmoothField_gaugeField hdir (exp_mem_gaugeGroup hf 1) hv
  have h1 {v : ℕ → MonopoleFloer.Field D.Slice} {f : ℕ → D.Slice → ℝ}
      (hv : ∀ n, IsSmoothField (v n)) (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n))
      (h1 : ∀ n, fieldNorm D.frame 2
        (gaugeField he D.field (fun q => exp (f n q * I)) (v n) - z (t n)) ≤ 1 / (n + 1)) :
      Tendsto (fun n => fieldNorm D.frame 2
        (gaugeField he D.field (fun q => exp (f (φ n) q * I)) (v (φ n)) - x₀)) atTop (𝓝 0) :=
    squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => (fieldNorm_sub_le he (hs' (hv _) (hf _))
      (hzs _) hx₀ 2).trans (add_le_add_left (h1 _) _)) (by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add (hlim 2))
  obtain ⟨h2, h3⟩ := tendsto_gaugeField_of_common_slice (he := he) hu hu0 hx₀ hx₀' le_rfl
    (fun n => hv (φ n)) (fun n => hf (φ n)) (fun n => hf' (φ n)) (h1 (fun n => (hv n).1) hf hvf)
    (h1 (fun n => (hv n).2) hf' hvf') (fun n => hc (φ n)) fun n => hs (φ n)
  obtain ⟨n, h4, h5⟩ := (h3.and ((h2.add (hlim 2)).eventually_le_const (by simpa using hr))).exists
  refine (hr' (φ n) h4).not_ge ((fieldNorm_sub_le he (hs' (hv _).2 (hf _)) hx₀ (hzs _) 2).trans ?_)
  rwa [fieldNorm_sub_comm he hx₀ (hzs _)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0))
  {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
  (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × D.Slice => θ n p.1 p.2)
  (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
  (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0)
  {z' : Fin 2 → ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hz : ∀ i n, ∃ x' y', IsPerturbedLine D.isLocalFrameOn D.field
    (smallChange Q w (θ n) S (ε n)) x' y' (z' i n))
  (hzz : ∀ i, ∀ r > 0, ∀ᶠ n in atTop,
    IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' i n) z)
include hε hθ hθS hθ0 hz hzz

/-- A solution near the exact one is near it after a fixed gauge transformation and a slow phase,
and near it with its derivatives after another phase at each time. -/
private theorem IsRigidLine.eventually_exists_phase (i : Fin 2) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∃ (g : D.Slice → ℂ) (α : ℝ → D.Slice → ℝ),
      g ∈ gaugeGroup D.Slice ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × D.Slice => α p.1 p.2) ∧
      let v (t : ℝ) := gaugeField D.isLocalFrameOn D.field g (z' i n t)
      let a (t : ℝ) := gaugeField D.isLocalFrameOn D.field (fun q => exp (α t q * I)) (v t) - z t
      (∀ t q, |deriv (fun s => α s q) t| ≤ r ∧ ‖(a t).1 q‖ ≤ r ∧ ‖(a t).2 q‖ ≤ r) ∧
        ∀ t, ∃ f : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ fieldNorm D.frame 2
          (gaugeField D.isLocalFrameOn D.field (fun q => exp (f q * I)) (v t) - z t) ≤ δ := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hzs := isSmoothField_slice h.isMovingLine.smooth
  obtain ⟨c, hc, K, hK⟩ := h.exists_spinor_bounds
  obtain ⟨M, hM, hM'⟩ := exists_norm_sub_le_mul he
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm he
  set ρ := min (c / 2) (1 / (2 * (4 / c + M)))
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ c / 2 := min_le_left _ _
  have hρ2 : 2 * ((4 / c + M) * ρ) ≤ 1 := by
    have h1 : ρ ≤ 1 / (2 * (4 / c + M)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [hzz i (min r ρ) (lt_min hr hρ), h.eventually_exists_fieldNorm_le Q hε hθ hθS hθ0
    (.of_forall (hz i)) (hzz i) 2 (show 0 < min δ (ρ / (C + 1)) by positivity)]
      with n ⟨γ, hγ, hγn⟩ hn
  obtain ⟨_, _, hz'⟩ := hz i n
  obtain ⟨α, hα, hαγ⟩ := exists_eq_mul_exp hγ fun p => (hγn p.1 p.2).1
  have hγt (t : ℝ) : (fun q => γ (t, q)) ∈ gaugeGroup D.Slice :=
    ⟨hγ.comp (contMDiff_const.prodMk contMDiff_id), fun q => (hγn t q).1⟩
  have hexp {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun q => exp (f q * I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hαt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (α t) :=
    hα.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun q => γ (0, q), α, hγt 0, hα, fun t q => ⟨(hαγ t q).2.trans
    ((hγn t q).2.1.trans (min_le_left _ _)), ?_⟩, fun t => ?_⟩
  · beta_reduce
    rw [gaugeField_gaugeField hu0 (hexp (hαt t)) (hγt 0), ← funext fun q => (hαγ t q).1]
    exact (hγn t q).2.2.imp (·.trans (min_le_left _ _)) (·.trans (min_le_left _ _))
  · obtain ⟨k, hk, h1⟩ := hn t
    have h2 (q : D.Slice) := hC' _ (isSmoothField_sub (isSmoothField_gaugeField (he := he) hdir hk
      (isSmoothField_slice hz'.smooth t)) (hzs t)) q
    have h3 := (mul_le_mul_of_nonneg_left (h1.trans (min_le_right _ _)) hC)
    have h4 : C * (ρ / (C + 1)) ≤ ρ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨f, hf, h5⟩ := exists_small_phase (he := he) hu0 hM' hc hρ1 hρ2 (hK t).1 (hγt t) hk
      (fun q => (hγn t q).2.2.imp (·.trans (min_le_right _ _)) (·.trans (min_le_right _ _)))
      fun q => (h2 q).imp (·.trans (h3.trans h4)) (·.trans (h3.trans h4))
    have h6 := (hαt t).add hf
    refine ⟨_, h6, ?_⟩
    rw [gaugeField_gaugeField hu0 (hexp h6) (hγt 0)]
    refine (congrArg (fun g => fieldNorm D.frame 2 (gaugeField he D.field g (z' i n t) - z t))
      (funext fun q => ?_)).trans_le (h1.trans (min_le_left _ _))
    rw [(h5 q).1, (hαγ t q).1, mul_assoc, ← exp_add, Pi.add_apply]
    push_cast
    ring_nf

/-- **Slices at each time.**  Two solutions near the exact one are in a common slice at each time,
after a gauge transformation of the second one that depends smoothly on the time. -/
theorem IsRigidLine.eventually_exists_slices {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop,
    ∃ (g : Fin 2 → D.Slice → ℂ) (α β : ℝ → D.Slice → ℝ), (∀ i, g i ∈ gaugeGroup D.Slice) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × D.Slice => α p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × D.Slice => β p.1 p.2) ∧
      let v (t : ℝ) := gaugeField D.isLocalFrameOn D.field (g 0) (z' 0 n t)
      let v' (t : ℝ) := gaugeField D.isLocalFrameOn D.field
        (fun q => Complex.exp (β t q * Complex.I))
          (gaugeField D.isLocalFrameOn D.field (g 1) (z' 1 n t))
      let a (t : ℝ) := gaugeField D.isLocalFrameOn D.field
        (fun q => Complex.exp (α t q * Complex.I)) (v t) - z t
      (∀ t q, |deriv (fun s => α s q) t| ≤ r ∧ ‖(a t).1 q‖ ≤ r ∧ ‖(a t).2 q‖ ≤ r) ∧ ∀ t,
        (∀ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∫ q, ∑ k, (v' t - v t).1 q k *
          frameDeriv D.frame k f q ∂frameVolume D.frame = 0) ∧
        ∫ q, ⟪spinorSMul (direction D.isLocalFrameOn D.field q) Complex.I ((v t).2 q),
          (v' t).2 q⟫ ∂frameVolume D.frame = 0 ∧
        ∃ g' ∈ gaugeGroup D.Slice,
          fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g' (v t) - z t) ≤ r ∧
          fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g' (v' t) - z t) ≤ r := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field hu hu0
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨δ, hδ, hK⟩ := h.exists_fieldNorm_gaugeField_le hr
  filter_upwards [eventually_all.2 fun i =>
    h.eventually_exists_phase Q hε hθ hθS hθ0 hz hzz i hr (lt_min hr hδ)] with n hn
  choose g α hg hα hαg hf using hn
  have hexp {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun q => exp (f q * I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  set x' : Fin 2 → ℝ → MonopoleFloer.Field D.Slice := fun i t =>
    gaugeField he D.field (g i) (z' i n t)
  have hx' (i : Fin 2) : IsSmoothFamily (x' i) := by
    obtain ⟨_, _, h1⟩ := hz i n
    exact isSmoothFamily_gaugeField he hu hu0 h1.smooth (G := fun _ => g i)
      ((hg i).1.comp contMDiff_snd) fun _ => (hg i).2
  -- the second solution in the slices of the first one
  obtain ⟨ξ, hξ, hξc⟩ := exists_coclosed_family (he := he) hu hu0
    (a := fun t => (x' 1 t).1 - (x' 0 t).1) ((hx' 1).1.sub (hx' 0).1)
  have hξt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ξ t) :=
    hξ.comp (contMDiff_const.prodMk contMDiff_id)
  set W : ℝ → MonopoleFloer.Field D.Slice := fun t =>
    gaugeField he D.field (fun q => exp ((-1 * ξ t q : ℝ) * I)) (x' 1 t)
  have hW : IsSmoothFamily W := isSmoothFamily_gaugeField he hu hu0 (hx' 1)
    (G := fun t q => exp ((-1 * ξ t q : ℝ) * I)) ((show ContDiff ℝ ∞ fun s : ℝ =>
      exp ((-1 * s : ℝ) * I) from ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp).comp_contMDiff hξ) fun t q => norm_exp_ofReal_mul_I _
  set Z : ℝ → ℂ := fun t => spinorProduct he D.field (x' 0 t).2 (W t).2
  have hZ : ContDiff ℝ ∞ Z := contDiff_spinorProduct hu hu0 (hx' 0) hW
  have hWc (c t : ℝ) : gaugeField he D.field (fun q => exp ((c - ξ t q : ℝ) * I)) (x' 1 t) =
      gaugeField he D.field (fun _ => exp (c * I)) (W t) := by
    rw [gaugeField_gaugeField hu0 (const_mem_gaugeGroup (norm_exp_ofReal_mul_I c))
      (exp_mem_gaugeGroup (hξt t) (-1))]
    refine congrArg (fun g => gaugeField he D.field g (x' 1 t)) (funext fun q => ?_)
    rw [← exp_add]
    push_cast
    ring_nf
  have hWs (c t : ℝ) : spinorProduct he D.field (x' 0 t).2 (gaugeField he D.field
      (fun q => exp ((c - ξ t q : ℝ) * I)) (x' 1 t)).2 = exp (c * I) * Z t := by
    rw [hWc]
    exact spinorProduct_spinorSMul hu hu0 (isSmoothField_slice (hx' 0) t).2
      (isSmoothField_slice hW t).2 _
  have hW0 (c t : ℝ) : orbitAdjoint he D.field 0 ((gaugeField he D.field
      (fun q => exp ((c - ξ t q : ℝ) * I)) (x' 1 t)).1 - (x' 0 t).1, 0) = 0 := by
    rw [← hξc t, hWc, gaugeField_const,
      show W t = orbitPath he D.field (x' 1 t) (ξ t) (-1) from gaugeField_exp (hξt t) _ _]
    refine congrArg (fun a => orbitAdjoint he D.field 0 (a, 0)) (funext fun q => funext fun k => ?_)
    simp only [orbitPath, orbitDirection, Pi.sub_apply]
    ring
  have key (c t : ℝ) (hc : exp (c * I) * Z t = ‖exp (c * I) * Z t‖) : Z t ≠ 0 ∧
      ∃ k ∈ gaugeGroup D.Slice, fieldNorm D.frame 2 (gaugeField he D.field k (x' 0 t) - z t) ≤ r ∧
        fieldNorm D.frame 2 (gaugeField he D.field k (gaugeField he D.field
          (fun q => exp ((c - ξ t q : ℝ) * I)) (x' 1 t)) - z t) ≤ r := by
    have hc' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q => c - ξ t q := contMDiff_const.sub (hξt t)
    choose f hf hfz using fun i => hf i t
    have h1 := hK t (x' 0 t) (gaugeField he D.field (fun q => exp ((c - ξ t q : ℝ) * I)) (x' 1 t))
      (f 0) (fun q => f 1 q - (c - ξ t q)) ⟨isSmoothField_slice (hx' 0) t,
        isSmoothField_gaugeField hdir (hexp hc') (isSmoothField_slice (hx' 1) t)⟩ (hf 0)
        ((hf 1).sub hc') ((hfz 0).trans (min_le_right _ _)) ?_ (hW0 c t)
        ((hWs c t).trans (hc.trans (by rw [← hWs])))
    · exact ⟨fun h => h1.1 ((hWs c t).trans (by rw [h, mul_zero])), _, hexp (hf 0),
        (hfz 0).trans (min_le_left _ _), h1.2⟩
    · rw [gaugeField_gaugeField hu0 (hexp ((hf 1).sub hc')) (hexp hc')]
      refine (congrArg (fun g => fieldNorm D.frame 2 (gaugeField he D.field g (x' 1 t) - z t))
        (funext fun q => ?_)).trans_le ((hfz 1).trans (min_le_right _ _))
      rw [← exp_add]
      push_cast
      ring_nf
  -- the angle of the scalar product
  have hZ0 (t : ℝ) : Z t ≠ 0 := fun h1 => (key 0 t (by simp [h1])).1 h1
  obtain ⟨φ, hφ, hφZ, -⟩ := PeriodicPhase.exists_phase isOpen_univ convex_univ
    (h := fun t => ‖Z t‖⁻¹ • Z t) (((hZ.norm ℝ hZ0).inv fun t => norm_ne_zero_iff.2 (hZ0 t)).smul
      hZ).contDiffOn fun t _ => norm_smul_inv_norm (𝕜 := ℝ) (hZ0 t)
  have hφZ' (t : ℝ) : exp ((-φ t : ℝ) * I) * Z t = ‖Z t‖ := by
    have h1 := (inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hZ0 t))).1 (hφZ t trivial)
    rw [h1, real_smul, mul_left_comm, ← exp_add]
    simp
  refine ⟨g, α 0, fun t q => -φ t - ξ t q, hg, hα 0,
    ((contDiffOn_univ.1 hφ).neg.comp_contMDiff contMDiff_fst).sub hξ, fun t q => ?_,
      fun t => ⟨fun f hf => ?_, ?_, ?_⟩⟩
  · exact hαg 0 t q
  · have hc' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q => -φ t - ξ t q := contMDiff_const.sub (hξt t)
    have h1 := fieldInner_orbitDirection (he := he) hdir h0 (h := ((gaugeField he D.field
      (fun q => exp ((-φ t - ξ t q : ℝ) * I)) (x' 1 t)).1 - (x' 0 t).1, 0))
        ⟨(isSmoothField_gaugeField hdir (hexp hc') (isSmoothField_slice (hx' 1) t)).1.sub
          (isSmoothField_slice (hx' 0) t).1, contMDiff_const⟩ hf
    simp only [hW0, Pi.zero_apply, mul_zero, integral_zero, fieldInner, orbitDirection,
      inner_zero_right, zero_add, mul_assoc, ← Finset.mul_sum, integral_const_mul] at h1
    simpa [mul_comm] using h1
  · have h1 := congrArg im ((hWs (-φ t) t).trans (hφZ' t))
    simpa [spinorProduct, fieldInner] using h1
  · exact (key (-φ t) t (by rw [hφZ', norm_real, norm_norm])).2

end FurtherProofs.MonopoleKnot.SliceDatum
