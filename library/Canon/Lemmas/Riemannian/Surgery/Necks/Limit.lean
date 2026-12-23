/-
Necks from convergence to the round cylinder, and their recentring.
-/
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Necks from convergence to the cylinder

* `Riemannian.Surgery.IsNeck.dilate`: a neck may be recentred at any of its spheres, at the cost
  of the length that is cut off.
* `Riemannian.Surgery.eventually_isNeck_of_tendstoNear`: maps that are eventually embeddings of
  the shell of width `1/ε` and pull the rescaled metrics back to forms converging to the cylinder
  with all derivatives are eventually necks of quality `ε`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

variable {n : ℕ}

section Dilate

variable {c : ℝ}

/-- A dilation moves the shell within the larger one. -/
theorem smul_mem_shell {L L' : ℝ} (hc : 0 < c) (hL : L' + |Real.log c| ≤ L) {x : Space n}
    (hx : x ∈ shell n L') : c • x ∈ shell n L := by
  obtain ⟨h1, h2⟩ := abs_le.1 (le_refl |Real.log c|)
  have hn : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  constructor
  · rw [hn]
    calc Real.exp (-L) ≤ Real.exp (Real.log c + -L') := Real.exp_le_exp.2 (by linarith)
      _ = c * Real.exp (-L') := by rw [Real.exp_add, Real.exp_log hc]
      _ < c * ‖x‖ := mul_lt_mul_of_pos_left hx.1 hc
  · rw [hn]
    calc c * ‖x‖ < c * Real.exp L' := mul_lt_mul_of_pos_left hx.2 hc
      _ = Real.exp (Real.log c + L') := by rw [Real.exp_add, Real.exp_log hc]
      _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

/-- **Recentring a neck.** Composed with the dilation by `c`, a neck is one of the same scale and
of every quality `ε'` at least its own with `1/ε' + |log c| ≤ 1/ε`. -/
theorem IsNeck.dilate {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {ε ε' Q : ℝ} {φ : Space 3 → M} (h : IsNeck g ε Q φ) (hc : 0 < c) (hε' : 0 < ε')
    (hL : ε'⁻¹ + |Real.log c| ≤ ε⁻¹) : IsNeck g ε' Q fun x => φ (c • x) := by
  have hεε : ε ≤ ε' := (inv_le_inv₀ hε' h.quality_pos).1 (by linarith [abs_nonneg (Real.log c)])
  have hmaps : MapsTo (fun x : Space 3 => c • x) (shell 3 ε'⁻¹) (shell 3 ε⁻¹) :=
    fun x hx => smul_mem_shell hc hL hx
  refine ⟨hε', h.scale_pos, h.contMDiffOn.comp (contDiff_const_smul c).contMDiff.contMDiffOn hmaps,
    fun x hx y hy hxy => smul_right_injective (Space 3) hc.ne' (h.injOn (hmaps hx) (hmaps hy) hxy),
    fun j hj x hx => ?_⟩
  let e : Space 3 ≃L[ℝ] Space 3 := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne')
  have he : ∀ z, e z = c • z := fun z => rfl
  set F := fun z => Q • pullback g φ z - cylinder z
  have heq : (fun z => Q • pullback g (fun x => φ (c • x)) z - cylinder z) =ᶠ[𝓝 x]
      fun z => c ^ 2 • (F ∘ e) z := by
    filter_upwards [(isOpen_shell 3 _).mem_nhds hx] with z hz
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ (c • z) :=
      ((h.contMDiffOn _ (hmaps hz)).contMDiffAt
        ((isOpen_shell 3 _).mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
    have hp : pullback g (fun x => φ (c • x)) z = c ^ 2 • pullback g φ (c • z) := by
      have hder : HasMFDerivAt (𝓡 3) (𝓡 3) (fun x => φ (c • x)) z
          ((mfderiv (𝓡 3) (𝓡 3) φ (c • z)).comp (c • ContinuousLinearMap.id ℝ (Space 3))) :=
        hd.hasMFDerivAt.comp z ((hasFDerivAt_id z).const_smul c).hasMFDerivAt
      let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) φ (c • z)
      let B : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := g.inner (φ (c • z))
      have hA : (mfderiv (𝓡 3) (𝓡 3) (fun x => φ (c • x)) z : Space 3 →L[ℝ] Space 3) =
          A.comp (c • ContinuousLinearMap.id ℝ (Space 3)) := hder.mfderiv
      ext u v
      show B ((mfderiv (𝓡 3) (𝓡 3) (fun x => φ (c • x)) z : Space 3 →L[ℝ] Space 3) u)
          ((mfderiv (𝓡 3) (𝓡 3) (fun x => φ (c • x)) z : Space 3 →L[ℝ] Space 3) v) =
        c ^ 2 * B (A u) (A v)
      rw [hA]
      show B (A (c • u)) (A (c • v)) = c ^ 2 * B (A u) (A v)
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    simp only [Function.comp_apply, he, F, smul_sub, sq_smul_cylinder_smul hc.ne', hp,
      smul_comm Q (c ^ 2)]
  have hj' : (j : ℝ) ≤ ε⁻¹ := by linarith [abs_nonneg (Real.log c)]
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  let k : (Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) ≃L[ℝ] Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (c ^ 2) (pow_ne_zero 2 hc.ne'))
  have h1 : ‖iteratedFDeriv ℝ j (fun z => c ^ 2 • (F ∘ e) z) x‖ ≤
      c ^ (2 + j) * ‖iteratedFDeriv ℝ j F (c • x)‖ := by
    rw [show (fun z => c ^ 2 • (F ∘ e) z) = k ∘ (F ∘ e) from rfl,
      ContinuousLinearEquiv.iteratedFDeriv_comp_left]
    have h2 : ‖iteratedFDeriv ℝ j (F ∘ e) x‖ ≤ c ^ j * ‖iteratedFDeriv ℝ j F (c • x)‖ := by
      rw [← iteratedFDerivWithin_univ, show (univ : Set (Space 3)) = e ⁻¹' univ from rfl,
        e.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (mem_univ _) j,
        iteratedFDerivWithin_univ, he]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine ((iteratedFDeriv ℝ j F (c • x)).le_opNorm _).trans_eq ?_
      simp only [ContinuousLinearEquiv.coe_coe, he, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    have := (iteratedFDeriv ℝ j (F ∘ e) x).le_opNorm v
    calc ‖(k.toContinuousLinearMap.compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (F ∘ e) x)) v‖
        = c ^ 2 * ‖iteratedFDeriv ℝ j (F ∘ e) x v‖ :=
          (norm_smul (c ^ 2) _).trans (by rw [Real.norm_eq_abs, abs_of_pos (pow_pos hc 2)]; rfl)
      _ ≤ c ^ 2 * ((c ^ j * ‖iteratedFDeriv ℝ j F (c • x)‖) * ∏ i, ‖v i‖) :=
          mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right h2
            (Finset.prod_nonneg fun i _ => norm_nonneg _))) (by positivity)
      _ = _ := by rw [pow_add]; ring
  calc _ ≤ ‖x‖ ^ (2 + j) * (c ^ (2 + j) * ‖iteratedFDeriv ℝ j F (c • x)‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖c • x‖ ^ (2 + j) * ‖iteratedFDeriv ℝ j F (c • x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow]; ring
    _ ≤ ε := h.close j hj' _ (hmaps hx)
    _ ≤ ε' := hεε

end Dilate

universe u

variable {ι : Type*} {l : Filter ι} {M : ι → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Space n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {Q : ι → ℝ} {φ : ∀ i, Space n → M i}

/-- **Necks from convergence.** Maps that are eventually embeddings of the shell of width `1/ε`,
and pull the rescaled metrics back to forms that tend to the cylinder with all derivatives near
every point but the origin, are eventually necks of quality `ε`. -/
theorem eventually_isNeck_of_tendstoNear (hQ : ∀ᶠ i in l, 0 < Q i) {ε : ℝ}
    (hemb : ∀ᶠ i in l,
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (φ i) (shell n ε⁻¹) ∧ InjOn (φ i) (shell n ε⁻¹))
    (hlim : ∀ z : Space n, z ≠ 0 →
      SmoothConvergence.TendstoNear l (fun i y => Q i • pullback (g i) (φ i) y) cylinder z)
    (hε : 0 < ε) : ∀ᶠ i in l, IsNeck (g i) ε (Q i) (φ i) := by
  set L := ε⁻¹
  set K : Set (Space n) := {z | Real.exp (-L) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp L}
  have hK : IsCompact K := (isCompact_closedBall (0 : Space n) (Real.exp L)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun z hz => mem_closedBall_zero_iff.2 hz.2
  have hK0 : ∀ z ∈ K, z ≠ 0 := fun z hz => norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.1)
  choose V hVo hzV _ _ hd using hlim
  set J := ⌊L⌋₊
  set B := Real.exp L ^ (2 + J) + 1
  have hB : 0 < B := by positivity
  have hev : ∀ᶠ i in l, ∀ j ≤ J, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun z => Q i • pullback (g i) (φ i) z - cylinder z) x‖ ≤ ε / B := by
    refine (hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ j ≤ J, ∀ x ∈ s,
        ‖iteratedFDeriv ℝ j (fun z => Q i • pullback (g i) (φ i) z - cylinder z) x‖ ≤ ε / B)
      (Eventually.of_forall fun _ _ _ x hx => absurd hx (notMem_empty x))
      (fun s t hst ht => ht.mono fun i hi j hj x hx => hi j hj x (hst hx))
      (fun s t hs ht => by
        filter_upwards [hs, ht] with i h1 h2 j hj x hx
        exact hx.elim (h1 j hj x) (h2 j hj x))
      fun z hz => ⟨V z (hK0 z hz), mem_nhdsWithin_of_mem_nhds
        ((hVo z (hK0 z hz)).mem_nhds (hzV z (hK0 z hz))), ?_⟩)
    have hall : ∀ j ∈ Finset.range (J + 1), ∀ᶠ i in l, ∀ x ∈ V z (hK0 z hz),
        ‖iteratedFDeriv ℝ j (fun z => Q i • pullback (g i) (φ i) z - cylinder z) x‖ ≤ ε / B :=
      fun j _ => (hd z (hK0 z hz) j j le_rfl _ (div_pos hε hB)).mono fun i hi x hx => (hi x hx).le
    filter_upwards [(Finset.eventually_all _).2 hall] with i hi j hj x hx
    exact hi j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) x hx
  filter_upwards [hQ, hemb, hev] with i hi hi' hi''
  refine ⟨hε, hi, hi'.1, hi'.2, fun j hj x hx => ?_⟩
  have hjJ : j ≤ J := Nat.le_floor hj
  have hx' : x ∈ K := ⟨hx.1.le, hx.2.le⟩
  have hpow : ‖x‖ ^ (2 + j) ≤ B := by
    have h1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp (inv_nonneg.2 hε.le)
    calc ‖x‖ ^ (2 + j) ≤ Real.exp L ^ (2 + j) := pow_le_pow_left₀ (norm_nonneg x) hx.2.le _
      _ ≤ Real.exp L ^ (2 + J) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ B := le_add_of_nonneg_right zero_le_one
  calc _ ≤ B * (ε / B) := mul_le_mul hpow (hi'' j hjJ x hx') (norm_nonneg _) hB.le
    _ = ε := mul_div_cancel₀ _ hB.ne'

end Riemannian.Surgery
