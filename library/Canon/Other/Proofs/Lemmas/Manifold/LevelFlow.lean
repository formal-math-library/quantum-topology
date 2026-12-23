import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A flow across a compact level that keeps a second function

Where a function with compact zero level is independent on it of the zeros of a second one, a flow
does not lower the first, raises it strictly at its zeros, and keeps the second near its zeros.

## Main results

* `Canon.exists_levelFlow`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A flow by diffeomorphisms that moves the zeros of `u` up and keeps the sign of `σ` and, near its
zeros, `σ` itself. -/
theorem exists_levelFlow {u σ : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ) (hC : IsCompact {x | u x = 0})
    (hind : ∀ x, u x = 0 → ∀ c v : ℝ, ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x w = c ∧
      (σ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) σ x w = v)) :
    ∃ Φ : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ t, 0 ≤ t → ∀ x, u x ≤ u (Φ t x)) ∧
      (∀ t, 0 < t → ∀ x, 0 ≤ u x → 0 < u (Φ t x)) ∧
      (∀ t, t < 0 → ∀ x, u x ≤ 0 → u (Φ t x) < 0) ∧
      (∀ t x, (0 < σ (Φ t x) ↔ 0 < σ x) ∧ (σ (Φ t x) = 0 ↔ σ x = 0)) ∧
      ∀ t x, σ x = 0 → (fun y => σ (Φ t y)) =ᶠ[𝓝 x] σ := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set Z : Set N := {x | σ x = 0}
  have hZ : IsClosed Z := isClosed_eq hσ.continuous continuous_const
  obtain ⟨X, K, V, W, hX, hK, hX0, hV, hCV, hXu, hW⟩ := exists_constrained_field hu
    (σ := fun _ : Unit => σ) (fun _ => hσ) hC (Z := fun _ => Z) (fun _ => hZ)
    fun x hx c v => (hind x hx c (v ())).imp fun w hw => ⟨hw.1, fun _ h => hw.2 h⟩
  obtain ⟨hWo, hCW, hXσ⟩ := hW ()
  set V₁ : Set N := V ∩ (W () ∪ Zᶜ)
  have hV₁ : IsOpen V₁ := hV.inter (hWo.union hZ.isOpen_compl)
  have hCV₁ : {x | u x = 0} ⊆ V₁ := fun x hx =>
    ⟨hCV hx, (em (x ∈ Z)).imp (fun h => hCW ⟨hx, h⟩) id⟩
  obtain ⟨L, hL, hCL, hLV⟩ := exists_compact_between hC hV₁ hCV₁
  obtain ⟨ρ, hρ1, hρ0, hρI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓡 3) (n := ⊤) hC.isClosed hCL
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => ρ y • X y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) :=
    ρ.contMDiff.smul_section hX
  have hY0 : ∀ y ∉ K, Y y = 0 := fun y hy => by
    simp only [Y, hX0 y hy]
    exact smul_zero _
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hK hY0
  have hΦs := contMDiff_flow_of_eq_zero hY h0 hint hK hY0
  have hΦ : Continuous fun p : ℝ × N => Φ p.1 p.2 := hΦs.continuous
  have hback : ∀ t x, Φ (-t) (Φ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  let D : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := fun t =>
    { toFun := Φ t
      invFun := Φ (-t)
      left_inv := hback t
      right_inv := fun x => by simpa using hback (-t) x
      contMDiff_toFun := hΦs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΦs.comp (contMDiff_const.prodMk contMDiff_id) }
  -- along a curve `u` rises with speed `ρ`
  have hspeed : ∀ x t, HasDerivAt (fun s => u (Φ s x)) (ρ (Φ t x)) t := fun x t => by
    refine hasDerivAt_map_curve (hint x) ((hu (Φ t x)).mdifferentiableAt (by simp)) ?_
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (Φ t x)) (ρ (Φ t x)) (X (Φ t x))).trans ?_
    by_cases hL' : Φ t x ∈ L
    · rw [hXu _ (hLV hL').1]
      exact mul_one (ρ (Φ t x))
    · rw [hρ0 _ hL']
      exact zero_smul ℝ _
  have hmono : ∀ x, Monotone fun s => u (Φ s x) := fun x =>
    monotone_of_hasDerivAt_nonneg (hspeed x) fun t => (hρI _).1
  have hone : ∀ y, u y = 0 → ρ y = 1 := fun y hy =>
    (show ∀ᶠ z in 𝓝 y, ρ z = 1 from mem_nhdsSet_iff_forall.1 hρ1 y hy).self_of_nhds
  have hstrict : ∀ x a b, a < b → ¬ (0 ≤ u (Φ a x) ∧ u (Φ b x) ≤ 0) := fun x a b hab ⟨h1, h2⟩ => by
    obtain ⟨c, hc⟩ := exists_between hab
    have hzero : ∀ s ∈ Ioo a b, u (Φ s x) = 0 := fun s hs =>
      le_antisymm ((hmono x hs.2.le).trans h2) (h1.trans (hmono x hs.1.le))
    have := (hspeed x c).unique ((hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds hc.1 hc.2) hzero))
    rw [hone _ (hzero c hc)] at this
    exact one_ne_zero this
  -- near its zeros `σ` stands still
  set U : Set N := W () ∪ Lᶜ
  have hU : IsOpen U := hWo.union hL.isClosed.isOpen_compl
  have hZU : Z ⊆ U := fun y hy =>
    (em (y ∈ L)).imp (fun h => (hLV h).2.resolve_right fun h' => h' hy) id
  have hσ0 : ∀ y ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) σ y ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) σ y (Y y) = (0 : ℝ) := fun y hy => by
    refine ⟨(hσ y).mdifferentiableAt (by simp),
      (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) σ y) (ρ y) (X y)).trans ?_⟩
    rcases hy with hy | hy
    · rw [hXσ y hy]
      exact mul_zero (ρ y)
    · rw [hρ0 y hy]
      exact zero_smul ℝ _
  have hconst : ∀ x a b, a ≤ b → (∀ s ∈ Icc a b, Φ s x ∈ U) → ∀ t₀ ∈ Icc a b, ∀ t ∈ Icc a b,
      σ (Φ t x) = σ (Φ t₀ x) := fun x a b _ hmem t₀ ht₀ t ht => by
    simpa using map_curve_eq_add_smul (v := (0 : ℝ)) (hint x) hσ.continuous hU hσ0 ht₀
      (fun s hs _ => hmem s hs) t ht
  have hstay : ∀ x, σ x = 0 → ∀ t, σ (Φ t x) = 0 := fun x hx => by
    have hc : IsClopen {t | σ (Φ t x) = 0} := by
      refine ⟨isClosed_eq (hσ.continuous.comp (hΦ.comp (continuous_id.prodMk continuous_const)))
        continuous_const, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
        ((hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
          (hU.mem_nhds (hZU ht)) : (fun s => Φ s x) ⁻¹' U ∈ 𝓝 t)
      filter_upwards [Metric.ball_mem_nhds t (half_pos hr)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      exact (hconst x (t - r / 2) (t + r / 2) (by linarith) (fun s' hs' => hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs'.1, hs'.2])) t ⟨by linarith, by linarith⟩ s
          ⟨by linarith, by linarith⟩).trans ht
    intro t
    exact (hc.eq_univ ⟨0, show σ (Φ 0 x) = 0 by rwa [h0]⟩).ge (mem_univ t)
  have hzero : ∀ t x, σ (Φ t x) = 0 ↔ σ x = 0 := fun t x =>
    ⟨fun h => by simpa [hback] using hstay _ h (-t), fun h => hstay x h t⟩
  refine ⟨D, hΦ, h0, fun t ht x => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_,
    fun t x => ⟨?_, hzero t x⟩, fun t x hx => ?_⟩
  · show u x ≤ u (Φ t x)
    simpa only [h0] using hmono x ht
  · exact not_le.1 fun h => hstrict x 0 t ht ⟨by rwa [h0], h⟩
  · exact not_le.1 fun h => hstrict x t 0 ht ⟨h, by rwa [h0]⟩
  · by_cases hx : σ x = 0
    · show 0 < σ (Φ t x) ↔ 0 < σ x
      rw [(hzero t x).2 hx, hx]
    have hne : ∀ s, σ (Φ s x) ≠ 0 := fun s hs => hx ((hzero s x).1 hs)
    have hc : Continuous fun s => σ (Φ s x) :=
      hσ.continuous.comp (hΦ.comp (continuous_id.prodMk continuous_const))
    show 0 < σ (Φ t x) ↔ _
    constructor <;> intro hp <;> by_contra hn
    · obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hc ⟨by simpa [h0] using not_lt.1 hn, hp.le⟩
      exact hne s hs
    · obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc ⟨not_lt.1 hn, by simpa [h0] using hp.le⟩
      exact hne s hs
  · have hmem : ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc 0 t, Φ s y ∈ U :=
      isCompact_uIcc.eventually_forall_of_forall_eventually fun s _ =>
        (hΦ.comp continuous_swap).continuousAt.preimage_mem_nhds (hU.mem_nhds (hZU (hstay x hx s)))
    filter_upwards [hmem] with y hy
    show σ (Φ t y) = σ y
    simpa only [h0] using hconst y (min 0 t) (max 0 t) min_le_max hy 0 left_mem_uIcc t right_mem_uIcc

end Canon

end
