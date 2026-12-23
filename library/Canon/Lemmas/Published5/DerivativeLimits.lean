import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Limits of derivatives of composites

The derivatives of a composite at a point are small, or close to those of another composite, when
this holds for the derivatives of its parts.

## Main results

* `Published5.tendsto_iteratedFDeriv_comp`: the derivatives of composites converge when those of
  the maps do.
* `Published5.exists_forall_norm_iteratedFDeriv_lt`: a small map in a smooth formula.
* `Published5.exists_forall_norm_iteratedFDeriv_comp_lt`: a small map after a smooth one.
-/

open Filter
open scoped ContDiff Topology

namespace Published5

variable {B V W Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The derivatives of composites converge when those of the maps do. -/
theorem tendsto_iteratedFDeriv_comp {ι : Type*} {l : Filter ι} {H : ι → W → Y} {G : ι → V → W}
    {x : ι → V} {H₀ : W → Y} {G₀ : V → W} {x₀ : V} {k : ℕ}
    (hH : ∀ i ≤ k, Tendsto (fun a => iteratedFDeriv ℝ i (H a) (G a (x a))) l
      (𝓝 (iteratedFDeriv ℝ i H₀ (G₀ x₀))))
    (hG : ∀ i ≤ k, Tendsto (fun a => iteratedFDeriv ℝ i (G a) (x a)) l
      (𝓝 (iteratedFDeriv ℝ i G₀ x₀)))
    (hc : ∀ᶠ a in l, ContDiffAt ℝ k (H a) (G a (x a)) ∧ ContDiffAt ℝ k (G a) (x a))
    (hH₀ : ContDiffAt ℝ k H₀ (G₀ x₀)) (hG₀ : ContDiffAt ℝ k G₀ x₀) :
    Tendsto (fun a => iteratedFDeriv ℝ k (H a ∘ G a) (x a)) l
      (𝓝 (iteratedFDeriv ℝ k (H₀ ∘ G₀) x₀)) := by
  rw [iteratedFDeriv_comp hH₀ hG₀ le_rfl]
  refine Tendsto.congr' (hc.mono fun a ha => (iteratedFDeriv_comp ha.1 ha.2 le_rfl).symm) ?_
  simp only [FormalMultilinearSeries.taylorComp]
  refine tendsto_finsetSum _ fun c _ => ?_
  have hB := (c.compAlongOrderedFinpartitionL ℝ V W Y).continuous_uncurry_of_multilinear
  exact (hB.tendsto (_, fun i => _)).comp ((hH c.length c.length_le).prodMk_nhds
    (tendsto_pi_nhds.2 fun i => hG (c.partSize i) (c.partSize_le i)))

/-- The derivatives of a pair of maps converge when those of the two maps do. -/
theorem tendsto_iteratedFDeriv_prodMk {ι : Type*} {l : Filter ι} {G : ι → V → W} {H : ι → V → Y}
    {x : ι → V} {G₀ : V → W} {H₀ : V → Y} {x₀ : V} {i : ℕ}
    (hG : Tendsto (fun a => iteratedFDeriv ℝ i (G a) (x a)) l (𝓝 (iteratedFDeriv ℝ i G₀ x₀)))
    (hH : Tendsto (fun a => iteratedFDeriv ℝ i (H a) (x a)) l (𝓝 (iteratedFDeriv ℝ i H₀ x₀)))
    (hc : ∀ᶠ a in l, ContDiffAt ℝ i (G a) (x a) ∧ ContDiffAt ℝ i (H a) (x a))
    (hG₀ : ContDiffAt ℝ i G₀ x₀) (hH₀ : ContDiffAt ℝ i H₀ x₀) :
    Tendsto (fun a => iteratedFDeriv ℝ i (fun z => (G a z, H a z)) (x a)) l
      (𝓝 (iteratedFDeriv ℝ i (fun z => (G₀ z, H₀ z)) x₀)) := by
  rw [iteratedFDeriv_prodMk hG₀ hH₀ le_rfl]
  refine Tendsto.congr' (hc.mono fun a ha => (iteratedFDeriv_prodMk ha.1 ha.2 le_rfl).symm) ?_
  exact ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => V) W Y).continuous.tendsto
    (_, _)).comp (hG.prodMk_nhds hH)

/-- **A small map in a smooth formula.** When `F (b₀, z, 0)` vanishes for `z` near `x₀`, the maps
`z ↦ F (b, z, u z)` are small at `x`, with their derivatives, for `b` near `b₀`, for `x` near `x₀`
and for the maps `u` that are small at `x` with their derivatives. -/
theorem exists_forall_norm_iteratedFDeriv_lt {F : B × V × W → Y} {b₀ : B} {x₀ : V}
    (hF : ContDiffAt ℝ ∞ F (b₀, x₀, 0)) (h0 : ∀ᶠ z in 𝓝 x₀, F (b₀, z, 0) = 0) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ b x, dist b b₀ < δ → dist x x₀ < δ → ∀ u : V → W,
      ContDiffAt ℝ k u x → (∀ i ≤ k, ‖iteratedFDeriv ℝ i u x‖ < δ) →
        ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => F (b, z, u z)) x‖ < ε := by
  suffices ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ b x, dist b b₀ < δ → dist x x₀ < δ → ∀ u : V → W,
      ContDiffAt ℝ k u x → (∀ i ≤ k, ‖iteratedFDeriv ℝ i u x‖ < δ) →
        ‖iteratedFDeriv ℝ k (fun z => F (b, z, u z)) x‖ < ε by
    choose δ hδ h using this
    have hle : ∀ i ≤ k, (Finset.range (k + 1)).inf' ⟨0, by simp⟩ δ ≤ δ i := fun i hi =>
      Finset.inf'_le _ (Finset.mem_range.2 (by omega))
    exact ⟨_, (Finset.lt_inf'_iff _).2 fun i _ => hδ i, fun b x hb hx u hu hui i hi =>
      h i b x (hb.trans_le (hle i hi)) (hx.trans_le (hle i hi)) u (hu.of_le (mod_cast hi))
        fun j hj => (hui j (hj.trans hi)).trans_le (hle i hi)⟩
  intro k
  by_contra! h
  choose b x hb hx u hu hδ hFε using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hb' : Tendsto b atTop (𝓝 b₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hb n).le) hlim)
  have hx' : Tendsto x atTop (𝓝 x₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hx n).le) hlim)
  have hu0 (i : ℕ) (hi : i ≤ k) :
      Tendsto (fun n => iteratedFDeriv ℝ i (u n) (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hδ n i hi).le) hlim
  have hFk : ContDiffAt ℝ k F (b₀, x₀, 0) := hF.of_le (mod_cast le_top)
  have hval : Tendsto (fun n => (b n, x n, u n (x n))) atTop (𝓝 (b₀, x₀, 0)) := by
    refine hb'.prodMk_nhds (hx'.prodMk_nhds (squeeze_zero_norm (fun n => ?_) hlim))
    have := hδ n 0 (Nat.zero_le k)
    rw [norm_iteratedFDeriv_zero] at this
    exact this.le
  have hid (i : ℕ) : Tendsto (fun n => iteratedFDeriv ℝ i (id : V → V) (x n)) atTop
      (𝓝 (iteratedFDeriv ℝ i id x₀)) :=
    ((contDiff_id (n := i)).continuous_iteratedFDeriv le_rfl).continuousAt.tendsto.comp hx'
  have hcb (i : ℕ) : Tendsto (fun n => iteratedFDeriv ℝ i (fun _ : V => b n) (x n)) atTop
      (𝓝 (iteratedFDeriv ℝ i (fun _ : V => b₀) x₀)) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
      exact ((continuousMultilinearCurryFin0 ℝ V B).symm.continuous.tendsto _).comp hb'
    · simp only [iteratedFDeriv_const_of_ne hi.ne']
      exact tendsto_const_nhds
  have key := tendsto_iteratedFDeriv_comp (l := atTop) (H := fun _ => F) (H₀ := F) (k := k)
    (G := fun n z => (b n, z, u n z)) (G₀ := fun z => (b₀, z, (0 : W))) (x := x) (x₀ := x₀)
    (fun i hi => (hFk.continuousAt_iteratedFDeriv (mod_cast hi)).tendsto.comp hval)
    (fun i hi => ?_) ?_ hFk (by fun_prop)
  · have hz : iteratedFDeriv ℝ k (F ∘ fun z => (b₀, z, (0 : W))) x₀ = 0 := by
      refine (EventuallyEq.iteratedFDeriv ℝ (f₂ := fun _ => (0 : Y)) h0 k).eq_of_nhds.trans ?_
      simp [iteratedFDeriv_fun_zero]
    rw [hz] at key
    obtain ⟨n, hn⟩ := (key.norm.eventually_lt_const (by rwa [norm_zero])).exists
    exact (hFε n).not_gt hn
  · have hci : ∀ n, ContDiffAt ℝ i (u n) (x n) := fun n => (hu n).of_le (mod_cast hi)
    refine tendsto_iteratedFDeriv_prodMk (hcb i) (tendsto_iteratedFDeriv_prodMk (hid i) ?_
      (.of_forall fun n => ⟨contDiffAt_id, hci n⟩) contDiffAt_id contDiffAt_const)
      (.of_forall fun n => ⟨contDiffAt_const, contDiffAt_id.prodMk (hci n)⟩) contDiffAt_const
      (contDiffAt_id.prodMk contDiffAt_const)
    simpa [iteratedFDeriv_fun_zero] using hu0 i hi
  · exact (hval.eventually (hFk.eventually (by simp))).mono fun n hn =>
      ⟨hn, contDiffAt_const.prodMk (contDiffAt_id.prodMk (hu n))⟩

/-- The derivatives of a small map after a smooth one are small. -/
theorem exists_forall_norm_iteratedFDeriv_comp_lt {φ : V → W} (hφ : ContDiff ℝ ∞ φ) {K : Set V}
    (hK : IsCompact K) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ' : ℝ, 0 < δ' ∧ ∀ x ∈ K, ∀ g : W → Y,
      ContDiff ℝ ∞ g → (∀ i ≤ k, ‖iteratedFDeriv ℝ i g (φ x)‖ < δ') →
        ∀ i ≤ k, ‖iteratedFDeriv ℝ i (g ∘ φ) x‖ < δ := by
  choose C hC using fun i : ℕ => hK.exists_bound_of_continuousOn
    (hφ.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |C i|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hD : ∀ i ≤ k, ∀ x ∈ K, 1 ≤ i → ‖iteratedFDeriv ℝ i φ x‖ ≤ D ^ i := fun i hi x hx h1 =>
    calc _ ≤ C i := hC i x hx
      _ ≤ |C i| := le_abs_self _
      _ ≤ ∑ i ∈ Finset.range (k + 1), |C i| := Finset.single_le_sum (f := fun i => |C i|)
          (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
      _ ≤ D := le_add_of_nonneg_left zero_le_one
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  have hpos : 0 < k.factorial * D ^ k := by positivity
  refine ⟨δ / (k.factorial * D ^ k) / 2, by positivity, fun x hx g hg hgδ i hi => ?_⟩
  refine (norm_iteratedFDeriv_comp_le hg hφ (mod_cast le_top) x
    (fun j hj => (hgδ j (hj.trans hi)).le) fun j h1 hj => hD j (hj.trans hi) x hx h1).trans_lt ?_
  calc (i.factorial : ℝ) * (δ / (k.factorial * D ^ k) / 2) * D ^ i
      ≤ k.factorial * (δ / (k.factorial * D ^ k) / 2) * D ^ k := by gcongr
    _ = δ / 2 := by field_simp
    _ < δ := half_lt_self hδ

end Published5
