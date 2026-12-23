/-
Limits of the zeros of large solutions are carried along by the flow.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VortexArc

/-!
# Limits of points with large values

On a three-manifold with a field `v` let `h i` be functions whose derivatives along `v` are bounded.
Suppose that they are small on an open set as soon as they are at most `1 / 2` there. Then the
limits of points where `h i` is at least `1 / 2` are carried along by the flow of `v`.

## Main definition

* `SeibergWitten.LargeField.limitSet F S`: the limits of points of the sets `S i` along `F`.

## Main results

* `SeibergWitten.LargeField.eventually_disjoint`: a compact set without limits is disjoint from the
  sets in the end.
* `SeibergWitten.LargeField.flow_mem_limitSet`: **the flow carries limits to limits.**
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] {ι : Type*}

/-- The points all of whose neighbourhoods meet the sets `S i` in the end. -/
def limitSet (F : Filter ι) (S : ι → Set Y) : Set Y :=
  {q | ∀ U ∈ 𝓝 q, ∀ᶠ i in F, (U ∩ S i).Nonempty}

variable {F : Filter ι} {S : ι → Set Y}

theorem isClosed_limitSet : IsClosed (limitSet F S) := by
  refine isClosed_of_closure_subset fun q hq U hU => ?_
  obtain ⟨V, hVU, hV, hqV⟩ := mem_nhds_iff.1 hU
  obtain ⟨p, hpV, hp⟩ := mem_closure_iff.1 hq V hV hqV
  exact (hp V (hV.mem_nhds hpV)).mono fun i hi => hi.mono (inter_subset_inter_left _ hVU)

/-- A compact set without limits is disjoint from the sets in the end. -/
theorem eventually_disjoint {F : Ultrafilter ι} {K : Set Y} (hK : IsCompact K)
    (h : Disjoint K (limitSet F S)) : ∀ᶠ i in F, Disjoint K (S i) := by
  have h1 (q : Y) (hq : q ∈ K) : ∃ U ∈ 𝓝 q, ∀ᶠ i in F, Disjoint U (S i) := by
    have h2 := disjoint_left.1 h hq
    simp only [limitSet, mem_ofPred_eq, not_forall] at h2
    obtain ⟨U, hU, h3⟩ := h2
    refine ⟨U, hU, (Ultrafilter.eventually_not.2 h3).mono fun i hi => ?_⟩
    rwa [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  choose! U hU h2 using h1
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover U hU
  filter_upwards [(t.eventually_all).2 fun q hq => h2 q (ht q hq)] with i hi
  exact (disjoint_iUnion₂_left.2 hi).mono_left hKt

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {v : Y → Fin 3 → ℝ} {Θ : ℝ → Y → Y} {κ : ℝ}

/-- A function with a small derivative along the flow changes slowly. -/
theorem abs_flow_sub_le (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) fun x => ∑ k, v x k • e k x)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hκ : ∀ x, |∑ k, v x k * frameDeriv e k f x| ≤ κ) (x : Y) (s t : ℝ) :
    |f (Θ t x) - f (Θ s x)| ≤ κ * |t - s| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun t => f (Θ t x))
    (fun _ _ => (hasDerivAt_comp_integralCurve (hΘ x)
      (hf.mdifferentiableAt (by simp))).hasDerivWithinAt) (fun _ _ => hκ _) (mem_univ s)
        (mem_univ t)

/-- **The flow carries limits to limits.** -/
theorem flow_mem_limitSet (hΘc : Continuous fun p : ℝ × Y => Θ p.1 p.2) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) fun x => ∑ k, v x k • e k x)
    (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hκ : 0 < κ) {h : ι → Y → ℝ}
    (hh : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h i))
    (hh1 : ∀ᶠ i in F, ∀ x, |∑ k, v x k * frameDeriv e k (h i) x| ≤ κ)
    (hh2 : ∀ U : Set Y, IsOpen U → ∀ K ⊆ U, IsCompact K → ∀ c > 0, ∀ᶠ i in F,
      (∀ x ∈ U, h i x ≤ 1 / 2) → ∀ x ∈ K, h i x ≤ c)
    {p : Y} (hp : p ∈ limitSet F fun i => {x | 1 / 2 ≤ h i x}) {t : ℝ} (ht : 0 ≤ t) :
    Θ t p ∈ limitSet F fun i => {x | 1 / 2 ≤ h i x} := by
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * κ * t)
  have hN0 : (0 : ℝ) < N := (by positivity : 0 ≤ 8 * κ * t).trans_lt hN
  set σ := t / N
  have hσ : κ * |σ| ≤ 1 / 8 := by
    rw [abs_of_nonneg (by positivity), mul_div_assoc', div_le_iff₀ hN0]
    linarith
  have h1 (n : ℕ) : Θ (n * σ) p ∈ limitSet F fun i => {x | 1 / 2 ≤ h i x} := by
    induction n with
    | zero => simpa [hΘ0] using hp
    | succ n ih =>
      intro U hU
      rw [Nat.cast_succ, add_one_mul, add_comm, hΘa] at hU
      obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
      obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds (hO.mem_nhds hxO)
      have h2 := ih _ ((hΘc.comp (Continuous.prodMk_right σ)).continuousAt.preimage_mem_nhds hK)
      filter_upwards [h2, hh1, hh2 O hO K hKO hKc (1 / 4) (by norm_num)] with i h3 h4 h5
      by_contra! h6
      obtain ⟨x, hx, h7⟩ := h3
      have h8 := h5 (fun x hx => (not_le.1 fun h9 => h6.subset ⟨hOU hx, h9⟩).le) _ hx
      have h9 := abs_le.1 (abs_flow_sub_le hΘ (hh i) h4 x 0 σ)
      rw [sub_zero, hΘ0] at h9
      have h10 : h i (Θ σ x) ≤ 1 / 4 := h8
      have h11 : 1 / 2 ≤ h i x := h7
      linarith [h9.1]
  have h2 := h1 N
  rwa [mul_div_cancel₀ _ hN0.ne'] at h2

end SeibergWitten.LargeField
