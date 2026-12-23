/-
A path in a set near a path of its closure.
-/
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UnitInterval

/-!
# Paths near a path

If each point of a path has small neighbourhoods that meet a set in path-connected parts, then two
points of the set near the ends of the path are joined in the set by a path that stays near it.

## Main results

* `Manifold3.SeifertIsotopy.isPathConnected_inter_of_isPreconnected`
* `Manifold3.SeifertIsotopy.exists_nearby_path`
-/

open Set Function Filter Topology Metric
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- An open set meets a locally path-connected set in a path-connected part if in a connected
one. -/
theorem isPathConnected_inter_of_isPreconnected {X : Type*} [TopologicalSpace X] {T W : Set X}
    [LocallyPathConnectedSpace T] (hW : IsOpen W) (hc : IsPreconnected (W ∩ T))
    (hne : (W ∩ T).Nonempty) : IsPathConnected (W ∩ T) := by
  set V : Set T := Subtype.val ⁻¹' W
  have hV : Subtype.val '' V = W ∩ T := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨hy, y.2⟩, fun hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩⟩
  have hVc : IsConnected V :=
    ⟨image_nonempty.1 (hV ▸ hne), IsInducing.subtypeVal.isPreconnected_image.1 (hV ▸ hc)⟩
  exact hV ▸ ((hW.preimage continuous_subtype_val).isConnected_iff_isPathConnected.1 hVc).image
    continuous_subtype_val

variable {X : Type*} [PseudoMetricSpace X] {T : Set X} (Y : C(I, X))

/-- **A path nearby in the set.** -/
theorem exists_nearby_path
    (h : ∀ s, ∀ N ∈ 𝓝 (Y s), ∃ W ⊆ N, W ∈ 𝓝 (Y s) ∧ IsPathConnected (W ∩ T)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ x ∈ T, dist x (Y 0) < ρ → ∀ y ∈ T, dist y (Y 1) < ρ →
      ∃ Z : Path x y, ∀ s, Z s ∈ T ∧ dist (Z s) (Y s) < δ := by
  choose W hWN hW hWT using fun s => h s _ (ball_mem_nhds (Y s) (half_pos hδ))
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s => Y ⁻¹' interior (W s)) (fun s => isOpen_interior.preimage Y.continuous)
    fun r _ => mem_iUnion.2 ⟨r, mem_interior_iff_mem_nhds.2 (hW r)⟩
  have key : ∀ i, ∃ ρ > 0, ∀ x ∈ T, dist x (Y 0) < ρ → ∀ y ∈ T, dist y (Y (t i)) < ρ →
      (0 < t i ∨ x = y) → ∃ f : ℝ → X, Continuous f ∧ f 0 = x ∧ f (t i) = y ∧
        ∀ s ≤ t i, f s ∈ T ∧ dist (f s) (Y s) < δ := by
    intro i
    induction i with
    | zero =>
      refine ⟨δ, hδ, fun x hx hxd y _ _ hor => ?_⟩
      obtain rfl := hor.resolve_left (by rw [ht0]; exact lt_irrefl _)
      refine ⟨fun _ => x, continuous_const, rfl, rfl, fun s hs => ⟨hx, ?_⟩⟩
      obtain rfl : s = 0 := le_antisymm (hs.trans_eq ht0) s.2.1
      exact hxd
    | succ i ih =>
      obtain ⟨ρ, hρ, hρi⟩ := ih
      rcases (htm i.le_succ).eq_or_lt with he | hlt
      · exact ⟨ρ, hρ, by rw [← he]; exact hρi⟩
      obtain ⟨c, hc⟩ := htc i
      have hnear : ∀ r ∈ Icc (t i) (t (i + 1)), ∃ ε > 0, ball (Y r) ε ⊆ W c := fun r hr =>
        Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (hc hr))
      obtain ⟨ε₀, hε₀, hb₀⟩ := hnear (t i) ⟨le_rfl, hlt.le⟩
      obtain ⟨ε₁, hε₁, hb₁⟩ := hnear (t (i + 1)) ⟨hlt.le, le_rfl⟩
      refine ⟨min (min ρ ε₀) ε₁, lt_min (lt_min hρ hε₀) hε₁, fun x hx hxd y hy hyd _ => ?_⟩
      simp only [lt_min_iff] at hxd hyd
      obtain ⟨m, hm, hmd, hmor⟩ : ∃ m ∈ T, dist m (Y (t i)) < min ρ ε₀ ∧ (0 < t i ∨ x = m) := by
        rcases (t i).2.1.eq_or_lt with h0 | h0
        · obtain he : t i = 0 := Subtype.ext h0.symm
          exact ⟨x, hx, he ▸ lt_min hxd.1.1 hxd.1.2, Or.inr rfl⟩
        · obtain ⟨W', hW'N, -, hW'T⟩ := h (t i) _ (ball_mem_nhds (Y (t i)) (lt_min hρ hε₀))
          obtain ⟨m, hmW, hm⟩ := hW'T.nonempty
          exact ⟨m, hm, hW'N hmW, Or.inl h0⟩
      simp only [lt_min_iff] at hmd
      obtain ⟨f, hf, hf0, hfi, hfs⟩ := hρi x hx hxd.1.1 m hm hmd.1 hmor
      obtain ⟨p, hp⟩ := (hWT c).joinedIn m ⟨hb₀ hmd.2, hm⟩ y ⟨hb₁ hyd.2, hy⟩
      set a : ℝ := ((t i : I) : ℝ)
      set b : ℝ := ((t (i + 1) : I) : ℝ)
      have hab : a < b := hlt
      refine ⟨fun s => if s ≤ a then f s else p.extend ((s - a) / (b - a)),
        Continuous.if_le hf (p.continuous_extend.comp (by fun_prop)) continuous_id continuous_const
          (fun s hs => by rw [hs, sub_self, zero_div, p.extend_zero, hfi]),
        (if_pos (t i).2.1).trans hf0,
        (if_neg (not_le.2 hab)).trans (by rw [div_self (sub_ne_zero.2 hab.ne'), p.extend_one]),
        fun s hs => ?_⟩
      by_cases hsa : (s : ℝ) ≤ a
      · simp only [if_pos hsa]
        exact hfs s hsa
      · simp only [if_neg hsa]
        have hr : p.extend (((s : ℝ) - a) / (b - a)) ∈ W c ∩ T := by
          obtain ⟨u, hu⟩ := p.extend_range.subset (mem_range_self (((s : ℝ) - a) / (b - a)))
          exact hu ▸ hp u
        refine ⟨hr.2, ?_⟩
        have h1 : dist (p.extend (((s : ℝ) - a) / (b - a))) (Y c) < δ / 2 := hWN c hr.1
        have h2 : dist (Y s) (Y c) < δ / 2 :=
          hWN c (interior_subset (hc ⟨(not_le.1 hsa).le, hs⟩))
        linarith [dist_triangle_right (p.extend (((s : ℝ) - a) / (b - a))) (Y s) (Y c)]
  obtain ⟨ρ, hρ, hρn⟩ := key n
  have h1 : t n = 1 := hn n le_rfl
  refine ⟨ρ, hρ, fun x hx hxd y hy hyd => ?_⟩
  obtain ⟨f, hf, hf0, hf1, hfs⟩ :=
    hρn x hx hxd y hy (by rwa [h1]) (Or.inl (by rw [h1]; exact zero_lt_one))
  refine ⟨⟨⟨fun s => f s, hf.comp continuous_subtype_val⟩, hf0, by rw [h1] at hf1; exact hf1⟩,
    fun s => hfs s ?_⟩
  rw [h1]
  exact s.2.2

end Manifold3.SeifertIsotopy
