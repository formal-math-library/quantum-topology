/-
The sides of a component at the circles that bound it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.Sutured.NotTaut.PieceEnds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The sides of a component

Let `W` be a closed set and `P` a component of its complement.  Where `W` is in a disc the zero
line of a linear form, each half of the disc is in `P` or misses it, and the number of the halves
in `P` is one if a point of the line is in the closure of `P`, and one more if it is inside the
closure.  So this number is constant along a circle that is all of `W` nearby, and it is the number
of the ends of `P` at the circle.

## Main results

* `Sutured.circleEnds_singleton_of_notMem`: at a point off `W`.
* `Sutured.circleEnds_singleton_of_halves`: at a point of the line, from the two halves.
* `Sutured.circleEnds_range`: along a circle.
-/

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] {W : Set S} {s : S}

/-- The ends of a set at one point, in terms of closures. -/
theorem circleEnds_singleton {P : Set S} (p : S) :
    circleEnds P {p} =
      (closure P).indicator 1 p + (interior (closure P)).indicator 1 p := by
  classical
  simp only [circleEnds, singleton_subset_iff, indicator_apply, Pi.one_apply]

/-- A point outside `W` in the closure of a component of the complement is in the component. -/
theorem mem_component_of_mem_closure [LocallyConnectedSpace S] (hW : IsClosed W) {p : S}
    (hp : p ∈ closure (connectedComponentIn Wᶜ s)) (hpW : p ∉ W) :
    p ∈ connectedComponentIn Wᶜ s := by
  obtain ⟨q, hqp, hqs⟩ := mem_closure_iff.1 hp _
    hW.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hpW)
  rw [connectedComponentIn_eq hqs, ← connectedComponentIn_eq hqp]
  exact mem_connectedComponentIn hpW

/-- At a point off `W` a component has two ends or none. -/
theorem circleEnds_singleton_of_notMem [LocallyConnectedSpace S] (hW : IsClosed W) {p : S}
    (hp : p ∉ W) : circleEnds (connectedComponentIn Wᶜ s) {p} =
      2 * (connectedComponentIn Wᶜ s).indicator 1 p := by
  classical
  set P := connectedComponentIn Wᶜ s
  rw [circleEnds_singleton]
  by_cases h : p ∈ P
  · rw [indicator_of_mem (subset_closure h), indicator_of_mem h, indicator_of_mem
      (interior_maximal subset_closure hW.isOpen_compl.connectedComponentIn h)]
    norm_num
  · have hc : p ∉ closure P := fun hc => h (mem_component_of_mem_closure hW hc hp)
    rw [indicator_of_notMem hc, indicator_of_notMem h,
      indicator_of_notMem fun hi => hc (interior_subset hi)]
    norm_num

/-- **The halves.**  At a point of the line the ends are the halves in the component. -/
theorem circleEnds_singleton_of_halves [LocallyConnectedSpace S] (hW : IsClosed W) {φ : ℂ → S}
    {r : ℝ} (hφ : ContinuousOn φ (ball 0 r))
    (hopen : ∀ V, IsOpen V → V ⊆ ball (0 : ℂ) r → IsOpen (φ '' V)) (L : ℂ →L[ℝ] ℝ)
    (hL : ∀ z ∈ ball (0 : ℂ) r, φ z ∈ W ↔ L z = 0) {z a b : ℂ} (hz : z ∈ ball (0 : ℂ) r)
    (hz0 : L z = 0) (ha : a ∈ ball (0 : ℂ) r) (hLa : 0 < L a) (hb : b ∈ ball (0 : ℂ) r)
    (hLb : L b < 0) :
    circleEnds (connectedComponentIn Wᶜ s) {φ z} =
      (connectedComponentIn Wᶜ s).indicator 1 (φ a) +
        (connectedComponentIn Wᶜ s).indicator 1 (φ b) := by
  classical
  set P := connectedComponentIn Wᶜ s with hP
  have hhalf : ∀ e : ℝ, ∀ u ∈ ball (0 : ℂ) r, ∀ v ∈ ball (0 : ℂ) r, 0 < e * L u → 0 < e * L v →
      (φ u ∈ P ↔ φ v ∈ P) := by
    intro e u hu v hv hu0 hv0
    set H := ball (0 : ℂ) r ∩ {w | 0 < (e • L) w}
    have hH : IsPreconnected H :=
      ((convex_ball 0 r).inter (convex_halfSpace_gt (e • L).toLinearMap.isLinear 0)).isPreconnected
    have hsub : φ '' H ⊆ Wᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hwW
      exact (lt_irrefl (0 : ℝ)) (by simpa [(hL w hw.1).1 hwW] using hw.2)
    have key : ∀ w ∈ H, ∀ w' ∈ H, φ w ∈ P → φ w' ∈ P := fun w hw w' hw' h => by
      rw [hP, connectedComponentIn_eq h]
      exact (hH.image φ (hφ.mono inter_subset_left)).subset_connectedComponentIn
        (mem_image_of_mem φ hw) hsub (mem_image_of_mem φ hw')
    have huH : u ∈ H := ⟨hu, by simpa using hu0⟩
    have hvH : v ∈ H := ⟨hv, by simpa using hv0⟩
    exact ⟨key u huH v hvH, key v hvH u huH⟩
  have hpos : ∀ u ∈ ball (0 : ℂ) r, 0 < L u → (φ u ∈ P ↔ φ a ∈ P) := fun u hu h =>
    hhalf 1 u hu a ha (by simpa using h) (by simpa using hLa)
  have hneg : ∀ u ∈ ball (0 : ℂ) r, L u < 0 → (φ u ∈ P ↔ φ b ∈ P) := fun u hu h =>
    hhalf (-1) u hu b hb (by simpa using h) (by simpa using hLb)
  have hU : IsOpen (φ '' ball 0 r) := hopen _ isOpen_ball subset_rfl
  have hlin : ∀ (x v : ℂ) (t : ℝ), L x = 0 → L (x + t • (v - x)) = t * L v := fun x v t h => by
    rw [map_add, map_smul, map_sub, h, smul_eq_mul]
    ring
  have hray : ∀ x v : ℂ, Tendsto (fun t : ℝ => x + t • (v - x)) (𝓝[>] 0) (𝓝 x) := fun x v =>
    ((show Continuous fun t : ℝ => x + t • (v - x) by fun_prop).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  have hnear : ∀ v ∈ ball (0 : ℂ) r, L v ≠ 0 → φ v ∈ P → φ z ∈ closure P := by
    intro v hv hv0 hvP
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, φ (z + t • (v - z)) ∈ P := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hw : z + t • (v - z) ∈ ball (0 : ℂ) r :=
        (convex_ball 0 r).add_smul_sub_mem hz hv ⟨ht.1.le, ht.2.le⟩
      have hLw := hlin z v t hz0
      rcases lt_or_gt_of_ne hv0 with h | h
      · rw [hneg _ hw (by rw [hLw]; exact mul_neg_of_pos_of_neg ht.1 h), ← hneg v hv h]
        exact hvP
      · rw [hpos _ hw (by rw [hLw]; exact mul_pos ht.1 h), ← hpos v hv h]
        exact hvP
    exact mem_closure_of_tendsto
      ((hφ.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp (hray z v)) hev
  have hcl : φ z ∈ closure P ↔ φ a ∈ P ∨ φ b ∈ P := by
    refine ⟨fun h => ?_, fun h => h.elim (hnear a ha hLa.ne') (hnear b hb hLb.ne)⟩
    obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := mem_closure_iff.1 h _ hU ⟨z, hz, rfl⟩
    have hw0 : L w ≠ 0 := fun h0 => connectedComponentIn_subset _ _ hq ((hL w hw).2 h0)
    rcases lt_or_gt_of_ne hw0 with h0 | h0
    · exact Or.inr ((hneg w hw h0).1 hq)
    · exact Or.inl ((hpos w hw h0).1 hq)
  have hint : φ z ∈ interior (closure P) ↔ φ a ∈ P ∧ φ b ∈ P := by
    constructor
    · intro h
      obtain ⟨U, hUs, hUo, hzU⟩ := mem_interior.1 h
      have hev : ∀ d : ℂ, L d ≠ 0 →
          ∃ t : ℝ, 0 < t ∧ z + t • (d - z) ∈ ball (0 : ℂ) r ∧ φ (z + t • (d - z)) ∈ P := by
        intro d hd0
        have h1 := (hray z d).eventually (isOpen_ball.mem_nhds hz)
        have h2 := (hray z d).eventually
          ((hφ.continuousAt (isOpen_ball.mem_nhds hz)).preimage_mem_nhds (hUo.mem_nhds hzU))
        obtain ⟨t, ⟨hw, hwU⟩, ht0 : (0 : ℝ) < t⟩ :=
          ((h1.and h2).and self_mem_nhdsWithin).exists
        refine ⟨t, ht0, hw, mem_component_of_mem_closure hW (hUs hwU) fun hwW => hd0 ?_⟩
        have h3 := (hL _ hw).1 hwW
        rw [hlin z d t hz0, mul_eq_zero] at h3
        exact h3.resolve_left ht0.ne'
      obtain ⟨t, ht, hw, hwP⟩ := hev a hLa.ne'
      obtain ⟨t', ht', hw', hwP'⟩ := hev b hLb.ne
      exact ⟨(hpos _ hw (by rw [hlin z a t hz0]; exact mul_pos ht hLa)).1 hwP,
        (hneg _ hw' (by rw [hlin z b t' hz0]; exact mul_neg_of_pos_of_neg ht' hLb)).1 hwP'⟩
    · rintro ⟨hA, hB⟩
      refine mem_interior.2 ⟨φ '' ball 0 r, ?_, hU, ⟨z, hz, rfl⟩⟩
      rintro _ ⟨w, hw, rfl⟩
      rcases lt_trichotomy (L w) 0 with h0 | h0 | h0
      · exact subset_closure ((hneg w hw h0).2 hB)
      · have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, φ (w + t • (a - w)) ∈ P := by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
          have hw' := (convex_ball (0 : ℂ) r).add_smul_sub_mem hw ha ⟨ht.1.le, ht.2.le⟩
          exact (hpos _ hw' (by rw [hlin w a t h0]; exact mul_pos ht.1 hLa)).2 hA
        exact mem_closure_of_tendsto
          ((hφ.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp (hray w a)) hev
      · exact subset_closure ((hpos w hw h0).2 hA)
  rw [circleEnds_singleton]
  simp only [indicator_apply, Pi.one_apply, hcl, hint]
  by_cases h1 : φ a ∈ P <;> by_cases h2 : φ b ∈ P <;> simp [h1, h2]

section Circle

variable [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ} {c : Fin d → Circle → S}

/-- **Along a circle** that is all of `W` nearby the ends at every point are the ends at the
circle. -/
theorem circleEnds_range (hc : IsCurveFamily c) (hW : IsClosed W) (k : Fin d)
    (hnear : ∀ q ∈ range (c k), ∀ᶠ y in 𝓝 q, y ∈ W ↔ y ∈ range (c k)) {p : S}
    (hp : p ∈ range (c k)) :
    circleEnds (connectedComponentIn Wᶜ s) (range (c k)) =
      circleEnds (connectedComponentIn Wᶜ s) {p} := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set P := connectedComponentIn Wᶜ s
  have hloc : ∀ u : Circle, ∀ᶠ v in 𝓝 u, circleEnds P {c k v} = circleEnds P {c k u} := by
    intro u
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    set q := c k (Circle.exp θ)
    have hk : ∀ᶠ y in 𝓝 q, (y ∈ W ↔ y ∈ range (c k)) ∧
        (y ∈ ⋃ l, range (c l) → y ∈ range (c k)) := by
      refine (hnear q ⟨_, rfl⟩).and ?_
      have hev : ∀ᶠ y in 𝓝 q, ∀ l, l ≠ k → y ∉ range (c l) := eventually_all.2 fun l => by
        rcases eq_or_ne l k with rfl | hl
        · exact Eventually.of_forall fun y h => absurd rfl h
        · exact ((hc.isClosed_range l).isOpen_compl.eventually_mem
            (disjoint_right.1 (hc.disjoint hl) ⟨_, rfl⟩)).mono fun y hy _ => hy
      filter_upwards [hev] with y hy hyU
      obtain ⟨l, hl⟩ := mem_iUnion.1 hyU
      by_contra hne
      exact hy l (fun e => hne (e ▸ hl)) hl
    obtain ⟨r, Ψ, hr, -, hΨ, hsub, -, hax⟩ := FloerAnalysis.exists_straightening_arc
      (n := 1) one_ne_zero hc hc.contMDiff k θ hk
    have hcont : ContinuousOn Ψ.symm (ball 0 1) := hΨ.target_eq ▸ Ψ.continuousOn_symm
    have hopen : ∀ V, IsOpen V → V ⊆ ball (0 : ℂ) 1 → IsOpen (Ψ.symm '' V) := fun V hV hVs =>
      Ψ.isOpen_image_symm_of_subset_target hV (hΨ.target_eq ▸ hVs)
    have hline : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm z ∈ W ↔ Complex.imCLM z = 0 := fun z hz => by
      have hs := Ψ.map_target (hΨ.target_eq.symm ▸ hz)
      have h := hax _ hs
      rw [Ψ.right_inv (hΨ.target_eq.symm ▸ hz)] at h
      rw [(hsub hs).1, Complex.imCLM_apply, ← h]
      exact ⟨fun h' => mem_iUnion.2 ⟨k, h'⟩, (hsub hs).2⟩
    have hI : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 ∧ (-Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      constructor <;> norm_num [mem_ball_zero_iff]
    have hval : ∀ y ∈ Ψ.source, y ∈ range (c k) → circleEnds P {y} =
        P.indicator 1 (Ψ.symm (Complex.I / 2)) + P.indicator 1 (Ψ.symm (-Complex.I / 2)) := by
      intro y hy hyc
      have hz : Ψ y ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hy
      have h := circleEnds_singleton_of_halves (s := s) hW hcont hopen Complex.imCLM hline hz
        ((hax y hy).1 (mem_iUnion.2 ⟨k, hyc⟩)) hI.1 (by simp) hI.2 (by norm_num)
      rwa [Ψ.left_inv hy] at h
    filter_upwards [(hc.continuous k).continuousAt.preimage_mem_nhds
      (Ψ.open_source.mem_nhds hΨ.mem_source)] with v hv
    rw [hval _ hv ⟨v, rfl⟩, hval _ hΨ.mem_source ⟨_, rfl⟩]
  obtain ⟨u₀, rfl⟩ := hp
  have hconst : ∀ u, circleEnds P {c k u} = circleEnds P {c k u₀} := fun u =>
    IsLocallyConstant.apply_eq_of_preconnectedSpace
      (IsLocallyConstant.iff_eventually_eq _ |>.2 hloc) u u₀
  simp only [circleEnds, singleton_subset_iff, range_subset_iff] at hconst ⊢
  have hiff : ∀ u, (c k u ∈ closure P ↔ c k u₀ ∈ closure P) ∧
      (c k u ∈ interior (closure P) ↔ c k u₀ ∈ interior (closure P)) := fun u => by
    have h := hconst u
    have hu := fun h : c k u ∈ interior (closure P) => interior_subset h
    have hu₀ := fun h : c k u₀ ∈ interior (closure P) => interior_subset h
    split_ifs at h <;> simp_all
  exact congrArg₂ (· + ·) (if_congr ⟨fun h => h u₀, fun h u => (hiff u).1.2 h⟩ rfl rfl)
    (if_congr ⟨fun h => h u₀, fun h u => (hiff u).2.2 h⟩ rfl rfl)

end Circle

end Sutured

end
