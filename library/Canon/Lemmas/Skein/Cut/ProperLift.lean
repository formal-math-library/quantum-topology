import Canon.Lemmas.Skein.Cut.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Lifting a rectangle through a closed map with finite fibres

Let `j : X → Y` be a closed map with finite fibres from a Hausdorff space onto `Y`, as is the map
that glues boundary arcs of a surface.  Let `K` be a set of a normed space that lies between a
convex set `R₀` and its closure.  A continuous map of `K` to `Y` that has exactly one point of
`X` above each of its values on `R₀` lifts to a continuous map of `K` to `X`: at a point of `K`
the lift takes the one point above the value there to which the lifts of the near points of `R₀`
tend.  Nothing is asked of `Y`, and `X` need not be regular.  The case of the closed rectangle
`Skein.bandRect` and its part `0 < t < 1` lifts a band through the gluing map; the case of a
product of an interval with the rectangle lifts a family of bands.

## Main statements

* `Skein.exists_continuousOn_lift_of_convex`: the lift.
* `Skein.exists_continuousOn_lift_bandRect`: the lift of a rectangle.
-/

open Set Topology

namespace Skein

section ProperLift

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : X → Y}

/-- A closed map carries a small neighbourhood of a point back into a given neighbourhood of the
fibre over the point. -/
private theorem exists_isOpen_preimage_subset_of_isClosedMap (hcl : IsClosedMap j) {y : Y}
    {N : Set X} (hN : IsOpen N) (hy : j ⁻¹' {y} ⊆ N) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ j ⁻¹' V ⊆ N := by
  refine ⟨(j '' Nᶜ)ᶜ, (hcl _ hN.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx (hy rfl)
  · intro x hx
    by_contra hxN
    exact hx ⟨x, hxN, rfl⟩

/-- **Lifting through a closed map with finite fibres.**  Let `j` be a closed map with finite
fibres from a Hausdorff space onto `Y`, and let `K` be a set of a normed space between a convex
set `R₀` and its closure.  A continuous map `β` of `K` whose values on `R₀` have exactly one
point above them lifts to a continuous map of `K`. -/
theorem exists_continuousOn_lift_of_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [T2Space X] (hcl : IsClosedMap j) (hsurj : Function.Surjective j)
    (hfin : ∀ y, (j ⁻¹' {y}).Finite) {K R₀ : Set V} (hR₀ : Convex ℝ R₀) (hsub : R₀ ⊆ K)
    (hK : K ⊆ closure R₀) {β : V → Y} (hβ : ContinuousOn β K)
    (hinj : ∀ p ∈ R₀, ∀ x x', j x = β p → j x' = β p → x = x') :
    ∃ g : V → X, ContinuousOn g K ∧ ∀ p ∈ K, j (g p) = β p := by
  classical
  -- every point of `K` is a limit of points of `R₀`
  have hdense : ∀ p ∈ K, ∀ ε : ℝ, 0 < ε → ∃ q ∈ R₀, dist q p < ε := by
    intro p hp ε hε
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 (hK hp) ε hε
    exact ⟨q, hq, by rwa [dist_comm]⟩
  -- a section of `j` along `β`: on `R₀` it is the only lift
  set g₀ : V → X := fun p => Function.surjInv hsurj (β p) with hg₀
  have hjg₀ : ∀ p, j (g₀ p) = β p := fun p => Function.surjInv_eq hsurj (β p)
  have : Nonempty X := ⟨g₀ 0⟩
  -- `β` carries the points of `K` near `p` into a neighbourhood of `β p`
  have hnear : ∀ p ∈ K, ∀ W : Set Y, IsOpen W → β p ∈ W →
      ∃ ε > 0, ∀ q ∈ K, dist q p < ε → β q ∈ W := by
    intro p hp W hW hpW
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1
      ((hβ p hp).preimage_mem_nhdsWithin (hW.mem_nhds hpW))
    exact ⟨ε, hε, fun q hq hd => h ⟨Metric.mem_ball.2 hd, hq⟩⟩
  -- the lift is continuous on `R₀`, because `j` is closed
  have hcont₀ : ContinuousOn g₀ R₀ := by
    intro p hp
    rw [ContinuousWithinAt, tendsto_nhds]
    intro U hU hpU
    have hfib : j ⁻¹' {β p} ⊆ U := by
      intro x hx
      rw [hinj p hp x (g₀ p) hx (hjg₀ p)]
      exact hpU
    obtain ⟨W, hW, hpW, hWU⟩ := exists_isOpen_preimage_subset_of_isClosedMap hcl hU hfib
    obtain ⟨ε, hε, h⟩ := hnear p (hsub hp) W hW hpW
    refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun q hq => hWU ?_⟩
    show j (g₀ q) ∈ W
    rw [hjg₀]
    exact h q (hsub hq.2) (Metric.mem_ball.1 hq.1)
  -- at every point of `K` the lifts of the near points of `R₀` tend to a point above the value
  have hlim : ∀ p ∈ K, ∃ x, j x = β p ∧ ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ ε > 0, ∀ q ∈ R₀, dist q p < ε → g₀ q ∈ U := by
    intro p hp
    set F : Set X := j ⁻¹' {β p} with hF
    obtain ⟨N, hN, hdisj⟩ := (hfin (β p)).t2_separation
    have hNo : IsOpen (⋃ x ∈ F, N x) := isOpen_biUnion fun x _ => (hN x).2
    have hFN : F ⊆ ⋃ x ∈ F, N x := fun x hx => mem_biUnion hx (hN x).1
    obtain ⟨W, hW, hpW, hWN⟩ := exists_isOpen_preimage_subset_of_isClosedMap hcl hNo hFN
    obtain ⟨ε, hε, h⟩ := hnear p hp W hW hpW
    -- a small convex piece of `R₀`
    set C : Set V := R₀ ∩ Metric.ball p ε with hC
    have hCconv : Convex ℝ C := hR₀.inter (convex_ball p ε)
    have hCimg : g₀ '' C ⊆ ⋃ x ∈ F, N x := by
      rintro _ ⟨q, hq, rfl⟩
      apply hWN
      show j (g₀ q) ∈ W
      rw [hjg₀]
      exact h q (hsub hq.1) (Metric.mem_ball.1 hq.2)
    have hpre : IsPreconnected (g₀ '' C) :=
      hCconv.isPreconnected.image _ (hcont₀.mono inter_subset_left)
    obtain ⟨c, hcR, hcd⟩ := hdense p hp ε hε
    have hc : c ∈ C := ⟨hcR, Metric.mem_ball.2 hcd⟩
    obtain ⟨x₀, hx₀F, hcx₀⟩ : ∃ x₀ ∈ F, g₀ c ∈ N x₀ := by
      simpa using hCimg ⟨c, hc, rfl⟩
    -- the lift of the piece lies in the neighbourhood of one point `x₀` of the fibre
    set v : Set X := ⋃ x ∈ F \ {x₀}, N x with hv
    have hvo : IsOpen v := isOpen_biUnion fun x _ => (hN x).2
    have huv : Disjoint (N x₀) v := by
      rw [disjoint_iUnion₂_right]
      intro x hx
      exact hdisj hx₀F hx.1 (Ne.symm hx.2)
    have hcover : g₀ '' C ⊆ N x₀ ∪ v := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hCimg hz)
      by_cases hxx : x = x₀
      · left
        rw [← hxx]
        exact hzx
      · right
        exact mem_biUnion (show x ∈ F \ {x₀} from ⟨hx, hxx⟩) hzx
    have hsubN : g₀ '' C ⊆ N x₀ := by
      rcases hpre.subset_or_subset (hN x₀).2 hvo huv hcover with h1 | h1
      · exact h1
      · exact absurd (h1 ⟨c, hc, rfl⟩) fun hcv => Set.disjoint_left.1 huv hcx₀ hcv
    refine ⟨x₀, hx₀F, fun U hU hxU => ?_⟩
    have hNo' : IsOpen ((N x₀ ∩ U) ∪ v) := ((hN x₀).2.inter hU).union hvo
    have hFN' : F ⊆ (N x₀ ∩ U) ∪ v := by
      intro x hx
      by_cases hxx : x = x₀
      · left
        rw [hxx]
        exact ⟨(hN x₀).1, hxU⟩
      · right
        exact mem_biUnion (show x ∈ F \ {x₀} from ⟨hx, hxx⟩) (hN x).1
    obtain ⟨W', hW', hpW', hWN'⟩ := exists_isOpen_preimage_subset_of_isClosedMap hcl hNo' hFN'
    obtain ⟨ε', hε', h'⟩ := hnear p hp W' hW' hpW'
    refine ⟨min ε ε', lt_min hε hε', fun q hq hd => ?_⟩
    have hqC : q ∈ C := ⟨hq, Metric.mem_ball.2 (hd.trans_le (min_le_left _ _))⟩
    have h1 : g₀ q ∈ N x₀ := hsubN ⟨q, hqC, rfl⟩
    have h2 : g₀ q ∈ (N x₀ ∩ U) ∪ v := by
      apply hWN'
      show j (g₀ q) ∈ W'
      rw [hjg₀]
      exact h' q (hsub hq) (hd.trans_le (min_le_right _ _))
    rcases h2 with h2 | h2
    · exact h2.2
    · exact absurd h2 fun hv' => Set.disjoint_left.1 huv h1 hv'
  choose! g hg using hlim
  refine ⟨g, ?_, fun p hp => (hg p hp).1⟩
  -- continuity of the limit values: the fibre over `β p` is finite and `X` is Hausdorff
  intro p hp
  rw [ContinuousWithinAt, tendsto_nhds]
  intro U hU hpU
  set F : Set X := j ⁻¹' {β p} with hF
  obtain ⟨N₀, M, hN₀, hM, hxN₀, hFM, hdisj⟩ : ∃ N₀ M : Set X, IsOpen N₀ ∧ IsOpen M ∧
      g p ∈ N₀ ∧ F \ {g p} ⊆ M ∧ Disjoint N₀ M := by
    have h1 : IsCompact ({g p} : Set X) := isCompact_singleton
    have h2 : IsCompact (F \ {g p}) := ((hfin (β p)).subset sdiff_subset).isCompact
    have h3 : Disjoint ({g p} : Set X) (F \ {g p}) := disjoint_sdiff_right
    obtain ⟨N₀, M, hN₀, hM, h4, h5, h6⟩ := SeparatedNhds.of_isCompact_isCompact h1 h2 h3
    exact ⟨N₀, M, hN₀, hM, h4 rfl, h5, h6⟩
  have hNo : IsOpen ((N₀ ∩ U) ∪ M) := (hN₀.inter hU).union hM
  have hFN : F ⊆ (N₀ ∩ U) ∪ M := by
    intro x hx
    by_cases hxx : x = g p
    · left
      rw [hxx]
      exact ⟨hxN₀, hpU⟩
    · right
      exact hFM ⟨hx, hxx⟩
  obtain ⟨W, hW, hpW, hWN⟩ := exists_isOpen_preimage_subset_of_isClosedMap hcl hNo hFN
  obtain ⟨ε₁, hε₁, h1⟩ := hnear p hp W hW hpW
  obtain ⟨ε₂, hε₂, h2⟩ := (hg p hp).2 (N₀ ∩ U) (hN₀.inter hU) ⟨hxN₀, hpU⟩
  refine Metric.mem_nhdsWithin_iff.2 ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq => ?_⟩
  obtain ⟨hqb, hqK⟩ := hq
  have hqd : dist q p < min ε₁ ε₂ := Metric.mem_ball.1 hqb
  have hgq : g q ∈ (N₀ ∩ U) ∪ M := by
    apply hWN
    show j (g q) ∈ W
    rw [(hg q hqK).1]
    exact h1 q hqK (hqd.trans_le (min_le_left _ _))
  rcases hgq with hgq | hgq
  · exact hgq.2
  · exfalso
    obtain ⟨δ, hδ, h3⟩ := (hg q hqK).2 M hM hgq
    obtain ⟨q', hq', hd'⟩ := hdense q hqK _ (lt_min hδ (sub_pos.2 hqd))
    have hq'p : dist q' p < min ε₁ ε₂ := by
      have := dist_triangle q' q p
      have := hd'.trans_le (min_le_right _ _)
      linarith
    have h4 : g₀ q' ∈ N₀ ∩ U := h2 q' hq' (hq'p.trans_le (min_le_right _ _))
    have h5 : g₀ q' ∈ M := h3 q' hq' (hd'.trans_le (min_le_left _ _))
    exact Set.disjoint_left.1 hdisj h4.1 h5

/-- **Lifting a rectangle.**  Let `j` be a continuous closed map with finite fibres from a
Hausdorff space onto `Y`.  A continuous map `β` of the closed rectangle whose values on the part
`0 < t < 1` have exactly one point above them lifts to a continuous map of the closed rectangle. -/
theorem exists_continuousOn_lift_bandRect [T2Space X] (_hj : Continuous j) (hcl : IsClosedMap j)
    (hsurj : Function.Surjective j) (hfin : ∀ y, (j ⁻¹' {y}).Finite) {β : ℝ × ℝ → Y}
    (hβ : ContinuousOn β bandRect)
    (hinj : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ x x', j x = β p → j x' = β p → x = x') :
    ∃ g : ℝ × ℝ → X, ContinuousOn g bandRect ∧ ∀ p ∈ bandRect, j (g p) = β p := by
  refine exists_continuousOn_lift_of_convex hcl hsurj hfin
    ((convex_Ioo (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
    (prod_mono Ioo_subset_Icc_self subset_rfl) ?_ hβ hinj
  rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_Icc]

end ProperLift

end Skein
