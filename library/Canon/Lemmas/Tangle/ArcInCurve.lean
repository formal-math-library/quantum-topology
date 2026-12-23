import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Arcs inside curves

Point-set facts about an arc lying on a parametrised curve in a Hausdorff space, free of any
definition of a tangle.

* `TangleB.exists_subset_of_isPreconnected`: a connected set inside a finite union of pairwise
  disjoint closed sets lies in one of them.
* `TangleB.exists_continuousOn_lift`: a continuous map into the image of a compact set under a
  continuous map `γ`, injective on the part where the values are taken, lifts continuously
  through `γ`.
* `TangleB.exists_window`: an arc lying on an injective open piece of a curve is the image of a
  closed parameter interval, the two parameters corresponding by a strictly monotone map.
* `TangleB.exists_notMem_iUnion_image`: a simple closed curve is not covered by finitely many
  pairwise disjoint arcs.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- A nonempty connected set inside a finite union of pairwise disjoint closed sets lies in one
of them. -/
theorem exists_subset_of_isPreconnected {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {S : Set X} (hS : IsPreconnected S) (hne : S.Nonempty) {C : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hsub : S ⊆ ⋃ i, C i) : ∃ i, S ⊆ C i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, fun y hy => ?_⟩
  by_contra hyi
  have hB : IsClosed (⋃ j ∈ {j | j ≠ i}, C j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hC j
  have hcov : S ⊆ C i ∪ ⋃ j ∈ {j | j ≠ i}, C j := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_biUnion hji hj)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
  have hji : j ≠ i := fun h => hyi (h ▸ hj)
  obtain ⟨z, -, hzi, hzB⟩ := (isPreconnected_closed_iff.1 hS) _ _ (hC i) hB hcov
    ⟨x, hx, hi⟩ ⟨y, hy, mem_biUnion hji hj⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzB
  exact (hdisj k i hk).le_bot ⟨hzk, hzi⟩

/-- Lifting through a map that is injective on a part `K₀` of a compact set `K`: a continuous
map `h` with values in `γ '' K₀`, whose values are not taken by `γ` on `K \ K₀`, factors through
`γ` by a continuous map into `K₀`. -/
theorem exists_continuousOn_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {K K₀ : Set X} (hK : IsCompact K) (hK₀ : K₀ ⊆ K) {γ : X → E}
    (hγ : ContinuousOn γ K) (hinj : InjOn γ K₀) {h : Y → E} {D : Set Y} (hh : ContinuousOn h D)
    (hsub : ∀ y ∈ D, h y ∈ γ '' K₀) (hoff : ∀ y ∈ D, ∀ t ∈ K, γ t = h y → t ∈ K₀) :
    ∃ g : Y → X, ContinuousOn g D ∧ ∀ y ∈ D, g y ∈ K₀ ∧ γ (g y) = h y := by
  have hex : ∀ y : Y, ∃ x : X, y ∈ D → x ∈ K₀ ∧ γ x = h y := by
    intro y
    by_cases hy : y ∈ D
    · obtain ⟨x, hx, hxy⟩ := hsub y hy
      exact ⟨x, fun _ => ⟨hx, hxy⟩⟩
    · exact ⟨Classical.arbitrary X, fun h' => absurd h' hy⟩
  choose g hg using hex
  refine ⟨g, fun y hy => ?_, hg⟩
  have hev : ∀ᶠ x in 𝓝[D] y, g x ∈ K :=
    eventually_mem_nhdsWithin.mono fun x hx => hK₀ (hg x hx).1
  refine hK.tendsto_nhds_of_unique_mapClusterPt hev fun t ht hcl => ?_
  have : (𝓝 t ⊓ map g (𝓝[D] y)).NeBot := hcl
  have h1 : Tendsto γ (𝓝 t ⊓ map g (𝓝[D] y)) (𝓝 (γ t)) :=
    (hγ t ht).mono_left (inf_le_inf_left _ (le_principal_iff.2 hev))
  have h2 : Tendsto γ (𝓝 t ⊓ map g (𝓝[D] y)) (𝓝 (h y)) := by
    have h3 : Tendsto (γ ∘ g) (𝓝[D] y) (𝓝 (h y)) :=
      (hh y hy).congr' (eventually_mem_nhdsWithin.mono fun x hx => (hg x hx).2.symm)
    exact (tendsto_map'_iff.2 h3).mono_left inf_le_right
  have hγt : γ t = h y := tendsto_nhds_unique h1 h2
  exact hinj (hoff y hy t ht hγt) (hg y hy).1 (hγt.trans (hg y hy).2.symm)

/-- The window of an arc inside a curve: if the arc `α '' [0, 1]` lies on `γ '' (u, v)`, where
`γ` is injective, and does not contain `γ u`, `γ v`, then it is the image under `γ` of a closed
parameter interval `[t₀, t₁]` inside `(u, v)`, and the parameters correspond by a strictly
monotone map `f` with `γ ∘ f = α` on `[0, 1]`. -/
theorem exists_window {γ α : ℝ → E} {u v : ℝ} (hγ : ContinuousOn γ (Icc u v))
    (hinj : InjOn γ (Ioo u v)) (hα : ContinuousOn α (Icc 0 1)) (hαinj : InjOn α (Icc 0 1))
    (hsub : α '' Icc 0 1 ⊆ γ '' Ioo u v) (hu : γ u ∉ α '' Icc 0 1) (hv : γ v ∉ α '' Icc 0 1) :
    ∃ (f : ℝ → ℝ) (t₀ t₁ : ℝ), u < t₀ ∧ t₀ < t₁ ∧ t₁ < v ∧ ContinuousOn f (Icc 0 1) ∧
      (StrictMonoOn f (Icc 0 1) ∧ f 0 = t₀ ∧ f 1 = t₁ ∨
        StrictAntiOn f (Icc 0 1) ∧ f 0 = t₁ ∧ f 1 = t₀) ∧
      f '' Icc 0 1 = Icc t₀ t₁ ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ (f s) = α s := by
  obtain ⟨f, hf, hfγ⟩ := exists_continuousOn_lift isCompact_Icc Ioo_subset_Icc_self hγ hinj hα
    (fun y hy => hsub (mem_image_of_mem α hy)) (fun y hy t ht hty => by
      refine ⟨lt_of_le_of_ne ht.1 fun h => hu ?_, lt_of_le_of_ne ht.2 fun h => hv ?_⟩
      · exact ⟨y, hy, by rw [h, hty]⟩
      · exact ⟨y, hy, by rw [← h, hty]⟩)
  have hfinj : InjOn f (Icc 0 1) := fun a ha b hb hab =>
    hαinj ha hb (by rw [← (hfγ a ha).2, ← (hfγ b hb).2, hab])
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hf.strictMonoOn_of_injOn_Icc' zero_le_one hfinj with hmono | hanti
  · refine ⟨f, f 0, f 1, (hfγ 0 h0).1.1, hmono h0 h1 zero_lt_one, (hfγ 1 h1).1.2, hf,
      Or.inl ⟨hmono, rfl, rfl⟩, ?_, fun s hs => (hfγ s hs).2⟩
    refine Subset.antisymm ?_ (intermediate_value_Icc zero_le_one hf)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hmono.monotoneOn h0 hs hs.1, hmono.monotoneOn hs h1 hs.2⟩
  · refine ⟨f, f 1, f 0, (hfγ 1 h1).1.1, hanti h0 h1 zero_lt_one, (hfγ 0 h0).1.2, hf,
      Or.inr ⟨hanti, rfl, rfl⟩, ?_, fun s hs => (hfγ s hs).2⟩
    refine Subset.antisymm ?_ (intermediate_value_Icc' zero_le_one hf)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hanti.antitoneOn hs h1 hs.2, hanti.antitoneOn h0 hs hs.1⟩

/-- A simple closed curve, given as a continuous map of period one that is injective on a
period, is not covered by finitely many pairwise disjoint arcs. -/
theorem exists_notMem_iUnion_image {ι : Type*} [Finite ι] {γ : ℝ → E} (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) (hinj : InjOn γ (Ico 0 1)) {α : ι → ℝ → E}
    (hα : ∀ j, ContinuousOn (α j) (Icc 0 1)) (hαinj : ∀ j, InjOn (α j) (Icc 0 1))
    (hdisj : ∀ j l, j ≠ l → Disjoint (α j '' Icc 0 1) (α l '' Icc 0 1)) :
    ∃ τ, ∀ j, γ τ ∉ α j '' Icc 0 1 := by
  by_contra hcon
  have hcov : ∀ τ, ∃ j, γ τ ∈ α j '' Icc 0 1 := by
    intro τ
    by_contra hτ
    exact hcon ⟨τ, fun j hj => hτ ⟨j, hj⟩⟩
  obtain ⟨j, hj⟩ := exists_subset_of_isPreconnected (S := (univ : Set ℝ)) isPreconnected_univ
    univ_nonempty (C := fun j => γ ⁻¹' (α j '' Icc 0 1))
    (fun j => ((isCompact_Icc.image_of_continuousOn (hα j)).isClosed).preimage hγ)
    (fun j l hjl => (hdisj j l hjl).preimage γ)
    (fun τ _ => mem_iUnion.2 (hcov τ))
  obtain ⟨g, hg, hgα⟩ := exists_continuousOn_lift (K := Icc (0 : ℝ) 1) isCompact_Icc
    Subset.rfl (hα j) (hαinj j) (h := γ) (D := univ) hγ.continuousOn
    (fun y _ => hj (mem_univ y)) (fun _ _ t ht _ => ht)
  have hgper : ∀ y, g (y + 1) = g y := fun y =>
    hαinj j (hgα _ (mem_univ _)).1 (hgα _ (mem_univ _)).1
      (by rw [(hgα _ (mem_univ _)).2, (hgα _ (mem_univ _)).2, hper y])
  have hginj : InjOn g (Ico 0 1) := fun a ha b hb hab =>
    hinj ha hb (by rw [← (hgα a (mem_univ a)).2, ← (hgα b (mem_univ b)).2, hab])
  have hg1 : g 1 = g 0 := by simpa using hgper 0
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : g 0 ≠ g (1 / 2) := fun h => by
    have := hginj h0 hhalf h
    norm_num at this
  have hc1 : ContinuousOn g (Icc 0 (1 / 2)) := hg.mono (subset_univ _)
  have hc2 : ContinuousOn g (Icc (1 / 2) 1) := hg.mono (subset_univ _)
  have key : ∀ s₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ s₂ ∈ Ioo (1 / 2 : ℝ) 1, g s₁ ≠ g s₂ := by
    intro s₁ hs₁ s₂ hs₂ h
    have := hginj ⟨hs₁.1.le, hs₁.2.trans (by norm_num)⟩
      ⟨(show (0 : ℝ) ≤ 1 / 2 by norm_num).trans hs₂.1.le, hs₂.2⟩ h
    exact absurd this (hs₁.2.trans hs₂.1).ne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc⟩ := exists_between hlt
    obtain ⟨s₁, hs₁, hs₁c⟩ := intermediate_value_Ioo (by norm_num) hc1 hc
    obtain ⟨s₂, hs₂, hs₂c⟩ := intermediate_value_Ioo' (by norm_num) hc2
      (show c ∈ Ioo (g 1) (g (1 / 2)) by rwa [hg1])
    exact key s₁ hs₁ s₂ hs₂ (hs₁c.trans hs₂c.symm)
  · obtain ⟨c, hc⟩ := exists_between hgt
    obtain ⟨s₁, hs₁, hs₁c⟩ := intermediate_value_Ioo' (by norm_num) hc1 hc
    obtain ⟨s₂, hs₂, hs₂c⟩ := intermediate_value_Ioo (by norm_num) hc2
      (show c ∈ Ioo (g (1 / 2)) (g 1) by rwa [hg1])
    exact key s₁ hs₁ s₂ hs₂ (hs₁c.trans hs₂c.symm)

end TangleB
