/-
Two step functions on the unit interval with the same jumps which agree near one end are equal.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Step functions with the same jumps

A function with values `1` and `-1` which is continuous on the open unit interval minus a finite
set `P` and takes both values near every point of `P` is a step function: it is constant between
two consecutive points of `P` and changes its value at each of them.  Two such functions with
the same set `P` which agree near `0` agree everywhere.  This is how the signs of two faces of a
triangulated surface are compared along a common side which a curve crosses in finitely many
points.

## Main results

* `Surface.exists_forall_eq_and_eq_neg_of_flips`: the values of a step function on a small
  interval around a point.
* `Surface.eqOn_of_flips`: two step functions with the same jumps which agree near `0` are equal.
-/

open Set Topology

namespace Surface

/-- A continuous function with values `1` and `-1` on a preconnected set of real numbers is
constant there. -/
theorem eq_of_isPreconnected_of_eq_one_or_eq_neg_one {s : Set ℝ} (hs : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (h1 : ∀ x ∈ s, f x = 1 ∨ f x = -1) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  rcases h1 x hx with hx1 | hx1 <;> rcases h1 y hy with hy1 | hy1
  · rw [hx1, hy1]
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hx hf
      (show (0 : ℝ) ∈ Icc (f y) (f x) by rw [hx1, hy1]; constructor <;> norm_num)
    rcases h1 z hz with h | h <;> rw [hz0] at h <;> norm_num at h
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hx hy hf
      (show (0 : ℝ) ∈ Icc (f x) (f y) by rw [hx1, hy1]; constructor <;> norm_num)
    rcases h1 z hz with h | h <;> rw [hz0] at h <;> norm_num at h
  · rw [hx1, hy1]

/-- **A step function near a point.**  Let `f` be a continuous function with values `1` and
`-1` on the unit interval minus a set `P`, taking both values near every point of `P`, and let
`J` be an open interval around `u` inside the unit interval which contains no point of `P` other
than `u`.  Then `f` is constant on `J` if `u` is not in `P`, and on the two halves of `J` it has
opposite constant values if `u` is in `P`. -/
theorem exists_forall_eq_and_eq_neg_of_flips {P : Set ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1 \ P)) (hf1 : ∀ u ∈ Ioo (0 : ℝ) 1 \ P, f u = 1 ∨ f u = -1)
    (hfP : ∀ τ ∈ P, ∀ W ∈ 𝓝 τ,
      (∃ u ∈ W ∩ (Ioo 0 1 \ P), f u = 1) ∧ ∃ u ∈ W ∩ (Ioo 0 1 \ P), f u = -1)
    {u ε : ℝ} (hε : 0 < ε) (hJ : Ioo (u - ε) (u + ε) ⊆ Ioo 0 1 ∩ (P \ {u})ᶜ) :
    ∃ a : ℝ, ∀ v ∈ Ioo (u - ε) (u + ε) ∩ (Ioo 0 1 \ P),
      (¬(u ∈ P ∧ u < v) → f v = a) ∧ (u ∈ P ∧ u < v → f v = -a) := by
  by_cases huP : u ∈ P
  · -- the two halves of the interval lie off `P`
    have hL : Ioo (u - ε) u ⊆ Ioo 0 1 \ P := fun v hv => by
      have h := hJ ⟨hv.1, by linarith [hv.2]⟩
      exact ⟨h.1, fun hvP => h.2 ⟨hvP, ne_of_lt hv.2⟩⟩
    have hR : Ioo u (u + ε) ⊆ Ioo 0 1 \ P := fun v hv => by
      have h := hJ ⟨by linarith [hv.1], hv.2⟩
      exact ⟨h.1, fun hvP => h.2 ⟨hvP, ne_of_gt hv.1⟩⟩
    have hmL : u - ε / 2 ∈ Ioo (u - ε) u := ⟨by linarith, by linarith⟩
    have hmR : u + ε / 2 ∈ Ioo u (u + ε) := ⟨by linarith, by linarith⟩
    have hcL : ∀ v ∈ Ioo (u - ε) u, f v = f (u - ε / 2) := fun v hv =>
      eq_of_isPreconnected_of_eq_one_or_eq_neg_one isPreconnected_Ioo (hf.mono hL)
        (fun x hx => hf1 x (hL hx)) hv hmL
    have hcR : ∀ v ∈ Ioo u (u + ε), f v = f (u + ε / 2) := fun v hv =>
      eq_of_isPreconnected_of_eq_one_or_eq_neg_one isPreconnected_Ioo (hf.mono hR)
        (fun x hx => hf1 x (hR hx)) hv hmR
    -- a point of the interval off `P` is in one of the halves
    have hsplit : ∀ v ∈ Ioo (u - ε) (u + ε) ∩ (Ioo 0 1 \ P),
        v ∈ Ioo (u - ε) u ∨ v ∈ Ioo u (u + ε) := by
      intro v hv
      rcases lt_trichotomy v u with h | h | h
      · exact Or.inl ⟨hv.1.1, h⟩
      · exact absurd (h ▸ huP) hv.2.2
      · exact Or.inr ⟨h, hv.1.2⟩
    -- the two values are different
    have hne : f (u + ε / 2) ≠ f (u - ε / 2) := by
      intro heq
      obtain ⟨⟨v₁, hv₁, h₁⟩, v₂, hv₂, h₂⟩ := hfP u huP (Ioo (u - ε) (u + ε))
        (Ioo_mem_nhds (by linarith) (by linarith))
      have e₁ : f v₁ = f (u - ε / 2) := by
        rcases hsplit v₁ hv₁ with h | h
        · exact hcL v₁ h
        · rw [hcR v₁ h, heq]
      have e₂ : f v₂ = f (u - ε / 2) := by
        rcases hsplit v₂ hv₂ with h | h
        · exact hcL v₂ h
        · rw [hcR v₂ h, heq]
      rw [h₁] at e₁
      rw [h₂, ← e₁] at e₂
      norm_num at e₂
    have hneg : f (u + ε / 2) = -f (u - ε / 2) := by
      rcases hf1 _ (hL hmL) with h | h <;> rcases hf1 _ (hR hmR) with h' | h'
      · exact absurd (h'.trans h.symm) hne
      · rw [h, h']
      · rw [h, h', neg_neg]
      · exact absurd (h'.trans h.symm) hne
    refine ⟨f (u - ε / 2), fun v hv => ⟨fun hc => ?_, fun hc => ?_⟩⟩
    · rcases hsplit v hv with h | h
      · exact hcL v h
      · exact absurd ⟨huP, h.1⟩ hc
    · rcases hsplit v hv with h | h
      · exact absurd hc.2 (not_lt.2 h.2.le)
      · rw [hcR v h, hneg]
  · -- the whole interval lies off `P`
    have hJ' : Ioo (u - ε) (u + ε) ⊆ Ioo 0 1 \ P := fun v hv => by
      have h := hJ hv
      exact ⟨h.1, fun hvP => h.2 ⟨hvP, fun hvu => huP (hvu ▸ hvP)⟩⟩
    refine ⟨f u, fun v hv => ⟨fun _ => ?_, fun hc => absurd hc.1 huP⟩⟩
    exact eq_of_isPreconnected_of_eq_one_or_eq_neg_one isPreconnected_Ioo (hf.mono hJ')
      (fun x hx => hf1 x (hJ' hx)) hv.1 ⟨by linarith, by linarith⟩

/-- **Two step functions with the same jumps.**  Let `f` and `g` be continuous functions with
values `1` and `-1` on the unit interval minus a finite set `P`, each taking both values near
every point of `P`.  If they agree near `0`, they agree everywhere. -/
theorem eqOn_of_flips {P : Set ℝ} (hP : P.Finite) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioo 0 1 \ P)) (hg : ContinuousOn g (Ioo 0 1 \ P))
    (hf1 : ∀ u ∈ Ioo (0 : ℝ) 1 \ P, f u = 1 ∨ f u = -1)
    (hg1 : ∀ u ∈ Ioo (0 : ℝ) 1 \ P, g u = 1 ∨ g u = -1)
    (hfP : ∀ τ ∈ P, ∀ W ∈ 𝓝 τ,
      (∃ u ∈ W ∩ (Ioo 0 1 \ P), f u = 1) ∧ ∃ u ∈ W ∩ (Ioo 0 1 \ P), f u = -1)
    (hgP : ∀ τ ∈ P, ∀ W ∈ 𝓝 τ,
      (∃ u ∈ W ∩ (Ioo 0 1 \ P), g u = 1) ∧ ∃ u ∈ W ∩ (Ioo 0 1 \ P), g u = -1)
    (h0 : ∃ δ > 0, ∀ u ∈ Ioo 0 δ, f u = g u) : EqOn f g (Ioo 0 1 \ P) := by
  -- the points near which the two functions agree, and those near which they differ
  have hopen : ∀ R : ℝ → Prop,
      IsOpen {u : ℝ | ∃ ε > 0, ∀ v ∈ Ioo (u - ε) (u + ε) ∩ (Ioo 0 1 \ P), R v} := by
    intro R
    refine isOpen_iff_forall_mem_open.2 fun u ⟨ε, hε, h⟩ => ?_
    refine ⟨Ioo (u - ε) (u + ε), fun w hw => ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
    refine ⟨min (w - (u - ε)) (u + ε - w), lt_min (by linarith [hw.1]) (by linarith [hw.2]),
      fun v hv => h v ⟨⟨?_, ?_⟩, hv.2⟩⟩
    · linarith [hv.1.1, min_le_left (w - (u - ε)) (u + ε - w)]
    · linarith [hv.1.2, min_le_right (w - (u - ε)) (u + ε - w)]
  set U₁ : Set ℝ := {u | ∃ ε > 0, ∀ v ∈ Ioo (u - ε) (u + ε) ∩ (Ioo 0 1 \ P), f v = g v}
  set U₂ : Set ℝ := {u | ∃ ε > 0, ∀ v ∈ Ioo (u - ε) (u + ε) ∩ (Ioo 0 1 \ P), f v ≠ g v}
  have hU₁o : IsOpen U₁ := hopen fun v => f v = g v
  have hU₂o : IsOpen U₂ := hopen fun v => f v ≠ g v
  -- every point of the interval is of one of the two kinds
  have hcover : Ioo (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro u hu
    have hcl : IsClosed (P \ {u}) := (hP.subset sdiff_subset).isClosed
    have hnhds : Ioo (0 : ℝ) 1 ∩ (P \ {u})ᶜ ∈ 𝓝 u :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hu) (hcl.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨a, ha⟩ := exists_forall_eq_and_eq_neg_of_flips hf hf1 hfP hε hball
    obtain ⟨b, hb⟩ := exists_forall_eq_and_eq_neg_of_flips hg hg1 hgP hε hball
    by_cases hab : a = b
    · refine Or.inl ⟨ε, hε, fun v hv => ?_⟩
      by_cases hc : u ∈ P ∧ u < v
      · rw [(ha v hv).2 hc, (hb v hv).2 hc, hab]
      · rw [(ha v hv).1 hc, (hb v hv).1 hc, hab]
    · refine Or.inr ⟨ε, hε, fun v hv => ?_⟩
      by_cases hc : u ∈ P ∧ u < v
      · rw [(ha v hv).2 hc, (hb v hv).2 hc]
        exact fun h => hab (neg_injective h)
      · rw [(ha v hv).1 hc, (hb v hv).1 hc]
        exact hab
  -- near `0` the functions agree
  obtain ⟨δ, hδ, hδeq⟩ := h0
  have hne₁ : (Ioo (0 : ℝ) 1 ∩ U₁).Nonempty := by
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    refine ⟨min δ 1 / 2, ⟨by linarith, by linarith [min_le_right δ 1]⟩, min δ 1 / 2,
      by linarith, fun v hv => ?_⟩
    exact hδeq v ⟨hv.2.1.1, by linarith [hv.1.2, min_le_left δ 1]⟩
  -- no point is of the second kind
  have hempty : ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ U₂ := by
    intro u₀ hu₀ hu₀2
    obtain ⟨u, ⟨hu, ⟨ε₁, hε₁, h₁⟩, ε₂, hε₂, h₂⟩⟩ :=
      isPreconnected_Ioo U₁ U₂ hU₁o hU₂o hcover hne₁ ⟨u₀, hu₀, hu₀2⟩
    -- a point off `P` near `u`
    have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    have hinf : (Ioo (max (u - min ε₁ ε₂) 0) (min (u + min ε₁ ε₂) 1)).Infinite :=
      Ioo_infinite (max_lt (lt_min (by linarith) (by linarith [hu.2]))
        (lt_min (by linarith [hu.1]) one_pos))
    obtain ⟨v, hv, hvP⟩ := (hinf.sdiff hP).nonempty
    have hv1 : u - min ε₁ ε₂ < v := lt_of_le_of_lt (le_max_left _ _) hv.1
    have hv2 : (0 : ℝ) < v := lt_of_le_of_lt (le_max_right _ _) hv.1
    have hv3 : v < u + min ε₁ ε₂ := lt_of_lt_of_le hv.2 (min_le_left _ _)
    have hv4 : v < 1 := lt_of_lt_of_le hv.2 (min_le_right _ _)
    refine h₂ v ⟨⟨?_, ?_⟩, ⟨hv2, hv4⟩, hvP⟩ (h₁ v ⟨⟨?_, ?_⟩, ⟨hv2, hv4⟩, hvP⟩)
    · linarith [min_le_right ε₁ ε₂]
    · linarith [min_le_right ε₁ ε₂]
    · linarith [min_le_left ε₁ ε₂]
    · linarith [min_le_left ε₁ ε₂]
  intro u hu
  obtain ⟨ε, hε, h⟩ : u ∈ U₁ := (hcover hu.1).resolve_right (hempty u hu.1)
  exact h u ⟨⟨by linarith, by linarith⟩, hu⟩

end Surface
