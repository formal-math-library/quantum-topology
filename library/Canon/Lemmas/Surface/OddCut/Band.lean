/-
A band around a level of a proper function, and connectedness of a sublevel set read in a double
cover.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Bands around a level, and quotient-connectedness

Two lemmas of general topology for cutting a sublevel set of a proper function in a double
cover.

* `Surface.exists_band_subset`: an open set containing the level `f = c` of a continuous
  function with compact sublevel sets contains a band `|f - c| ≤ η`.
* `Surface.nonempty_inter_of_isPreconnected_image`: let `p : F → M` be a continuous surjection
  whose fibres are the orbits `{x, τ x}` of a map `τ`, and `X` a preconnected subset of `M` with
  compact preimage.  Two closed non-empty sets which cover the preimage of `X`, one of them
  `τ`-invariant, meet.
-/

open Set

namespace Surface

/-- **A band around a level.**  Let `f` be a continuous real function with compact sublevel
sets.  An open set containing the level `f = c` contains the band `|f - c| ≤ η` for some
`η > 0`. -/
theorem exists_band_subset {F : Type*} [TopologicalSpace F] {f : F → ℝ} (hf : Continuous f)
    (hproper : ∀ a, IsCompact (f ⁻¹' Iic a)) {c : ℝ} {V : Set F} (hV : IsOpen V)
    (hcV : f ⁻¹' {c} ⊆ V) : ∃ η > 0, ∀ x, |f x - c| ≤ η → x ∈ V := by
  -- the part of the band of width `1` outside `V` is compact and misses the level
  have hK : IsCompact (f ⁻¹' Icc (c - 1) (c + 1) ∩ Vᶜ) :=
    (hproper (c + 1)).of_isClosed_subset
      ((isClosed_Icc.preimage hf).inter hV.isClosed_compl)
      fun x hx => (hx.1 : f x ∈ Icc (c - 1) (c + 1)).2
  rcases (f ⁻¹' Icc (c - 1) (c + 1) ∩ Vᶜ).eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_contra hxV
    have : x ∈ f ⁻¹' Icc (c - 1) (c + 1) ∩ Vᶜ := by
      rw [abs_le] at hx
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hxV⟩
    rw [h0] at this
    exact this
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
      (continuous_abs.comp (hf.sub continuous_const)).continuousOn
    have hpos : 0 < |f x₀ - c| := by
      rw [abs_pos, sub_ne_zero]
      exact fun h => hx₀.2 (hcV h)
    refine ⟨min 1 (|f x₀ - c| / 2), lt_min one_pos (half_pos hpos), fun x hx => ?_⟩
    by_contra hxV
    have hx1 : |f x - c| ≤ 1 := hx.trans (min_le_left _ _)
    have hxK : x ∈ f ⁻¹' Icc (c - 1) (c + 1) ∩ Vᶜ := by
      rw [abs_le] at hx1
      exact ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, hxV⟩
    have h1 : |f x₀ - c| ≤ |f x - c| := hmin hxK
    have h2 : |f x - c| ≤ |f x₀ - c| / 2 := hx.trans (min_le_right _ _)
    linarith

/-- **Quotient-connectedness in a double cover.**  Let `p : F → M` be a continuous surjection
onto a Hausdorff space whose fibres are the orbits `{x, τ x}` of a map `τ`, and let `X` be a
preconnected subset of `M` whose preimage is compact.  If two closed non-empty sets `A` and `B`, the first of them
`τ`-invariant, cover the preimage of `X`, then they meet: their images are closed and cover
`X`, and a point of `B` over a point of the image of `A` lies in `A`. -/
theorem nonempty_inter_of_isPreconnected_image {F M : Type*} [TopologicalSpace F]
    [TopologicalSpace M] [T2Space M] {p : F → M} (hp : Continuous p)
    (hps : Function.Surjective p) {τ : F → F} (hfib : ∀ x y, p x = p y → y = x ∨ y = τ x)
    {X : Set M} (hX : IsPreconnected X) (hXc : IsCompact (p ⁻¹' X)) {A B : Set F}
    (hA : IsClosed A) (hB : IsClosed B) (hAτ : ∀ x ∈ A, τ x ∈ A) (hAB : A ∪ B = p ⁻¹' X) (hAne : A.Nonempty) (hBne : B.Nonempty) : (A ∩ B).Nonempty := by
  have hAX : A ⊆ p ⁻¹' X := hAB ▸ subset_union_left
  have hBX : B ⊆ p ⁻¹' X := hAB ▸ subset_union_right
  have hAc : IsClosed (p '' A) := ((hXc.of_isClosed_subset hA hAX).image hp).isClosed
  have hBc : IsClosed (p '' B) := ((hXc.of_isClosed_subset hB hBX).image hp).isClosed
  have hcover : X ⊆ p '' A ∪ p '' B := by
    intro y hy
    obtain ⟨x, rfl⟩ := hps y
    have hx : x ∈ A ∪ B := by rw [hAB]; exact hy
    exact hx.imp (fun h => mem_image_of_mem p h) fun h => mem_image_of_mem p h
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨y, -, ⟨a', ha', rfl⟩, ⟨b', hb', hab⟩⟩ :=
    isPreconnected_closed_iff.1 hX _ _ hAc hBc hcover
      ⟨p a, hAX ha, mem_image_of_mem p ha⟩ ⟨p b, hBX hb, mem_image_of_mem p hb⟩
  refine ⟨b', ?_, hb'⟩
  rcases hfib a' b' hab.symm with h | h
  · rw [h]; exact ha'
  · rw [h]; exact hAτ a' ha'

end Surface
