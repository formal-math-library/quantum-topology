import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement

/-!
# Surfaces that agree over a part of the plane

Cobordisms with the same positive frames over a part of the plane during a stretch of time have
there the same points, tangent planes and general position, and their slices pass common points
the same way.

## Main definitions

* `LinkCobordism.AgreeOn`, `LinkCobordism.AgreeOff`: agreement over a set, and off an open disc.

## Main results

* `LinkCobordism.AgreeOn.isGenericOver`, `LinkCobordism.AgreeOn.exists_pos_smul`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ K₀ K₁ : Link}

/-- The cobordisms have the same positive frames at the points of the times `I` over the set. -/
def AgreeOn (T : LinkCobordism L₀ L₁) (T' : LinkCobordism K₀ K₁) (Ω : Set (ℝ × ℝ))
    (I : Set ℝ) : Prop :=
  ∀ p u v, p.2 ∈ I → shadowPoint p ∈ Ω →
    (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)

/-- The cobordisms have the same positive frames at the points of the times `I` that are not over
the open disc. -/
abbrev AgreeOff (T : LinkCobordism L₀ L₁) (T' : LinkCobordism K₀ K₁) (centre : ℝ × ℝ) (radius : ℝ)
    (I : Set ℝ) : Prop :=
  AgreeOn T T' (openRoundDisc centre radius)ᶜ I

variable {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁} {Ω : Set (ℝ × ℝ)} {t : ℝ}
  {I J : Set ℝ} {p : SpaceTime}

namespace AgreeOn

theorem symm (h : AgreeOn T T' Ω I) : AgreeOn T' T Ω I :=
  fun p u v hp hs => (h p u v hp hs).symm

theorem mono (h : AgreeOn T T' Ω I) (hJ : J ⊆ I) : AgreeOn T T' Ω J :=
  fun p u v hp => h p u v (hJ hp)

theorem mono_set (h : AgreeOn T T' Ω I) {Ω' : Set (ℝ × ℝ)} (hΩ : Ω' ⊆ Ω) : AgreeOn T T' Ω' I :=
  fun p u v hp hs => h p u v hp (hΩ hs)

variable (h : AgreeOn T T' Ω I)
include h

/-- The same points there. -/
theorem mem_carrier_iff (hp : p.2 ∈ I) (hs : shadowPoint p ∈ Ω) :
    p ∈ T.carrier ↔ p ∈ T'.carrier := by
  simp [mem_carrier_iff_exists_frame, h p _ _ hp hs]

/-- The same tangent planes there. -/
theorem tangentSpan_eq (hT : p ∈ T.carrier) (hp : p.2 ∈ I)
    (hs : shadowPoint p ∈ Ω) :
    tangentSpan T'.carrier p = tangentSpan T.carrier p := by
  obtain ⟨u, v, hf⟩ := mem_carrier_iff_exists_frame.1 hT
  rw [← T.span_pair_eq_tangentSpan hf, T'.span_pair_eq_tangentSpan ((h p u v hp hs).1 hf)]

/-- The same critical points there. -/
theorem isCriticalPoint_iff (hp : p.2 ∈ I) (hs : shadowPoint p ∈ Ω) :
    T.IsCriticalPoint p ↔ T'.IsCriticalPoint p :=
  ⟨fun hc => ⟨(h.mem_carrier_iff hp hs).1 hc.1, h.tangentSpan_eq hc.1 hp hs ▸ hc.2⟩,
    fun hc => ⟨(h.mem_carrier_iff hp hs).2 hc.1,
      h.tangentSpan_eq ((h.mem_carrier_iff hp hs).2 hc.1) hp hs ▸ hc.2⟩⟩

/-- The same general position there. -/
theorem isGenericOver {U : Set (ℝ × ℝ)} (hg : T.IsGenericOver t U) (ht : t ∈ I)
    (hU : ∀ x ∈ U, x ∈ Ω) : T'.IsGenericOver t U := by
  obtain ⟨h₁, h₂, h₃⟩ := hg
  have hX : ∀ {q : SpaceTime}, q ∈ {q ∈ T'.carrier | q.2 = t ∧ shadowPoint q ∈ U} →
      q ∈ {q ∈ T.carrier | q.2 = t ∧ shadowPoint q ∈ U} ∧
        tangentSpan T'.carrier q = tangentSpan T.carrier q := by
    rintro q ⟨hq, rfl, hqU⟩
    have hqT := (h.mem_carrier_iff ht (hU _ hqU)).2 hq
    exact ⟨⟨hqT, rfl, hqU⟩, h.tangentSpan_eq hqT ht (hU _ hqU)⟩
  refine ⟨fun q hq => ?_, fun q hq q' hq' he hne => ?_,
    fun q hq q' hq' q'' hq'' => h₃ q (hX hq).1 q' (hX hq').1 q'' (hX hq'').1⟩
  · obtain ⟨hcrit, hvert⟩ := h₁ q (hX hq).1
    rw [IsCriticalPoint, HasNoVerticalTangent, (hX hq).2]
    exact ⟨fun hc => hcrit ⟨(hX hq).1.1, hc.2⟩, hvert⟩
  · rw [CrossesAt, (hX hq).2, (hX hq').2]
    exact h₂ q (hX hq).1 q' (hX hq').1 he hne

variable {L L' : Link} (hL : T.IsSliceAt t L) (hL' : T'.IsSliceAt t L') (ht : t ∈ I)
include hL hL' ht

/-- Slices at a time of agreement have the same points there. -/
theorem mem_image_iff {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∈ Ω) :
    x ∈ L.image ↔ x ∈ L'.image := by
  exact (Set.ext_iff.1 hL.1 x).symm.trans
    ((h.mem_carrier_iff (p := (x, t)) ht hx).trans (Set.ext_iff.1 hL'.1 x))

/-- Slices at a time of agreement pass their common points there the same way. -/
theorem exists_pos_smul {i : Fin L.numComponents} {j : Fin L'.numComponents} {s u : ℝ}
    (he : L'.curve j u = L.curve i s) (hs : L.shadow i s ∈ Ω) :
    ∃ k : ℝ, 0 < k ∧ deriv (L.curve i) s = k • deriv (L'.curve j) u := by
  obtain ⟨w, hw, hpos⟩ := hL.2 i s
  obtain ⟨w', hw', hpos'⟩ := hL'.2 j u
  rw [he, ← h (L.curve i s, t) _ _ ht hs] at hpos'
  exact T.exists_pos_smul_of_isPositiveFrame hpos' hpos hw' hw

end AgreeOn

end Canon.LinkCobordism

end
