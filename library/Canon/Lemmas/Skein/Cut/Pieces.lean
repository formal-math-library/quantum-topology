/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Preimage
import Canon.Lemmas.Skein.Cut.Heights
import Canon.Lemmas.Skein.Cut.LiftTransverse
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.Splitting

/-!
# The pieces of a transverse tangle

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  A stated tangle of
`S` that is vertically transverse to the wall is cut into a stated tangle of `S₁`: the preimage
of its bands is the set of bands of a stated tangle, the ends that go to the boundary of `S` keep
their states, and the new ends over the wall can be given the state `+`.  Whatever the states of
its ends, a stated tangle of `S₁` with these bands is vertically transverse to the preimages of
the further curves to which the tangle of `S` is transverse jointly with the wall.

## Main statements

* `Skein.IsCutMap.exists_lift`: a stated tangle that is vertically transverse to the wall has a
  lift to the cut surface.
* `Skein.IsCutMap.isJointlyVerticallyTransverse_of_eq_preimage`: the pieces of a tangle which is
  transverse to several curves at once, the wall being one of them, are transverse to the
  preimages of the curves that meet neither the wall nor the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace IsCutMap

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

/-- **The pieces are transverse to the other walls.**  Let `j : S₁ → S` cut the surface `S`
along the wall `W`, and let the stated tangle `K` of `S` be vertically transverse to the curves
`c k` at once, the wall being one of them.  Every stated tangle of `S₁` whose bands are the
preimage of the bands of `K` is vertically transverse, at once, to the preimages of the curves
`c k` that meet neither the wall nor the boundary. -/
theorem isJointlyVerticallyTransverse_of_eq_preimage [T2Space S₁] (hj : IsCutMap j W)
    {ι : Type*} {c : ι → Set S} {k₀ : ι} (hk₀ : c k₀ = W)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.IsJointlyVerticallyTransverse c)
    {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hB : K₁.1.1 = Prod.map j id ⁻¹' K.1.1) :
    K₁.IsJointlyVerticallyTransverse (fun k : {k : ι // Disjoint (c k) W ∧
      Disjoint (c k) ((𝓡∂ 2).boundary S)} => j ⁻¹' c k.1) := by
  obtain ⟨n, m, cl, a, σ, h, hK1, hcross⟩ := hK
  have hKb : K.1.1 = bandSystemSet cl a := congrArg Prod.fst hK1
  obtain ⟨hclW, haW, hhW⟩ := hcross k₀
  rw [hk₀] at hclW haW hhW
  rw [hKb] at hhW
  obtain ⟨n₁, m₁, cl₁, a₁, h₁, hset₁, hcl₁, ha₁, -⟩ :=
    hj.exists_isTangleParam_preimage h hclW haW
      (hj.apply_eq_of_mem_connectedComponentIn_boundary h hhW)
  have hB₁ : K₁.1.1 = bandSystemSet cl₁ a₁ := by rw [hB, hKb, hset₁]
  obtain ⟨σ₁, hσ₁⟩ := K₁.exists_labels_of_bands_eq h₁ hB₁
  exact hj.isJointlyVerticallyTransverse_preimage (fun k => k.2.1) (fun k => k.2.2) hB
    (fun k => hcross k.1) h₁ (Prod.ext hB₁ hσ₁) hcl₁ ha₁

/-- **A transverse tangle has a lift.**  Let `j : S₁ → S` cut the surface `S` along the wall
`W`.  A stated tangle `K` of `S` that is vertically transverse to the wall is cut into a stated
tangle `K₁` of `S₁`: the bands of `K₁` are the preimage of the bands of `K`, the ends of `K₁`
that go to the boundary of `S` carry the states of `K`, and two ends of `K₁` that are glued to
each other carry the same state. -/
theorem exists_lift [T2Space S₁] (hj : IsCutMap j W) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsVerticallyTransverse W) :
    ∃ K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁,
      K₁.1.1 = Prod.map j id ⁻¹' K.1.1 ∧
      (∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ (𝓡∂ 2).boundary S →
        (p ∈ K₁.1.2 l ↔ (j p.1, p.2) ∈ K.1.2 l)) ∧
      ∀ l, ∀ p p' : S₁ × ℝ, j p.1 = j p'.1 → p.2 = p'.2 →
        (p ∈ K₁.1.2 l ↔ p' ∈ K₁.1.2 l) := by
  obtain ⟨n, m, cl, a, σ, h, hK1, hclW, haW, hhW⟩ := hK
  have hKb : K.1.1 = bandSystemSet cl a := congrArg Prod.fst hK1
  have hKe : K.1.2 = bandEnds a σ := congrArg Prod.snd hK1
  rw [hKb] at hhW
  obtain ⟨n₁, m₁, cl₁, a₁, h₁, hset₁, -, -, hends⟩ :=
    hj.exists_isTangleParam_preimage h hclW haW
      (hj.apply_eq_of_mem_connectedComponentIn_boundary h hhW)
  have hvert₁ : ∀ (e : Fin m₁ × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      (a₁ e.1 (endParam e.2, s)).1 = (a₁ e.1 (endParam e.2, 0)).1 := fun e s hs =>
    (h₁.2.1 e.1 _ (endParam_mem e.2) s hs).2
  -- the states of the ends upstairs: the old state over the boundary, `+` over the wall
  have key : ∀ e : Fin m₁ × Bool, ∃ l : ℤˣ,
      (j (a₁ e.1 (endParam e.2, 0)).1 ∈ (𝓡∂ 2).boundary S → ∃ e' : Fin m × Bool,
        σ e'.1 e'.2 = l ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
          Prod.map j id (a₁ e.1 (endParam e.2, s)) = a e'.1 (endParam e'.2, s)) ∧
      (j (a₁ e.1 (endParam e.2, 0)).1 ∉ (𝓡∂ 2).boundary S → l = 1) := by
    intro e
    by_cases hb : j (a₁ e.1 (endParam e.2, 0)).1 ∈ (𝓡∂ 2).boundary S
    · obtain ⟨j', t', ht', hj'⟩ := hends e.1 _ (endParam_mem e.2) hb
      rcases ht' with rfl | rfl
      · exact ⟨σ j' false, fun _ => ⟨(j', false), rfl, hj'⟩, fun hn => absurd hb hn⟩
      · exact ⟨σ j' true, fun _ => ⟨(j', true), rfl, hj'⟩, fun hn => absurd hb hn⟩
    · exact ⟨1, fun hb' => absurd hb' hb, fun _ => rfl⟩
  choose τ hτb hτw using key
  refine ⟨⟨(bandSystemSet cl₁ a₁, bandEnds a₁ fun k β => τ (k, β)), n₁, m₁, cl₁, a₁,
    fun k β => τ (k, β), h₁, rfl, rfl⟩, ?_, ?_, ?_⟩
  · show bandSystemSet cl₁ a₁ = Prod.map j id ⁻¹' K.1.1
    rw [hset₁, hKb]
  · intro l p hb
    show p ∈ bandEnds a₁ (fun k β => τ (k, β)) l ↔ (j p.1, p.2) ∈ K.1.2 l
    rw [hKe, mem_bandEnds_iff, mem_bandEnds_iff]
    constructor
    · rintro ⟨e₁, he₁, s, hs, rfl⟩
      have hb' : j (a₁ e₁.1 (endParam e₁.2, 0)).1 ∈ (𝓡∂ 2).boundary S := by
        rw [← hvert₁ e₁ s hs]
        exact hb
      obtain ⟨e', he', hs'⟩ := hτb e₁ hb'
      exact ⟨e', he'.trans he₁, s, hs, (hs' s hs).symm⟩
    · rintro ⟨e, he, s, hs, hes⟩
      have hp : p ∈ bandSystemSet cl₁ a₁ := by
        rw [hset₁]
        show (j p.1, p.2) ∈ bandSystemSet cl a
        rw [← hes]
        exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
      have hpb : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) :=
        TangleStack.mem_boundary_prod_real_iff.2 (hj.mem_boundary p.1 hb)
      obtain ⟨e₁, s₁, hs₁, rfl⟩ := IsTangleParam.exists_mem_endSegment h₁ hp hpb
      have hb' : j (a₁ e₁.1 (endParam e₁.2, 0)).1 ∈ (𝓡∂ 2).boundary S := by
        rw [← hvert₁ e₁ s₁ hs₁]
        exact hb
      obtain ⟨e', he', hs'⟩ := hτb e₁ hb'
      have hee : e' = e := IsTangleParam.eq_of_mem_endSegment h
        (p := Prod.map j id (a₁ e₁.1 (endParam e₁.2, s₁))) ⟨s₁, hs₁, (hs' s₁ hs₁).symm⟩
        ⟨s, hs, hes⟩
      exact ⟨e₁, by rw [← he, ← hee]; exact he'.symm, s₁, hs₁, rfl⟩
  · have half : ∀ l, ∀ p p' : S₁ × ℝ, j p.1 = j p'.1 → p.2 = p'.2 →
        p ∈ bandEnds a₁ (fun k β => τ (k, β)) l → p' ∈ bandEnds a₁ (fun k β => τ (k, β)) l := by
      intro l p p' hjp h2 hp
      by_cases hpp : p.1 = p'.1
      · have : p = p' := Prod.ext hpp h2
        rw [← this]
        exact hp
      · have hW : j p.1 ∈ W := (hj.eq_of_eq p.1 p'.1 hjp).resolve_left hpp
        have hnb : ∀ q : S₁, j q = j p.1 → j q ∉ (𝓡∂ 2).boundary S := by
          intro q hq hb
          rw [hq] at hb
          exact Set.disjoint_left.1 hj.disjoint_wall_boundary hW hb
        rw [mem_bandEnds_iff] at hp ⊢
        obtain ⟨e₁, he₁, s, hs, rfl⟩ := hp
        have hl : l = 1 := by
          rw [← he₁]
          exact hτw e₁ (hnb _ (congrArg j (hvert₁ e₁ s hs).symm))
        have hp' : p' ∈ bandSystemSet cl₁ a₁ := by
          have h0 : a₁ e₁.1 (endParam e₁.2, s) ∈ bandSystemSet cl₁ a₁ :=
            Or.inr (mem_iUnion.2 ⟨e₁.1, _, endParam_mem_bandRect e₁.2 hs, rfl⟩)
          rw [hset₁] at h0 ⊢
          have : Prod.map j id p' = Prod.map j id (a₁ e₁.1 (endParam e₁.2, s)) :=
            Prod.ext hjp.symm h2.symm
          show Prod.map j id p' ∈ bandSystemSet cl a
          rw [this]
          exact h0
        have hpb' : p' ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) :=
          TangleStack.mem_boundary_prod_real_iff.2 ((hj.mem_wall_iff p'.1).1 (hjp ▸ hW)).1
        obtain ⟨e₁', s', hs', rfl⟩ := IsTangleParam.exists_mem_endSegment h₁ hp' hpb'
        refine ⟨e₁', ?_, s', hs', rfl⟩
        rw [hl]
        exact hτw e₁' (hnb _ ((congrArg j (hvert₁ e₁' s' hs').symm).trans hjp.symm))
    exact fun l p p' hjp h2 => ⟨half l p p' hjp h2, half l p' p hjp.symm h2.symm⟩

end IsCutMap

end Skein
