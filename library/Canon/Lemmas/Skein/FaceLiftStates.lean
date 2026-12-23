/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FaceLiftPieces
import Canon.Lemmas.Skein.Wall.Basic

/-!
# A lift of a stated tangle from parametrisations of its pieces

Let the maps `χ₁ f : D → S₁` cut the surface `S₁` into copies of the surface `D`, only boundary
points being identified, and let `K₁` be a stated tangle of `S₁`.  Suppose that for every `f`
the preimage of the bands of `K₁` under `χ₁ f` is the set of bands of a parametrised boundary
tangle of `D`.  Then these parametrisations carry states with which they form a lift of `K₁`
(`Skein.StatedTangle.IsFaceLift`): an end over a point that goes to the boundary of `S₁` gets
the state of `K₁` there, and every other end, over a point where `K₁` crosses a cut, gets a
state given in advance.

## Main statement

* `Skein.StatedTangle.exists_labels_isFaceLift`: the lift with a given state at the cuts.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S₁ D : Type u} [TopologicalSpace S₁] [ChartedSpace H S₁]
  [TopologicalSpace D] [ChartedSpace H D] {L : Type*}

/-- **The lift with a given state at the cuts.**  Let the maps `χ₁ f : D → S₁` send only
boundary points to boundary points and identify only boundary points, let `K₁` be a stated
tangle of `S₁`, and for every `f` let the preimage of the bands of `K₁` under `χ₁ f` be the set
of bands of a parametrised boundary tangle of `D`.  Then there are states `σ f` of these
parametrisations with which they form a lift of `K₁`, every end over a point that does not go
to the boundary of `S₁` having the state `l₀`. -/
theorem StatedTangle.exists_labels_isFaceLift [Finite L] {F₁ : Type*} {χ₁ : F₁ → D → S₁}
    (hbd : ∀ f d, χ₁ f d ∈ I.boundary S₁ → d ∈ I.boundary D)
    (hglue : ∀ f g x y, χ₁ f x = χ₁ g y →
      (f = g ∧ x = y) ∨ (x ∈ I.boundary D ∧ y ∈ I.boundary D))
    (K₁ : StatedTangle I (I.boundary S₁) L) {n m : F₁ → ℕ}
    {c : ∀ f, Fin (n f) → ℝ × ℝ → D × ℝ} {a : ∀ f, Fin (m f) → ℝ × ℝ → D × ℝ}
    (h : ∀ f, IsTangleParam I (I.boundary D) (c f) (a f))
    (hB : ∀ f, bandSystemSet (c f) (a f) = Prod.map (χ₁ f) id ⁻¹' K₁.1.1) (l₀ : L) :
    ∃ σ : ∀ f, Fin (m f) → Bool → L,
      StatedTangle.IsFaceLift χ₁ K₁ (fun f => StatedTangle.ofParam (h f) (σ f)) ∧
      ∀ f j b, χ₁ f (a f j (endParam b, 0)).1 ∉ I.boundary S₁ → σ f j b = l₀ := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the points of an end lie over its base point, and go to points of the bands of `K₁`
  have hvert : ∀ f (e : Fin (m f) × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      a f e.1 (endParam e.2, s) =
        ((a f e.1 (endParam e.2, 0)).1, (a f e.1 (endParam e.2, s)).2) := fun f e s hs =>
    Prod.ext ((h f).2.1 e.1 _ (endParam_mem e.2) s hs).2 rfl
  have hmem : ∀ f (e : Fin (m f) × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      (χ₁ f (a f e.1 (endParam e.2, 0)).1, (a f e.1 (endParam e.2, s)).2) ∈ K₁.1.1 := by
    intro f e s hs
    have h1 : a f e.1 (endParam e.2, s) ∈ bandSystemSet (c f) (a f) :=
      Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
    rw [hB f, hvert f e s hs] at h1
    exact h1
  have hJ : ∀ f (e : Fin (m f) × Bool),
      IsPreconnected ((fun s => (a f e.1 (endParam e.2, s)).2) '' Icc (-1 : ℝ) 1) := fun f e =>
    isPreconnected_Icc.image _ (continuous_snd.comp_continuousOn
      (((h f).1.2.1 e.1).continuousOn.comp (by fun_prop)
        fun s hs => endParam_mem_bandRect e.2 hs))
  -- along an end over a point that goes to the boundary, `K₁` has one state
  have hconst : ∀ f (e : Fin (m f) × Bool),
      χ₁ f (a f e.1 (endParam e.2, 0)).1 ∈ I.boundary S₁ → ∀ (l : L) (s : ℝ),
      s ∈ Icc (-1 : ℝ) 1 →
      ((χ₁ f (a f e.1 (endParam e.2, 0)).1, (a f e.1 (endParam e.2, 0)).2) ∈ K₁.1.2 l ↔
        (χ₁ f (a f e.1 (endParam e.2, 0)).1, (a f e.1 (endParam e.2, s)).2) ∈ K₁.1.2 l) := by
    intro f e hb l s hs
    refine K₁.mem_ends_iff_of_vertical (hJ f e) ?_ hb ⟨0, h0, rfl⟩ ⟨s, hs, rfl⟩ l
    rintro _ ⟨s', hs', rfl⟩
    exact hmem f e s' hs'
  -- the states
  have key : ∀ f (e : Fin (m f) × Bool), ∃ l : L,
      (χ₁ f (a f e.1 (endParam e.2, 0)).1 ∈ I.boundary S₁ →
        (χ₁ f (a f e.1 (endParam e.2, 0)).1, (a f e.1 (endParam e.2, 0)).2) ∈ K₁.1.2 l) ∧
      (χ₁ f (a f e.1 (endParam e.2, 0)).1 ∉ I.boundary S₁ → l = l₀) := by
    intro f e
    by_cases hb : χ₁ f (a f e.1 (endParam e.2, 0)).1 ∈ I.boundary S₁
    · obtain ⟨l, hl⟩ := K₁.exists_mem_ends (hmem f e 0 h0) hb
      exact ⟨l, fun _ => hl, fun hn => absurd hb hn⟩
    · exact ⟨l₀, fun hb' => absurd hb' hb, fun _ => rfl⟩
  choose τ hτb hτi using key
  -- a boundary point of the bands of a piece lies on an end
  have hend : ∀ f (p : D × ℝ), p ∈ bandSystemSet (c f) (a f) → p.1 ∈ I.boundary D →
      ∃ e : Fin (m f) × Bool, ∃ s ∈ Icc (-1 : ℝ) 1, a f e.1 (endParam e.2, s) = p := by
    intro f p hp hpb
    obtain ⟨j, t, ht, s, hs, hq⟩ := (h f).exists_end_of_mem_boundary hp
      (TangleStack.mem_boundary_prod_real_iff.2 hpb)
    rcases ht with rfl | rfl
    · exact ⟨(j, false), s, hs, hq⟩
    · exact ⟨(j, true), s, hs, hq⟩
  -- the ends of the pieces over points that go to the boundary
  have hiff : ∀ f (l : L) (p : D × ℝ), χ₁ f p.1 ∈ I.boundary S₁ →
      (p ∈ bandEnds (a f) (fun j b => τ f (j, b)) l ↔ (χ₁ f p.1, p.2) ∈ K₁.1.2 l) := by
    intro f l p hpb
    rw [mem_bandEnds_iff]
    constructor
    · rintro ⟨e, hl, s, hs, rfl⟩
      rw [hvert f e s hs] at hpb ⊢
      exact (hconst f e hpb l s hs).1 (hl ▸ hτb f e hpb)
    · intro hp
      have hp1 : p ∈ bandSystemSet (c f) (a f) := by
        rw [hB f]
        exact (K₁.ends_subset_inter_boundary l hp).1
      obtain ⟨e, s, hs, rfl⟩ := hend f p hp1 (hbd f p.1 hpb)
      rw [hvert f e s hs] at hpb hp
      have h1 := (hconst f e hpb (τ f e) s hs).1 (hτb f e hpb)
      exact ⟨e, K₁.eq_of_mem_ends h1 hp, s, hs, rfl⟩
  -- the ends of the pieces over the other points
  have hint : ∀ f (l : L) (p : D × ℝ), χ₁ f p.1 ∉ I.boundary S₁ →
      (p ∈ bandEnds (a f) (fun j b => τ f (j, b)) l ↔
        l = l₀ ∧ p ∈ bandSystemSet (c f) (a f) ∧ p.1 ∈ I.boundary D) := by
    intro f l p hpb
    rw [mem_bandEnds_iff]
    constructor
    · rintro ⟨e, hl, s, hs, rfl⟩
      rw [hvert f e s hs] at hpb
      refine ⟨hl ▸ hτi f e hpb, Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩),
        ?_⟩
      rw [hvert f e s hs]
      exact ((h f).2.1 e.1 _ (endParam_mem e.2) 0 h0).1
    · rintro ⟨rfl, hp, hb⟩
      obtain ⟨e, s, hs, rfl⟩ := hend f p hp hb
      rw [hvert f e s hs] at hpb
      exact ⟨e, hτi f e hpb, s, hs, rfl⟩
  refine ⟨fun f j b => τ f (j, b), ⟨fun f => hB f, fun f l p hpb => hiff f l p hpb,
    fun f g l p q hpq hh => ?_⟩, fun f j b hb => hτi f (j, b) hb⟩
  change p ∈ bandEnds (a f) (fun j b => τ f (j, b)) l ↔
    q ∈ bandEnds (a g) (fun j b => τ g (j, b)) l
  by_cases hpb : χ₁ f p.1 ∈ I.boundary S₁
  · rw [hiff f l p hpb, hiff g l q (hpq ▸ hpb), hpq, hh]
  · rw [hint f l p hpb, hint g l q (hpq ▸ hpb)]
    have hset : p ∈ bandSystemSet (c f) (a f) ↔ q ∈ bandSystemSet (c g) (a g) := by
      rw [hB f, hB g]
      change (χ₁ f p.1, p.2) ∈ K₁.1.1 ↔ (χ₁ g q.1, q.2) ∈ K₁.1.1
      rw [hpq, hh]
    rcases hglue f g p.1 q.1 hpq with ⟨rfl, hx⟩ | ⟨hx, hy⟩
    · rw [show p = q from Prod.ext hx hh]
    · simp only [hset, hx, hy]
