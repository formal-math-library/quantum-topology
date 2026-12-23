/-
Plane A2 webs cut into legs.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Mathlib.Algebra.Ring.Int.Units

/-!
# Plane A2 webs cut into legs

A plane A2 web in an open region of the plane with its ends on the boundary is cut into finitely
many arcs, the legs. A leg runs from its centre, a point of the region, to its foot. Two or three
legs have the same centre; a foot is an end of the web, or the common foot of two legs.

## Main definitions

* `Skein.A2.IsStarWeb`: the legs of an oriented web with given ends.

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace Skein.A2

/-- The arcs `a l` from the centres `c l` to the feet `f l` are the legs of a plane web in the open
region `D` with the ends `P 0, P 1, …` on the boundary. The sign of a leg is `1` when its edge is
oriented from the centre to the foot, and the signs at the ends are the word `s`: an end with the
sign `1` is the head of its edge. A centre with two legs is an inner point of an edge, and one with
three legs is a source or a sink. -/
structure IsStarWeb {Λ : Type*} (D : Set ℂ) (P : ℕ → ℂ) (s : List ℤˣ) (a : Λ → Set ℂ) (c f : Λ → ℂ)
    (σ : Λ → ℤˣ) : Prop where
  /-- The legs are arcs. -/
  isArc : ∀ l, Jordan.IsArc (a l) (c l) (f l)
  /-- The legs run in the region, except perhaps for their feet. -/
  inner : ∀ l, ∀ z ∈ a l, z ≠ f l → z ∈ D
  /-- Two legs meet in a common centre or a common foot. -/
  inter : ∀ l m, l ≠ m → ∀ z ∈ a l, z ∈ a m → z = c l ∧ z = c m ∨ z = f l ∧ z = f m
  /-- A centre is no foot. -/
  centre_ne : ∀ l m, c l ≠ f m
  /-- A foot is a joint of two legs of the same edge, or an end of the web. -/
  foot : ∀ l, (f l ∈ D ∧ ∃ m, m ≠ l ∧ f m = f l ∧ σ m = -σ l ∧ ∀ n, f n = f l → n = l ∨ n = m) ∨
    ∃ k, f l = P k ∧ s[k]? = some (σ l) ∧ ∀ m, f m = f l → m = l
  /-- Every end of the web has a leg. -/
  place : ∀ k < s.length, ∃ l, f l = P k
  /-- A centre has two legs of the same edge, or three legs with the same sign. -/
  centre : ∀ l, (∃ m, m ≠ l ∧ c m = c l ∧ σ m = -σ l ∧ ∀ n, c n = c l → n = l ∨ n = m) ∨
    ∃ m n, m ≠ l ∧ n ≠ l ∧ m ≠ n ∧ c m = c l ∧ c n = c l ∧ σ m = σ l ∧ σ n = σ l ∧
      ∀ k, c k = c l → k = l ∨ k = m ∨ k = n

namespace IsStarWeb

variable {Λ : Type*} {D : Set ℂ} {P : ℕ → ℂ} {s : List ℤˣ} {a : Λ → Set ℂ} {c f : Λ → ℂ}
  {σ : Λ → ℤˣ}

/-- The image of a plane web under a continuous injective map. -/
theorem image (h : IsStarWeb D P s a c f σ) {D' : Set ℂ} {P' : ℕ → ℂ} {φ : ℂ → ℂ}
    (hφ : ContinuousOn φ (⋃ l, a l)) (hinj : InjOn φ (⋃ l, a l)) (hD : MapsTo φ D D')
    (hP : ∀ k < s.length, φ (P k) = P' k) :
    IsStarWeb D' P' s (fun l => φ '' a l) (φ ∘ c) (φ ∘ f) σ := by
  have hsub : ∀ l, a l ⊆ ⋃ l, a l := fun l => subset_iUnion a l
  have hc : ∀ l, c l ∈ ⋃ l, a l := fun l => hsub l (h.isArc l).left_mem
  have hf : ∀ l, f l ∈ ⋃ l, a l := fun l => hsub l (h.isArc l).right_mem
  have hcc : ∀ l m, φ (c l) = φ (c m) ↔ c l = c m := fun l m => hinj.eq_iff (hc l) (hc m)
  have hff : ∀ l m, φ (f l) = φ (f m) ↔ f l = f m := fun l m => hinj.eq_iff (hf l) (hf m)
  refine ⟨fun l => (h.isArc l).image (hφ.mono (hsub l)) (hinj.mono (hsub l)), ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rintro l _ ⟨z, hz, rfl⟩ hzf
    exact hD (h.inner l z hz fun e => hzf (e ▸ rfl))
  · rintro l m hlm _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hinj (hsub m hw) (hsub l hz) hwz
    exact (h.inter l m hlm w hz hw).imp (fun e => ⟨congrArg φ e.1, congrArg φ e.2⟩)
      fun e => ⟨congrArg φ e.1, congrArg φ e.2⟩
  · exact fun l m e => h.centre_ne l m (hinj (hc l) (hf m) e)
  · intro l
    simp only [Function.comp_apply, hff]
    refine (h.foot l).imp (fun e => ⟨hD e.1, e.2⟩) fun ⟨k, e, hk, e'⟩ => ⟨k, ?_, hk, e'⟩
    rw [e, hP k (List.getElem?_eq_some_iff.1 hk).1]
  · intro k hk
    obtain ⟨l, hl⟩ := h.place k hk
    exact ⟨l, (congrArg φ hl).trans (hP k hk)⟩
  · intro l
    simp only [Function.comp_apply, hcc]
    exact h.centre l

end IsStarWeb

end Skein.A2
