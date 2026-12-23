/-
Plane graphs cut into stars.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Jordan.UprightEnd
import Mathlib.Algebra.Order.Field.Pi

/-!
# Plane graphs cut into stars

A finite graph in an open region of the plane with its ends on the boundary is cut into finitely
many arcs, the legs. A leg runs from its centre, a point of the region, to its foot. A centre is a
vertex of the graph, with any number of legs, or an inner point of an edge, with two legs; a foot is
an end of the graph, or an inner point of an edge and the common foot of two legs. In the lower half
plane the legs become vertical near the real axis by a homeomorphism of the plane that fixes the
upper half plane.

## Main definitions

* `Skein.IsStarGraph`: the legs of a graph with given vertices and ends.

## Main results

* `Skein.IsStarGraph.exists_upright`: upright ends.

This file contains lemmas and auxiliary definitions only.
-/

open Set

namespace Skein

/-- The arcs `a l` from the centres `c l` to the feet `f l` are the legs of a plane graph in the
open region `D` with the vertices `V` and the ends `P 0, …, P (n - 1)` on the boundary. A vertex may
be isolated, and a centre which is no vertex is an inner point of an edge. -/
structure IsStarGraph {Λ : Type*} (D : Set ℂ) (P : ℕ → ℂ) (n : ℕ) (V : Set ℂ) (a : Λ → Set ℂ)
    (c f : Λ → ℂ) : Prop where
  /-- There are finitely many vertices. -/
  finite : V.Finite
  /-- The vertices lie in the region. -/
  subset : V ⊆ D
  /-- The legs are arcs. -/
  isArc : ∀ l, Jordan.IsArc (a l) (c l) (f l)
  /-- The legs run in the region, except perhaps for their feet. -/
  inner : ∀ l, ∀ z ∈ a l, z ≠ f l → z ∈ D
  /-- Two legs meet in a common centre or a common foot. -/
  inter : ∀ l m, l ≠ m → ∀ z ∈ a l, z ∈ a m → z = c l ∧ z = c m ∨ z = f l ∧ z = f m
  /-- A centre is no foot. -/
  centre_ne : ∀ l m, c l ≠ f m
  /-- A vertex on a leg is its centre. -/
  vertex : ∀ l, ∀ z ∈ a l, z ∈ V → z = c l
  /-- A foot is a joint of two legs of the same edge, or an end of the graph. -/
  foot : ∀ l, (f l ∈ D ∧ ∃ m, m ≠ l ∧ f m = f l ∧ ∀ k, f k = f l → k = l ∨ k = m) ∨
    ∃ k < n, f l = P k ∧ ∀ m, f m = f l → m = l
  /-- Every end of the graph has a leg. -/
  place : ∀ k < n, ∃ l, f l = P k
  /-- A centre is a vertex or has two legs of the same edge. -/
  centre : ∀ l, c l ∈ V ∨ ∃ m, m ≠ l ∧ c m = c l ∧ ∀ k, c k = c l → k = l ∨ k = m

namespace IsStarGraph

variable {Λ : Type*} {D : Set ℂ} {P : ℕ → ℂ} {n : ℕ} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- The image of a plane graph under a continuous injective map. -/
theorem image (h : IsStarGraph D P n V a c f) {D' : Set ℂ} {P' : ℕ → ℂ} {φ : ℂ → ℂ}
    (hφ : Continuous φ) (hinj : Function.Injective φ) (hD : MapsTo φ D D')
    (hP : ∀ k < n, φ (P k) = P' k) :
    IsStarGraph D' P' n (φ '' V) (fun l => φ '' a l) (φ ∘ c) (φ ∘ f) := by
  refine ⟨h.finite.image φ, image_subset_iff.2 (h.subset.trans hD),
    fun l => (h.isArc l).image hφ.continuousOn hinj.injOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l _ ⟨z, hz, rfl⟩ hzf
    exact hD (h.inner l z hz fun e => hzf (e ▸ rfl))
  · rintro l m hlm _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hinj hwz
    exact (h.inter l m hlm w hz hw).imp (fun e => ⟨congrArg φ e.1, congrArg φ e.2⟩)
      fun e => ⟨congrArg φ e.1, congrArg φ e.2⟩
  · exact fun l m e => h.centre_ne l m (hinj e)
  · rintro l _ ⟨z, hz, rfl⟩ hzV
    exact congrArg φ (h.vertex l z hz (hinj.mem_set_image.1 hzV))
  · intro l
    simp only [Function.comp_apply, hinj.eq_iff]
    exact (h.foot l).imp (fun e => ⟨hD e.1, e.2⟩) fun ⟨k, hk, e, e'⟩ =>
      ⟨k, hk, by rw [e, hP k hk], e'⟩
  · intro k hk
    obtain ⟨l, hl⟩ := h.place k hk
    exact ⟨l, (congrArg φ hl).trans (hP k hk)⟩
  · intro l
    simp only [Function.comp_apply, hinj.eq_iff, hinj.mem_set_image]
    exact h.centre l

/-- The centres of the legs lie in the region. -/
theorem centre_mem (h : IsStarGraph D P n V a c f) (l : Λ) : c l ∈ D :=
  h.inner l _ (h.isArc l).left_mem (h.isArc l).ne

end IsStarGraph

/-- A homeomorphism that fixes the upper half plane keeps the lower one. -/
theorem im_neg_of_fix {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 0 ≤ z.im → φ z = z) {z : ℂ} (hz : z.im < 0) :
    (φ z).im < 0 := by
  by_contra h
  rw [φ.injective (hφ (φ z) (not_lt.1 h))] at h
  exact h hz

/-- A homeomorphism that fixes the upper half plane moves the lower one to itself. -/
theorem im_neg_iff_of_fix {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 0 ≤ z.im → φ z = z) {z : ℂ} :
    (φ z).im < 0 ↔ z.im < 0 := by
  refine ⟨fun h => ?_, im_neg_of_fix hφ⟩
  by_contra! h'
  exact (hφ z h' ▸ h).not_ge h'

namespace IsStarGraph

variable {Λ : Type*} {n : ℕ} {V : Set ℂ} {a : Λ → Set ℂ} {c f : Λ → ℂ}

/-- A plane graph is moved by a homeomorphism that fixes the upper half plane. -/
theorem map (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n V a c f) {φ : ℂ ≃ₜ ℂ}
    (hφ : ∀ z, 0 ≤ z.im → φ z = z) :
    IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n (φ '' V) (fun l => φ '' a l) (φ ∘ c) (φ ∘ f) :=
  h.image φ.continuous φ.injective (fun _ hz => im_neg_of_fix hφ hz) fun k _ => hφ k (by simp)

/-- The foot of a leg lies in the lower half plane or on the real axis. -/
theorem foot_im (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n V a c f) (l : Λ) :
    (f l).im < 0 ∨ (f l).im = 0 := by
  rcases h.foot l with h | ⟨k, -, hk, -⟩
  · exact Or.inl h.1
  · exact Or.inr (by simp [hk])

/-- A plane graph lies in the closed lower half plane. -/
theorem im_nonpos (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n V a c f) {l : Λ} {z : ℂ}
    (hz : z ∈ a l) : z.im ≤ 0 := by
  by_cases hzf : z = f l
  · exact hzf ▸ (h.foot_im l).elim le_of_lt le_of_eq
  · exact le_of_lt (h.inner l z hz hzf)

/-- An end of the graph on the real axis belongs to one leg only. -/
theorem notMem_of_ne (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n V a c f) {l m : Λ}
    (hl : (f l).im = 0) (hlm : m ≠ l) : f l ∉ a m := fun hm => by
  rcases h.inter l m hlm.symm _ (h.isArc l).right_mem hm with e | e
  · exact h.centre_ne l l e.1.symm
  · rcases h.foot l with h' | ⟨k, -, -, h'⟩
    · exact (show (f l).im < 0 from h'.1).ne hl
    · exact hlm (h' m e.2.symm)

/-- **Upright ends.** The legs of a plane graph become vertical near the real axis, and the centres
and the vertices lie below, by a homeomorphism which fixes the upper half plane and a given closed
set that does not contain their ends on the axis. -/
theorem exists_upright [Finite Λ]
    (h : IsStarGraph {z | z.im < 0} (fun k => (k : ℂ)) n V a c f) {B : Set ℂ} (hB : IsClosed B) :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ (∀ z ∈ B, φ z = z) ∧ ∃ η > 0,
      (∀ z ∈ V ∪ range c, (φ z).im < -η) ∧ ∀ l, ((f l).im = 0 → f l ∉ B) →
      ∀ z ∈ φ '' a l, -η ≤ z.im → z.re = (f l).re ∧ (f l).im = 0 := by
  classical
  have := Fintype.ofFinite Λ
  have key : ∀ T : Finset Λ, ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ (∀ z ∈ B, φ z = z) ∧
      ∀ l ∈ T, f l ∉ B → (f l).im = 0 →
      ∃ η > 0, ∀ z ∈ φ '' a l, -η ≤ z.im → z.re = (f l).re := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl ℂ, fun _ _ => rfl, fun _ _ => rfl,
        fun l hl => absurd hl (by simp)⟩
    | insert l T hl ih =>
      obtain ⟨φ, hφ, hφB, hT⟩ := ih
      by_cases hfl : f l ∉ B ∧ (f l).im = 0
      swap
      · refine ⟨φ, hφ, hφB, fun m hm hfB hfm => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact absurd ⟨hfB, hfm⟩ hfl
        · exact hT m hm hfB hfm
      obtain ⟨hfB, hfl⟩ := hfl
      have h' := h.map hφ
      have hfl' : φ (f l) = f l := hφ _ hfl.ge
      obtain ⟨ψ, hψ, hψB, η, hη, hψη⟩ := Jordan.exists_homeomorph_upright (h'.isArc l)
        (k := φ (f l)) (by rw [hfl']; exact hfl) (fun z hz hzf => h'.inner l z hz hzf)
        (B := B ∪ ⋃ m ∈ (Finset.univ.erase l : Finset Λ), φ '' a m)
        (hB.union (isClosed_biUnion_finset fun m _ => (h'.isArc m).isClosed)) (by
          rw [hfl', mem_union, not_or]
          simp only [mem_iUnion, not_exists]
          exact ⟨hfB, fun m hm => hfl' ▸ h'.notMem_of_ne (l := l) (by simpa [hfl'] using hfl)
            (Finset.ne_of_mem_erase hm)⟩)
      refine ⟨φ.trans ψ, fun z hz => by rw [Homeomorph.trans_apply, hφ z hz, hψ z hz],
        fun z hz => by rw [Homeomorph.trans_apply, hφB z hz, hψB z (Or.inl hz)],
        fun m hm hmB hfm => ?_⟩
      have himg : φ.trans ψ '' a m = ψ '' (φ '' a m) := (image_image ψ φ (a m)).symm
      rw [himg]
      by_cases hml : m = l
      · subst hml
        rw [hfl'] at hψη
        exact ⟨η, hη, hψη⟩
      · rw [image_congr fun z hz => hψB z (Or.inr (mem_biUnion (Finset.mem_erase.2
          ⟨hml, Finset.mem_univ m⟩) hz)), image_id']
        exact hT m ((Finset.mem_insert.1 hm).resolve_left hml) hmB hfm
  obtain ⟨φ, hφ, hφB, hT⟩ := key Finset.univ
  have hall : ∀ l, ∃ η > 0, ((f l).im = 0 → f l ∉ B) → ∀ z ∈ φ '' a l, -η ≤ z.im →
      z.re = (f l).re ∧ (f l).im = 0 := by
    intro l
    rcases h.foot_im l with hfl | hfl
    · have h' := h.map hφ
      obtain ⟨w, hw, hmax⟩ := (h'.isArc l).isCompact.exists_isMaxOn ⟨_, (h'.isArc l).left_mem⟩
        Complex.continuous_im.continuousOn
      have hwneg : w.im < 0 := by
        by_cases hwf : w = φ (f l)
        · exact hwf ▸ im_neg_of_fix hφ hfl
        · exact h'.inner l w hw hwf
      refine ⟨-w.im / 2, by linarith, fun _ z hz hz' => ?_⟩
      have : z.im ≤ w.im := hmax hz
      linarith
    · by_cases hfB : f l ∈ B
      · exact ⟨1, one_pos, fun h => absurd hfB (h hfl)⟩
      · obtain ⟨η, hη, hz⟩ := hT l (Finset.mem_univ l) hfB hfl
        exact ⟨η, hη, fun _ z hz' hz'' => ⟨hz z hz' hz'', hfl⟩⟩
  choose η hη hz using hall
  have hfin : (V ∪ range c).Finite := h.finite.union (finite_range c)
  have := hfin.to_subtype
  have hneg : ∀ z : ↥(V ∪ range c), (φ z).im < 0 := by
    rintro ⟨z, hz | ⟨l, rfl⟩⟩
    exacts [im_neg_of_fix hφ (h.subset hz), im_neg_of_fix hφ (h.centre_mem l)]
  obtain ⟨ε, hε, hε'⟩ := Pi.exists_forall_pos_add_lt hneg
  obtain ⟨δ, hδ, hδ'⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : Λ => (0 : ℝ)) (y := η) hη
  refine ⟨φ, hφ, hφB, min ε δ, lt_min hε hδ, fun z hz => ?_,
    fun l hB z hz' hz'' => hz l hB z hz' ?_⟩
  · have := hε' ⟨z, hz⟩
    linarith [min_le_left ε δ, show (φ z).im + ε < 0 from this]
  · have := hδ' l
    linarith [min_le_right ε δ, show 0 + δ < η l from this]

end IsStarGraph

end Skein
