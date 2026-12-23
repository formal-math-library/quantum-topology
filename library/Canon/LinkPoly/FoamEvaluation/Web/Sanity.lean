/-
Tests for plane webs.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for plane webs

Circles of every thickness, the theta web of any two thin thicknesses, the empty web; what the
axioms give at points of two and of three segments, and which webs are `gl_N` webs.
-/

namespace GlFoam

namespace WebSanity

/-- A circle of thickness `k` directed anticlockwise, drawn as a triangle. -/
abbrev circle (k : ℕ) (hk : 0 < k) : PlaneWeb where
  numEdges := 3
  tail := ![(0, 0), (2, 0), (0, 2)]
  head := ![(2, 0), (0, 2), (0, 0)]
  thickness _ := k
  thickness_pos _ := hk
  tail_ne_head e := by fin_cases e <;> simp
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  degree p hp := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;> simp [Prod.ext_iff]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    by_cases h0 : ((0, 0) : ℝ × ℝ) = p <;> by_cases h1 : ((2, 0) : ℝ × ℝ) = p <;>
      by_cases h2 : ((0, 2) : ℝ × ℝ) = p <;> simp_all [add_comm]

/-- The theta web: a thick edge that runs up the middle and parts at the top into thin edges of
thicknesses `a` and `b`, which run down on the left and on the right and join at the bottom. -/
abbrev theta (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : PlaneWeb where
  numEdges := 5
  tail := ![(0, 0), (0, 4), (-2, 2), (0, 4), (2, 2)]
  head := ![(0, 4), (-2, 2), (0, 0), (2, 2), (0, 0)]
  thickness := ![a + b, a, a, b, b]
  thickness_pos e := by fin_cases e <;> simp <;> omega
  tail_ne_head e := by fin_cases e <;> simp [Prod.ext_iff]
  meet e e' h := by
    rintro ⟨x, y⟩ ⟨⟨s, t, hs, ht, hst, hx⟩, ⟨s', t', hs', ht', hst', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  degree p hp := by
    simp only [Finset.card_filter, Fin.sum_univ_five]
    rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> fin_cases e <;> norm_num [Prod.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]
  flow p := by
    simp only [Finset.sum_filter, Fin.sum_univ_five]
    by_cases h0 : p = (0, 0)
    · subst h0; norm_num [Prod.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]; try omega
    by_cases h1 : p = (0, 4)
    · subst h1; norm_num [Prod.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]; try omega
    by_cases h2 : p = (-2, 2)
    · subst h2; norm_num [Prod.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]
    by_cases h3 : p = (2, 2)
    · subst h3; norm_num [Prod.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]
    simp [Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail]

/-- The theta web has two vertices; its bends are no vertices. -/
theorem theta_isVertex (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (theta a b ha hb).IsVertex (0, 0) ∧ (theta a b ha hb).IsVertex (0, 4) ∧
      ¬ (theta a b ha hb).IsVertex (2, 2) ∧ ¬ (theta a b ha hb).IsVertex (-2, 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold PlaneWeb.IsVertex <;>
    simp only [Finset.card_filter, Fin.sum_univ_five] <;>
    norm_num [Prod.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]

/-- A circle has no vertex. -/
theorem circle_no_vertex (k : ℕ) (hk : 0 < k) :
    ¬ (circle k hk).IsVertex (0, 0) ∧ (circle k hk).numEdges = 3 := by
  refine ⟨?_, rfl⟩
  unfold PlaneWeb.IsVertex
  rw [Finset.card_filter, Fin.sum_univ_three]
  simp [Prod.ext_iff]

/-- The empty web has neither segments nor points. -/
theorem empty_points : PlaneWeb.empty.numEdges = 0 ∧ PlaneWeb.empty.points = ∅ := by
  refine ⟨rfl, Finset.eq_empty_of_forall_notMem fun p hp => ?_⟩
  simp only [PlaneWeb.points, Finset.mem_union, Finset.mem_image] at hp
  rcases hp with ⟨e, -⟩ | ⟨e, -⟩ <;> exact Fin.elim0 e

/-- Every segment is followed by one, and preceded by one: nothing ends in the plane. -/
theorem exists_next (Γ : PlaneWeb) (e : Fin Γ.numEdges) :
    (∃ e', Γ.tail e' = Γ.head e) ∧ ∃ e', Γ.head e' = Γ.tail e := by
  constructor
  · by_contra h
    push Not at h
    have h0 := Γ.flow (Γ.head e)
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => Γ.tail x = Γ.head e)
      fun x hx => absurd (Finset.mem_filter.1 hx).2 (h x)] at h0
    exact absurd (Finset.sum_eq_zero_iff.1 h0 e (by simp)) (Γ.thickness_pos e).ne'
  · by_contra h
    push Not at h
    have h0 := Γ.flow (Γ.tail e)
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => Γ.head x = Γ.tail e)
      fun x hx => absurd (Finset.mem_filter.1 hx).2 (h x)] at h0
    exact absurd (Finset.sum_eq_zero_iff.1 h0.symm e (by simp)) (Γ.thickness_pos e).ne'

/-- At most three segments meet at a point, and a segment is not alone at its end. -/
theorem ends_le_three (Γ : PlaneWeb) (e : Fin Γ.numEdges) :
    2 ≤ (Finset.univ.filter fun x => Γ.tail x = Γ.head e ∨ Γ.head x = Γ.head e).card ∧
      (Finset.univ.filter fun x => Γ.tail x = Γ.head e ∨ Γ.head x = Γ.head e).card ≤ 3 := by
  have h := Γ.degree (Γ.head e) (Or.inr ⟨e, rfl⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- Where two segments form a path, the edge keeps its thickness. -/
theorem thickness_eq_of_two (Γ : PlaneWeb) (p : ℝ × ℝ) (e e' : Fin Γ.numEdges)
    (h : Γ.head e = p) (h' : Γ.tail e' = p)
    (hall : ∀ x, Γ.tail x = p ∨ Γ.head x = p → x = e ∨ x = e') :
    Γ.thickness e = Γ.thickness e' := by
  have hin : Finset.univ.filter (fun x => Γ.head x = p) = {e} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ h⟩
    rcases hall x (Or.inr hx) with rfl | rfl
    · rfl
    · exact absurd (h'.trans hx.symm) (Γ.tail_ne_head x)
  have hout : Finset.univ.filter (fun x => Γ.tail x = p) = {e'} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ h'⟩
    rcases hall x (Or.inl hx) with rfl | rfl
    · exact absurd (hx.trans h.symm) (Γ.tail_ne_head x)
    · rfl
  simpa [hin, hout] using Γ.flow p

/-- At a vertex with one segment coming in and two going out the thin thicknesses add up to the
thick one. -/
theorem thickness_add_of_three (Γ : PlaneWeb) (p : ℝ × ℝ) (e e₁ e₂ : Fin Γ.numEdges)
    (h : Γ.head e = p) (h₁ : Γ.tail e₁ = p) (h₂ : Γ.tail e₂ = p) (hne : e₁ ≠ e₂)
    (hv : Γ.IsVertex p) : Γ.thickness e = Γ.thickness e₁ + Γ.thickness e₂ := by
  have he₁ : e ≠ e₁ := fun hh => Γ.tail_ne_head e ((hh ▸ h₁).trans h.symm)
  have he₂ : e ≠ e₂ := fun hh => Γ.tail_ne_head e ((hh ▸ h₂).trans h.symm)
  have hs : Finset.univ.filter (fun x => Γ.tail x = p ∨ Γ.head x = p) = {e, e₁, e₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [*]
    · rw [hv]
      simp [he₁, he₂, hne]
  have mem : ∀ x, Γ.tail x = p ∨ Γ.head x = p → x = e ∨ x = e₁ ∨ x = e₂ := fun x hx => by
    have : x ∈ Finset.univ.filter (fun x => Γ.tail x = p ∨ Γ.head x = p) := by simpa using hx
    rwa [hs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
  have hin : Finset.univ.filter (fun x => Γ.head x = p) = {e} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx ▸ h⟩
    rcases mem x (Or.inr hx) with rfl | rfl | rfl
    · rfl
    · exact absurd (h₁.trans hx.symm) (Γ.tail_ne_head x)
    · exact absurd (h₂.trans hx.symm) (Γ.tail_ne_head x)
  have hout : Finset.univ.filter (fun x => Γ.tail x = p) = {e₁, e₂} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hx => ?_, fun hx => hx.elim (· ▸ h₁) (· ▸ h₂)⟩
    rcases mem x (Or.inl hx) with rfl | hx'
    · exact absurd (hx.trans h.symm) (Γ.tail_ne_head x)
    · exact hx'
  simpa [hin, hout, Finset.sum_pair hne] using Γ.flow p

/-- No segment crosses another one or runs along it. -/
theorem openSegment_disjoint (Γ : PlaneWeb) (e e' : Fin Γ.numEdges) (h : e ≠ e') :
    Disjoint (openSegment ℝ (Γ.tail e) (Γ.head e))
      (openSegment ℝ (Γ.tail e') (Γ.head e')) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hm := (Γ.meet e e' h ⟨openSegment_subset_segment ℝ _ _ hx,
    openSegment_subset_segment ℝ _ _ hx'⟩).1
  rcases hm with rfl | rfl
  · exact Γ.tail_ne_head e (left_mem_openSegment_iff.1 hx)
  · exact Γ.tail_ne_head e (right_mem_openSegment_iff.1 hx)

/-- No segment ends inside a segment: the curve does not touch itself. -/
theorem tail_notMem_openSegment (Γ : PlaneWeb) (e e' : Fin Γ.numEdges) :
    Γ.tail e' ∉ openSegment ℝ (Γ.tail e) (Γ.head e) := by
  intro hx
  have hm : Γ.tail e' = Γ.tail e ∨ Γ.tail e' = Γ.head e := by
    rcases eq_or_ne e e' with rfl | h
    · exact .inl rfl
    · exact (Γ.meet e e' h ⟨openSegment_subset_segment ℝ _ _ hx, left_mem_segment ℝ _ _⟩).1
  rcases hm with h | h <;> rw [h] at hx
  · exact Γ.tail_ne_head e (left_mem_openSegment_iff.1 hx)
  · exact Γ.tail_ne_head e (right_mem_openSegment_iff.1 hx)

/-- A circle of thickness `k` is a `gl_N` web exactly if `k` is at most `N`. -/
theorem circle_isGl (k N : ℕ) (hk : 0 < k) : (circle k hk).IsGl N ↔ k ≤ N :=
  ⟨fun h => h (0 : Fin 3), fun h _ => h⟩

/-- The theta web is a `gl_N` web exactly if its thick edge has thickness at most `N`. -/
theorem theta_isGl (a b N : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (theta a b ha hb).IsGl N ↔ a + b ≤ N := by
  refine ⟨fun h => h (0 : Fin 5), fun h e => ?_⟩
  fin_cases e <;> simp <;> omega

/-- The empty web is a `gl_N` web for every `N`, and no web with a segment is a `gl_0` web. -/
theorem isGl_zero (Γ : PlaneWeb) (N : ℕ) :
    PlaneWeb.empty.IsGl N ∧ (Γ.IsGl 0 ↔ Γ.numEdges = 0) := by
  refine ⟨fun e => Fin.elim0 e, fun h => ?_, fun h e => (Fin.cast h e).elim0⟩
  by_contra hne
  exact absurd (h ⟨0, Nat.pos_of_ne_zero hne⟩) (Γ.thickness_pos _).not_ge

/-- For every positive thickness there is a circle of three segments, all of that thickness, and
it is a `gl_N` web exactly for `N` at least that thickness. -/
theorem exists_web_of_thickness (k : ℕ) (hk : 0 < k) :
    ∃ Γ : PlaneWeb, Γ.numEdges = 3 ∧ (∀ e, Γ.thickness e = k) ∧ ∀ N, Γ.IsGl N ↔ k ≤ N :=
  ⟨circle k hk, rfl, fun _ => rfl, fun N => circle_isGl k N hk⟩

/-- For all positive thicknesses `a` and `b` there is a web with two vertices, between which edges of
thicknesses `a + b`, `a` and `b` run. -/
theorem exists_web_of_vertices (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ (Γ : PlaneWeb) (p q : ℝ × ℝ), p ≠ q ∧ Γ.IsVertex p ∧ Γ.IsVertex q ∧
      Set.range Γ.thickness = {a + b, a, b} := by
  refine ⟨theta a b ha hb, (0, 0), (0, 4), by simp, (theta_isVertex a b ha hb).1,
    (theta_isVertex a b ha hb).2.1, ?_⟩
  ext n
  constructor
  · rintro ⟨e, rfl⟩
    fin_cases e <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨(0 : Fin 5), rfl⟩, ⟨(1 : Fin 5), rfl⟩, ⟨(3 : Fin 5), rfl⟩]

end WebSanity

end GlFoam
