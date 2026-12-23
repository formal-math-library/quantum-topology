/-
The double edges of drawn B2 webs.
-/
import Canon.Lemmas.Skein.Spider.B2.NormalForm
import Canon.Lemmas.Skein.Spider.Drawing.ColourMarks

/-!
# The double edges of drawn B2 webs

A B2 web without lower ends, tetravalent vertices allowed, is drawn in the lower half plane. The
components of its double strands are its double edges. They all reach the real line if the web is
non-elliptic. Conversely, if they do, then no isotopy brings out a double edge between two vertices.

## Main results

* `Skein.B2.IsNonElliptic.double_edges`: the double edges of non-elliptic webs.
* `Skein.B2.not_contains_doubleEdge`: webs whose double edges reach the real line.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- The pieces of the layers of some slices. -/
theorem exists_mem_of_mem_layersOf {w : List Strand} {l : Slices} {x : extendedSignature.Layer}
    (hx : x ∈ layersOf w l) : ∃ i, (i, x.2.1) ∈ l := by
  induction l generalizing w with
  | nil => simp [layersOf] at hx
  | cons s l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self ..⟩
    · exact (ih hx).imp fun i hi => List.mem_cons_of_mem _ hi

/-- A non-elliptic web is isotopic to one without double caps. -/
theorem exists_isotopic_of_isNonElliptic {s : List Strand} {d : extendedSignature.Web [] s}
    (h : IsNonElliptic (Quot.mk _ d)) :
    ∃ d' : extendedSignature.Web [] s, Isotopic d d' ∧ ∀ x ∈ d'.1, double ∉ x.2.1.dom := by
  have join {w : extendedSignature.Vertex} {k : ℕ} : ∀ x ∈ joinOp w k, double ∉ x.2.dom := by
    simp [joinOp, Piece.dom]
  have merge (ls : List Letter) : ∀ x ∈ mergeAll ls, double ∉ x.2.dom := by
    have shift {k : ℕ} {l : Slices} (hl : ∀ x ∈ l, double ∉ x.2.dom) :
        ∀ x ∈ shift k l, double ∉ x.2.dom := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hl y hy
    induction ls with
    | nil => simp [mergeAll]
    | cons e ls ih =>
      cases e
      · exact shift ih
      · exact shift ih
      · exact List.forall_mem_append.2 ⟨join, shift ih⟩
  have grown {w : List Strand} {f : ℕ → ℕ} {l : Slices} (hb : Built w f l) :
      ∀ x ∈ l, double ∉ x.2.dom := by
    induction hb with
    | nil => simp
    | step _ hp _ ih =>
      refine List.forall_mem_append.2 ⟨ih, ?_⟩
      cases hp with
      | cup => simp [Piece.dom]
      | cross => exact join
  rcases normal_of_run (runs_slicesOf (S := extendedSignature) d.2) with hR | ⟨ls, f, l, -, hb, hi⟩
  · exact absurd h (IsRed.not_nonElliptic hR)
  have hr := hi.runs_eq.symm.trans (runs_slicesOf (S := extendedSignature) d.2)
  have e := hi.class_eq (runs_slicesOf (S := extendedSignature) d.2) hr
  rw [webOf_slicesOf (S := extendedSignature) d] at e
  refine ⟨_, Quot.eqvGen_exact e, fun x hx => ?_⟩
  obtain ⟨i, hx⟩ := exists_mem_of_mem_layersOf hx
  exact (List.mem_append.1 hx).elim (grown hb _) (merge ls _)

variable {s : List extendedSignature.Colour} {d : extendedSignature.Web [] s}

/-- **The double edges of a non-elliptic web** all reach the real line: no double edge joins two
vertices. -/
theorem IsNonElliptic.double_edges (h : IsNonElliptic (Quot.mk _ d)) :
    ∀ z ∈ strandsOf double d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf double d.1) z) {z | z.im = 0} := by
  obtain ⟨d', hi, hd'⟩ := exists_isotopic_of_isNonElliptic h
  exact hi.strandsOf_of_notMem_dom rfl hd'

/-- **No double edge between two vertices** comes out in an isotopy when all double edges of the
drawing reach the real line. -/
theorem not_contains_doubleEdge (h : ∀ z ∈ strandsOf double d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf double d.1) z) {z | z.im = 0}) :
    ¬ Contains d (⟨doubleEdgeLayers, doubleEdgeLayers_isWeb⟩ :
      extendedSignature.Web [] [single, single, single, single]) :=
  not_contains_of_marks (by decide) rfl h [[], [2], [2, 3]] rfl (by decide) (by decide)
    fun k => by fin_cases k <;> decide

end Skein.B2
