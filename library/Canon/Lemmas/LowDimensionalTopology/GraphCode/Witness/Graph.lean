/-
Searchable witnesses of an isomorphism of two presented graphs of groups in a choice.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Vertex

/-!
# Witnesses of isomorphisms in a choice

A witness for two presented graphs and a choice is a certificate of an isomorphism of the whole
groups, a witness at each vertex and, for each glue, the places of its ends at their vertices
and of its image with a derivation.  The word map of the certificate is the isomorphism of an
isomorphism of the graphs in the choice: on a vertex it is the map of the vertex followed by a
conjugation, and on a glue it is the word of the image of the glue with the conjugators.

## Main definitions and results

* `LowDimensionalTopology.GraphWitness`, `LowDimensionalTopology.wordsLie`, `LowDimensionalTopology.mulConstants`.
* `LowDimensionalTopology.GraphData.witnessTest`, `LowDimensionalTopology.GraphData.witnessTest_iff`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

/-- The listed word maps allowed by pairs of vertices and positions of members. -/
abbrev LiesTable : Type := List (List (List (Option (List GenWord))))

/-- The word map of a choice at a vertex. -/
def liesAt (L : LiesTable) (c : Choice) (v : ℕ) : Option (List GenWord) :=
  ((L.getD v []).getD (c.1.getD v 0) []).getD (c.2.getD v 0) none

/-- The predicate of a table of word maps at two vertices and a position. -/
def wordsLie (L : LiesTable) {P Q : Presentation} (v w i : ℕ)
    (ψ : listedGroup P ≃* listedGroup Q) : Prop :=
  wordLies (((L.getD v []).getD w []).getD i none) ψ

/-- The product of two matrices of constants. -/
def mulConstants (g h : Constants) : Constants :=
  ((g.1.1 * h.1.1 + g.1.2 * h.2.1, g.1.1 * h.1.2 + g.1.2 * h.2.2),
    (g.2.1 * h.1.1 + g.2.2 * h.2.1, g.2.1 * h.1.2 + g.2.2 * h.2.2))

/-- The product of the matrices is the matrix of the product. -/
theorem const_mulConstants (g h : Constants) : const (mulConstants g h) = const g * const h := by
  simp [const, mulConstants]

/-- The places of the two ends of a glue and of its image, with a derivation. -/
abbrev GlueWitness : Type := ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × Derivation

/-- The certificate of the whole, the vertices and the glues. -/
abbrev GraphWitness : Type := IsoCert × List VertexWitness × List GlueWitness

/-- The images of the generators of the whole. -/
def GraphWitness.words (W : GraphWitness) : List GenWord := W.1.1.1.1

/-- The witness at a vertex. -/
def GraphWitness.vertexAt (W : GraphWitness) (v : ℕ) : VertexWitness :=
  W.2.1.getD v ((((([], []), []), (([], []), [])), []), [], [], ([], []), ([], []))

/-- The witness of a glue. -/
def GraphWitness.glueWitness (W : GraphWitness) (i : ℕ) : GlueWitness :=
  W.2.2.getD i (((0, 0), (0, 0), 0), [])

namespace GraphData

variable (A A' : GraphData) (T : EndsCode) (table : MemberTable) (L : LiesTable) (c : Choice)
  (W : GraphWitness)

/-- The group of a vertex with the member of the choice, and its map in the whole. -/
def vertexPartTest (v : ℕ) : Bool :=
  vertexTest A A' v (c.1.getD v 0) (W.vertexAt v) &&
    (isAbsorbing T v ||
      memberTest A A' v (c.1.getD v 0) (W.vertexAt v) (memberAt table c v) (liesAt L c v)) &&
    conjImagesTest A'.whole
      ((List.range (A.pres v).1).map fun k =>
        substitute (A'.inclWords (c.1.getD v 0)) ((W.vertexAt v).images.getD k []))
      ((List.range (A.pres v).1).map fun k => substitute W.words ((A.inclWords v).getD k []))
      (W.vertexAt v).2.2.2.2

/-- The ends of a glue act exactly. -/
def glueEndTest (p : ℕ × ℕ) (e : ℕ) : Bool :=
  decide (p.1 < T.1.length) && decide (p.2 < (A.ends p.1).length) &&
    decide ((A.endAt p.1 p.2).1 = e) &&
    vertexEndTest A A' p.1 (c.1.getD p.1 0) (W.vertexAt p.1) p.2

/-- The number of the image of a place of an end. -/
def imageNumber (p : ℕ × ℕ) : ℕ :=
  (A'.endAt (c.1.getD p.1 0) ((W.vertexAt p.1).endWitness p.2).1.1).1

/-- The matrix at a place of an end. -/
def placeConstants (p : ℕ × ℕ) : Constants :=
  ((W.vertexAt p.1).endWitness p.2).1.2

/-- The conjugators at a place of an end in the whole. -/
def placeWord (p : ℕ × ℕ) : GenWord :=
  (W.vertexAt p.1).2.2.2.2.1 ++
    substitute (A'.inclWords (c.1.getD p.1 0)) ((W.vertexAt p.1).endWitness p.2).2.1

/-- The relation that the image of the word of a glue satisfies. -/
def glueRelator (i : ℕ) : GenWord :=
  substitute W.words (A.glueAt i).2 ++ FreeGroup.invRev
    (placeWord A' c W (W.glueWitness i).1.1 ++ (A'.glueAt (W.glueWitness i).1.2.2).2 ++
      FreeGroup.invRev (placeWord A' c W (W.glueWitness i).1.2.1))

/-- A glue goes to the listed glue with the equation of the matrices. -/
def gluePartTest (i : ℕ) : Bool :=
  glueEndTest A A' T c W (W.glueWitness i).1.1 (A.glueAt i).1.1.1 &&
    glueEndTest A A' T c W (W.glueWitness i).1.2.1 (A.glueAt i).1.1.2 &&
    decide ((W.glueWitness i).1.2.2 < A'.glues.length) &&
    decide ((A'.glueAt (W.glueWitness i).1.2.2).1.1 =
      (imageNumber A' c W (W.glueWitness i).1.1, imageNumber A' c W (W.glueWitness i).1.2.1)) &&
    decide (mulConstants (A'.glueAt (W.glueWitness i).1.2.2).1.2
        (placeConstants W (W.glueWitness i).1.1) =
      mulConstants (placeConstants W (W.glueWitness i).1.2.1) (A.glueAt i).1.2) &&
    isTrivialWord A'.whole (glueRelator A A' c W i) (W.glueWitness i).2

/-- **The test of a witness of an isomorphism in a choice.** -/
def witnessTest : Bool :=
  isoTest A.whole A'.whole W.1 && decide (A.glues.length = A'.glues.length) &&
    (List.range T.1.length).all (vertexPartTest A A' T table L c W) &&
    (List.range A.glues.length).all (gluePartTest A A' T c W) &&
    (List.range A.glues.length).all fun i => (List.range A.glues.length).all fun j =>
      decide (i = j) || !decide ((W.glueWitness i).1.2.2 = (W.glueWitness j).1.2.2)

variable {A A' T table L c W}

/-- The conditions on a witness. -/
theorem witnessTest_iff :
    witnessTest A A' T table L c W = true ↔
      isoTest A.whole A'.whole W.1 = true ∧ A.glues.length = A'.glues.length ∧
        (∀ v < T.1.length, vertexPartTest A A' T table L c W v = true) ∧
        (∀ i < A.glues.length, gluePartTest A A' T c W i = true) ∧
        ∀ i < A.glues.length, ∀ j < A.glues.length,
          (W.glueWitness i).1.2.2 = (W.glueWitness j).1.2.2 → i = j := by
  simp only [witnessTest, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₄_congr fun i _ j _ => ⟨fun h he => ?_, fun h => ?_⟩
  · exact h.resolve_right (by simp [he])
  · exact (em _).elim (fun he => Or.inl (h he)) Or.inr

/-- The conditions at a glue. -/
theorem gluePartTest_iff {i : ℕ} :
    gluePartTest A A' T c W i = true ↔
      glueEndTest A A' T c W (W.glueWitness i).1.1 (A.glueAt i).1.1.1 = true ∧
        glueEndTest A A' T c W (W.glueWitness i).1.2.1 (A.glueAt i).1.1.2 = true ∧
        (W.glueWitness i).1.2.2 < A'.glues.length ∧
        (A'.glueAt (W.glueWitness i).1.2.2).1.1 =
          (imageNumber A' c W (W.glueWitness i).1.1,
            imageNumber A' c W (W.glueWitness i).1.2.1) ∧
        const (A'.glueAt (W.glueWitness i).1.2.2).1.2 *
            const (placeConstants W (W.glueWitness i).1.1) =
          const (placeConstants W (W.glueWitness i).1.2.1) * const (A.glueAt i).1.2 ∧
        isTrivialWord A'.whole (glueRelator A A' c W i) (W.glueWitness i).2 = true := by
  simp only [gluePartTest, Bool.and_eq_true, decide_eq_true_eq, and_assoc, ← const_mulConstants,
    const_injective.eq_iff]

end GraphData

end LowDimensionalTopology
