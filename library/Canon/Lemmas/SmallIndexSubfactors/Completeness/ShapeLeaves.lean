import Canon.Lemmas.SmallIndexSubfactors.Enumeration.ClosedShape
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The test that a closed state has a given shape

A state is tested against two shapes and a vertical relation by searching labellings of the
vertices of the shapes by its labels, level by level, and checking depths, edges and vertical
edges. The weights of the shapes, being eigenvectors, then fix the modulus and the weights of the
lattice. The order of the vertices within
a depth of the state does not matter, and only the check enters the proof of soundness.

## Main results

* `SmallIndexSubfactors.Enumeration.leafFits`: the test.
* `SmallIndexSubfactors.Enumeration.exists_isShapeMatching_of_leafFits`: its soundness.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap LambdaLattice

/-- The lists of `n` different labels, each of which passes `ok` after those before it. -/
def labellings (labels : List (ℕ × ℕ)) (ok : List (ℕ × ℕ) → ℕ × ℕ → Bool) :
    ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | n + 1 => (labellings labels ok n).flatMap fun m =>
      (labels.filter fun l => !m.contains l && ok m l).map fun l => m ++ [l]

/-- The function that a list of labels gives on an enumerated type. -/
def labelOf {α : Type} {n : ℕ} (e : α ≃ Fin n) (m : List (ℕ × ℕ)) (a : α) : ℕ × ℕ :=
  m.getD (e a) (0, 0)

variable {A B : GradedShape} {n n' : ℕ}

/-- The pruning of the search: the depth and the edges to the vertices labelled before. -/
def labelOk (e : A.V ≃ Fin n) (T : List (List (List ℕ))) (m : List (ℕ × ℕ)) (l : ℕ × ℕ) : Bool :=
  if h : m.length < n then
    l.1 == A.depth (e.symm ⟨m.length, h⟩) && (List.finRange n).all fun j =>
      Nat.ble m.length j || pieceEntry T l (m.getD j (0, 0)) ==
        if A.adj (e.symm ⟨m.length, h⟩) (e.symm j) then 1 else 0
  else false

/-- The check of one labelling of one graph against its shape. -/
def rowFits (e : A.V ≃ Fin n) (T : List (List (List ℕ))) (m : List (ℕ × ℕ)) : Bool :=
  let σ := labelOf e m
  m.length == n && n == (pieceLabels T).length && decide m.Nodup &&
    (m.all fun l => (pieceLabels T).contains l) &&
    decide (∀ a, A.depth a = (σ a).1) &&
    decide (∀ a b, pieceEntry T (σ a) (σ b) = if A.adj a b then 1 else 0)

/-- The test that a state is a closed pair of graphs with the shapes `A`, `B` and the vertical
relation `R`. -/
def leafFits (R : VertShape A B) (e : A.V ≃ Fin n) (e' : B.V ≃ Fin n') (s : List LevelUnits) :
    Bool :=
  let T := s.map LevelUnits.leftRows
  let T' := s.map LevelUnits.rightRows
  endsEmpty T && endsEmpty T' &&
    (n == (pieceLabels T).length && n' == (pieceLabels T').length) &&
    (labellings (pieceLabels T) (labelOk e T) n).any fun m =>
      rowFits e T m &&
        (labellings (pieceLabels T') (labelOk e' T') n').any fun m' =>
          rowFits e' T' m' &&
            decide (∀ a c, vertEntry s (labelOf e m a) (labelOf e' m' c) =
              if R.vadj a c then 1 else 0)

/-- What a labelling that passes the check satisfies. -/
theorem spec_of_rowFits {e : A.V ≃ Fin n} {T : List (List (List ℕ))} {m : List (ℕ × ℕ)}
    (h : rowFits e T m = true) :
    Function.Injective (labelOf e m) ∧ (∀ a, labelOf e m a ∈ pieceLabels T) ∧
      Fintype.card A.V = (pieceLabels T).length ∧ (∀ a, A.depth a = (labelOf e m a).1) ∧
      ∀ a b, pieceEntry T (labelOf e m a) (labelOf e m b) = if A.adj a b then 1 else 0 := by
  simp only [rowFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hlen, hn⟩, hnd⟩, hmem⟩, hdepth⟩, hadj⟩ := h
  have hlt : ∀ a, ((e a : Fin n) : ℕ) < m.length := fun a => hlen.symm ▸ (e a).isLt
  have hget : ∀ a, labelOf e m a = m[((e a : Fin n) : ℕ)]'(hlt a) := fun a =>
    List.getD_eq_getElem _ _ (hlt a)
  exact ⟨fun a b hab => e.injective (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1
    ((hget a).symm.trans (hab.trans (hget b))))),
    fun a => hmem _ (by rw [hget]; exact List.getElem_mem _),
    by rw [Fintype.card_congr e, Fintype.card_fin, hn], hdepth, hadj⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {R : VertShape A B} {e : A.V ≃ Fin n} {e' : B.V ≃ Fin n'}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {s : List LevelUnits}

/-- **Soundness of the test.** When the weights of the shapes are eigenvectors for `c₀` that are
`1` at the bases, a lattice with a truncation that passes the test has modulus `c₀` and is
matched with the shapes. -/
theorem exists_isShapeMatching_of_leafFits (hst : L.IsStandard) {c₀ : ℝ}
    (hbase : A.weight A.base = 1) (hbase' : B.weight B.base = 1)
    (hsum : ∀ a, ∑ b, (if A.adj a b then A.weight b else 0) = c₀ * A.weight a)
    (hsum' : ∀ a, ∑ b, (if B.adj a b then B.weight b else 0) = c₀ * B.weight a)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (hfit : leafFits R e e' s = true) :
    L.modulus = c₀ ∧ ∃ f g, IsShapeMatching L A B R f g := by
  simp only [leafFits, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hfit
  obtain ⟨⟨⟨hT, hT'⟩, -⟩, m, -, hm, m', -, hm', hvert⟩ := hfit
  obtain ⟨hσ, hσmem, hσcard, hdepth, hadj⟩ := spec_of_rowFits hm
  obtain ⟨hτ, hτmem, hτcard, hdepth', hadj'⟩ := spec_of_rowFits hm'
  exact h.exists_isShapeMatching hst hT hT' _ _ hσ hτ hσmem hτmem hσcard hτcard hdepth hdepth'
    hadj hadj' hvert hbase hbase' hsum hsum'

end SmallIndexSubfactors.Enumeration
