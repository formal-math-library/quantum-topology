import Canon.LinkPoly.HomflyTreewidth
import Canon.Complexity.Encoding.Sanity
import Canon.LinkPoly.HomflyPolynomial.Sanity
import Canon.Lemmas.Diagram.RecordCodeBounds
import Canon.Lemmas.Diagram.RecordCodeIso
import Canon.Lemmas.Graph.Treewidth
import Canon.Lemmas.Graph.TreewidthEquiv
import Canon.Lemmas.LinkPoly.HomflyTreewidthExamples
import Mathlib.Tactic

/-!
# Tests for the problem of computing the HOMFLY-PT polynomial, parameterised by treewidth

* The graph of a diagram: its vertices are the crossings, two crossings are adjacent exactly
  when an arc runs between them, and a diagram with `n` crossings has `2 n` arcs; the
  figure-eight diagram (four crossings, eight arcs, every two crossings joined), the Hopf
  diagram (four parallel arcs), the kink (two loops), a chain of three crossings.
* The parameter: `-1` without crossings, `0` for the kink, `1` for the Hopf diagram and for the
  chain of three crossings, `2` for the trefoil, `3` for the figure-eight diagram; it lies
  between `-1` and the number of crossings minus one.
* Instances and answers: on the word of an oriented diagram the problem has exactly one triple,
  with the treewidth of its graph and the word of its polynomial, whichever diagram with that
  word is taken; the diagram without components is an instance, with parameter `-1` and the word
  of the polynomial `1`; the empty word, a word that announces a crossing without its record and
  the word of a diagram without its directions are no instances.
* The output determines the polynomial, and it is an invariant of the oriented link: diagrams
  that differ by a relabelling or a Reidemeister move have the same output, while the parameter
  changes.
* Computed triples: the round circle, the kink, the chain of three crossings, the Hopf link, the
  left-handed trefoil, the figure-eight knot.
-/

namespace LinkPoly

namespace HomflyTreewidthSanity

open Diagram Computability Complexity LaurentPolynomial HomflyExample

open scoped Graph

/-! ### The graph of a diagram -/

/-- The vertices of the graph `Diagram.PD.arcGraph` of a diagram are all its crossings. -/
theorem vertexSet_arcGraph (D : PD) : V(D.arcGraph) = Set.univ :=
  rfl

/-- The arc at a dart `d` is an edge of `Diagram.PD.arcGraph`; it joins the crossing of `d` and
the crossing at its other end. -/
theorem arcGraph_isLink (D : PD) (d : D.Dart) :
    D.arcGraph.IsLink s(d, D.edge d) d.1 (D.edge d).1 :=
  ⟨d, rfl, rfl⟩

/-- Two crossings are adjacent in `Diagram.PD.arcGraph` exactly when some arc runs from one to
the other. -/
theorem arcGraph_adj_iff (D : PD) (x y : D.Crossing) :
    D.arcGraph.Adj x y ↔ ∃ d : D.Dart, d.1 = x ∧ (D.edge d).1 = y := by
  constructor
  · rintro ⟨e, d, -, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨d, h1.symm, h2.symm⟩
    · exact ⟨D.edge d, h1.symm, by rw [D.edge_edge, h2]⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨_, arcGraph_isLink D d⟩

/-- The graph `Diagram.PD.arcGraph` of a diagram with `n` crossings has `2 n` edges: there are
four ends of arcs at every crossing, and every arc has two ends. -/
theorem ncard_edgeSet_arcGraph (D : PD) : E(D.arcGraph).ncard = 2 * D.numCrossings := by
  classical
  have hE : E(D.arcGraph) = ↑(Finset.univ.image fun d : D.Dart => s(d, D.edge d)) := by
    ext e
    simp [PD.arcGraph]
  rw [hE, Set.ncard_coe_finset]
  have hfib : ∀ b ∈ Finset.univ.image fun d : D.Dart => s(d, D.edge d),
      (Finset.univ.filter fun a : D.Dart => s(a, D.edge a) = b).card = 2 := by
    intro b hb
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hb
    have h : (Finset.univ.filter fun a : D.Dart => s(a, D.edge a) = s(d, D.edge d)) =
        {d, D.edge d} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · rfl
        · rw [D.edge_edge]
          exact Sym2.eq_swap
    rw [h, Finset.card_pair (D.edge_ne d).symm]
  have hcard := Finset.card_eq_sum_card_image (fun d : D.Dart => s(d, D.edge d)) Finset.univ
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hcard
  have hu : (Finset.univ : Finset D.Dart).card = D.numCrossings * 4 := by
    simp [ZMod.card]
  omega

/-- The figure-eight diagram: four crossings, eight arcs, and every two crossings are joined by
an arc. -/
theorem arcGraph_figureEight :
    figureEight.numCrossings = 4 ∧ E(figureEight.arcGraph).ncard = 8 ∧
      ∀ x y : figureEight.Crossing, x ≠ y → figureEight.arcGraph.Adj x y := by
  refine ⟨rfl, ncard_edgeSet_arcGraph figureEight, fun x y hxy => ?_⟩
  rw [arcGraph_adj_iff]
  revert x y
  decide

/-- The Hopf diagram: every arc joins the two crossings, so its graph consists of four parallel
edges. -/
theorem arcGraph_hopf :
    E(hopf.arcGraph).ncard = 4 ∧
      ∀ e ∈ E(hopf.arcGraph), hopf.arcGraph.IsLink e (0 : Fin 2) (1 : Fin 2) := by
  refine ⟨ncard_edgeSet_arcGraph hopf, ?_⟩
  rintro e ⟨d, rfl⟩
  refine ⟨d, rfl, ?_⟩
  revert d
  decide

/-- The kink: both arcs return to the one crossing, so its graph consists of two loops. -/
theorem arcGraph_kinkPos :
    E(kinkPos.arcGraph).ncard = 2 ∧
      ∀ e ∈ E(kinkPos.arcGraph), kinkPos.arcGraph.IsLoopAt e (0 : Fin 1) := by
  refine ⟨ncard_edgeSet_arcGraph kinkPos, ?_⟩
  rintro e ⟨d, rfl⟩
  refine ⟨d, rfl, ?_⟩
  revert d
  decide

/-- The chain of three crossings: the first and the last crossing are joined to the middle one
and not to each other. -/
theorem arcGraph_chain :
    chain.arcGraph.Adj (0 : Fin 3) (1 : Fin 3) ∧ chain.arcGraph.Adj (1 : Fin 3) (2 : Fin 3) ∧
      ¬ chain.arcGraph.Adj (0 : Fin 3) (2 : Fin 3) := by
  have key : (∃ d : Fin 3 × ZMod 4, d.1 = 0 ∧ (chainEdge d).1 = 1) ∧
      (∃ d : Fin 3 × ZMod 4, d.1 = 1 ∧ (chainEdge d).1 = 2) ∧
      ¬ ∃ d : Fin 3 × ZMod 4, d.1 = 0 ∧ (chainEdge d).1 = 2 := by
    decide
  exact ⟨(arcGraph_adj_iff chain _ _).2 key.1, (arcGraph_adj_iff chain _ _).2 key.2.1,
    fun h => key.2.2 ((arcGraph_adj_iff chain _ _).1 h)⟩

/-! ### The parameter -/

/-- A diagram without crossings has the graph without vertices, of treewidth `-1`. -/
theorem treewidth_arcGraph_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) :
    D.arcGraph.treewidth = -1 := by
  have : IsEmpty D.Crossing := by
    rw [show D.Crossing = Fin D.numCrossings from rfl, h]
    infer_instance
  exact Graph.treewidth_eq_neg_one (Set.eq_empty_of_isEmpty _)

/-- If every two crossings of a diagram are joined by an arc, the treewidth of its graph is the
number of crossings minus one. -/
theorem treewidth_arcGraph_of_forall_adj (D : PD)
    (h : ∀ x y : D.Crossing, x ≠ y → ∃ d : D.Dart, d.1 = x ∧ (D.edge d).1 = y) :
    D.arcGraph.treewidth = (D.numCrossings : ℤ) - 1 := by
  have h1 := Graph.treewidth_eq_of_pairwise_adj (G := D.arcGraph) Finset.univ
    (by simp [PD.arcGraph]) fun x _ y _ hxy => (arcGraph_adj_iff D x y).2 (h x y hxy)
  simpa using h1

/-- The graph of the kink, one vertex with two loops, has treewidth `0`. -/
theorem treewidth_arcGraph_kinkPos : kinkPos.arcGraph.treewidth = 0 := by
  have h := treewidth_arcGraph_of_forall_adj kinkPos (by decide)
  simpa [kinkPos] using h

/-- The graph of the Hopf diagram, two vertices with four parallel edges, has treewidth `1`. -/
theorem treewidth_arcGraph_hopf : hopf.arcGraph.treewidth = 1 := by
  have h := treewidth_arcGraph_of_forall_adj hopf (by decide)
  simpa [hopf] using h

/-- The graph of the trefoil diagram, a triangle with doubled edges, has treewidth `2`. -/
theorem treewidth_arcGraph_trefoilLeft : trefoilLeft.arcGraph.treewidth = 2 := by
  have h := treewidth_arcGraph_of_forall_adj trefoilLeft (by decide)
  simpa [trefoilLeft] using h

/-- The graph of the figure-eight diagram has treewidth `3`. -/
theorem treewidth_arcGraph_figureEight : figureEight.arcGraph.treewidth = 3 := by
  have h := treewidth_arcGraph_of_forall_adj figureEight (by decide)
  simpa [figureEight] using h

/-- A tree decomposition of the graph of the chain of three crossings into the bags `{0, 1}` and
`{1, 2}`. -/
def chainDecomposition : chain.arcGraph.TreeDecomposition (Fin 2) where
  tree := SimpleGraph.starGraph 0
  isTree := SimpleGraph.isTree_starGraph 0
  bag i := {i.castSucc, i.succ}
  bag_subset i := by simp [PD.arcGraph]
  exists_mem_bag := by
    intro v _
    have key : ∀ v : Fin 3, ∃ i : Fin 2, v ∈ ({i.castSucc, i.succ} : Finset (Fin 3)) := by
      decide
    exact key v
  exists_bag_of_isLink := by
    rintro e x y ⟨d, -, h⟩
    have key : ∀ d : Fin 3 × ZMod 4, ∀ x y : Fin 3, s(x, y) = s(d.1, (chainEdge d).1) →
        ∃ i : Fin 2, x ∈ ({i.castSucc, i.succ} : Finset (Fin 3)) ∧
          y ∈ ({i.castSucc, i.succ} : Finset (Fin 3)) := by
      decide
    exact key d x y h
  preconnected v := by
    refine SimpleGraph.preconnected_induce_starGraph ?_
    have key : ∀ v : Fin 3, v ∈ ({(0 : Fin 2).castSucc, (0 : Fin 2).succ} : Finset (Fin 3)) ∨
        ∀ i j : Fin 2, v ∈ ({i.castSucc, i.succ} : Finset (Fin 3)) →
          v ∈ ({j.castSucc, j.succ} : Finset (Fin 3)) → i = j := by
      decide
    rcases key v with h | h
    · exact Or.inl h
    · exact Or.inr fun i hi j hj => h i j hi hj

/-- The graph of the chain of three crossings has treewidth `1`, less than the number of its
crossings minus one. -/
theorem treewidth_arcGraph_chain : chain.arcGraph.treewidth = 1 := by
  apply le_antisymm
  · refine (Graph.treewidth_le_width chainDecomposition).trans ?_
    refine Graph.TreeDecomposition.width_le_of_card_bag_le _ fun i => ?_
    have h : ({i.castSucc, i.succ} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
    exact_mod_cast h
  · have key : ∀ x y : Fin 3, x ∈ ({0, 1} : Finset (Fin 3)) → y ∈ ({0, 1} : Finset (Fin 3)) →
        x ≠ y → ∃ d : Fin 3 × ZMod 4, d.1 = x ∧ (chainEdge d).1 = y := by
      decide
    have h := Graph.card_sub_one_le_treewidth (G := chain.arcGraph) (by simp [PD.arcGraph])
      ({0, 1} : Finset (Fin 3)) (by simp [PD.arcGraph]) (by
        intro x hx y hy hxy
        rw [arcGraph_adj_iff]
        exact key x y hx hy hxy)
    exact (show (1 : ℤ) = ((({0, 1} : Finset (Fin 3)).card : ℕ) : ℤ) - 1 by decide).trans_le h

/-- The treewidth of the graph of a diagram lies between `-1` and the number of crossings minus
one. -/
theorem neg_one_le_treewidth_arcGraph_and_le (D : PD) :
    -1 ≤ D.arcGraph.treewidth ∧ D.arcGraph.treewidth ≤ (D.numCrossings : ℤ) - 1 := by
  refine ⟨Graph.neg_one_le_treewidth _, ?_⟩
  have h := Graph.treewidth_le_ncard_sub_one (G := D.arcGraph) (by simp [PD.arcGraph])
  simpa [PD.arcGraph] using h

/-! ### Instances and answers -/

/-- Two diagrams that differ by a relabelling have graphs of the same treewidth: the relabelling
is a bijection of the crossings that carries arcs to arcs. -/
theorem treewidth_arcGraph_eq_of_isoCarrying {D D' : PD} {dir : D.Dart → Bool}
    {dir' : D'.Dart → Bool} (h : PD.IsoCarrying D D' dir dir') :
    D.arcGraph.treewidth = D'.arcGraph.treewidth := by
  obtain ⟨-, e, r, hE, -, -⟩ := h
  refine Graph.treewidth_eq_of_equiv e (fun x => by simp [PD.arcGraph]) fun x y => ?_
  rw [arcGraph_adj_iff, arcGraph_adj_iff]
  constructor
  · rintro ⟨⟨c, i⟩, rfl, rfl⟩
    exact ⟨(e c, i + r c), rfl, by rw [hE]⟩
  · rintro ⟨⟨c', j⟩, hc, hy⟩
    have hc' : c' = e x := hc
    subst hc'
    have h1 := hE x (j - r x)
    rw [sub_add_cancel] at h1
    rw [h1] at hy
    exact ⟨(x, j - r x), rfl, e.injective hy⟩

/-- On the word of an oriented diagram `D` the problem has the triple with parameter `k` and
output `v` exactly when `k` is the treewidth of the graph of `D` and `v` is the word of the
HOMFLY-PT polynomial of `D`.  The word does not hold the place from which the ends at a crossing
are numbered, nor the directions of the components without crossings: the diagrams with the word
of `D` are relabellings of `D` up to these directions, and have graphs of the same treewidth
and the same polynomial. -/
theorem recordCode_mem_iff (D : PD) (o : D.Orientation) (k : ℤ) (v : List Γ') :
    (D.recordCode o, k, v) ∈ homflyTreewidthProblem ↔
      k = D.arcGraph.treewidth ∧ v = monomialCode (homflyPT D o) := by
  constructor
  · rintro ⟨⟨D', o'⟩, hx⟩
    simp only [Prod.mk.injEq] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have hiso := PD.IsoCarrying.of_recordCode_eq h1
    have ht := treewidth_arcGraph_eq_of_isoCarrying hiso
    have hp : homflyPT D' o' = homflyPT D o :=
      HomflyPolynomialSanity.isHomflyPT_homflyPT.invariant ⟨D', o'⟩ ⟨D, o⟩ Fact.out Fact.out
        (Or.inl hiso)
    exact ⟨by rw [← h2, ht], by rw [← h3, hp]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨D, o⟩, rfl⟩

/-- The problem is the graph of a function: an input word has at most one parameter and one
output. -/
theorem eq_of_mem_of_mem {w v v' : List Γ'} {k k' : ℤ}
    (h : (w, k, v) ∈ homflyTreewidthProblem) (h' : (w, k', v') ∈ homflyTreewidthProblem) :
    k = k' ∧ v = v' := by
  obtain ⟨⟨D, o⟩, hx⟩ := h
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  rw [recordCode_mem_iff] at h'
  exact ⟨h'.1.symm, h'.2.symm⟩

/-- The instances are the words of the oriented diagrams. -/
theorem exists_mem_iff (w : List Γ') :
    (∃ k v, (w, k, v) ∈ homflyTreewidthProblem) ↔
      ∃ (D : PD) (o : D.Orientation), D.recordCode o = w := by
  constructor
  · rintro ⟨k, v, ⟨D, o⟩, hx⟩
    exact ⟨D, o, congrArg Prod.fst hx⟩
  · rintro ⟨D, o, rfl⟩
    exact ⟨_, _, (recordCode_mem_iff D o _ _).2 ⟨rfl, rfl⟩⟩

/-- The empty word is no instance. -/
theorem nil_notMem (k : ℤ) (v : List Γ') : ([], k, v) ∉ homflyTreewidthProblem := by
  rintro ⟨⟨D, o⟩, hx⟩
  exact PD.recordCode_ne_empty D o (congrArg Prod.fst hx)

/-- The word `1,`, which announces one crossing and holds no record, is no instance. -/
theorem one_notMem (k : ℤ) (v : List Γ') : (natListCode [1], k, v) ∉ homflyTreewidthProblem := by
  rintro ⟨⟨D, o⟩, hx⟩
  exact PD.recordCode_ne_natListCode_one D o (congrArg Prod.fst hx)

/-- The word `Diagram.PD.code` of the Hopf diagram without its directions is no instance: it is
not the word of a planar-diagram code, since its second numeral `7` is no edge label of a diagram
with two crossings. -/
theorem hopf_code_notMem (k : ℤ) (v : List Γ') : (hopf.code, k, v) ∉ homflyTreewidthProblem := by
  rintro ⟨⟨D, o⟩, hx⟩
  have h1 : D.recordCode o = hopf.code := congrArg Prod.fst hx
  have h2 := natListCode_injective h1
  have hc : hopf.codeList = [2, 7, 6, 5, 4, 3, 2, 1, 0, 1, 1] := by decide
  rw [hc] at h2
  obtain ⟨hn, h3⟩ := List.cons.inj h2
  have hn' : 0 < D.numCrossings := by omega
  have h4 : ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0)[0]? = some 7 := by rw [h3]; rfl
  have h5 : 7 ∈ D.recordList o ⟨0, hn'⟩ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    have h6 : (List.finRange D.numCrossings).flatMap (D.recordList o) =
        D.recordList o ⟨0, hn'⟩ ++
          ((List.finRange D.numCrossings).tail).flatMap (D.recordList o) := by
      have h7 : List.finRange D.numCrossings =
          ⟨0, hn'⟩ :: (List.finRange D.numCrossings).tail := by
        apply List.ext_getElem
        · simp [hm]
        · intro i hi1 hi2
          cases i with
          | zero => simp [List.getElem_finRange]
          | succ i => simp
      conv_lhs => rw [h7]
      rw [List.flatMap_cons]
    rw [h6, List.append_assoc] at h4
    have h8 : (D.recordList o ⟨0, hn'⟩)[0]? = some 7 := by
      rw [← h4]
      simp [PD.recordList]
    exact List.mem_of_getElem? h8
  have h9 := PD.le_two_mul_of_mem_recordList D o ⟨0, hn'⟩ h5
  omega

/-- The parameter of an instance lies between `-1` and the number of crossings minus one. -/
theorem neg_one_le_and_le_of_mem {D : PD} {o : D.Orientation} {k : ℤ} {v : List Γ'}
    (h : (D.recordCode o, k, v) ∈ homflyTreewidthProblem) :
    -1 ≤ k ∧ k ≤ (D.numCrossings : ℤ) - 1 := by
  rw [recordCode_mem_iff] at h
  rw [h.1]
  exact neg_one_le_treewidth_arcGraph_and_le D

/-! ### The output -/

/-- The polynomial is recovered from the output word: the sum of the monomials `c a^i z^j` over
the triples `j, i, c` read from the word is the HOMFLY-PT polynomial of the diagram. -/
theorem ofMonomialList_readInts_eq {D : PD} {o : D.Orientation} {k : ℤ} {v : List Γ'}
    (h : (D.recordCode o, k, v) ∈ homflyTreewidthProblem) :
    ofMonomialList (readInts v) = homflyPT D o := by
  rw [recordCode_mem_iff] at h
  rw [h.2, ofMonomialList_readInts_monomialCode]

/-- The output does not depend on the diagram of the oriented link: two diagrams that differ by
a relabelling or by a Reidemeister move have the same output. -/
theorem exists_mem_of_move {X Y : Σ D : PD, D.Orientation}
    (hXY : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, PD.IsOrientedReidemeisterMove τ X Y)
    {k : ℤ} {v : List Γ'} (h : (X.1.recordCode X.2, k, v) ∈ homflyTreewidthProblem) :
    ∃ k', (Y.1.recordCode Y.2, k', v) ∈ homflyTreewidthProblem := by
  rw [recordCode_mem_iff] at h
  refine ⟨_, (recordCode_mem_iff _ _ _ _).2 ⟨rfl, ?_⟩⟩
  rw [h.2]
  exact congrArg monomialCode
    (HomflyPolynomialSanity.isHomflyPT_homflyPT.invariant X Y Fact.out Fact.out hXY)

/-! ### Computed triples -/

/-- The diagram without components is an instance: parameter `-1`, and the output `00,00,01,`
writes the polynomial `1`, the value that `LinkPoly.homflyPT` gives to it. -/
theorem mem_empty_iff (k : ℤ) (v : List Γ') :
    ((loops 0).recordCode (loopsO 0), k, v) ∈ homflyTreewidthProblem ↔
      k = -1 ∧ v = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit false, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  rw [recordCode_mem_iff, treewidth_arcGraph_of_numCrossings_eq_zero _ rfl,
    HomflyPolynomialSanity.homflyPT_loops_zero, HomflyExample.monomialCode_one]

/-- The round circle: parameter `-1`, and the output `00,00,01,` writes the polynomial `1`. -/
theorem mem_unknot_iff (k : ℤ) (v : List Γ') :
    ((loops 1).recordCode (loopsO 1), k, v) ∈ homflyTreewidthProblem ↔
      k = -1 ∧ v = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit false, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  rw [recordCode_mem_iff, treewidth_arcGraph_of_numCrossings_eq_zero _ rfl,
    HomflyExample.homflyPT_loops_one, HomflyExample.monomialCode_one]

/-- The kink, a diagram of the unknot with one crossing: the same output as for the round circle,
with parameter `0`. -/
theorem mem_kinkPos_iff (k : ℤ) (v : List Γ') :
    (kinkPos.recordCode kinkPosO, k, v) ∈ homflyTreewidthProblem ↔
      k = 0 ∧ v = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit false, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  rw [recordCode_mem_iff, treewidth_arcGraph_kinkPos, HomflyPolynomialSanity.homflyPT_kinkPos,
    HomflyExample.monomialCode_one]

/-- The chain of three crossings, a diagram of the unknot: the same output again, with parameter
`1`, which is not the number of crossings minus one. -/
theorem mem_chain_iff (k : ℤ) (v : List Γ') :
    (chain.recordCode chainO, k, v) ∈ homflyTreewidthProblem ↔
      k = 1 ∧ v = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit false, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  rw [recordCode_mem_iff, treewidth_arcGraph_chain, HomflyExample.homflyPT_chain,
    HomflyExample.monomialCode_one]

/-- The Hopf link with linking number `1`: parameter `1`, and the output
`11,111,11,11,11,01,01,11,01,` writes `(a⁻¹ - a⁻³) z⁻¹ + a⁻¹ z`. -/
theorem mem_hopf_iff (k : ℤ) (v : List Γ') :
    (hopf.recordCode hopfPosO, k, v) ∈ homflyTreewidthProblem ↔
      k = 1 ∧ v = [Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.bit true,
        Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
        Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
        Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  rw [recordCode_mem_iff, treewidth_arcGraph_hopf, HomflyPolynomialSanity.homflyPT_hopf_pos,
    show (C (T (-1)) - C (T (-3)) : LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (T (-1) - T (-3)) from (map_sub _ _ _).symm, Complexity.monomialCode_hopf]

/-- The monomials `M i j = aⁱ * zʲ`, by the rules with which one computes with them. -/
theorem exists_monomials :
    ∃ M : ℤ → ℤ → LaurentPolynomial (LaurentPolynomial ℤ),
      (∀ j : ℤ, (T j : LaurentPolynomial (LaurentPolynomial ℤ)) = M 0 j) ∧
      (∀ i : ℤ, (C (T i) : LaurentPolynomial (LaurentPolynomial ℤ)) = M i 0) ∧
      (∀ i j k l : ℤ, M i j * M k l = M (i + k) (j + l)) ∧ M 0 0 = 1 := by
  refine ⟨fun i j => C (T i) * T j, fun j => ?_, fun i => ?_, fun i j k l => ?_, ?_⟩
  · simp only [LaurentPolynomial.T_zero, map_one, one_mul]
  · simp only [LaurentPolynomial.T_zero, mul_one]
  · simp only [LaurentPolynomial.T_add, map_mul]
    ring
  · simp only [LaurentPolynomial.T_zero, map_one, mul_one]

open HomflyPolynomialSanity in
/-- The polynomial of the left-handed trefoil: `(2 * a² - a⁴) + a² * z²`. -/
theorem homflyPT_trefoilLeft :
    homflyPT trefoilLeft trefoilLeftO = 2 * C (T 2) - C (T 4) + C (T 2) * T 2 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_trefoilLeft]
  obtain ⟨M, hT, hC, hM, h0⟩ := exists_monomials
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_one, map_sub, map_add,
    map_neg, map_mul, map_pow, map_one, hT, hC, hM, h0, pow_zero, pow_one, pow_succ, mul_add,
    add_mul, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg, one_mul, mul_one, add_zero, zero_add]
  ring_nf
  simp only [hM, h0, Int.reduceAdd, Int.reduceNeg]
  ring

/-- The left-handed trefoil: parameter `2`, and the output writes `2 a² - a⁴ + a² z²`. -/
theorem mem_trefoilLeft_iff (k : ℤ) (v : List Γ') :
    (trefoilLeft.recordCode trefoilLeftO, k, v) ∈ homflyTreewidthProblem ↔
      k = 2 ∧ v = monomialCode (2 * C (T 2) - C (T 4) + C (T 2) * T 2) := by
  rw [recordCode_mem_iff, treewidth_arcGraph_trefoilLeft,
    homflyPT_trefoilLeft]

open HomflyPolynomialSanity in
/-- The polynomial of the figure-eight knot: `(a⁻² - 1 + a²) - z²`. -/
theorem homflyPT_figureEight :
    homflyPT figureEight figureEightO = C (T (-2)) - 1 + C (T 2) - T 2 := by
  rw [homflyPT, skeinTemplateSum, skeinTemplateLeaves_figureEight]
  obtain ⟨M, hT, hC, hM, h0⟩ := exists_monomials
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_ofNat,
    Nat.cast_zero, Nat.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_one, map_sub, map_add,
    map_neg, map_mul, map_pow, map_one, hT, hC, hM, h0, pow_zero, pow_one, pow_succ, mul_add,
    add_mul, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg, one_mul, mul_one, add_zero, zero_add]
  ring_nf
  simp only [hM, h0, Int.reduceAdd, Int.reduceNeg]
  ring

/-- The figure-eight knot, in its diagram with four crossings and eight arcs: parameter `3`, and
the output writes `a⁻² - 1 + a² - z²`. -/
theorem mem_figureEight_iff (k : ℤ) (v : List Γ') :
    (figureEight.recordCode figureEightO, k, v) ∈ homflyTreewidthProblem ↔
      k = 3 ∧ v = monomialCode (C (T (-2)) - 1 + C (T 2) - T 2) := by
  rw [recordCode_mem_iff, treewidth_arcGraph_figureEight,
    homflyPT_figureEight]

/-- The figure-eight knot as an instance of the problem: its diagram has `4` crossings and `8`
arcs, and the diagram, the parameter `3` and the word that writes `a⁻² - 1 + a² - z²` make an
element of the problem. -/
theorem figureEight_mem :
    figureEight.numCrossings = 4 ∧ E(figureEight.arcGraph).ncard = 8 ∧
      (figureEight.recordCode figureEightO, 3,
        monomialCode (C (T (-2)) - 1 + C (T 2) - T 2)) ∈ homflyTreewidthProblem :=
  ⟨arcGraph_figureEight.1, arcGraph_figureEight.2.1, (mem_figureEight_iff _ _).2 ⟨rfl, rfl⟩⟩

end HomflyTreewidthSanity

end LinkPoly
