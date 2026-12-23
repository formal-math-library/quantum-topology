/-
The Euler characteristic of a finite surface pattern with trivial group.
-/
import Canon.Lemmas.Manifold3.Pattern.SphereTriangles
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Counting the triangles of a finite surface pattern

For a trivial group the weights of orbits are numbers of elements.  Each triangle of a pattern is
read in six orders and each square in eight, every ordered pair of adjacent faces starts two of
them, so a pattern of Euler characteristic two has `F + 4 = 2 V` triangles once the squares are
halved.

## Main results

* `Manifold3.Pattern.orbitWeight_of_subsingleton`: the weights are numbers of elements.
* `Manifold3.Pattern.Halving.card_triangles`: the count.
-/

noncomputable section

open Finset

namespace Manifold3.Pattern

/-- For a trivial group the weight of a set is its number of elements. -/
theorem orbitWeight_of_subsingleton (G : Type) [Group G] [Subsingleton G] {α : Type}
    [MulAction G α] [Finite α] (s : Set α) : orbitWeight G s = s.ncard := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e : MulAction.orbitRel.Quotient G α ≃ α :=
    { toFun := fun o => o.out
      invFun := Quotient.mk _
      left_inv := fun o => o.out_eq
      right_inv := fun a => by
        obtain ⟨g, hg⟩ : (Quotient.mk (MulAction.orbitRel G α) a).out ∈ MulAction.orbit G a :=
          MulAction.orbitRel_apply.1 (Quotient.mk_out a)
        show (Quotient.mk (MulAction.orbitRel G α) a).out = a
        rw [← hg, Subsingleton.elim g 1]
        exact one_smul G a }
  rw [orbitWeight]
  refine (finsum_comp_equiv e (f := fun a : α =>
    s.indicator (fun a => ((Nat.card (MulAction.stabilizer G a) : ℚ))⁻¹) a)).trans ?_
  rw [finsum_eq_sum_of_fintype, Set.ncard_eq_toFinset_card']
  have h1 : ∀ a : α, ((Nat.card (MulAction.stabilizer G a) : ℚ))⁻¹ = 1 := fun a => by
    have : Subsingleton (MulAction.stabilizer G a) := inferInstance
    rw [Nat.card_of_subsingleton (1 : MulAction.stabilizer G a), Nat.cast_one, inv_one]
  simp only [h1, Set.indicator_apply, Finset.sum_boole]
  congr 1
  exact congrArg card (by ext; simp)

variable {F : Type} {D : SimpleGraph F} [DecidableEq F] [Fintype F] {G : Type} [Group G]
  [MulAction G F] (hS : IsSurfacePattern G D)

open Classical in
/-- The ordered pairs of adjacent faces. -/
private def pairs (D : SimpleGraph F) : Finset (F × F) := {e | D.Adj e.1 e.2}

open Classical in
/-- The ordered triangles of a pattern. -/
private def orderedTriangles (D : SimpleGraph F) : Finset (F × F × F) :=
  {t | D.Adj t.1 t.2.1 ∧ D.Adj t.2.1 t.2.2 ∧ D.Adj t.2.2 t.1}

open Classical in
/-- The ordered squares of a pattern. -/
private def orderedSquares (D : SimpleGraph F) : Finset (F × F × F × F) :=
  {t | IsSquare D t.1 t.2.1 t.2.2.1 t.2.2.2}

include hS in
/-- Each ordered pair of adjacent faces starts two cells. -/
private theorem card_orderedTriangles_add :
    (orderedTriangles D).card + (orderedSquares D).card = 2 * (pairs D).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun t : F × F × F => (t.1, t.2.1))
      (s := orderedTriangles D) (t := pairs D) (fun t ht => by
        simpa [pairs] using (mem_filter.1 ht).2.1),
    card_eq_sum_card_fiberwise (f := fun t : F × F × F × F => (t.1, t.2.1))
      (s := orderedSquares D) (t := pairs D) (fun t ht => by
        simpa [pairs] using (mem_filter.1 ht).2.1),
    ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨u, v⟩ := e
  have huv : D.Adj u v := (mem_filter.1 he).2
  have h2 := hS.two_cells u v huv
  rw [Set.encard_eq_coe_toFinset_card, Set.encard_eq_coe_toFinset_card] at h2
  norm_cast at h2
  refine (congrArg₂ (· + ·) ?_ ?_).trans h2
  · refine card_bij (fun t _ => t.2.2) (fun t ht => ?_) (fun t ht t' ht' h => ?_) fun w hw => ?_
    · obtain ⟨a, b, c⟩ := t
      simp [orderedTriangles] at ht
      obtain ⟨⟨h1, hbc, hca⟩, rfl, rfl⟩ := ht
      simpa using ⟨hca.symm, hbc⟩
    · obtain ⟨a, b, c⟩ := t
      obtain ⟨a', b', c'⟩ := t'
      simp [orderedTriangles] at ht ht' h
      simp [ht.2.1, ht.2.2, ht'.2.1, ht'.2.2, h]
    · simp at hw
      exact ⟨(u, v, w), by simp [orderedTriangles, huv, hw.2, hw.1.symm], rfl⟩
  · refine card_bij (fun t _ => t.2.2) (fun t ht => ?_) (fun t ht t' ht' h => ?_) fun w hw => ?_
    · obtain ⟨a, b, c, d⟩ := t
      simp [orderedSquares] at ht
      obtain ⟨h1, rfl, rfl⟩ := ht
      simpa using h1
    · obtain ⟨a, b, c, d⟩ := t
      obtain ⟨a', b', c', d'⟩ := t'
      simp [orderedSquares] at ht ht' h
      simp [ht.2.1, ht.2.2, ht'.2.1, ht'.2.2, h.1, h.2]
    · simp at hw
      exact ⟨(u, v, w), by simp [orderedSquares, hw], rfl⟩

open Classical in
/-- The triangles of a pattern. -/
private def cliques (D : SimpleGraph F) : Finset (Finset F) := {t | D.IsNClique 3 t}

/-- A triangle is read in six orders. -/
private theorem card_orderedTriangles : (orderedTriangles D).card = 6 * (cliques D).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun t : F × F × F => ({t.1, t.2.1, t.2.2} : Finset F))
    (s := orderedTriangles D) (t := cliques D) (fun t ht => mem_filter.2 ⟨mem_univ _,
      SimpleGraph.is3Clique_triple_iff.2 ⟨(mem_filter.1 ht).2.1, (mem_filter.1 ht).2.2.2.symm,
        (mem_filter.1 ht).2.2.1⟩⟩),
    mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_filter.1 hs).2
  have e : {t ∈ orderedTriangles D | ({t.1, t.2.1, t.2.2} : Finset F) = {x, y, z}} =
      {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
    ext ⟨a, b, c⟩
    simp only [orderedTriangles, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      have ha : a ∈ ({x, y, z} : Finset F) := h ▸ by simp
      have hb : b ∈ ({x, y, z} : Finset F) := h ▸ by simp
      have hc : c ∈ ({x, y, z} : Finset F) := h ▸ by simp
      simp only [mem_insert, mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact absurd h1 D.irrefl
        | (rcases hc with rfl | rfl | rfl <;>
            first | exact absurd h2 D.irrefl | exact absurd h3 D.irrefl | simp)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        exact ⟨by simp [hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm], by grind⟩
  rw [e]
  simp [hxy.ne, hxy.ne.symm, hxz.ne, hxz.ne.symm, hyz.ne, hyz.ne.symm]

open Classical in
/-- The sets of four faces of squares. -/
private def squareSets (D : SimpleGraph F) : Finset (Finset F) := {t | IsSquareSet D t}

/-- A square is read in eight orders. -/
private theorem card_orderedSquares : (orderedSquares D).card = 8 * (squareSets D).card := by
  classical
  rw [card_eq_sum_card_fiberwise
    (f := fun t : F × F × F × F => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset F))
    (s := orderedSquares D) (t := squareSets D)
    (fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.isSquareSet⟩),
    mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨x, y, z, w, hsq, rfl⟩ := (mem_filter.1 hs).2
  have e : {t ∈ orderedSquares D |
      ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset F) = {x, y, z, w}} =
      {(x, y, z, w), (y, z, w, x), (z, w, x, y), (w, x, y, z),
        (x, w, z, y), (w, z, y, x), (z, y, x, w), (y, x, w, z)} := by
    ext ⟨a, b, c, d⟩
    simp only [orderedSquares, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h, hset⟩
      have ha : a ∈ ({x, y, z, w} : Finset F) := hset ▸ by simp
      have hb : b ∈ ({x, y, z, w} : Finset F) := hset ▸ by simp
      have hc : c ∈ ({x, y, z, w} : Finset F) := hset ▸ by simp
      have hd : d ∈ ({x, y, z, w} : Finset F) := hset ▸ by simp
      obtain ⟨hab, -, -, -, hac, hbd, nac, nbd⟩ := h
      rcases hsq.eq_or_opposite ha hc nac with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact absurd e hac
      all_goals
        rcases hsq.eq_or_opposite hb hd nbd with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩
        · exact absurd e hbd
        all_goals
          first
          | exact absurd hab D.irrefl
          | exact absurd hab nac
          | simp
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩) <;> refine ⟨?_, by grind⟩
      exacts [hsq, hsq.rotate, hsq.rotate.rotate, hsq.rotate.rotate.rotate, hsq.reflect,
        hsq.reflect.rotate, hsq.reflect.rotate.rotate, hsq.reflect.rotate.rotate.rotate]
  rw [e]
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hsq
  simp [h1.ne, h1.ne.symm, h2.ne, h2.ne.symm, h3.ne, h3.ne.symm, h4.ne, h4.ne.symm, h5, h5.symm,
    h6, h6.symm]

/-- For a trivial group the Euler characteristic is faces less edges plus triangles and
squares. -/
theorem patternEuler_eq [Subsingleton G] : patternEuler G D =
    Fintype.card F - Nat.card D.edgeSet + (Nat.card {t : Finset F // D.IsNClique 3 t} +
      Nat.card {s : Finset F // IsSquareSet D s}) := by
  classical
  rw [patternEuler, orbitWeight_of_subsingleton, orbitWeight_of_subsingleton,
    orbitWeight_of_subsingleton, orbitWeight_of_subsingleton]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_univ, card_univ, Set.toFinset_ofPred]
  change (Fintype.card F : ℚ) - ((pairs D).card : ℚ) / 2 + ((orderedTriangles D).card : ℚ) / 6 +
    ((orderedSquares D).card : ℚ) / 8 = _
  have hp : (pairs D).card = 2 * Nat.card D.edgeSet := by
    rw [← Nat.card_eq_finsetCard, Nat.card_eq_fintype_card (α := D.edgeSet),
      ← SimpleGraph.edgeFinset_card, ← D.dart_card_eq_twice_card_edges, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun e => ⟨e.1, (mem_filter.1 e.2).2⟩
        invFun := fun d => ⟨d.toProd, mem_filter.2 ⟨mem_univ _, d.adj⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have ht : Nat.card {t : Finset F // D.IsNClique 3 t} = (cliques D).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  have hs : Nat.card {s : Finset F // IsSquareSet D s} = (squareSets D).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  rw [hp, ht, hs, card_orderedTriangles, card_orderedSquares]
  push_cast
  ring

namespace Halving

variable (H : Halving D)

include hS in
/-- The triangles are those of the pattern and two for each square. -/
private theorem card_eq : H.triangles.card = (cliques D).card + 2 * (squareSets D).card := by
  classical
  have hdisj : ∀ s : {s // IsSquareSet D s}, ∀ t, t = H.left s ∨ t = H.right s →
      ¬D.IsNClique 3 t := fun s t ht hc => by
    obtain ⟨ha, hc'⟩ := H.diag_mem ht
    exact (H.isSquare s).2.2.2.2.2.2.1 (hc.1 ha hc' (H.isSquare s).2.2.2.2.1)
  have hsplit : H.triangles = cliques D ∪
      (univ : Finset {s // IsSquareSet D s}).biUnion fun s => {H.left s, H.right s} := by
    ext t
    simp [H.mem_triangles, cliques]
  rw [hsplit, card_union_of_disjoint, card_biUnion]
  · simp only [card_pair (H.left_ne_right _), sum_const, card_univ, smul_eq_mul, squareSets,
      ← Fintype.card_subtype]
    ring
  · intro s _ s' _ hne
    show Disjoint _ _
    rw [disjoint_left]
    intro t ht ht'
    simp only [mem_insert, mem_singleton] at ht ht'
    obtain ⟨ha, hc⟩ := H.diag_mem ht
    exact hne (Subtype.ext (hS.eq_of_opposite s.2 s'.2 (H.isSquare s).2.2.2.2.1
      (H.isSquare s).2.2.2.2.2.2.1 (H.subset_of_isHalf ht ha) (H.subset_of_isHalf ht hc)
      (H.subset_of_isHalf ht' ha) (H.subset_of_isHalf ht' hc)))
  · rw [disjoint_left]
    intro t ht ht'
    simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton] at ht'
    obtain ⟨s, hs⟩ := ht'
    exact hdisj s t hs (mem_filter.1 ht).2

include hS in
/-- **The count.**  A finite pattern of Euler characteristic two gives `F + 4 = 2 V`. -/
theorem card_triangles [Subsingleton G] (heuler : patternEuler G D = 2) :
    H.triangles.card + 4 = 2 * Fintype.card F := by
  classical
  rw [patternEuler, orbitWeight_of_subsingleton, orbitWeight_of_subsingleton,
    orbitWeight_of_subsingleton, orbitWeight_of_subsingleton] at heuler
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_univ, card_univ,
    Set.toFinset_ofPred] at heuler
  change (Fintype.card F : ℚ) - ((pairs D).card : ℚ) / 2 + ((orderedTriangles D).card : ℚ) / 6 +
    ((orderedSquares D).card : ℚ) / 8 = 2 at heuler
  have h : ((orderedTriangles D).card : ℚ) + (orderedSquares D).card = 2 * (pairs D).card := by
    exact_mod_cast card_orderedTriangles_add hS
  rw [card_orderedTriangles, card_orderedSquares] at heuler h
  push_cast at heuler h
  have : (H.triangles.card : ℚ) + 4 = 2 * Fintype.card F := by
    rw [card_eq hS H]
    push_cast
    linarith
  exact_mod_cast this

end Halving

end Manifold3.Pattern
