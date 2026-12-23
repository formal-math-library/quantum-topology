import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Edge
import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join

/-!
# Two thin strips along closed polygons

Closed polygons with vertices numbered modulo an even number carry two spokes of equal length at
each vertex. Each strip is made of two triangles per edge, the diagonal starting at the even end of
the edge, so at the even end `e` and the odd end `o` with spokes `s` the triangles are
`(o, e, o + s o)` and `(e, e + s e, o + s o)`. Short spokes, orthogonal to directions that separate
neighbouring vertices and ordered alike at the two ends of each edge, make the two strips a straight
complex: they meet in the polygon and in the spokes they share.

## Main definitions

* `Canon.StripVertex`, `Canon.stripTriangles`, `Canon.stripVertices`: the two strips.
* `Canon.IsStripLayout`: the discrete conditions on vertices and spokes.

## Main results

* `Canon.IsStripLayout.isStraightComplex`: the two strips form a straight complex.
* `Canon.stripTriangle_ne`: strips sharing spokes only at even vertices share no triangle.
-/

open Set Function
open scoped RealInnerProductSpace

namespace Canon

section Combinatorics

variable {ι : Type*} {N : ℕ}

/-- The vertices of two strips along closed polygons: those of the polygons, the spoke tips of
the first strip, and those of the second outside the set `Z` of shared spokes. -/
abbrev StripVertex (Z : Finset (ι × Fin N)) :=
  (ι × Fin N) ⊕ (ι × Fin N) ⊕ {x : ι × Fin N // x ∉ Z}

/-- The tip of the spoke of a strip at a vertex. -/
def stripTip [DecidableEq ι] (Z : Finset (ι × Fin N)) (c : Bool) (x : ι × Fin N) : StripVertex Z :=
  if c then (if h : x ∈ Z then .inr (.inl x) else .inr (.inr ⟨x, h⟩)) else .inr (.inl x)

/-- The odd end of the edge after a vertex. -/
def stripOddEnd [NeZero N] (x : ι × Fin N) : ι × Fin N :=
  if Even (x.2 : ℕ) then (x.1, x.2 + 1) else x

/-- The even end of the edge after a vertex. -/
def stripEvenEnd [NeZero N] (x : ι × Fin N) : ι × Fin N :=
  if Even (x.2 : ℕ) then x else (x.1, x.2 + 1)

/-- One of the two triangles of a strip on the edge after a vertex. -/
def stripTriangle [DecidableEq ι] [NeZero N] (Z : Finset (ι × Fin N)) (c t : Bool)
    (x : ι × Fin N) : Finset (StripVertex Z) :=
  bif t then {.inl (stripEvenEnd x), stripTip Z c (stripEvenEnd x), stripTip Z c (stripOddEnd x)}
  else {.inl (stripOddEnd x), .inl (stripEvenEnd x), stripTip Z c (stripOddEnd x)}

/-- The triangles of both strips. -/
def stripTriangles [Fintype ι] [DecidableEq ι] [NeZero N] (Z : Finset (ι × Fin N)) :
    Finset (Finset (StripVertex Z)) :=
  Finset.univ.image fun z : Bool × Bool × (ι × Fin N) => stripTriangle Z z.1 z.2.1 z.2.2

/-- The positions of the vertices of two strips with polygons `P` and spokes `S`. -/
def stripVertices {E : Type*} [Add E] (Z : Finset (ι × Fin N)) (P : ι → ℤ → E)
    (S : Bool → ι → ℤ → E) : StripVertex Z → E :=
  Sum.elim (fun x => P x.1 (x.2 : ℕ))
    (Sum.elim (fun x => P x.1 (x.2 : ℕ) + S false x.1 (x.2 : ℕ))
      fun x => P x.1.1 (x.1.2 : ℕ) + S true x.1.1 (x.1.2 : ℕ))

/-- The odd one of two consecutive integers, the first given. -/
def oddNode (k : ℤ) : ℤ := if Even k then k + 1 else k

/-- The even one of two consecutive integers, the first given. -/
def evenNode (k : ℤ) : ℤ := if Even k then k else k + 1

/-- The vertex with a given number. -/
def nodeOfInt (N : ℕ) [NeZero N] (k : ℤ) : Fin N :=
  ⟨(k % N).toNat, by
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < N by have := NeZero.pos N; omega)
    have := Int.emod_nonneg k (show (N : ℤ) ≠ 0 by exact_mod_cast NeZero.ne N)
    omega⟩

variable [NeZero N]

/-- The number of a numbered vertex. -/
theorem nodeOfInt_val (k : ℤ) : (((nodeOfInt N k : Fin N) : ℕ) : ℤ) = k % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast NeZero.ne N))

/-- Numbers congruent modulo the number of vertices name the same vertex. -/
theorem nodeOfInt_eq {k l m : ℤ} (h : l = k + m * N) : nodeOfInt N l = nodeOfInt N k := by
  refine Fin.ext (Int.ofNat_inj.1 ?_)
  rw [nodeOfInt_val, nodeOfInt_val, h, Int.add_mul_emod_self_right]

/-- Every vertex is named by its own number. -/
theorem nodeOfInt_natCast (x : Fin N) : nodeOfInt N (x : ℕ) = x := by
  refine Fin.ext (Int.ofNat_inj.1 ?_)
  rw [nodeOfInt_val, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)]

/-- The next number names the next vertex. -/
theorem nodeOfInt_add_one (k : ℤ) : nodeOfInt N k + 1 = nodeOfInt N (k + 1) := by
  refine Fin.ext (Int.ofNat_inj.1 ?_)
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, nodeOfInt_val]
  push_cast
  rw [nodeOfInt_val, Int.add_emod_emod, Int.emod_add_emod]

/-- With an even number of vertices, the parity of a vertex is that of each of its numbers. -/
theorem even_nodeOfInt (hN : Even N) (k : ℤ) : Even ((nodeOfInt N k : Fin N) : ℕ) ↔ Even k := by
  obtain ⟨n, hn⟩ := hN
  rw [← Int.even_coe_nat, nodeOfInt_val, Int.emod_def,
    show (N : ℤ) * (k / N) = 2 * (n * (k / N)) by rw [hn]; push_cast; ring]
  simp [Int.even_sub]

/-- The ends of the edge after a numbered vertex. -/
theorem stripEnd_nodeOfInt (hN : Even N) (i : ι) (k : ℤ) :
    stripOddEnd (i, nodeOfInt N k) = (i, nodeOfInt N (oddNode k)) ∧
      stripEvenEnd (i, nodeOfInt N k) = (i, nodeOfInt N (evenNode k)) := by
  simp only [stripOddEnd, stripEvenEnd, oddNode, evenNode, even_nodeOfInt hN, nodeOfInt_add_one]
  split_ifs <;> exact ⟨rfl, rfl⟩

omit [NeZero N] in
/-- The ends of an edge are its first number and the next one. -/
theorem oddNode_evenNode (k : ℤ) :
    (oddNode k = k + 1 ∧ evenNode k = k) ∨ (oddNode k = k ∧ evenNode k = k + 1) := by
  simp only [oddNode, evenNode]
  split_ifs <;> simp

/-- A function of period `N` at the number of a numbered vertex. -/
theorem apply_nodeOfInt {E : Type*} {f : ℤ → E} (hf : Periodic f (N : ℤ)) (k : ℤ) :
    f ((nodeOfInt N k : Fin N) : ℕ) = f k := by
  have := hf.int_mul (k / N) ((nodeOfInt N k : Fin N) : ℕ)
  rw [nodeOfInt_val] at this ⊢
  rw [← this, mul_comm, Int.cast_id, Int.emod_add_mul_ediv]

variable [DecidableEq ι] {Z : Finset (ι × Fin N)}

/-- The vertices of a triangle on an edge are the ends of the edge and spoke tips at them. -/
theorem mem_stripTriangle (hN : Even N) {c t : Bool} {i : ι} {k : ℤ} {u : StripVertex Z}
    (hu : u ∈ stripTriangle Z c t (i, nodeOfInt N k)) :
    ∃ n, (n = k ∨ n = k + 1) ∧
      (u = .inl (i, nodeOfInt N n) ∨ u = stripTip Z c (i, nodeOfInt N n)) := by
  obtain ⟨ho, he⟩ := stripEnd_nodeOfInt hN i k
  rcases oddNode_evenNode k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases t <;>
    simp only [stripTriangle, cond_true, cond_false, Finset.mem_insert, Finset.mem_singleton,
      ho, he, h1, h2] at hu <;> rcases hu with h | h | h <;>
    first
      | exact ⟨k, .inl rfl, .inl h⟩
      | exact ⟨k, .inl rfl, .inr h⟩
      | exact ⟨k + 1, .inr rfl, .inl h⟩
      | exact ⟨k + 1, .inr rfl, .inr h⟩

omit [NeZero N] in
/-- Every vertex of the strips is a vertex of a polygon or the tip of a spoke. -/
theorem exists_stripVertex_eq (u : StripVertex Z) :
    ∃ x, u = .inl x ∨ ∃ c, u = stripTip Z c x := by
  rcases u with x | x | ⟨x, hx⟩
  · exact ⟨x, .inl rfl⟩
  · exact ⟨x, .inr ⟨false, by simp [stripTip]⟩⟩
  · exact ⟨x, .inr ⟨true, by simp [stripTip, hx]⟩⟩

/-- Strips that share spokes at even vertices only share no triangle. -/
theorem stripTriangle_ne (hN : Even N) (hZ : ∀ x ∈ Z, Even (x.2 : ℕ)) (t t' : Bool)
    (x y : ι × Fin N) : stripTriangle Z false t x ≠ stripTriangle Z true t' y := fun h => by
  obtain ⟨i, n⟩ := x
  set x : ι × Fin N := (i, n)
  have hodd : ¬ Even ((stripOddEnd x).2 : ℕ) := by
    simp only [x]
    rw [← nodeOfInt_natCast n, (stripEnd_nodeOfInt hN i _).1, even_nodeOfInt hN]
    simp only [oddNode]
    split_ifs with h
    · simpa [Int.even_add_one, Int.even_coe_nat] using h
    · simpa [Int.even_coe_nat] using h
  have hmem : stripTip Z false (stripOddEnd x) ∈ stripTriangle Z true t' y :=
    h ▸ by cases t <;> simp [stripTriangle]
  have key : ∀ z, stripTip Z false (stripOddEnd x) ≠ stripTip Z true z := fun z hz => by
    by_cases hzZ : z ∈ Z <;> simp [stripTip, hzZ] at hz
    exact hodd (hz ▸ hZ z hzZ)
  have key' : ∀ z, stripTip Z false (stripOddEnd x) ≠ Sum.inl z := fun z => by simp [stripTip]
  cases t' <;> simp [stripTriangle, key, key'] at hmem

end Combinatorics

/-- Three vertices at independent places are independent. -/
theorem affineIndependent_image_triple {V E : Type*} [DecidableEq V] [AddCommGroup E]
    [Module ℝ E] {p : V → E} {a b c : V}
    (h : ∀ r s t : ℝ, r + s + t = 0 → r • p a + s • p b + t • p c = 0 → r = 0 ∧ s = 0 ∧ t = 0) :
    AffineIndependent ℝ fun v : ({a, b, c} : Finset V) => p v := by
  have h3 : AffineIndependent ℝ ![p a, p b, p c] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
    rw [Fin.sum_univ_three] at hw hs
    obtain ⟨h0, h1, h2⟩ := h _ _ _ hw (by simpa using hs)
    fin_cases i <;> assumption
  have hab : a ≠ b := fun e => by subst e; simpa using h 1 (-1) 0 (by simp) (by simp)
  have hac : a ≠ c := fun e => by subst e; simpa using h 1 0 (-1) (by simp) (by simp)
  have hbc : b ≠ c := fun e => by subst e; simpa using h 0 1 (-1) (by simp) (by simp)
  let e : ({a, b, c} : Finset V) ↪ Fin 3 :=
    ⟨fun v => if v.1 = a then 0 else if v.1 = b then 1 else 2, fun v w hvw => by
      obtain ⟨v, hv⟩ := v
      obtain ⟨w, hw⟩ := w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        simp_all [hab.symm, hac.symm, hbc.symm]⟩
  refine (congrArg (AffineIndependent ℝ) (funext fun v => ?_)).mp (h3.comp_embedding e)
  obtain ⟨v, hv⟩ := v
  change ![p a, p b, p c] (if v = a then 0 else if v = b then 1 else 2) = p v
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]

/-- The points of a triangle are the combinations of its three corners. -/
theorem exists_weights_of_mem_triangle {V E : Type*} [DecidableEq V] [AddCommGroup E]
    [Module ℝ E] {p : V → E} {a b c : V} {x : E}
    (hx : x ∈ convexHull ℝ (p '' ({a, b, c} : Finset V))) :
    ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r + s + t = 1 ∧ x = r • p a + s • p b + t • p c := by
  simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton] at hx
  rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left] at hx
  simp only [mem_iUnion, segment, mem_ofPred_eq] at hx
  obtain ⟨y, ⟨s, t, hs, ht, hst, rfl⟩, r, r', hr, hr', hrr, rfl⟩ := hx
  exact ⟨r, r' * s, r' * t, hr, mul_nonneg hr' hs, mul_nonneg hr' ht,
    by rw [add_assoc, ← mul_add, hst, mul_one, hrr],
    by rw [smul_add, smul_smul, smul_smul, add_assoc]⟩

/-- A combination of two corners lies in the hull of a set of vertices that has the corners of
non-zero weight. -/
theorem combo_mem_convexHull_image {V E : Type*} [AddCommGroup E] [Module ℝ E] {p : V → E}
    {T : Set V} {a b : V} {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (ha : w ≠ 1 → a ∈ T)
    (hb : w ≠ 0 → b ∈ T) : (1 - w) • p a + w • p b ∈ convexHull ℝ (p '' T) := by
  rcases eq_or_ne w 1 with h1 | h1
  · subst h1
    simpa using subset_convexHull ℝ _ (mem_image_of_mem p (hb one_ne_zero))
  rcases eq_or_ne w 0 with h0 | h0
  · subst h0
    simpa using subset_convexHull ℝ _ (mem_image_of_mem p (ha zero_ne_one))
  · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_image_of_mem p (ha h1)))
      (subset_convexHull ℝ _ (mem_image_of_mem p (hb h0))) (by linarith [hw.2]) hw.1
      (sub_add_cancel _ _)

section Layout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {N : ℕ}

/-- The discrete conditions on polygons `P` and two fields of spokes `S` for thin strips, shared at
the vertices `Z`: along the directions `v` nearby vertices and tips lie on their own side of the
plane at a vertex, far vertices are further apart than edges and spokes reach, and the spokes are
ordered alike at the two ends of each edge. -/
structure IsStripLayout (Z : Finset (ι × Fin N)) (P : ι → ℤ → E) (S : Bool → ι → ℤ → E)
    (v : ι → ℤ → E) (R : ℕ) (δ : ℝ) : Prop where
  even : Even N
  periodic : ∀ i, Periodic (P i) (N : ℤ) ∧ ∀ c, Periodic (S c i) (N : ℤ)
  norm_eq : ∀ i (k : ℤ), ‖S false i k‖ = ‖S true i k‖
  mem_iff : ∀ x : ι × Fin N, x ∈ Z ↔ S false x.1 (x.2 : ℕ) = S true x.1 (x.2 : ℕ)
  orth : ∀ c i (k : ℤ), ⟪v i k, S c i k⟫ = 0
  sep_right : ∀ i (k n : ℤ), k < n → n ≤ k + (R + 1 : ℕ) →
    0 < ⟪v i k, P i n - P i k⟫ ∧ ∀ c, 0 < ⟪v i k, P i n + S c i n - P i k⟫
  sep_left : ∀ i (k n : ℤ), n < k → k ≤ n + (R + 1 : ℕ) →
    ⟪v i k, P i n - P i k⟫ < 0 ∧ ∀ c, ⟪v i k, P i n + S c i n - P i k⟫ < 0
  apart : ∀ i j (k l : ℤ), ‖P i k - P j l‖ < δ → i = j ∧ ∃ m : ℤ, |l - k - m * N| ≤ R
  short : ∀ c i (k : ℤ), ‖P i (k + 1) - P i k‖ + ‖S c i k‖ < δ / 2 ∧
    ‖P i (k + 1) - P i k‖ + ‖S c i (k + 1)‖ < δ / 2
  ordered : ∀ i (k : ℤ), ∃ μ L q, StripEdge.IsOrdered (P i (evenNode k) - P i (oddNode k))
    (v i (oddNode k)) (v i (evenNode k)) (fun c => S c i (oddNode k))
    (fun c => S c i (evenNode k)) μ L q

variable [NeZero N] [DecidableEq ι] {Z : Finset (ι × Fin N)} {P : ι → ℤ → E}
variable {S : Bool → ι → ℤ → E} {v : ι → ℤ → E} {R : ℕ} {δ : ℝ}

namespace IsStripLayout

variable (H : IsStripLayout Z P S v R δ)
include H

omit [NeZero N] [DecidableEq ι] in
/-- Spokes do not vanish. -/
theorem spoke_ne_zero (c : Bool) (i : ι) (k : ℤ) : S c i k ≠ 0 := by
  obtain ⟨μ, L, q, h⟩ := H.ordered i k
  rcases oddNode_evenNode k with ⟨-, h2⟩ | ⟨h1, -⟩
  · simpa [h2] using (h.ne_zero c).2
  · simpa [h1] using (h.ne_zero c).1

omit [DecidableEq ι] in
/-- The position of a numbered vertex. -/
theorem stripVertices_node (i : ι) (k : ℤ) :
    stripVertices Z P S (.inl (i, nodeOfInt N k)) = P i k :=
  apply_nodeOfInt (H.periodic i).1 k

/-- The position of a tip. -/
theorem stripVertices_tip (c : Bool) (i : ι) (k : ℤ) :
    stripVertices Z P S (stripTip Z c (i, nodeOfInt N k)) = P i k + S c i k := by
  have key : ∀ c', P i ((nodeOfInt N k : Fin N) : ℕ) + S c' i ((nodeOfInt N k : Fin N) : ℕ) =
      P i k + S c' i k := fun c' => by
    rw [apply_nodeOfInt (H.periodic i).1, apply_nodeOfInt ((H.periodic i).2 c')]
  cases c
  · exact key false
  · by_cases h : (i, nodeOfInt N k) ∈ Z
    · have := (H.mem_iff _).1 h
      simp only [apply_nodeOfInt ((H.periodic i).2 _)] at this
      simp only [stripTip, if_true, dif_pos h, stripVertices, Sum.elim_inr, Sum.elim_inl, key,
        this]
    · simp only [stripTip, if_true, dif_neg h, stripVertices, Sum.elim_inr, key]

/-- Tips at a vertex with equal spokes are the same. -/
theorem stripTip_eq {c c' : Bool} {i : ι} {k : ℤ} (h : S c i k = S c' i k) :
    stripTip Z c (i, nodeOfInt N k) = stripTip Z c' (i, nodeOfInt N k) := by
  have hmem : ∀ b, S b i k = S (!b) i k → (i, nodeOfInt N k) ∈ Z := fun b hb => by
    rw [H.mem_iff]
    simp only [apply_nodeOfInt ((H.periodic i).2 _)]
    cases b
    · exact hb
    · exact hb.symm
  cases c <;> cases c' <;> try rfl
  · simp [stripTip, hmem false h]
  · simp [stripTip, hmem true h]

/-- The sides of the plane at a vertex on which nearby vertices lie. -/
theorem side {i : ι} {K n : ℤ} (hK : |n - K| ≤ (R + 1 : ℕ)) {u : StripVertex Z}
    (hu : u = .inl (i, nodeOfInt N n) ∨ ∃ c, u = stripTip Z c (i, nodeOfInt N n)) :
    (K < n → 0 < ⟪v i K, stripVertices Z P S u - P i K⟫) ∧
      (n < K → ⟪v i K, stripVertices Z P S u - P i K⟫ < 0) ∧
      (n = K → ⟪v i K, stripVertices Z P S u - P i K⟫ = 0) := by
  rw [abs_le] at hK
  rcases hu with rfl | ⟨c, rfl⟩
  · rw [H.stripVertices_node]
    refine ⟨fun h => (H.sep_right i K n h (by omega)).1,
      fun h => (H.sep_left i K n h (by omega)).1, ?_⟩
    rintro rfl
    simp
  · rw [H.stripVertices_tip]
    refine ⟨fun h => (H.sep_right i K n h (by omega)).2 c,
      fun h => (H.sep_left i K n h (by omega)).2 c, ?_⟩
    rintro rfl
    simp [H.orth c]

omit [DecidableEq ι] in
/-- Close vertices are named by close numbers. -/
theorem exists_close {i j : ι} {k l : ℤ} (h : ‖P i k - P j l‖ < δ) :
    i = j ∧ ∃ l', nodeOfInt N l' = nodeOfInt N l ∧ |l' - k| ≤ R := by
  obtain ⟨hij, m, hm⟩ := H.apart i j k l h
  refine ⟨hij, l - m * N, nodeOfInt_eq (m := -m) (by ring), ?_⟩
  rwa [sub_right_comm] at hm

/-- The places of the vertices are different. -/
theorem injective : Injective (stripVertices Z P S) := by
  have name : ∀ u : StripVertex Z, ∃ i k, (u = .inl (i, nodeOfInt N k) ∨
      ∃ c, u = stripTip Z c (i, nodeOfInt N k)) ∧ ‖stripVertices Z P S u - P i k‖ < δ / 2 := by
    intro u
    obtain ⟨x, hx⟩ := exists_stripVertex_eq u
    have hx' : x = (x.1, nodeOfInt N (x.2 : ℕ)) := by rw [nodeOfInt_natCast]
    rw [hx'] at hx
    refine ⟨x.1, (x.2 : ℕ), hx, ?_⟩
    have hpos := fun c => (H.short c x.1 (x.2 : ℕ)).1
    rcases hx with rfl | ⟨c, rfl⟩
    · simp only [H.stripVertices_node, sub_self, norm_zero]
      linarith [hpos false, norm_nonneg (P x.1 ((x.2 : ℕ) + 1) - P x.1 (x.2 : ℕ)),
        norm_nonneg (S false x.1 (x.2 : ℕ))]
    · rw [H.stripVertices_tip, add_sub_cancel_left]
      linarith [hpos c, norm_nonneg (P x.1 ((x.2 : ℕ) + 1) - P x.1 (x.2 : ℕ))]
  intro u w he
  obtain ⟨i, k, hu, hu'⟩ := name u
  obtain ⟨j, l, hw, hw'⟩ := name w
  have hclose : ‖P i k - P j l‖ < δ := by
    have := norm_sub_le_norm_sub_add_norm_sub (P i k) (stripVertices Z P S u) (P j l)
    rw [norm_sub_rev (P i k) (stripVertices Z P S u)] at this
    rw [← he] at hw'
    linarith
  obtain ⟨rfl, l', hl', hkl⟩ := H.exists_close hclose
  rw [← hl'] at hw
  have hside := H.side (K := k) (n := l') (hkl.trans (by push_cast; omega)) hw
  have hzero := (H.side (K := k) (n := k) (by simp; positivity) hu).2.2 rfl
  rw [he] at hzero
  rcases lt_trichotomy k l' with h | h | h
  · exact absurd hzero (hside.1 h).ne'
  · subst h
    rcases hu with rfl | ⟨c, rfl⟩ <;> rcases hw with rfl | ⟨c', rfl⟩ <;>
      simp only [H.stripVertices_node, H.stripVertices_tip, add_eq_left, left_eq_add,
        add_right_inj] at he
    · rfl
    · exact absurd he (H.spoke_ne_zero c' i k)
    · exact absurd he (H.spoke_ne_zero c i k)
    · exact H.stripTip_eq he
  · exact absurd hzero (hside.2.1 h).ne

/-- A point of a triangle on one side of the plane at an end of its edge, where the rest of the
triangle is strictly on the other side, lies on the spoke of the triangle at that end. -/
theorem exists_of_mem_side {i : ι} {k K : ℤ} {c t : Bool} (hK : K = k ∨ K = k + 1) {x : E}
    (hx : x ∈ convexHull ℝ (stripVertices Z P S '' stripTriangle Z c t (i, nodeOfInt N k)))
    (hg : if K = k + 1 then 0 ≤ ⟪v i K, x - P i K⟫ else ⟪v i K, x - P i K⟫ ≤ 0) :
    ∃ a ∈ Icc (0 : ℝ) 1, x = P i K + a • S c i K ∧
      (a ≠ 1 → .inl (i, nodeOfInt N K) ∈ stripTriangle Z c t (i, nodeOfInt N k)) ∧
      (a ≠ 0 → stripTip Z c (i, nodeOfInt N K) ∈ stripTriangle Z c t (i, nodeOfInt N k)) := by
  classical
  set σ := stripTriangle Z c t (i, nodeOfInt N k)
  set p := stripVertices Z P S
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  rw [Finset.sum_image H.injective.injOn] at hw1 hwx
  have hgx : ⟪v i K, x - P i K⟫ = ∑ u ∈ σ, w (p u) * ⟪v i K, p u - P i K⟫ := by
    simp only [p, inner_sub_right, ← hwx, inner_sum, inner_smul_right, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hzero : ∀ u ∈ σ, w (p u) ≠ 0 →
      u = .inl (i, nodeOfInt N K) ∨ u = stripTip Z c (i, nodeOfInt N K) := by
    have hcase : ∀ u ∈ σ, ∃ n, (n = k ∨ n = k + 1) ∧
        (u = .inl (i, nodeOfInt N n) ∨ u = stripTip Z c (i, nodeOfInt N n)) ∧
        (K < n → 0 < ⟪v i K, p u - P i K⟫) ∧ (n < K → ⟪v i K, p u - P i K⟫ < 0) ∧
        (n = K → ⟪v i K, p u - P i K⟫ = 0) := fun u hu => by
      obtain ⟨n, hn, hun⟩ := mem_stripTriangle H.even hu
      exact ⟨n, hn, hun, H.side (by rw [abs_le]; push_cast; omega)
        (hun.imp_right fun h => ⟨c, h⟩)⟩
    intro u hu hne
    by_contra hcon
    obtain ⟨n, hn, hun, hs1, hs2, hs3⟩ := hcase u hu
    have hnK : n ≠ K := fun e => hcon (e ▸ hun)
    have hwpos : 0 < w (p u) := (hw _ (Finset.mem_image_of_mem p hu)).lt_of_ne' hne
    rw [hgx] at hg
    split_ifs at hg with hK1
    · have hneg : ∀ u' ∈ σ, w (p u') * ⟪v i K, p u' - P i K⟫ ≤ 0 := fun u' hu' => by
        obtain ⟨n', hn', -, h1, h2, h3⟩ := hcase u' hu'
        refine mul_nonpos_of_nonneg_of_nonpos (hw _ (Finset.mem_image_of_mem p hu')) ?_
        rcases (show n' < K ∨ n' = K by omega) with h | h
        · exact (h2 h).le
        · exact (h3 h).le
      have : ∑ u' ∈ σ, w (p u') * ⟪v i K, p u' - P i K⟫ < 0 :=
        Finset.sum_neg' hneg ⟨u, hu, mul_neg_of_pos_of_neg hwpos (hs2 (by omega))⟩
      exact this.not_ge hg
    · have hpos : ∀ u' ∈ σ, 0 ≤ w (p u') * ⟪v i K, p u' - P i K⟫ := fun u' hu' => by
        obtain ⟨n', hn', -, h1, h2, h3⟩ := hcase u' hu'
        refine mul_nonneg (hw _ (Finset.mem_image_of_mem p hu')) ?_
        rcases (show K < n' ∨ n' = K by omega) with h | h
        · exact (h1 h).le
        · exact (h3 h).ge
      have : 0 < ∑ u' ∈ σ, w (p u') * ⟪v i K, p u' - P i K⟫ :=
        Finset.sum_pos' hpos ⟨u, hu, mul_pos hwpos (hs1 (by omega))⟩
      exact this.not_ge hg
  set T := stripTip Z c (i, nodeOfInt N K)
  refine ⟨if T ∈ σ then w (p T) else 0, ?_, ?_, fun ha => ?_, fun ha => ?_⟩
  · split_ifs with h
    · exact ⟨hw _ (Finset.mem_image_of_mem p h), hw1 ▸ Finset.single_le_sum
        (f := fun u => w (p u)) (fun u hu => hw _ (Finset.mem_image_of_mem p hu)) h⟩
    · simp
  · rw [← sub_eq_iff_eq_add']
    have hsum : x - P i K = ∑ u ∈ σ, w (p u) • (p u - P i K) := by
      simp only [p, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwx, hw1, one_smul]
    rw [hsum]
    have hT : ∀ u ∈ σ, u ≠ T → w (p u) • (p u - P i K) = 0 := fun u hu hne => by
      rcases eq_or_ne (w (p u)) 0 with h | h
      · rw [h, zero_smul]
      · rcases hzero u hu h with rfl | rfl
        · simp [p, H.stripVertices_node]
        · exact absurd rfl hne
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem T h hT]
      simp [p, T, H.stripVertices_tip]
    · rw [zero_smul]
      exact Finset.sum_eq_zero fun u hu => hT u hu fun e => h (e ▸ hu)
  · by_contra hN'
    have hall : ∀ u ∈ σ, u ≠ T → w (p u) = 0 := fun u hu hne => by
      by_contra h
      rcases hzero u hu h with rfl | rfl
      · exact hN' hu
      · exact hne rfl
    by_cases h : T ∈ σ
    · rw [if_pos h] at ha
      exact ha (hw1 ▸ (Finset.sum_eq_single_of_mem T h hall).symm)
    · exact zero_ne_one ((Finset.sum_eq_zero fun u hu => hall u hu fun e => h (e ▸ hu)).symm.trans
        hw1)
  · by_contra h
    simp [h] at ha

omit [NeZero N] [DecidableEq ι] in
/-- The directions at the ends of an edge separate the rest of each triangle on it. -/
theorem independent_edge {i : ι} {k : ℤ} (c : Bool) (t : Bool) {r s u : ℝ}
    (h0 : r + s + u = 0)
    (h : bif t then r • P i (evenNode k) + s • (P i (evenNode k) + S c i (evenNode k)) +
        u • (P i (oddNode k) + S c i (oddNode k)) = 0
      else r • P i (oddNode k) + s • P i (evenNode k) +
        u • (P i (oddNode k) + S c i (oddNode k)) = 0) : r = 0 ∧ s = 0 ∧ u = 0 := by
  obtain ⟨μ, L, q, hs⟩ := H.ordered i k
  set d := P i (evenNode k) - P i (oddNode k)
  have hd : ∀ x, q ≤ |⟪x, d⟫| → ⟪x, d⟫ ≠ 0 := fun x hx => abs_pos.1 (hs.pos.trans_le hx)
  obtain rfl : r = -s - u := by linarith
  cases t
  · have h' : s • d + u • S c i (oddNode k) = 0 := by
      rw [← h]; simp only [d]; module
    have hv := congrArg (inner ℝ (v i (oddNode k))) h'
    simp only [inner_add_right, inner_smul_right, H.orth c, mul_zero, add_zero,
      inner_zero_right] at hv
    have hs0 : s = 0 := (mul_eq_zero.1 hv).resolve_right (hd _ hs.le_abs.1)
    subst hs0
    have hu : u = 0 := by simpa [H.spoke_ne_zero c] using h'
    subst hu
    simp
  · have h' : s • S c i (evenNode k) + u • (S c i (oddNode k) - d) = 0 := by
      rw [← h]; simp only [d]; module
    have hv := congrArg (inner ℝ (v i (evenNode k))) h'
    simp only [inner_add_right, inner_smul_right, H.orth c, mul_zero, zero_add,
      inner_zero_right, inner_sub_right] at hv
    have hne : ⟪v i (evenNode k), S c i (oddNode k)⟫ - ⟪v i (evenNode k), d⟫ ≠ 0 := fun e => by
      have h1 := abs_real_inner_le_norm (v i (evenNode k)) (S c i (oddNode k))
      rw [sub_eq_zero.1 e, hs.norm_dir.2, one_mul] at h1
      have h2 : ‖S c i (oddNode k)‖ ≤ L := hs.norm_le c
      nlinarith [hs.le_abs.2, hs.small.1, hs.small.2, hs.pos, norm_nonneg (S c i (oddNode k))]
    have hu : u = 0 := (mul_eq_zero.1 hv).resolve_right hne
    subst hu
    have hs0 : s = 0 := by simpa [H.spoke_ne_zero c] using h'
    subst hs0
    simp

/-- Two triangles on one edge meet in their common vertices. -/
theorem meet_same {i : ι} {k : ℤ} {c c' t t' : Bool} {x : E}
    (hne : stripTriangle Z c t (i, nodeOfInt N k) ≠ stripTriangle Z c' t' (i, nodeOfInt N k))
    (hx : x ∈ convexHull ℝ (stripVertices Z P S '' stripTriangle Z c t (i, nodeOfInt N k)))
    (hx' : x ∈ convexHull ℝ (stripVertices Z P S '' stripTriangle Z c' t' (i, nodeOfInt N k))) :
    x ∈ convexHull ℝ (stripVertices Z P S '' (↑(stripTriangle Z c t (i, nodeOfInt N k)) ∩
      ↑(stripTriangle Z c' t' (i, nodeOfInt N k)))) := by
  obtain ⟨μ, L, q, hs⟩ := H.ordered i k
  obtain ⟨ho, he⟩ := stripEnd_nodeOfInt H.even i k
  set p := stripVertices Z P S
  set o := oddNode k
  set e := evenNode k
  set No : StripVertex Z := .inl (i, nodeOfInt N o)
  set Ne : StripVertex Z := .inl (i, nodeOfInt N e)
  have hno : p No = P i o := H.stripVertices_node i o
  have hne' : p Ne = P i e := H.stripVertices_node i e
  have hto : ∀ b, p (stripTip Z b (i, nodeOfInt N o)) = P i o + S b i o :=
    fun b => H.stripVertices_tip b i o
  have hte : ∀ b, p (stripTip Z b (i, nodeOfInt N e)) = P i e + S b i e :=
    fun b => H.stripVertices_tip b i e
  have heq : ∀ {b b' : Bool} {n : ℤ} {a a' : ℝ}, 0 ≤ a → 0 ≤ a' →
      a • S b i n = a' • S b' i n →
        a = a' ∧ (a ≠ 0 → stripTip Z b (i, nodeOfInt N n) = stripTip Z b' (i, nodeOfInt N n)) := by
    intro b b' n a a' ha ha' h
    have hnorm : ‖S b i n‖ = ‖S b' i n‖ := by
      cases b <;> cases b' <;> simp [H.norm_eq]
    obtain ⟨h1, h2⟩ := StripEdge.eq_of_smul_eq_smul (H.spoke_ne_zero b i n) hnorm ha ha' h
    exact ⟨h1, fun ha0 => H.stripTip_eq (h2.resolve_left ha0)⟩
  -- the first triangle of one strip and the second triangle of a strip
  have mixed : ∀ {b b' : Bool} {r s u r' s' u' : ℝ}, 0 ≤ r → 0 ≤ s → 0 ≤ u → r + s + u = 1 →
      0 ≤ s' → 0 ≤ u' → r' + s' + u' = 1 →
      r • p No + s • p Ne + u • p (stripTip Z b (i, nodeOfInt N o)) =
        r' • p Ne + s' • p (stripTip Z b' (i, nodeOfInt N e)) +
          u' • p (stripTip Z b' (i, nodeOfInt N o)) →
      r • p No + s • p Ne + u • p (stripTip Z b (i, nodeOfInt N o)) ∈ convexHull ℝ (p ''
        (↑({No, Ne, stripTip Z b (i, nodeOfInt N o)} : Finset _) ∩
          ↑({Ne, stripTip Z b' (i, nodeOfInt N e), stripTip Z b' (i, nodeOfInt N o)} :
            Finset _))) := by
    intro b b' r s u r' s' u' hr hs0 hu h1 hs' hu' h1' h
    rw [hno, hne', hto, hto, hte] at h
    obtain rfl : r = 1 - s - u := by linarith
    obtain rfl : r' = 1 - s' - u' := by linarith
    have h' : s • (P i e - P i o) + u • S b i o =
        (P i e - P i o) + u' • (S b' i o - (P i e - P i o)) + s' • S b' i e := by
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      module
    obtain ⟨rfl, hsu, huu⟩ := hs.eq_of_first_second (b := b) (c := b') (by linarith) hu hs' h'
    obtain ⟨rfl, htip⟩ := heq hu hu' huu
    obtain rfl : s = 1 - u := hsu
    rw [show 1 - (1 - u) - u = 0 by ring, zero_smul, zero_add]
    refine combo_mem_convexHull_image ⟨hu, by linarith⟩ (fun _ => ?_) fun hu0 => ?_
    · simp
    · exact ⟨by simp, by simp [htip hu0]⟩
  cases t <;> cases t' <;>
    simp only [stripTriangle, cond_true, cond_false, ho, he] at hne hx hx' ⊢ <;>
    obtain ⟨r, s, u, hr, hs0, hu, h1, rfl⟩ := exists_weights_of_mem_triangle hx <;>
    obtain ⟨r', s', u', hr', hs', hu', h1', h⟩ := exists_weights_of_mem_triangle hx'
  · rw [hno, hne', hto, hto] at h
    obtain rfl : r = 1 - s - u := by linarith
    obtain rfl : r' = 1 - s' - u' := by linarith
    have h' : s • (P i e - P i o) + u • S c i o = s' • (P i e - P i o) + u' • S c' i o := by
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      module
    obtain ⟨rfl, huu⟩ := hs.eq_of_first_first h'
    obtain ⟨rfl, htip⟩ := heq hu hu' huu
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [sub_zero, zero_smul, add_zero]
      exact combo_mem_convexHull_image ⟨hs0, by linarith⟩ (fun _ => by simp) fun _ => by simp
    · exact absurd (by rw [htip hu0]) hne
  · exact mixed hr hs0 hu h1 hs' hu' h1' h
  · rw [h, Set.inter_comm]
    exact mixed hr' hs' hu' h1' hs0 hu h1 h.symm
  · rw [hne', hto, hto, hte, hte] at h
    obtain rfl : r = 1 - s - u := by linarith
    obtain rfl : r' = 1 - s' - u' := by linarith
    have h' : u • (S c i o - (P i e - P i o)) + s • S c i e =
        u' • (S c' i o - (P i e - P i o)) + s' • S c' i e := by
      rw [← sub_eq_zero] at h ⊢
      rw [← h]
      module
    have key : u • S c i o = u' • S c' i o ∧ s • S c i e = s' • S c' i e := by
      cases c <;> cases c'
      · exact absurd rfl hne
      · exact hs.eq_of_second_second hu hu' hs0 hs' h'
      · exact (hs.eq_of_second_second hu' hu hs' hs0 h'.symm).imp Eq.symm Eq.symm
      · exact absurd rfl hne
    obtain ⟨rfl, htipo⟩ := heq hu hu' key.1
    obtain ⟨rfl, htipe⟩ := heq hs0 hs' key.2
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [sub_zero, zero_smul, add_zero]
      refine combo_mem_convexHull_image ⟨hs0, by linarith⟩ (fun _ => by simp) fun hs00 => ?_
      exact ⟨by simp, by simp [htipe hs00]⟩
    rcases eq_or_ne s 0 with rfl | hs00
    · rw [sub_zero, zero_smul, add_zero]
      exact combo_mem_convexHull_image ⟨hu, by linarith⟩ (fun _ => by simp)
        fun _ => ⟨by simp, by simp [htipo hu0]⟩
    · exact absurd (by rw [htipe hs00, htipo hu0]) hne

/-- Two triangles on edges with close numbers meet in their common vertices. -/
theorem meet_of_le {i : ι} {k l : ℤ} (hkl : k ≤ l) (hl : l ≤ k + R) {c c' t t' : Bool}
    (hne : stripTriangle Z c t (i, nodeOfInt N k) ≠ stripTriangle Z c' t' (i, nodeOfInt N l)) :
    convexHull ℝ (stripVertices Z P S '' stripTriangle Z c t (i, nodeOfInt N k)) ∩
        convexHull ℝ (stripVertices Z P S '' stripTriangle Z c' t' (i, nodeOfInt N l)) ⊆
      convexHull ℝ (stripVertices Z P S '' (↑(stripTriangle Z c t (i, nodeOfInt N k)) ∩
        ↑(stripTriangle Z c' t' (i, nodeOfInt N l)))) := by
  rintro x ⟨hx, hx'⟩
  rcases hkl.eq_or_lt with rfl | hlt
  · exact H.meet_same hne hx hx'
  set K := k + 1
  have hlin : IsLinearMap ℝ fun y : E => ⟪v i K, y⟫ :=
    ⟨fun y z => inner_add_right _ _ _, fun a y => inner_smul_right _ _ _⟩
  have hle : ∀ u ∈ stripTriangle Z c t (i, nodeOfInt N k),
      ⟪v i K, stripVertices Z P S u⟫ ≤ ⟪v i K, P i K⟫ := fun u hu => by
    obtain ⟨n, hn, hu'⟩ := mem_stripTriangle H.even hu
    have := H.side (K := K) (n := n) (by rw [abs_le]; push_cast; omega)
      (hu'.imp_right fun h => ⟨c, h⟩)
    rw [← sub_nonpos, ← inner_sub_right]
    rcases (show n < K ∨ n = K by omega) with h | h
    · exact (this.2.1 h).le
    · exact (this.2.2 h).le
  have hgx : ⟪v i K, x⟫ ≤ ⟪v i K, P i K⟫ :=
    convexHull_min (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu) (convex_halfSpace_le hlin _) hx
  rcases (show k + 1 = l ∨ k + 1 < l by omega) with rfl | hfar
  · have hge : ⟪v i K, P i K⟫ ≤ ⟪v i K, x⟫ := by
      refine convexHull_min ?_ (convex_halfSpace_ge hlin _) hx'
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn, hu'⟩ := mem_stripTriangle H.even (Finset.mem_coe.1 hu)
      have := H.side (K := K) (n := n) (by rw [abs_le]; push_cast; omega)
        (hu'.imp_right fun h => ⟨c', h⟩)
      show ⟪v i K, P i K⟫ ≤ _
      rw [← sub_nonneg, ← inner_sub_right]
      rcases (show K < n ∨ n = K by omega) with h | h
      · exact (this.1 h).le
      · exact (this.2.2 h).ge
    have h0 : ⟪v i K, x - P i K⟫ = 0 := by rw [inner_sub_right]; linarith
    obtain ⟨a, ha, hxa, hN1, hT1⟩ :=
      H.exists_of_mem_side (K := K) (.inr rfl) hx (by rw [if_pos rfl, h0])
    obtain ⟨a', ha', hxa', hN2, hT2⟩ :=
      H.exists_of_mem_side (K := K) (.inl rfl) hx' (by rw [if_neg (by omega), h0])
    have hnorm : ‖S c i K‖ = ‖S c' i K‖ := by cases c <;> cases c' <;> simp [H.norm_eq]
    obtain ⟨rfl, htip⟩ := StripEdge.eq_of_smul_eq_smul (H.spoke_ne_zero c i K) hnorm ha.1 ha'.1
      (add_left_cancel (hxa.symm.trans hxa'))
    have hxc : x = (1 - a) • stripVertices Z P S (.inl (i, nodeOfInt N K)) +
        a • stripVertices Z P S (stripTip Z c (i, nodeOfInt N K)) := by
      rw [hxa, H.stripVertices_node, H.stripVertices_tip]
      module
    rw [hxc]
    exact combo_mem_convexHull_image ha (fun h => ⟨hN1 h, hN2 h⟩)
      fun h => ⟨hT1 h, H.stripTip_eq (htip.resolve_left h) ▸ hT2 h⟩
  · refine absurd hgx (not_le.2 (convexHull_min ?_ (convex_halfSpace_gt hlin _) hx'))
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨n, hn, hu'⟩ := mem_stripTriangle H.even (Finset.mem_coe.1 hu)
    have := H.side (K := K) (n := n) (by rw [abs_le]; push_cast; omega)
      (hu'.imp_right fun h => ⟨c', h⟩)
    show _ < ⟪v i K, _⟫
    rw [← sub_pos, ← inner_sub_right]
    exact this.1 (by omega)

/-- The two strips form a straight complex. -/
theorem isStraightComplex [Fintype ι] :
    IsStraightComplex (stripTriangles Z) (stripVertices Z P S) := by
  refine ⟨H.injective, fun σ hσ => ?_, fun σ hσ τ hτ hne x hx => ?_⟩
  · obtain ⟨⟨c, t, i, y⟩, -, rfl⟩ := Finset.mem_image.1 hσ
    rw [← nodeOfInt_natCast y]
    simp only [stripTriangle]
    cases t <;>
      exact affineIndependent_image_triple fun r s u h1 h2 => by
        simp only [(stripEnd_nodeOfInt H.even i _).1, (stripEnd_nodeOfInt H.even i _).2,
          H.stripVertices_node, H.stripVertices_tip] at h2
        first
          | exact H.independent_edge c false h1 h2
          | exact H.independent_edge c true h1 h2
  obtain ⟨⟨c, t, i, y⟩, -, rfl⟩ := Finset.mem_image.1 hσ
  obtain ⟨⟨c', t', j, z⟩, -, rfl⟩ := Finset.mem_image.1 hτ
  rw [← nodeOfInt_natCast y, ← nodeOfInt_natCast z] at hne hx ⊢
  simp only at hne hx ⊢
  have hball : ∀ (b b' : Bool) (m : ι) (n : ℤ), convexHull ℝ (stripVertices Z P S ''
      stripTriangle Z b b' (m, nodeOfInt N n)) ⊆ Metric.ball (P m n) (δ / 2) := fun b b' m n =>
    convexHull_min (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n', hn', hu'⟩ := mem_stripTriangle H.even (Finset.mem_coe.1 hu)
      rw [Metric.mem_ball, dist_eq_norm]
      obtain ⟨hs1, hs2⟩ := H.short b m n
      have := norm_nonneg (P m (n + 1) - P m n)
      have := norm_nonneg (S b m n)
      have := norm_nonneg (S b m (n + 1))
      rcases hn' with rfl | rfl <;> rcases hu' with rfl | rfl <;>
        simp only [H.stripVertices_node, H.stripVertices_tip]
      · simp only [sub_self, norm_zero]; linarith
      · rw [add_sub_cancel_left]; linarith
      · linarith
      · rw [add_sub_right_comm]; exact (norm_add_le _ _).trans_lt hs2) (convex_ball _ _)
  obtain ⟨rfl, l, hl, hkl⟩ := H.exists_close (i := i) (j := j) (k := (y : ℕ)) (l := (z : ℕ))
    (by
      have h1 := hball _ _ _ _ hx.1
      have h2 := hball _ _ _ _ hx.2
      rw [Metric.mem_ball, dist_eq_norm] at h1 h2
      have := norm_sub_le_norm_sub_add_norm_sub (P i (y : ℕ)) x (P j (z : ℕ))
      rw [norm_sub_rev (P i (y : ℕ)) x] at this
      linarith)
  rw [← hl] at hne hx ⊢
  rw [abs_le] at hkl
  rcases le_total ((y : ℕ) : ℤ) l with h | h
  · exact H.meet_of_le h (by omega) hne hx
  · rw [Set.inter_comm]
    exact H.meet_of_le h (by omega) hne.symm hx.symm

end IsStripLayout

end Layout

end Canon
