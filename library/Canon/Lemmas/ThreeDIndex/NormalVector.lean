/-
Vectors of normal disc numbers and obstructions to index structures.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.ThreeDIndex.Growth
import Canon.Lemmas.TuraevViro.EdgeClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Normal disc numbers and obstructions to index structures

A vector of normal disc numbers gives a tetrahedron `t` the numbers `tri t a` of triangles at
its vertices `a` and `quad t j` of quadrilaterals avoiding the two edges with parameter `j`.
Matched vectors have a well defined weight on each edge of the triangulation.  Minus these weights
are edge weights whose three values in each tetrahedron differ by twice the quadrilateral numbers,
so an admissible vector with some quadrilateral and nonnegative Euler characteristic is the same
as an obstruction in the sense of `ThreeDIndex.HasObstruction`.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The parameter of the edge joining two vertices. -/
def pairIndex (a b : Fin 4) : Fin 3 :=
  if ({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3} then 0
  else if ({a, b} : Finset (Fin 4)) = {0, 2} ∨ ({a, b} : Finset (Fin 4)) = {1, 3} then 1 else 2

/-- The parameter of an edge in terms of its two ends. -/
theorem parameterIndex_eq_pairIndex {s : TetEdge} {a b : Fin 4} (h : s.1 = {a, b}) :
    s.parameterIndex = pairIndex a b := by
  rw [TetEdge.parameterIndex, h]
  rfl

/-- The three edges at a vertex have the three parameters. -/
theorem pairIndex_star : ∀ b u v : Fin 4, u ≠ v → u ≠ b → v ≠ b →
    pairIndex u b ≠ pairIndex v b ∧ pairIndex u b ≠ pairIndex u v ∧
      pairIndex v b ≠ pairIndex u v := by
  decide

/-- A sum over three distinct indices is the whole sum. -/
theorem sum_fin_three_of_ne {R : Type*} [AddCommMonoid R] (g : Fin 3 → R) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : g i + g j + g k = ∑ l, g l := by
  rw [show (Finset.univ : Finset (Fin 3)) = {i, j, k} from
    (Finset.eq_univ_of_card _ (Finset.card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩)).symm]
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, add_assoc]

/-- The discs of a tetrahedron meeting one of its edges: the triangles at its ends and the
quadrilaterals of the two other types. -/
def discsAtEdge (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (t : T.Tet) (s : TetEdge) :
    ℤ :=
  ∑ a ∈ s.1, tri t a + ((∑ j, quad t j) - quad t s.parameterIndex)

/-- The arcs cutting off the corner `u` of the side opposite to `b` are those of the triangles
at `u` and of the quadrilaterals separating `u` and `b` from the two other vertices. -/
def arcsAtCorner (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (t : T.Tet) (b u : Fin 4) :
    ℤ :=
  tri t u + quad t (pairIndex u b)

/-- On every face the arcs at each corner agree from the two sides. -/
def IsMatched (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) : Prop :=
  ∀ f u, u ≠ (T.side (f, false)).2 →
    arcsAtCorner tri quad (T.side (f, false)).1 (T.side (f, false)).2 u =
      arcsAtCorner tri quad (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f u)

/-- The discs at an edge of a side are the arcs at its two ends. -/
theorem discsAtEdge_eq_arcs (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (t : T.Tet)
    {s : TetEdge} {b u v : Fin 4} (hs : s.1 = {u, v}) (huv : u ≠ v) (hu : u ≠ b) (hv : v ≠ b) :
    discsAtEdge tri quad t s = arcsAtCorner tri quad t b u + arcsAtCorner tri quad t b v := by
  obtain ⟨h1, h2, h3⟩ := pairIndex_star b u v huv hu hv
  simp only [discsAtEdge, arcsAtCorner, parameterIndex_eq_pairIndex hs, hs, sum_pair huv,
    ← sum_fin_three_of_ne (quad t) h1 h2 h3]
  ring

/-- A matched vector has a weight on each edge of the triangulation. -/
theorem IsMatched.exists_weight {tri : T.Tet → Fin 4 → ℤ} {quad : T.Tet → Fin 3 → ℤ}
    (h : IsMatched tri quad) :
    ∃ y : T.Edge → ℤ, ∀ t s, y (T.edge t s) = discsAtEdge tri quad t s := by
  refine ⟨Quot.lift (fun p => discsAtEdge tri quad p.1 p.2) ?_, fun t s => rfl⟩
  rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, rfl, hb, rfl, hs'⟩
  obtain ⟨u, v, huv, hs⟩ := card_eq_two.1 s.2
  simp only [hs, mem_insert, mem_singleton, not_or] at hb
  simp only [hs, image_insert, image_singleton] at hs'
  have hperm (a : Fin 4) (ha : a ≠ (T.side (f, false)).2) :
      T.perm f a ≠ (T.side (f, true)).2 := by
    rw [← T.perm_apex f]
    exact (T.perm f).injective.ne ha
  rw [discsAtEdge_eq_arcs tri quad _ hs huv (Ne.symm hb.1) (Ne.symm hb.2),
    discsAtEdge_eq_arcs tri quad _ hs' ((T.perm f).injective.ne huv) (hperm u (Ne.symm hb.1))
      (hperm v (Ne.symm hb.2)), h f u (Ne.symm hb.1), h f v (Ne.symm hb.2)]

/-- A combination of an edge row reads the weights of the two edges with that parameter. -/
theorem sum_mul_edgeCount_eq_sum_tetEdge (g : T.Edge → ℤ) (t : T.Tet) (j : Fin 3) :
    ∑ e, g e * (T.edgeCount e t j : ℤ) =
      ∑ s ∈ ({s | s.parameterIndex = j} : Finset TetEdge), g (T.edge t s) := by
  classical
  rw [← sum_fiberwise (s := ({s | s.parameterIndex = j} : Finset TetEdge)) (g := T.edge t)
    (f := fun s => g (T.edge t s))]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl (g := fun _ => g e) fun s hs => by rw [(mem_filter.1 hs).2], sum_const,
    nsmul_eq_mul, mul_comm, edgeCount, filter_filter]
  congr 2
  exact congrArg card (filter_congr fun s _ => and_comm)

/-- The two edges with parameter `j`. -/
theorem filter_parameterIndex (j : Fin 3) :
    ({s | s.parameterIndex = j} : Finset TetEdge) =
      ![{TetEdge.mk' 0 1 (by decide), TetEdge.mk' 2 3 (by decide)},
        {TetEdge.mk' 0 2 (by decide), TetEdge.mk' 1 3 (by decide)},
        {TetEdge.mk' 0 3 (by decide), TetEdge.mk' 1 2 (by decide)}] j := by
  revert j
  decide

/-- A sum over two distinct tetrahedron edges with parameter `j`. -/
theorem sum_parameterIndex {R : Type*} [AddCommMonoid R] (g : TetEdge → R) (j : Fin 3) :
    ∑ s ∈ ({s | s.parameterIndex = j} : Finset TetEdge), g s =
      g (![TetEdge.mk' 0 1 (by decide), TetEdge.mk' 0 2 (by decide),
          TetEdge.mk' 0 3 (by decide)] j) +
        g (![TetEdge.mk' 2 3 (by decide), TetEdge.mk' 1 3 (by decide),
          TetEdge.mk' 1 2 (by decide)] j) := by
  rw [filter_parameterIndex]
  fin_cases j <;> exact sum_pair (by decide)

/-- The combination of edge rows by minus the weights of a vector: twice the quadrilaterals of
the type plus a value common to the tetrahedron. -/
theorem edgeSum_neg_weight {tri : T.Tet → Fin 4 → ℤ} {quad : T.Tet → Fin 3 → ℤ}
    {y : T.Edge → ℤ} (hy : ∀ t s, y (T.edge t s) = discsAtEdge tri quad t s) (t : T.Tet)
    (j : Fin 3) :
    ThreeDIndex.edgeSum (fun e t j => (T.edgeCount e t j : ℤ)) (-y) t j =
      -((∑ a, tri t a) + 2 * ∑ i, quad t i) + 2 * quad t j := by
  rw [ThreeDIndex.edgeSum]
  simp only [Pi.neg_apply, sum_mul_edgeCount_eq_sum_tetEdge, sum_parameterIndex, hy, discsAtEdge]
  fin_cases j <;>
    simp [TetEdge.mk', TetEdge.parameterIndex, Fin.sum_univ_four] <;>
    (try simp +decide) <;> ring

/-- An admissible matched vector with a quadrilateral and nonnegative Euler characteristic gives
an obstruction. -/
theorem hasObstruction_of_vector {tri : T.Tet → Fin 4 → ℤ} {quad : T.Tet → Fin 3 → ℤ}
    {y : T.Edge → ℤ} (hy : ∀ t s, y (T.edge t s) = discsAtEdge tri quad t s)
    (hquad : ∀ t j, 0 ≤ quad t j) (hadm : ∀ t, ∃ Q, ∀ j ≠ Q, quad t j = 0)
    (hne : ∃ t j, 0 < quad t j)
    (hχ : ∑ t, ((∑ a, tri t a) + 2 * ∑ j, quad t j) ≤ 2 * ∑ e, y e) :
    ThreeDIndex.HasObstruction fun e (t : T.Tet) j => (T.edgeCount e t j : ℤ) := by
  choose Q hQ using hadm
  refine ⟨-y, Q, fun t => -((∑ a, tri t a) + 2 * ∑ i, quad t i), fun t j hj => ?_, fun t => ?_,
    ?_, ?_⟩
  · rw [edgeSum_neg_weight hy, hQ t j hj, mul_zero, add_zero]
  · rw [edgeSum_neg_weight hy]
    linarith [hquad t (Q t)]
  · obtain ⟨t, j, hj⟩ := hne
    have : j = Q t := by
      by_contra h
      exact hj.ne' (hQ t j h)
    exact ⟨t, by rw [edgeSum_neg_weight hy, ← this]; linarith⟩
  · simp only [Pi.neg_apply, sum_neg_distrib]
    linarith

/-- The triangles of the vector of edge weights `k`, common values `ω` and `n` vertex links: at
the vertex `a`, `ω` less the weights of the edges at `a`, plus `n`. -/
def weightTri (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (n : ℤ) (t : T.Tet) (a : Fin 4) : ℤ :=
  ω t - ∑ s ∈ ({s | a ∈ s.1} : Finset TetEdge), k (T.edge t s) + n

/-- The quadrilaterals of the vector of edge weights `k` and common values `ω`. -/
def weightQuad (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (t : T.Tet) (j : Fin 3) : ℤ :=
  ThreeDIndex.edgeSum (fun e t j => (T.edgeCount e t j : ℤ)) k t j - ω t

/-- The edges at a vertex of a tetrahedron. -/
theorem filter_mem_tetEdge (a : Fin 4) : ({s | a ∈ s.1} : Finset TetEdge) =
    ![{TetEdge.mk' 0 1 (by decide), TetEdge.mk' 0 2 (by decide), TetEdge.mk' 0 3 (by decide)},
      {TetEdge.mk' 0 1 (by decide), TetEdge.mk' 1 3 (by decide), TetEdge.mk' 1 2 (by decide)},
      {TetEdge.mk' 2 3 (by decide), TetEdge.mk' 0 2 (by decide), TetEdge.mk' 1 2 (by decide)},
      {TetEdge.mk' 2 3 (by decide), TetEdge.mk' 1 3 (by decide),
        TetEdge.mk' 0 3 (by decide)}] a := by
  revert a
  decide

/-- The weight of the vector of edge weights `k` on an edge is `2 n - 2 k`. -/
theorem discsAtEdge_weightVector (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (n : ℤ) (t : T.Tet)
    (s : TetEdge) :
    discsAtEdge (weightTri k ω n) (weightQuad k ω) t s = 2 * n - 2 * k (T.edge t s) := by
  have hval := fun j => (sum_mul_edgeCount_eq_sum_tetEdge k t j).trans
    (sum_parameterIndex (fun s => k (T.edge t s)) j)
  have hs : s ∈ (univ : Finset TetEdge) := mem_univ s
  rw [univ_tetEdge] at hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [discsAtEdge, weightTri, weightQuad, filter_mem_tetEdge, ThreeDIndex.edgeSum,
      hval, Fin.sum_univ_three, TetEdge.mk',
      TetEdge.parameterIndex] <;> ring

/-- The sum of the disc numbers of the vector of edge weights `k` in a tetrahedron. -/
theorem sum_weightVector (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (n : ℤ) (t : T.Tet) :
    (∑ a, weightTri k ω n t a) + 2 * ∑ j, weightQuad k ω t j = 4 * n - 2 * ω t := by
  have hval := fun j => (sum_mul_edgeCount_eq_sum_tetEdge k t j).trans
    (sum_parameterIndex (fun s => k (T.edge t s)) j)
  simp +decide [weightTri, weightQuad, filter_mem_tetEdge, ThreeDIndex.edgeSum, hval,
    Fin.sum_univ_three, Fin.sum_univ_four, TetEdge.mk']
  ring

/-- The vector of edge weights is matched. -/
theorem isMatched_weightVector (k : T.Edge → ℤ) (ω : T.Tet → ℤ) (n : ℤ) :
    IsMatched (weightTri k ω n) (weightQuad k ω) := by
  intro f u hu
  set tri := weightTri k ω n
  set quad := weightQuad k ω
  have key (t : T.Tet) (b u v w : Fin 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hub : u ≠ b) (hvb : v ≠ b) (hwb : w ≠ b) :
      2 * arcsAtCorner tri quad t b u = discsAtEdge tri quad t ⟨{u, v}, card_pair huv⟩ +
        discsAtEdge tri quad t ⟨{u, w}, card_pair huw⟩ -
        discsAtEdge tri quad t ⟨{v, w}, card_pair hvw⟩ := by
    rw [discsAtEdge_eq_arcs tri quad t rfl huv hub hvb,
      discsAtEdge_eq_arcs tri quad t rfl huw hub hwb,
      discsAtEdge_eq_arcs tri quad t rfl hvw hvb hwb]
    ring
  obtain ⟨v, w, huv, huw, hvw, hvb, hwb⟩ : ∃ v w : Fin 4, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      v ≠ (T.side (f, false)).2 ∧ w ≠ (T.side (f, false)).2 := by
    revert hu
    generalize (T.side (f, false)).2 = b
    revert u b
    decide
  have hp (a : Fin 4) (ha : a ≠ (T.side (f, false)).2) :
      T.perm f a ≠ (T.side (f, true)).2 := by
    rw [← T.perm_apex f]
    exact (T.perm f).injective.ne ha
  have hglue (a c : Fin 4) (hac : a ≠ c) (ha : a ≠ (T.side (f, false)).2)
      (hc : c ≠ (T.side (f, false)).2) :
      discsAtEdge tri quad (T.side (f, false)).1 ⟨{a, c}, card_pair hac⟩ =
        discsAtEdge tri quad (T.side (f, true)).1
          ⟨{T.perm f a, T.perm f c}, card_pair ((T.perm f).injective.ne hac)⟩ := by
    rw [discsAtEdge_weightVector, discsAtEdge_weightVector]
    have : T.edge (T.side (f, false)).1 ⟨{a, c}, card_pair hac⟩ =
        T.edge (T.side (f, true)).1
          ⟨{T.perm f a, T.perm f c}, card_pair ((T.perm f).injective.ne hac)⟩ :=
      Quot.sound ⟨f, rfl, by simp [Ne.symm ha, Ne.symm hc], rfl,
        by simp [image_insert, image_singleton]⟩
    rw [this]
  have inj := (T.perm f).injective
  have := key (T.side (f, false)).1 _ u v w huv huw hvw hu hvb hwb
  rw [hglue u v huv hu hvb, hglue u w huw hu hwb, hglue v w hvw hvb hwb,
    ← key _ (T.side (f, true)).2 _ _ _ (inj.ne huv) (inj.ne huw) (inj.ne hvw) (hp u hu) (hp v hvb) (hp w hwb)]
    at this
  linarith

/-- Weights that make the three values equal in each tetrahedron give triangles that are constant
on the classes of vertices. -/
theorem weightTri_eq_of_vertexStep {k : T.Edge → ℤ} {ω : T.Tet → ℤ}
    (h : ∀ t j, ThreeDIndex.edgeSum (fun e t j => (T.edgeCount e t j : ℤ)) k t j = ω t)
    {x y : T.Tet × Fin 4} (hxy : T.VertexStep x y) :
    weightTri k ω 0 x.1 x.2 = weightTri k ω 0 y.1 y.2 := by
  obtain ⟨f, hx, hu, rfl⟩ := hxy
  have := isMatched_weightVector k ω 0 f x.2 hu
  simpa [arcsAtCorner, weightQuad, h, ← hx] using this

/-- An obstruction gives an admissible matched vector of nonnegative numbers, with a
quadrilateral and nonnegative Euler characteristic. -/
theorem exists_vector_of_hasObstruction (hN : Fintype.card T.Edge = Fintype.card T.Tet)
    (h : ThreeDIndex.HasObstruction fun e (t : T.Tet) j => (T.edgeCount e t j : ℤ)) :
    ∃ (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (y : T.Edge → ℤ),
      IsMatched tri quad ∧ (∀ t s, y (T.edge t s) = discsAtEdge tri quad t s) ∧
      (∀ t a, 0 ≤ tri t a) ∧ (∀ t j, 0 ≤ quad t j) ∧ (∀ t, ∃ Q, ∀ j ≠ Q, quad t j = 0) ∧
      (∃ t j, 0 < quad t j) ∧
      ∑ t, ((∑ a, tri t a) + 2 * ∑ j, quad t j) ≤ 2 * ∑ e, y e := by
  obtain ⟨k, Q, ω, hω, hQ, ⟨t₀, ht₀⟩, hk⟩ := h
  let n : ℤ := ∑ t, ∑ a, |weightTri k ω 0 t a|
  refine ⟨weightTri k ω n, weightQuad k ω, fun e => 2 * n - 2 * k e, isMatched_weightVector k ω n,
    fun t s => (discsAtEdge_weightVector k ω n t s).symm, fun t a => ?_, fun t j => ?_,
    fun t => ⟨Q t, fun j hj => sub_eq_zero.2 (hω t j hj)⟩, ⟨t₀, Q t₀, sub_pos.2 ht₀⟩, ?_⟩
  · have := (single_le_sum (f := fun a => |weightTri k ω 0 t a|) (fun _ _ => abs_nonneg _)
      (mem_univ a)).trans (single_le_sum (f := fun t => ∑ a, |weightTri k ω 0 t a|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ t))
    have := neg_abs_le (weightTri k ω 0 t a)
    have : weightTri k ω n t a = weightTri k ω 0 t a + n := by simp [weightTri]
    linarith
  · rcases eq_or_ne j (Q t) with rfl | hj
    · exact sub_nonneg.2 (hQ t)
    · exact (sub_eq_zero.2 (hω t j hj)).ge
  · simp only [sum_weightVector, sum_sub_distrib, ← mul_sum, sum_const, card_univ, hN,
      nsmul_eq_mul]
    linarith

end TuraevViro.GluedTetrahedra

end
