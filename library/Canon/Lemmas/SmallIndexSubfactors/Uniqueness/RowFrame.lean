import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Mathlib.Analysis.Real.Sqrt

/-!
# Frames of a row of a λ-lattice along a graded graph

Fix a row `i` of a λ-lattice and a finite simple graph with a depth function and a weight. A frame
of the row chooses, for every vertex `a` and every level `j` of its parity from its depth on, a
minimal projection of `A i (i + j)`, and for every edge a partial isometry from one level to the
next, so that the reflected edges are given by the Jones projections. Products of these partial
isometries along paths from the base are matrix units of the whole row, which is how two lattices
with the same graphs are compared.

## Main definitions

* `SmallIndexSubfactors.GradedShape`: a finite simple graph with depth, weight and base.
* `SmallIndexSubfactors.RowFrame L i G`: a frame of the row `i` along `G`.

## Main results

* `SmallIndexSubfactors.RowFrame.eq_smul_proj`: corners of the projections are scalars.
* `SmallIndexSubfactors.RowFrame.hop_succ_succ`: the partial isometries two levels up.
* `SmallIndexSubfactors.RowFrame.star_hop_mul_hop_ne`: the edges out of a vertex are orthogonal.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- A finite simple graph with a depth function, a weight and a base vertex. -/
structure GradedShape where
  /-- The vertices. -/
  V : Type
  /-- The vertices form a finite type. -/
  [fintype : Fintype V]
  /-- Equality of vertices is decidable. -/
  [decEq : DecidableEq V]
  /-- Adjacency. -/
  adj : V → V → Prop
  /-- Adjacency is decidable. -/
  [decAdj : DecidableRel adj]
  /-- The depth. -/
  depth : V → ℕ
  /-- The weight. -/
  weight : V → ℝ
  /-- The base. -/
  base : V
  adj_symm : ∀ {a b}, adj a b → adj b a
  depth_adj : ∀ {a b}, adj a b → depth b = depth a + 1 ∨ depth a = depth b + 1
  depth_base : depth base = 0
  weight_pos : ∀ a, 0 < weight a

namespace GradedShape

variable (G : GradedShape)

/-- The vertices form a finite type. -/
instance : Fintype G.V := G.fintype

/-- Equality of vertices is decidable. -/
instance : DecidableEq G.V := G.decEq

/-- Adjacency is decidable. -/
instance : DecidableRel G.adj := G.decAdj

/-- The vertex occurs at the level: the level is at least its depth and has the same parity. -/
def At (a : G.V) (j : ℕ) : Prop := G.depth a ≤ j ∧ (j - G.depth a) % 2 = 0

/-- Occurring at a level is decidable. -/
instance (a : G.V) (j : ℕ) : Decidable (G.At a j) := by unfold At; infer_instance

variable {G}

/-- A vertex occurs at its depth. -/
theorem at_depth (a : G.V) : G.At a (G.depth a) := ⟨le_rfl, by simp⟩

/-- The base occurs at the level zero. -/
theorem at_base : G.At G.base 0 := ⟨G.depth_base.le, by simp⟩

/-- A vertex that occurs at a level occurs two levels up. -/
theorem At.add_two {a : G.V} {j : ℕ} (h : G.At a j) : G.At a (j + 2) := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨by omega, by omega⟩

/-- A neighbour occurs at the next level. -/
theorem At.succ {a b : G.V} {j : ℕ} (h : G.At a j) (hab : G.adj a b) : G.At b (j + 1) := by
  obtain ⟨h₁, h₂⟩ := h
  rcases G.depth_adj hab with h | h <;> exact ⟨by omega, by omega⟩

/-- Above its depth a vertex occurs two levels down. -/
theorem At.of_add_two {a : G.V} {j : ℕ} (h : G.At a (j + 2)) (hne : G.depth a ≠ j + 2) :
    G.At a j := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨by omega, by omega⟩

/-- A vertex that occurs below the level two has that level as its depth. -/
theorem At.depth_eq {a : G.V} {j : ℕ} (h : G.At a j) (hj : j < 2) : G.depth a = j := by
  obtain ⟨h₁, h₂⟩ := h
  omega

/-- A level at which a vertex occurs is its depth plus an even number. -/
theorem At.exists_eq {a : G.V} {j : ℕ} (h : G.At a j) : ∃ s, j = G.depth a + 2 * s :=
  ⟨(j - G.depth a) / 2, by obtain ⟨h₁, h₂⟩ := h; omega⟩

variable (G) in
/-- The ratio `√(d μ a / μ b)` that normalises the reflection of the edge from `a` to `b`. -/
def foldRatio (d : ℝ) (a b : G.V) : ℂ :=
  ((√(d * G.weight a / G.weight b) : ℝ) : ℂ)

/-- The normalisation is not zero. -/
theorem foldRatio_ne_zero {d : ℝ} (hd : 0 < d) (a b : G.V) : G.foldRatio d a b ≠ 0 :=
  Complex.ofReal_ne_zero.2
    (Real.sqrt_ne_zero'.2 (div_pos (mul_pos hd (G.weight_pos a)) (G.weight_pos b)))

/-- The two normalisations of an edge multiply to the modulus. -/
theorem foldRatio_mul_swap {d : ℝ} (hd : 0 < d) (a b : G.V) :
    G.foldRatio d a b * G.foldRatio d b a = d := by
  have ha := G.weight_pos a
  have hb := G.weight_pos b
  rw [foldRatio, foldRatio, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  rw [show d * G.weight a / G.weight b * (d * G.weight b / G.weight a) = d * d by field_simp,
    Real.sqrt_mul_self hd.le]

/-- The normalisations are real. -/
theorem star_foldRatio (d : ℝ) (a b : G.V) : star (G.foldRatio d a b) = G.foldRatio d a b :=
  Complex.conj_ofReal _

end GradedShape

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A frame of the row `i` of `L` along the graph `G`: minimal projections of the levels, one for
each vertex that occurs there, and partial isometries along the edges. -/
structure RowFrame (L : LambdaLattice 𝔄) (i : ℕ) (G : GradedShape) where
  /-- The projection of a vertex at a level. -/
  proj : G.V → ℕ → 𝔄
  /-- The partial isometry of an edge out of a level. -/
  hop : G.V → G.V → ℕ → 𝔄
  proj_base : proj G.base 0 = 1
  proj_mem : ∀ a j, G.At a j → proj a j ∈ L.alg i (i + j)
  isStarProjection_proj : ∀ a j, G.At a j → IsStarProjection (proj a j)
  proj_succ_succ : ∀ a j, G.At a j → proj a (j + 2) = proj a j * L.e (i + j + 1)
  sandwich : ∀ a j, G.At a j → ∀ x ∈ L.alg i (i + j), ∃ c : ℂ,
    proj a j * x * proj a j = c • proj a j
  ortho : ∀ a b j, a ≠ b → G.At a j → G.At b j → ∀ x ∈ L.alg i (i + j),
    proj a j * x * proj b j = 0
  tr_proj : ∀ a j, G.At a j → L.tr (proj a j) = ((G.weight a / L.modulus ^ j : ℝ) : ℂ)
  hop_mem : ∀ a b j, G.adj a b → G.At a j → hop a b j ∈ L.alg i (i + (j + 1))
  star_hop_mul_hop : ∀ a b j, G.adj a b → G.At a j →
    star (hop a b j) * hop a b j = proj b (j + 1)
  proj_mul_hop : ∀ a b j, G.adj a b → G.At a j → proj a j * hop a b j = hop a b j
  sum_hop : ∀ a j, G.At a j →
    ∑ b, (if G.adj a b then hop a b j * star (hop a b j) else 0) = proj a j
  hop_down : ∀ a b j, G.adj a b → G.At a j →
    hop b a (j + 1) = G.foldRatio L.modulus a b • (star (hop a b j) * L.e (i + j + 1))

variable {L : LambdaLattice 𝔄} {i : ℕ} {G : GradedShape}

/-- A level of a row lies in every later one. -/
theorem mem_row_of_le {j k : ℕ} (h : j ≤ k) {x : 𝔄} (hx : x ∈ L.alg i (i + j)) :
    x ∈ L.alg i (i + k) :=
  L.alg_mono _ _ _ _ le_rfl (by omega) hx

/-- The Jones projection that reflects a level of a row. -/
theorem e_mem_row (j : ℕ) : L.e (i + j + 1) ∈ L.alg i (i + (j + 2)) :=
  L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (i + j + 1) (by omega))

/-- A level of a row commutes with the Jones projection that reflects it. -/
theorem e_mul_comm_row (j : ℕ) {x : 𝔄} (hx : x ∈ L.alg i (i + j)) :
    L.e (i + j + 1) * x = x * L.e (i + j + 1) :=
  L.e_mul_comm_of_mem le_rfl hx

/-- Compressing by the reflecting Jones projection lands in the level two below. -/
theorem exists_mem_row_e_mul_mul_e (j : ℕ) {x : 𝔄} (hx : x ∈ L.alg i (i + (j + 2))) :
    ∃ y ∈ L.alg i (i + j), L.e (i + j + 1) * x * L.e (i + j + 1) = y * L.e (i + j + 1) := by
  obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_eq (i := i) (j := i + j + 1) (by omega) hx
  refine ⟨L.cond i (i + j) a, L.cond_mem _ _ a, ?_⟩
  rw [mul_assoc, ← hax, ← mul_assoc]
  exact L.e_mul_mul_e i (i + j + 1) (by omega) a ha

/-- The Markov property in a row. -/
theorem tr_mul_e_row (j : ℕ) {x : 𝔄} (hx : x ∈ L.alg i (i + j)) :
    L.tr (x * L.e (i + j + 1)) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr x :=
  L.tr_mul_e (by omega) (L.alg_mono _ _ _ _ (Nat.zero_le i) (by omega) hx)

/-- The compression of an element of the next level is its expectation. -/
theorem e_mul_mul_e_row (j : ℕ) {x : 𝔄} (hx : x ∈ L.alg i (i + (j + 1))) :
    L.e (i + j + 1) * x * L.e (i + j + 1) = L.cond i (i + j) x * L.e (i + j + 1) :=
  L.e_mul_mul_e i (i + j + 1) (by omega) x hx

namespace RowFrame

variable (F : RowFrame L i G)

/-- A projection of the frame is self-adjoint. -/
theorem star_proj {a : G.V} {j : ℕ} (ha : G.At a j) : star (F.proj a j) = F.proj a j :=
  (F.isStarProjection_proj a j ha).isSelfAdjoint.star_eq

/-- A projection of the frame is idempotent. -/
theorem proj_mul_proj {a : G.V} {j : ℕ} (ha : G.At a j) :
    F.proj a j * F.proj a j = F.proj a j :=
  (F.isStarProjection_proj a j ha).isIdempotentElem.eq

/-- The trace of a projection of the frame is not zero. -/
theorem tr_proj_ne_zero {a : G.V} {j : ℕ} (ha : G.At a j) : L.tr (F.proj a j) ≠ 0 := by
  rw [F.tr_proj a j ha]
  exact Complex.ofReal_ne_zero.2 (div_pos (G.weight_pos a) (pow_pos L.modulus_pos j)).ne'

/-- An element of the corner of a projection is a multiple of it, read off by the trace. -/
theorem eq_smul_proj {a : G.V} {j : ℕ} (ha : G.At a j) {x : 𝔄} (hx : x ∈ L.alg i (i + j))
    (hl : F.proj a j * x = x) (hr : x * F.proj a j = x) :
    x = (L.tr x / L.tr (F.proj a j)) • F.proj a j := by
  obtain ⟨c, hc⟩ := F.sandwich a j ha x hx
  rw [hl, hr] at hc
  have hc' : L.tr x = c * L.tr (F.proj a j) := by rw [hc, map_smul, smul_eq_mul]
  rw [hc', mul_div_assoc, div_self (F.tr_proj_ne_zero ha), mul_one, ← hc]

/-- The corner between two different vertices vanishes. -/
theorem eq_zero_of_ne {a b : G.V} {j : ℕ} (hab : a ≠ b) (ha : G.At a j) (hb : G.At b j) {x : 𝔄}
    (hx : x ∈ L.alg i (i + j)) (hl : F.proj a j * x = x) (hr : x * F.proj b j = x) : x = 0 := by
  have h := F.ortho a b j hab ha hb x hx
  rwa [hl, hr] at h

/-- A partial isometry absorbs the projection at its end. -/
theorem hop_mul_proj {a b : G.V} {j : ℕ} (hab : G.adj a b) (ha : G.At a j) :
    F.hop a b j * F.proj b (j + 1) = F.hop a b j :=
  L.mul_eq_self_of_star_mul_self (F.isStarProjection_proj b (j + 1) (ha.succ hab))
    (F.star_hop_mul_hop a b j hab ha)

/-- The adjoint absorbs the projection at the end. -/
theorem proj_mul_star_hop {a b : G.V} {j : ℕ} (hab : G.adj a b) (ha : G.At a j) :
    F.proj b (j + 1) * star (F.hop a b j) = star (F.hop a b j) := by
  conv_rhs => rw [← F.hop_mul_proj hab ha, star_mul, F.star_proj (ha.succ hab)]

/-- The edges out of one vertex are orthogonal. -/
theorem star_hop_mul_hop_ne {a b b' : G.V} {j : ℕ} (hb : G.adj a b) (hb' : G.adj a b')
    (hne : b ≠ b') (ha : G.At a j) : star (F.hop a b j) * F.hop a b' j = 0 := by
  refine F.eq_zero_of_ne hne (ha.succ hb) (ha.succ hb')
    (mul_mem (star_mem (F.hop_mem a b j hb ha)) (F.hop_mem a b' j hb' ha)) ?_ ?_
  · rw [← mul_assoc, F.proj_mul_star_hop hb ha]
  · rw [mul_assoc, F.hop_mul_proj hb' ha]

/-- Two levels up a partial isometry is carried along by the Jones projections. -/
theorem hop_succ_succ {a b : G.V} {j : ℕ} (hab : G.adj a b) (ha : G.At a j) :
    F.hop a b (j + 2) =
      (L.modulus : ℂ) • (L.e (i + j + 1) * F.hop a b j * L.e (i + j + 2)) := by
  have h1 := F.hop_down a b j hab ha
  have h2 := F.hop_down b a (j + 1) (G.adj_symm hab) (ha.succ hab)
  rw [show j + 1 + 1 = j + 2 from rfl] at h2
  rw [h2, h1, star_smul, GradedShape.star_foldRatio, star_mul, star_star,
    (L.e_isStarProjection (i + j + 1) (by omega)).isSelfAdjoint.star_eq, smul_mul_assoc, smul_smul,
    mul_comm (G.foldRatio _ b a), GradedShape.foldRatio_mul_swap L.modulus_pos,
    show i + (j + 1) + 1 = i + j + 2 by omega]

end RowFrame

end SmallIndexSubfactors

end
