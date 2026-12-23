import Canon.LevinWen.ZModTwo
import Canon.CombinatorialMap.Basic.Sanity
import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.FusionTheory.LevinWen.Witnesses.Bridge
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.ToricCode.Operators

/-!
# Tests for the Levin–Wen model of `ℤ/2`-graded vector spaces and the toric code

The tests check the ingredients of the model against the category: the F-symbols satisfy the
pentagon equation and have tetrahedral symmetry, the total dimension is `2`, and at a vertex with
three edges the fusion rule says that the three labels add up to zero. They compute the operators
on all vectors: `Q_v` keeps the labellings that satisfy the fusion rule at `v`, and `B_p` takes the
mean of a labelling and its translate by the boundary of `p` when the rule holds around `p`. From
these values the algebra follows: the operators `B_p^s` multiply as the labels add, all `Q_v` and
`B_p` are commuting projections, and on the states fixed by every `Q_v` the operators are those of
the toric code.

The toric code Hamiltonian has the products of `σˣ` at the vertices, with the coupling `J_e`,
and the products of `σᶻ` around the faces, with the coupling `J_m`, so the Levin–Wen model of a
map is compared with the toric code Hamiltonian of the dual map with both couplings `1`. The
matrix entries of the toric code Hamiltonian of the theta graph on the sphere tell the two
couplings apart: the diagonal entry at the zero labelling is `-3 J_m` and the entry from it to the
labelling with three ones is `-2 J_e`. On the theta graph on the sphere the sum of the basis
vectors of the four cycles is an eigenvector of both Hamiltonians with eigenvalue `-5`, one unit
for each vertex and face, and on the theta graph on the torus, where the face lies on both sides
of every edge, each cycle is one. On the tetrahedron a labelling that breaks the fusion rule at
two of the four vertices has energy `-2`. On the square lattice on the torus the toric code
Hamiltonian is the toric code of that lattice, with the same two couplings.

The ground states of both Hamiltonians are the states fixed by every term, and the space of
ground states of the Levin–Wen Hamiltonian has dimension `4 ^ g` on a surface of genus `g`: `1`
on the theta graph on the sphere and `4` on the theta graph on the torus. For positive couplings
the toric code Hamiltonian has ground energy `-(J_e |V| + J_m |F|)` and the same ground states as
the Hamiltonian of the projectors `(1 + A_v) / 2` and `(1 + B_p) / 2`, of which it is a positive
multiple plus a constant when the couplings are equal. A pair of charges at the ends of an edge
path raises the energy by `4 J_e`, a pair of vortices at the ends of a path of the dual map by
`4 J_m`. Every term squares to the identity and commutes with the Hamiltonian; the vertex terms
have the eigenvalue `-1` exactly at the two charges and the face terms exactly at the two
vortices, which is the sign `-1` of a charge carried around a vortex.

The Levin–Wen model of a general fusion theory of `Canon.FusionTheory.LevinWen` lives on a
trivalent map with a branching. Taken for the theory of the group of order two it is the model of
this file: its configurations are the labellings of the edges, and its vertex projectors, its
operators `B_p^s`, its plaquette operators and its Hamiltonian have the matrix entries of those
defined here.
-/

namespace LevinWen

open ZModTwo

namespace ZModTwoTest

open Quantum CombinatorialMapB CombinatorialMapB.BasicTest

/-! ### The category: fusion rule, F-symbols, dimensions -/

/-- The F-symbol is `1` on the labels that satisfy the fusion rule around the four triangles of
the tetrahedron, as a natural number. -/
theorem fSymbol_eq_natCast (a b c d e f : ZMod 2) :
    fSymbol a b c d e f =
      ((if a + b + c = 0 ∧ a + e + f = 0 ∧ d + b + f = 0 ∧ d + e + c = 0 then 1 else 0 : ℕ) :
        ℂ) := by
  unfold fSymbol
  split_ifs <;> simp

/-- The F-symbol vanishes when the labels of a triangle do not fuse to the unit. -/
theorem fSymbol_eq_zero (a b c d e f : ZMod 2) (h : a + b + c ≠ 0) : fSymbol a b c d e f = 0 := by
  unfold fSymbol
  rw [if_neg fun h' => h h'.1]

/-- With three labels that fuse to the unit on one triangle, and the unit label opposite to one of
them, the F-symbol is `1`: the associator is trivial. -/
theorem fSymbol_unit : ∀ a b : ZMod 2, fSymbol a b (a + b) 0 (a + b) b = 1 := by
  intro a b
  rw [fSymbol_eq_natCast, if_pos (by revert a b; decide), Nat.cast_one]

/-- Tetrahedral symmetry of the F-symbol: it is unchanged by the symmetries of the tetrahedron
that carries its six labels. -/
theorem fSymbol_symm (a b c d e f : ZMod 2) :
    fSymbol a b c d e f = fSymbol b a c e d f ∧ fSymbol a b c d e f = fSymbol a c b d f e ∧
      fSymbol a b c d e f = fSymbol a e f d b c := by
  simp only [fSymbol_eq_natCast, Nat.cast_inj]
  revert a b c d e f
  decide

/-- The pentagon equation for the F-symbols, in the form of Levin and Wen with all quantum
dimensions `1`. -/
theorem fSymbol_pentagon (i j k l m p q r s : ZMod 2) :
    ∑ n, fSymbol m l q k p n * fSymbol j i p m n s * fSymbol j s n l k r =
      fSymbol j i p q k r * fSymbol r i q m l s := by
  simp only [fSymbol_eq_natCast]
  norm_cast
  revert i j k l m p q r s
  decide

/-- The total dimension: `D² = d_0² + d_1² = 2`. -/
theorem sum_qdim_sq : ∑ s : ZMod 2, qdim s * qdim s = 2 := by
  simp [qdim]

/-- At each vertex of the theta graph on the sphere the three edges meet, so the fusion rule asks
that the three labels add up to zero. -/
theorem vertexSum_theta : ∀ v x, vertexSum theta v x = x 0 + x 1 + x 2 := by
  decide

/-- A loop has both its ends at its vertex, so its label counts twice in the fusion rule, which
then always holds. -/
theorem vertexSum_loop : ∀ x, vertexSum loop 0 x = 0 := by
  decide

/-- At the end of a segment the fusion rule asks that the label of the edge is zero: a string
cannot end. -/
theorem vertexSum_segment : ∀ v x, vertexSum segment v x = x () := by
  decide

/-- At a vertex with three edges the label entering a corner is the label of the third edge. -/
theorem legLabel_theta :
    ∀ x d,
      legLabel theta x d = x (theta.edge (theta.rot (theta.rot d))) := by
  decide

/-! ### The vertex projector -/

section Operators

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq E]

/-- The value of `Q_v ψ` at a labelling `x`: the value of `ψ` when the labels of the ends of
edges at `v` add up to zero, which says that `x` meets the star of `v` evenly, and zero
otherwise. -/
theorem vertexProj_apply [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (vertexProj M v ψ).ofLp x = (if M.star v ⬝ᵥ x = 0 then 1 else 0) * ψ.ofLp x := by
  simp only [vertexProj, vertexSum, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
    M.star_dotProduct]
  rfl

/-- `Q_v` fixes the basis vector of a labelling that satisfies the fusion rule at `v` and kills
the basis vector of any other labelling. -/
theorem vertexProj_apply_single [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V)
    (x : E → ZMod 2) :
    vertexProj M v (EuclideanSpace.single x 1) =
      if M.star v ⬝ᵥ x = 0 then EuclideanSpace.single x 1 else 0 := by
  ext y
  rw [vertexProj_apply]
  by_cases hxy : y = x
  · subst hxy
    split_ifs <;> simp
  · split_ifs <;> simp [hxy]

/-- `Q_v` is a projection. -/
theorem vertexProj_mul_self [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) :
    vertexProj M v * vertexProj M v = vertexProj M v := by
  ext ψ x
  simp only [mul_apply_eq_comp, vertexProj_apply]
  split_ifs <;> simp

/-- The vertex projectors commute. -/
theorem vertexProj_commute [DecidableEq V] (M : CombinatorialMapB D V E F) (v w : V) :
    Commute (vertexProj M v) (vertexProj M w) := by
  ext ψ x
  simp only [mul_apply_eq_comp, vertexProj_apply]
  ring

/-- `Q_v = (1 + A_v) / 2`, where `A_v` is the product of `σᶻ` over the star of the vertex. -/
theorem vertexProj_eq [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) :
    vertexProj M v = (1 / 2 : ℂ) • (1 + pauliZString (M.star v)) := by
  ext ψ x
  simp only [vertexProj_apply, smul_apply, add_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.add_apply, pauliZString_apply, smul_eq_mul]
  split_ifs <;> ring

/-! ### The plaquette operator -/

/-- The product of F-symbols in a matrix entry of `B_p^s` is `1` when the fusion rule holds at
every vertex of the face, and `0` otherwise; it does not depend on `s`. -/
theorem prod_fSymbol [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (s : ZMod 2) (x : E → ZMod 2) :
    ∏ d ∈ Finset.univ.filter (fun d => M.face d = p),
        fSymbol (legLabel M x d) (x (M.edge d)) (x (M.edge (M.rot d)))
          s (x (M.edge (M.rot d)) + s) (x (M.edge d) + s) =
      if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0 := by
  have key : ∀ d, fSymbol (legLabel M x d) (x (M.edge d)) (x (M.edge (M.rot d)))
      s (x (M.edge (M.rot d)) + s) (x (M.edge d) + s) =
        if M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0 := by
    intro d
    have h : ∀ s t a b : ZMod 2, (t - a - b + a + b = 0 ∧ t - a - b + (b + s) + (a + s) = 0 ∧
        s + a + (a + s) = 0 ∧ s + (b + s) + b = 0) ↔ t = 0 := by
      decide
    rw [M.star_dotProduct, fSymbol, legLabel, vertexSum]
    exact if_congr (h _ _ _ _) rfl rfl
  simp only [key]
  rw [Finset.prod_ite_zero]
  simp

/-- The value of `B_p^s ψ` at a labelling `x`: the value of `ψ` at `x + s • ∂p` when the fusion
rule holds at every vertex of the face, and zero otherwise. -/
theorem loopOp_apply [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (s : ZMod 2) (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (loopOp M p s ψ).ofLp x =
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0) *
        ψ.ofLp (x + s • M.dual.star p) := by
  simp only [loopOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp only [prod_fSymbol]
  rw [Finset.sum_eq_single (x + s • M.dual.star p)]
  · have h1 : x = x + s • M.dual.star p + s • M.dual.star p := by
      rw [add_assoc, ZModModule.add_self, add_zero]
    have h2 : ∀ d, M.star (M.vert d) ⬝ᵥ (x + s • M.dual.star p) = M.star (M.vert d) ⬝ᵥ x := by
      intro d
      rw [dotProduct_add, dotProduct_smul, M.star_dotProduct_dual_star, smul_zero, add_zero]
    rw [if_pos h1]
    simp only [h2]
    rfl
  · intro y _ hy
    rw [if_neg, zero_mul]
    rintro rfl
    apply hy
    rw [add_assoc, ZModModule.add_self, add_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The operators `B_p^s` multiply as the labels add: two loops in a face fuse to one loop with
the sum of the labels. -/
theorem loopOp_mul_loopOp [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (s t : ZMod 2) : loopOp M p s * loopOp M p t = loopOp M p (s + t) := by
  ext ψ x
  have h2 : ∀ d, M.star (M.vert d) ⬝ᵥ (x + s • M.dual.star p) = M.star (M.vert d) ⬝ᵥ x := by
    intro d
    rw [dotProduct_add, dotProduct_smul, M.star_dotProduct_dual_star, smul_zero, add_zero]
  simp only [mul_apply_eq_comp, loopOp_apply, h2, add_smul, add_assoc]
  split_ifs <;> simp

/-- The value of `B_p ψ` at a labelling `x`: the mean of the values of `ψ` at `x` and at
`x + ∂p` when the fusion rule holds at every vertex of the face, and zero otherwise. -/
theorem plaquetteOp_apply [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (plaquetteOp M p ψ).ofLp x =
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0) *
        ((ψ.ofLp x + ψ.ofLp (x + M.dual.star p)) / 2) := by
  have h2 : ∀ f : ZMod 2 → ℂ, ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h3 : ∀ f : ZMod 2 → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2),
      ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [plaquetteOp, qdim, h2, h3, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply,
    loopOp_apply, smul_eq_mul, zero_smul, one_smul, add_zero, mul_one]
  ring

/-- `B_p` is the mean of the two operators `B_p^s`: both quantum dimensions are `1` and
`D² = 2`. -/
theorem plaquetteOp_eq_loopOp [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (p : F) : plaquetteOp M p = (1 / 2 : ℂ) • (loopOp M p 0 + loopOp M p 1) := by
  have h2 : ∀ f : ZMod 2 → ℂ, ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h3 : ∀ f : ZMod 2 → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2),
      ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [plaquetteOp, qdim, h2, h3, one_smul, mul_one]
  congr 1
  norm_num

/-- `B_p` absorbs a loop in its face: `B_p^s B_p = B_p` for both labels `s`, because two loops
fuse to one loop with the sum of the labels. -/
theorem loopOp_mul_plaquetteOp [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (p : F) (s : ZMod 2) : loopOp M p s * plaquetteOp M p = plaquetteOp M p := by
  rw [plaquetteOp_eq_loopOp, mul_smul_comm, mul_add, loopOp_mul_loopOp, loopOp_mul_loopOp]
  have hs : s = 0 ∨ s = 1 := by
    revert s
    decide
  rcases hs with rfl | rfl
  · rw [zero_add, zero_add]
  · rw [add_zero, show (1 : ZMod 2) + 1 = 0 from by decide, add_comm]

/-- `B_p` kills the basis vector of a labelling that breaks the fusion rule at a vertex of the
face. -/
theorem plaquetteOp_apply_single_of_ne [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (x : E → ZMod 2) (d : D) (hd : M.face d = p)
    (hx : M.star (M.vert d) ⬝ᵥ x ≠ 0) : plaquetteOp M p (EuclideanSpace.single x 1) = 0 := by
  ext y
  have h2 : M.star (M.vert d) ⬝ᵥ (y + M.dual.star p) = M.star (M.vert d) ⬝ᵥ y := by
    rw [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
  rw [plaquetteOp_apply]
  by_cases hy : ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ y = 0
  · have h1 : y ≠ x := fun h => hx (h ▸ hy d hd)
    have h3 : y + M.dual.star p ≠ x := fun h => hx (h ▸ h2.trans (hy d hd))
    simp [h1, h3]
  · rw [if_neg hy, zero_mul]
    rfl

/-- `B_p` is a projection. -/
theorem plaquetteOp_mul_self [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (p : F) : plaquetteOp M p * plaquetteOp M p = plaquetteOp M p := by
  ext ψ x
  have h2 : ∀ d, M.star (M.vert d) ⬝ᵥ (x + M.dual.star p) = M.star (M.vert d) ⬝ᵥ x := by
    intro d
    rw [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
  have h3 : x + M.dual.star p + M.dual.star p = x := by
    rw [add_assoc, ZModModule.add_self, add_zero]
  simp only [mul_apply_eq_comp, plaquetteOp_apply, h2, h3]
  split_ifs <;> ring

/-- The plaquette operators commute with the vertex projectors. -/
theorem plaquetteOp_commute_vertexProj [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (v : V) :
    Commute (plaquetteOp M p) (vertexProj M v) := by
  ext ψ x
  have h2 : M.star v ⬝ᵥ (x + M.dual.star p) = M.star v ⬝ᵥ x := by
    rw [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
  simp only [mul_apply_eq_comp, plaquetteOp_apply, vertexProj_apply, h2]
  ring

/-- The plaquette operators commute with each other. -/
theorem plaquetteOp_commute [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (p q : F) : Commute (plaquetteOp M p) (plaquetteOp M q) := by
  ext ψ x
  have h2 : ∀ (r : F) (d : D),
      M.star (M.vert d) ⬝ᵥ (x + M.dual.star r) = M.star (M.vert d) ⬝ᵥ x := by
    intro r d
    rw [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
  have h3 : x + M.dual.star q + M.dual.star p = x + M.dual.star p + M.dual.star q := by
    rw [add_assoc, add_assoc, add_comm (M.dual.star q)]
  simp only [mul_apply_eq_comp, plaquetteOp_apply, h2, h3]
  ring

/-- A state fixed by `Q_v` vanishes at the labellings that break the fusion rule at `v`. -/
theorem apply_eq_zero_of_vertexProj [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : vertexProj M v ψ = ψ) (x : E → ZMod 2)
    (hx : M.star v ⬝ᵥ x ≠ 0) : ψ.ofLp x = 0 := by
  have h := vertexProj_apply M v ψ x
  rw [hψ, if_neg hx, zero_mul] at h
  exact h

/-- On the states fixed by every vertex projector, `B_p = (1 + B'_p) / 2`, where `B'_p` is the
product of `σˣ` over the boundary of the face. -/
theorem plaquetteOp_apply_of_vertexProj [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2))
    (hψ : ∀ v, vertexProj M v ψ = ψ) :
    plaquetteOp M p ψ = (1 / 2 : ℂ) • (ψ + pauliXString (M.dual.star p) ψ) := by
  ext x
  rw [plaquetteOp_apply, PiLp.smul_apply, PiLp.add_apply, pauliXString_apply, smul_eq_mul]
  by_cases hx : ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0
  · rw [if_pos hx]
    ring
  · rw [if_neg hx]
    rw [not_forall] at hx
    obtain ⟨d, hd⟩ := hx
    rw [Classical.not_imp] at hd
    have h2 : M.star (M.vert d) ⬝ᵥ (x + M.dual.star p) ≠ 0 := by
      rw [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
      exact hd.2
    rw [apply_eq_zero_of_vertexProj M _ ψ (hψ _) x hd.2,
      apply_eq_zero_of_vertexProj M _ ψ (hψ _) _ h2]
    ring

/-- A state fixed by `Q_v` is fixed by `A_v`, the product of `σᶻ` over the star of `v`. -/
theorem pauliZString_apply_of_vertexProj [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : vertexProj M v ψ = ψ) :
    pauliZString (M.star v) ψ = ψ := by
  ext x
  rw [pauliZString_apply]
  by_cases hx : M.star v ⬝ᵥ x = 0
  · rw [if_pos hx, one_mul]
  · rw [apply_eq_zero_of_vertexProj M v ψ hψ x hx, mul_zero]

/-- The toric code Hamiltonian of the dual map has the products of `σˣ` around the faces of the
map, with the first coupling, and the products of `σᶻ` over the stars of its vertices, with the
second: the vertices of the dual map are the faces, and the dual of the dual map has the stars of
the map itself. -/
theorem toricHamiltonian_dual [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (Je Jm : ℝ) :
    M.dual.toricHamiltonian Je Jm =
      -(Je • ∑ p, pauliXString (M.dual.star p)) - Jm • ∑ v, pauliZString (M.star v) := by
  simp only [CombinatorialMapB.toricHamiltonian, M.dual_dual_star]

/-- On the states fixed by every vertex projector the Levin–Wen Hamiltonian is half the toric
code Hamiltonian of the dual map with both couplings `1`, whose terms are the products of `σᶻ`
over the stars of the vertices and of `σˣ` around the faces, minus half the number of vertices
and faces. -/
theorem hamiltonian_apply_of_vertexProj [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (ψ : EuclideanSpace ℂ (E → ZMod 2))
    (hψ : ∀ v, vertexProj M v ψ = ψ) :
    hamiltonian M ψ = (1 / 2 : ℂ) • M.dual.toricHamiltonian 1 1 ψ -
      (((Fintype.card V : ℂ) + Fintype.card F) / 2) • ψ := by
  have hZ : ∀ v, pauliZString (M.star v) ψ = ψ := fun v =>
    pauliZString_apply_of_vertexProj M v ψ (hψ v)
  simp only [hamiltonian, toricHamiltonian_dual, sub_apply, neg_apply, sum_apply,
    hψ, hZ, plaquetteOp_apply_of_vertexProj M _ ψ hψ, one_smul, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum, Finset.sum_add_distrib, smul_add, smul_sub, smul_neg]
  module

/-! ### Values at the zero labelling -/

/-- The diagonal matrix entry of `Q_v` at the zero labelling is `1`. -/
theorem vertexProj_single_zero [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) :
    (vertexProj M v (EuclideanSpace.single 0 1)).ofLp 0 = 1 := by
  rw [vertexProj_apply, dotProduct_zero, if_pos rfl, one_mul]
  simp

/-- The diagonal matrix entry of `B_p` at the zero labelling is `1` when the boundary of the face
vanishes and `1 / 2` otherwise. -/
theorem plaquetteOp_single_zero [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (p : F) :
    (plaquetteOp M p (EuclideanSpace.single 0 1)).ofLp 0 =
      if M.dual.star p = 0 then 1 else 1 / 2 := by
  rw [plaquetteOp_apply, if_pos fun d _ => dotProduct_zero _, one_mul, zero_add]
  by_cases h : M.dual.star p = 0
  · rw [if_pos h, h]
    simp
  · rw [if_neg h]
    simp [h]

end Operators

/-! ### Examples -/

/-- At the vertex of a loop the fusion rule always holds, because the label of the loop counts
twice: the diagonal matrix entry of `Q_v` at the labelling `1` of the loop is `1`. -/
theorem vertexProj_loop_one :
    (vertexProj loop 0 (EuclideanSpace.single 1 1)).ofLp 1 = 1 := by
  have h : loop.star 0 ⬝ᵥ (1 : Fin 1 → ZMod 2) = 0 := by decide
  rw [vertexProj_apply, if_pos h, one_mul]
  simp

/-- At the two vertices of the theta graph on the sphere, where three edges meet, `Q_v` is the
projector of the fusion rule of `ℤ/2` at a trivalent vertex: it fixes the basis vector of a
labelling whose three labels add up to zero and kills the basis vector of any other labelling. -/
theorem vertexProj_theta_single (v : Fin 2) (x : Fin 3 → ZMod 2) :
    vertexProj theta v (EuclideanSpace.single x 1) =
      if x 0 + x 1 + x 2 = 0 then EuclideanSpace.single x 1 else 0 := by
  have hstar : ∀ v x, theta.star v ⬝ᵥ x = x 0 + x 1 + x 2 := by decide
  rw [vertexProj_apply_single, hstar]

/-- On the theta graph on the sphere the diagonal entry of each `B_p` at the zero labelling is
`1 / 2`: of the two loops only the trivial one gives the zero labelling back. -/
theorem plaquetteOp_theta_zero :
    ∀ p, (plaquetteOp theta p (EuclideanSpace.single 0 1)).ofLp 0 = 1 / 2 := by
  intro p
  rw [plaquetteOp_single_zero, if_neg]
  revert p
  decide

/-- On the theta graph on the sphere the matrix entry of `B_p` from the zero labelling to the
boundary of the face `p` is the term of the loop with label `1`: its quantum dimension divided by
`D²`, times one F-symbol for each of the two corners of the face, with the labels `0, 0, 0` of
the three edges at the corner on one triangle and the labels `1, 1, 1` opposite to them. Each of
the four triangles then has the labels `0, 1, 1`, so the F-symbol is `1` and the entry is
`1 / 2`. -/
theorem plaquetteOp_theta_fSymbol (p : Fin 3) :
    (plaquetteOp theta p (EuclideanSpace.single 0 1)).ofLp (theta.dual.star p) =
        (∑ s : ZMod 2, qdim s * qdim s)⁻¹ *
          (qdim 1 * (fSymbol 0 0 0 1 1 1 * fSymbol 0 0 0 1 1 1)) ∧
      (∑ s : ZMod 2, qdim s * qdim s)⁻¹ *
        (qdim 1 * (fSymbol 0 0 0 1 1 1 * fSymbol 0 0 0 1 1 1)) = 1 / 2 := by
  have h2 : ∀ f : ZMod 2 → ℂ, ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hne : theta.dual.star p ≠ 0 := by
    revert p
    decide
  have hF : fSymbol 0 0 0 1 1 1 = 1 := by
    rw [fSymbol, if_pos (by decide)]
  have hval : (∑ s : ZMod 2, qdim s * qdim s)⁻¹ *
      (qdim 1 * (fSymbol 0 0 0 1 1 1 * fSymbol 0 0 0 1 1 1)) = 1 / 2 := by
    rw [h2, hF]
    simp only [qdim]
    norm_num
  refine ⟨?_, hval⟩
  rw [hval, plaquetteOp_apply, if_pos fun d _ => theta.star_dotProduct_dual_star _ p,
    ZModModule.add_self]
  simp [hne]

/-- On the theta graph on the sphere `B_p` kills the basis vector of the labelling with the edge
`0` alone labelled `1`, which breaks the fusion rule at both vertices: its diagonal matrix entry
there is `0`. -/
theorem plaquetteOp_theta_single_of_ne :
    (plaquetteOp theta 0 (EuclideanSpace.single (Pi.single 0 1) 1)).ofLp
      (Pi.single 0 1) = 0 := by
  rw [plaquetteOp_apply_single_of_ne theta 0 (Pi.single 0 1) 0 (by decide) (by decide)]
  rfl

/-- On the theta graph on the torus the face lies on both sides of every edge, so the loop with
label `1` also gives the zero labelling back, and the diagonal entry of `B_p` is `1`. -/
theorem plaquetteOp_thetaOnTorus_zero :
    (plaquetteOp thetaOnTorus 0 (EuclideanSpace.single 0 1)).ofLp 0 = 1 := by
  rw [plaquetteOp_single_zero, if_pos]
  decide

/-- The diagonal entry of the Levin–Wen Hamiltonian of the theta graph on the sphere at the zero
labelling: `-1` for each of the two vertices and `-1 / 2` for each of the three faces. -/
theorem hamiltonian_theta_zero :
    (hamiltonian theta (EuclideanSpace.single 0 1)).ofLp 0 = -7 / 2 := by
  simp only [hamiltonian, sub_apply, neg_apply, sum_apply, PiLp.sub_apply, PiLp.neg_apply,
    WithLp.ofLp_sum, Finset.sum_apply, vertexProj_single_zero, plaquetteOp_theta_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The diagonal entry of the toric code Hamiltonian of the theta graph on the sphere at the zero
labelling: `-J_m` for each of the three faces, whose terms are diagonal, and nothing for the two
vertices, whose terms move every labelling, whatever their coupling `J_e` is. -/
theorem toricHamiltonian_theta_zero (Je Jm : ℝ) :
    (theta.toricHamiltonian Je Jm (EuclideanSpace.single 0 1)).ofLp 0 = -(3 * Jm) := by
  have h : ∀ v, theta.star v ≠ 0 := by decide
  simp only [CombinatorialMapB.toricHamiltonian, sub_apply, neg_apply, smul_apply, sum_apply,
    PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    pauliZString_apply, pauliXString_apply, dotProduct_zero, zero_add, if_true, one_mul,
    PiLp.single_apply, h, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.real_smul]
  ring

/-- The entry of the toric code Hamiltonian of the theta graph on the sphere from the zero
labelling to the labelling `1` on all three edges: `-J_e` for each of the two vertices, whose
star is the set of all three edges, and nothing for the faces, whose terms are diagonal, whatever
their coupling `J_m` is. -/
theorem toricHamiltonian_theta_zero_one (Je Jm : ℝ) :
    (theta.toricHamiltonian Je Jm (EuclideanSpace.single 0 1)).ofLp 1 = -(2 * Je) := by
  have h : ∀ v, (1 : Fin 3 → ZMod 2) + theta.star v = 0 := by decide
  have h1 : (1 : Fin 3 → ZMod 2) ≠ 0 := by decide
  simp only [CombinatorialMapB.toricHamiltonian, sub_apply, neg_apply, smul_apply, sum_apply,
    PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    pauliZString_apply, pauliXString_apply, PiLp.single_apply, h, h1, if_true, if_false,
    mul_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.real_smul]
  ring

/-- The sum of the basis vectors of the four cycles of the theta graph, the labellings whose
three labels add up to zero. -/
noncomputable def cycleState : EuclideanSpace ℂ (Fin 3 → ZMod 2) :=
  WithLp.toLp 2 fun x => if x 0 + x 1 + x 2 = 0 then 1 else 0

/-- The sum of the cycles of the theta graph on the sphere is fixed by both vertex projectors. -/
theorem vertexProj_theta_cycleState (v : Fin 2) :
    vertexProj theta v cycleState = cycleState := by
  have hstar : ∀ v x, theta.star v ⬝ᵥ x = x 0 + x 1 + x 2 := by decide
  ext x
  rw [vertexProj_apply, hstar]
  change (if x 0 + x 1 + x 2 = 0 then (1 : ℂ) else 0) * (if x 0 + x 1 + x 2 = 0 then 1 else 0) =
    if x 0 + x 1 + x 2 = 0 then 1 else 0
  split_ifs <;> simp

/-- The sum of the cycles of the theta graph on the sphere is invariant under the product of `σˣ`
around each face: the boundary of a face is a cycle. -/
theorem pauliXString_theta_cycleState (p : Fin 3) :
    pauliXString (theta.dual.star p) cycleState = cycleState := by
  have hbd : ∀ p x, (x + theta.dual.star p) 0 + (x + theta.dual.star p) 1 +
      (x + theta.dual.star p) 2 = x 0 + x 1 + x 2 := by decide
  ext x
  rw [pauliXString_apply]
  change (if (x + theta.dual.star p) 0 + (x + theta.dual.star p) 1 +
    (x + theta.dual.star p) 2 = 0 then (1 : ℂ) else 0) = if x 0 + x 1 + x 2 = 0 then 1 else 0
  rw [hbd]

/-- The sum of the cycles of the theta graph on the sphere is fixed by the three plaquette
operators. -/
theorem plaquetteOp_theta_cycleState (p : Fin 3) :
    plaquetteOp theta p cycleState = cycleState := by
  rw [plaquetteOp_apply_of_vertexProj theta p cycleState vertexProj_theta_cycleState,
    pauliXString_theta_cycleState, ← two_smul ℂ, smul_smul]
  norm_num

/-- The sum of the cycles of the theta graph on the sphere is an eigenvector of the Levin–Wen
Hamiltonian with eigenvalue `-5`: one unit for each of the two vertices and the three faces. -/
theorem hamiltonian_theta_cycleState :
    hamiltonian theta cycleState = (-5 : ℂ) • cycleState := by
  simp only [hamiltonian, sub_apply, neg_apply, sum_apply, vertexProj_theta_cycleState,
    plaquetteOp_theta_cycleState, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- The sum of the cycles of the theta graph on the sphere is an eigenvector of the toric code
Hamiltonian of the dual map: the eigenvalue is minus the first coupling for each of the three
faces of the theta graph and minus the second for each of its two vertices. With both couplings
`1` it is the eigenvalue `-5` of the Levin–Wen Hamiltonian. -/
theorem toricHamiltonian_theta_cycleState (Je Jm : ℝ) :
    theta.dual.toricHamiltonian Je Jm cycleState = (-(3 * Je + 2 * Jm) : ℂ) • cycleState := by
  have hZ : ∀ v, pauliZString (theta.star v) cycleState = cycleState := fun v =>
    pauliZString_apply_of_vertexProj theta v cycleState (vertexProj_theta_cycleState v)
  simp only [toricHamiltonian_dual, sub_apply, neg_apply, smul_apply, sum_apply, hZ,
    pauliXString_theta_cycleState, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- On the theta graph on the torus the basis vector of each cycle is an eigenvector of the
Levin–Wen Hamiltonian with eigenvalue `-3`: the face lies on both sides of every edge, so the
plaquette operator does not move the labellings. There are four cycles, as many as the dimension
`4 ^ 1` of the space of ground states on the torus. -/
theorem hamiltonian_thetaOnTorus_single (x : Fin 3 → ZMod 2) (hx : x 0 + x 1 + x 2 = 0) :
    hamiltonian thetaOnTorus (EuclideanSpace.single x 1) = (-3 : ℂ) • EuclideanSpace.single x 1 := by
  have hstar : ∀ v x, thetaOnTorus.star v ⬝ᵥ x = x 0 + x 1 + x 2 := by decide
  have hbd : thetaOnTorus.dual.star 0 = 0 := by decide
  have hQ : ∀ v, vertexProj thetaOnTorus v (EuclideanSpace.single x 1) = EuclideanSpace.single x 1 :=
    fun v => by rw [vertexProj_apply_single, hstar, if_pos hx]
  have hB : plaquetteOp thetaOnTorus 0 (EuclideanSpace.single x 1) = EuclideanSpace.single x 1 := by
    rw [plaquetteOp_apply_of_vertexProj thetaOnTorus 0 _ hQ, hbd, pauliXString_zero,
      one_apply_eq_self, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonian, sub_apply, neg_apply, sum_apply, hQ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, hB]
  module

/-- On the theta graph on the torus the basis vector of a labelling that is not a cycle is killed
by the Levin–Wen Hamiltonian: the fusion rule fails at both vertices, so every term vanishes, and
the energy is `3` above that of the cycles. -/
theorem hamiltonian_thetaOnTorus_single_of_ne (x : Fin 3 → ZMod 2) (hx : x 0 + x 1 + x 2 ≠ 0) :
    hamiltonian thetaOnTorus (EuclideanSpace.single x 1) = 0 := by
  have hstar : ∀ v x, thetaOnTorus.star v ⬝ᵥ x = x 0 + x 1 + x 2 := by decide
  have hQ : ∀ v, vertexProj thetaOnTorus v (EuclideanSpace.single x 1) = 0 :=
    fun v => by rw [vertexProj_apply_single, hstar, if_neg hx]
  have hB : plaquetteOp thetaOnTorus 0 (EuclideanSpace.single x 1) = 0 :=
    plaquetteOp_apply_single_of_ne thetaOnTorus 0 x 0 (by decide) (by rw [hstar]; exact hx)
  simp only [hamiltonian, sub_apply, neg_apply, sum_apply, hQ, Finset.sum_const,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, hB]
  simp

/-! ### The toric code -/

/-- On the torus with one vertex and one face every edge is a loop with the face on both sides,
so the star and the boundary vanish and the toric code Hamiltonian is the constant
`-(J_e + J_m)`, one coupling for the vertex term and the other for the face term. -/
theorem toricHamiltonian_torus (Je Jm : ℝ) :
    torus.toricHamiltonian Je Jm =
      (-(Je + Jm)) • (1 : EuclideanSpace ℂ (ZMod 2 → ZMod 2) →L[ℂ] _) := by
  have h1 : torus.star () = 0 := by decide
  have h2 : torus.dual.star () = 0 := by decide
  simp only [CombinatorialMapB.toricHamiltonian, Finset.univ_unique, Finset.sum_singleton,
    PUnit.default_eq_unit, h1, h2, pauliZString_zero, pauliXString_zero]
  module

section Ground

variable {D V E F : Type*} [Fintype D] [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
  [DecidableEq E] [DecidableEq F]

/-- The toric code Hamiltonian applied to a state: minus `J_e` times the sum of the vertex terms
minus `J_m` times the sum of the face terms, applied to the state. -/
theorem toricHamiltonian_apply (M : CombinatorialMapB D V E F) (Je Jm : ℝ)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    M.toricHamiltonian Je Jm ψ =
      -((Je : ℂ) • ∑ v, pauliXString (M.star v) ψ) -
        (Jm : ℂ) • ∑ p, pauliZString (M.dual.star p) ψ := by
  simp only [CombinatorialMapB.toricHamiltonian, sub_apply, neg_apply, smul_apply, sum_apply,
    Complex.coe_smul]

/-- With equal couplings `J` the toric code Hamiltonian is `-J (∑_v A_v + ∑_p B_p)`, a single
coupling multiplying both sums. -/
theorem toricHamiltonian_self (M : CombinatorialMapB D V E F) (J : ℝ) :
    M.toricHamiltonian J J =
      -(J • (∑ v, pauliXString (M.star v) + ∑ p, pauliZString (M.dual.star p))) := by
  rw [CombinatorialMapB.toricHamiltonian, smul_add, neg_add, sub_eq_add_neg]

/-- The toric code Hamiltonian is Hermitian, for all real couplings. -/
theorem isSelfAdjoint_toricHamiltonian (M : CombinatorialMapB D V E F) (Je Jm : ℝ) :
    IsSelfAdjoint (M.toricHamiltonian Je Jm) :=
  isSelfAdjoint_neg_smul_sum_sub_smul_sum Je Jm _ _ (fun _ => star_pauliXString _)
    fun _ => star_pauliZString _

/-- Two commuting operators may be applied to a vector in either order. -/
theorem apply_comm_of_commute {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {A B : H →L[ℂ] H} (h : Commute A B) (ψ : H) : A (B ψ) = B (A ψ) := by
  have h' := congrArg (fun O : H →L[ℂ] H => O ψ) h.eq
  simpa only [mul_apply_eq_comp] using h'

omit [Fintype V] [Fintype F] in
/-- The vertex terms and the face terms of the toric code Hamiltonian commute pairwise: the star
of a vertex meets the boundary of every face in an even number of edges, counted with
multiplicity. -/
theorem commute_pauliXString_star_pauliZString_dual_star (M : CombinatorialMapB D V E F) (v : V)
    (p : F) : Commute (pauliXString (M.star v)) (pauliZString (M.dual.star p)) :=
  commute_pauliXString_pauliZString (M.star_dotProduct_dual_star v p)

/-- Every vertex term of the toric code Hamiltonian, the product of `σˣ` over the star of a
vertex, commutes with the Hamiltonian: the star of a vertex meets the boundary of every face
evenly. -/
theorem commute_pauliXString_star_toricHamiltonian (M : CombinatorialMapB D V E F) (Je Jm : ℝ)
    (v : V) : Commute (pauliXString (M.star v)) (M.toricHamiltonian Je Jm) := by
  have h1 : ∀ w ψ, pauliXString (M.star v) (pauliXString (M.star w) ψ) =
      pauliXString (M.star w) (pauliXString (M.star v) ψ) := fun w ψ =>
    apply_comm_of_commute (commute_pauliXString _ _) ψ
  have h2 : ∀ p ψ, pauliXString (M.star v) (pauliZString (M.dual.star p) ψ) =
      pauliZString (M.dual.star p) (pauliXString (M.star v) ψ) := fun p ψ =>
    apply_comm_of_commute (commute_pauliXString_pauliZString (M.star_dotProduct_dual_star v p)) ψ
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, toricHamiltonian_apply, toricHamiltonian_apply]
  simp only [map_sub, map_neg, map_sum, map_smul, h1, h2]

/-- Every face term of the toric code Hamiltonian, the product of `σᶻ` around a face, commutes
with the Hamiltonian. -/
theorem commute_pauliZString_dual_star_toricHamiltonian (M : CombinatorialMapB D V E F)
    (Je Jm : ℝ) (p : F) : Commute (pauliZString (M.dual.star p)) (M.toricHamiltonian Je Jm) := by
  have h1 : ∀ q ψ, pauliZString (M.dual.star p) (pauliZString (M.dual.star q) ψ) =
      pauliZString (M.dual.star q) (pauliZString (M.dual.star p) ψ) := fun q ψ =>
    apply_comm_of_commute (commute_pauliZString _ _) ψ
  have h2 : ∀ v ψ, pauliZString (M.dual.star p) (pauliXString (M.star v) ψ) =
      pauliXString (M.star v) (pauliZString (M.dual.star p) ψ) := fun v ψ =>
    apply_comm_of_commute
      (commute_pauliXString_pauliZString (M.star_dotProduct_dual_star v p)).symm ψ
  refine ContinuousLinearMap.ext fun ψ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, toricHamiltonian_apply, toricHamiltonian_apply]
  simp only [map_sub, map_neg, map_sum, map_smul, h1, h2]

/-- Every vertex term of the toric code Hamiltonian, the product `A_v` of `σˣ` over the star of
a vertex, squares to the identity, and conjugation by it leaves the Hamiltonian unchanged:
`A_v A_v = 1` and `A_v H A_v = H`, for all couplings. -/
theorem pauliXString_star_mul_self_and_conj_toricHamiltonian (M : CombinatorialMapB D V E F)
    (Je Jm : ℝ) (v : V) :
    pauliXString (M.star v) * pauliXString (M.star v) = 1 ∧
      pauliXString (M.star v) * M.toricHamiltonian Je Jm * pauliXString (M.star v) =
        M.toricHamiltonian Je Jm :=
  ⟨pauliXString_mul_self _, by
    rw [(commute_pauliXString_star_toricHamiltonian M Je Jm v).eq, mul_assoc,
      pauliXString_mul_self, mul_one]⟩

/-- Every face term of the toric code Hamiltonian, the product `B_p` of `σᶻ` around a face,
squares to the identity, and conjugation by it leaves the Hamiltonian unchanged: `B_p B_p = 1`
and `B_p H B_p = H`, for all couplings. -/
theorem pauliZString_dual_star_mul_self_and_conj_toricHamiltonian
    (M : CombinatorialMapB D V E F) (Je Jm : ℝ) (p : F) :
    pauliZString (M.dual.star p) * pauliZString (M.dual.star p) = 1 ∧
      pauliZString (M.dual.star p) * M.toricHamiltonian Je Jm * pauliZString (M.dual.star p) =
        M.toricHamiltonian Je Jm :=
  ⟨pauliZString_mul_self _, by
    rw [(commute_pauliZString_dual_star_toricHamiltonian M Je Jm p).eq, mul_assoc,
      pauliZString_mul_self, mul_one]⟩

/-- The products of `σᶻ` over the stars of the vertices and the products of `σˣ` around the
faces of a combinatorial map have a common non-zero fixed vector: the sum of the basis vectors of
the sums of boundaries of faces. -/
theorem exists_ne_zero_fixed (M : CombinatorialMapB D V E F) :
    ∃ ψ : EuclideanSpace ℂ (E → ZMod 2), ψ ≠ 0 ∧
      (∀ v, pauliZString (M.star v) ψ = ψ) ∧ ∀ p, pauliXString (M.dual.star p) ψ = ψ := by
  classical
  refine ⟨WithLp.toLp 2 fun x => if x ∈ M.boundarySpan then (1 : ℂ) else 0, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun ψ : EuclideanSpace ℂ (E → ZMod 2) => ψ.ofLp 0) h
    simp at this
  · intro v
    rw [pauliZString_apply_eq_self_iff]
    intro x hx
    change (if x ∈ M.boundarySpan then (1 : ℂ) else 0) = 0
    rw [if_neg]
    intro hb
    exact hx ((M.mem_cycleSpace x).mp (M.boundarySpan_le_cycleSpace hb) v)
  · intro p
    rw [pauliXString_apply_eq_self_iff]
    intro x
    change (if x + M.dual.star p ∈ M.boundarySpan then (1 : ℂ) else 0) =
      if x ∈ M.boundarySpan then (1 : ℂ) else 0
    rw [Submodule.add_mem_iff_left _ (M.dual_star_mem_boundarySpan p)]

/-- The vertex and face terms of the toric code Hamiltonian of a combinatorial map have a common
non-zero fixed vector: the one of the dual map above, whose vertices are the faces. -/
theorem exists_ne_zero_fixed_toric (M : CombinatorialMapB D V E F) :
    ∃ ψ : EuclideanSpace ℂ (E → ZMod 2), ψ ≠ 0 ∧
      (∀ v, pauliXString (M.star v) ψ = ψ) ∧ ∀ p, pauliZString (M.dual.star p) ψ = ψ := by
  obtain ⟨ψ, h0, hZ, hX⟩ := exists_ne_zero_fixed M.dual
  simp only [M.dual_dual_star] at hX
  exact ⟨ψ, h0, hX, hZ⟩

/-- The ground states of the toric code: for positive couplings, equal or not, the ground space
of the toric code Hamiltonian of any combinatorial map is the space of the states fixed by every
vertex term and every face term, so a ground state minimises each term separately. -/
theorem coe_groundSpace_toricHamiltonian (M : CombinatorialMapB D V E F) (Je Jm : ℝ)
    (hJe : 0 < Je) (hJm : 0 < Jm) :
    (groundSpace (M.toricHamiltonian Je Jm) : Set (EuclideanSpace ℂ (E → ZMod 2))) =
      {ψ | (∀ v, pauliXString (M.star v) ψ = ψ) ∧ ∀ p, pauliZString (M.dual.star p) ψ = ψ} :=
  coe_groundSpace_neg_smul_sum_sub_smul_sum Je Jm hJe hJm _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (fun _ => star_pauliXString _) (fun _ => star_pauliZString _) (exists_ne_zero_fixed_toric M)

/-- The ground energy of the toric code Hamiltonian with positive couplings is `-J_e` for each
vertex and `-J_m` for each face. -/
theorem groundEnergy_toricHamiltonian (M : CombinatorialMapB D V E F) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    groundEnergy (M.toricHamiltonian Je Jm) = -(Je * Fintype.card V + Jm * Fintype.card F) :=
  groundEnergy_neg_smul_sum_sub_smul_sum Je Jm hJe hJm _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (exists_ne_zero_fixed_toric M)

/-- The Hamiltonian `-∑_v (1 + A_v) / 2 - ∑_p (1 + B_p) / 2` of the projectors onto the states
fixed by a vertex term `A_v` or a face term `B_p` of the toric code: the quantum double
Hamiltonian of the group of order two, in terms of Pauli operators. -/
noncomputable def projectorHamiltonian (M : CombinatorialMapB D V E F) :
    EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) :=
  -(∑ v, (1 / 2 : ℂ) • (1 + pauliXString (M.star v))) -
    ∑ p, (1 / 2 : ℂ) • (1 + pauliZString (M.dual.star p))

/-- With equal couplings `J` the toric code Hamiltonian is `2 J` times the Hamiltonian of the
projectors plus the constant `J (|V| + |F|)`: a positive multiple plus a constant when
`J > 0`. -/
theorem toricHamiltonian_eq_smul_projectorHamiltonian (M : CombinatorialMapB D V E F) (J : ℝ) :
    M.toricHamiltonian J J =
      (2 * J) • projectorHamiltonian M + (J * (Fintype.card V + Fintype.card F)) • 1 := by
  ext1 ψ
  simp only [CombinatorialMapB.toricHamiltonian, projectorHamiltonian, sub_apply, neg_apply,
    add_apply, smul_apply, sum_apply, one_apply_eq_self, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum, ← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, smul_add, smul_sub, smul_neg, smul_smul]
  module

/-- For positive couplings, equal or not, the toric code Hamiltonian and the Hamiltonian of the
projectors have the same space of ground states. -/
theorem groundSpace_toricHamiltonian_eq_projectorHamiltonian (M : CombinatorialMapB D V E F)
    (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    groundSpace (M.toricHamiltonian Je Jm) = groundSpace (projectorHamiltonian M) := by
  apply SetLike.coe_injective
  have hH : projectorHamiltonian M = -∑ i : V ⊕ F,
      Sum.elim (fun v => (1 / 2 : ℂ) • (1 + pauliXString (M.star v)))
        (fun p => (1 / 2 : ℂ) • (1 + pauliZString (M.dual.star p))) i := by
    simp only [projectorHamiltonian, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_add,
      sub_eq_add_neg]
  have hfix : ∀ (A : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2))
      (ψ : EuclideanSpace ℂ (E → ZMod 2)), ((1 / 2 : ℂ) • (1 + A)) ψ = ψ ↔ A ψ = ψ := by
    intro A ψ
    simp only [smul_apply, add_apply, one_apply_eq_self]
    constructor
    · intro h
      have h2 : A ψ = (2 : ℂ) • ((1 / 2 : ℂ) • (ψ + A ψ)) - ψ := by module
      rw [h2, h]
      module
    · intro h
      rw [h]
      module
  rw [coe_groundSpace_toricHamiltonian M Je Jm hJe hJm, hH,
    groundSpace_neg_sum_of_norm_two_smul_sub]
  · ext ψ
    simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, hfix]
  · rintro (v | p) ψ
    · have : (2 : ℂ) • ((1 / 2 : ℂ) • (1 + pauliXString (M.star v))) ψ - ψ =
          pauliXString (M.star v) ψ := by
        simp only [smul_apply, add_apply, one_apply_eq_self]
        module
      simp only [Sum.elim_inl]
      rw [this, norm_pauliXString_apply]
    · have : (2 : ℂ) • ((1 / 2 : ℂ) • (1 + pauliZString (M.dual.star p))) ψ - ψ =
          pauliZString (M.dual.star p) ψ := by
        simp only [smul_apply, add_apply, one_apply_eq_self]
        module
      simp only [Sum.elim_inr]
      rw [this, norm_pauliZString_apply]
  · have hhalf : IsSelfAdjoint (1 / 2 : ℂ) := by
      rw [isSelfAdjoint_iff, Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
    rintro (v | p)
    · exact hhalf.smul (IsSelfAdjoint.add
        (R := EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2))
        (IsSelfAdjoint.one _) (star_pauliXString _))
    · exact hhalf.smul (IsSelfAdjoint.add
        (R := EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2))
        (IsSelfAdjoint.one _) (star_pauliZString _))
  · obtain ⟨ψ, h0, hX, hZ⟩ := exists_ne_zero_fixed_toric M
    refine ⟨ψ, h0, ?_⟩
    rintro (v | p)
    · exact (hfix _ ψ).mpr (hX v)
    · exact (hfix _ ψ).mpr (hZ p)

/-- Two electric charges: the product of `σᶻ` along an edge path with different ends, applied to
a state fixed by all vertex and face terms, gives an eigenvector of the toric code Hamiltonian
whose energy is higher by `4 J_e`. The vertex terms at the two ends of the path have changed
sign, each at the cost `2 J_e`, and the coupling `J_m` of the face terms plays no part. -/
theorem toricHamiltonian_apply_pauliZString_pathChain (M : CombinatorialMapB D V E F)
    (Je Jm : ℝ) (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hA : ∀ v, pauliXString (M.star v) ψ = ψ)
    (hB : ∀ p, pauliZString (M.dual.star p) ψ = ψ) (γ : List D) (u w : V)
    (hγ : M.IsPath γ u w) (huw : u ≠ w) :
    M.toricHamiltonian Je Jm (pauliZString (M.pathChain γ) ψ) =
      ((-(Je * Fintype.card V + Jm * Fintype.card F) + 4 * Je : ℝ) : ℂ) •
        pauliZString (M.pathChain γ) ψ := by
  have hdot : ∀ v, M.star v ⬝ᵥ M.pathChain γ = if v = u ∨ v = w then 1 else 0 := fun v => by
    rw [M.star_dotProduct_pathChain v γ u w hγ]
    by_cases h1 : v = u
    · subst h1
      rw [if_pos rfl, if_neg huw, if_pos (Or.inl rfl), add_zero]
    · by_cases h2 : v = w
      · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩), add_zero]
  rw [CombinatorialMapB.toricHamiltonian,
    neg_smul_sum_sub_smul_sum_apply_of_sign Je Jm _ _ _ {u, w} ∅
      (fun v => by
        have h := congrArg
          (fun O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) => O ψ)
          (pauliXString_mul_pauliZString (M.star v) (M.pathChain γ))
        simp only [mul_apply_eq_comp, smul_apply, hA v] at h
        rw [h, hdot v]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hv : v = u ∨ v = w
        · rw [if_pos hv, if_neg one_ne_zero, if_pos hv]
        · rw [if_neg hv, if_pos rfl, if_neg hv])
      (fun p => by
        rw [apply_comm_of_commute (commute_pauliZString _ _) ψ, hB p,
          if_neg (Finset.notMem_empty p), one_smul]),
    Finset.card_pair huw]
  simp only [Finset.card_empty, Nat.cast_zero, Nat.cast_ofNat]
  congr 2
  ring

/-- Two vortices: the product of `σˣ` over the edges crossed by a path of the dual map with
different end faces, applied to a state fixed by all vertex and face terms, gives an eigenvector
of the toric code Hamiltonian whose energy is higher by `4 J_m`. The face terms at the two end
faces have changed sign, each at the cost `2 J_m`, and the coupling `J_e` of the vertex terms
plays no part. -/
theorem toricHamiltonian_apply_pauliXString_dual_pathChain (M : CombinatorialMapB D V E F)
    (Je Jm : ℝ) (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hA : ∀ v, pauliXString (M.star v) ψ = ψ)
    (hB : ∀ p, pauliZString (M.dual.star p) ψ = ψ) (γ' : List D) (p q : F)
    (hγ : M.dual.IsPath γ' p q) (hpq : p ≠ q) :
    M.toricHamiltonian Je Jm (pauliXString (M.dual.pathChain γ') ψ) =
      ((-(Je * Fintype.card V + Jm * Fintype.card F) + 4 * Jm : ℝ) : ℂ) •
        pauliXString (M.dual.pathChain γ') ψ := by
  have hdot : ∀ r, M.dual.star r ⬝ᵥ M.dual.pathChain γ' = if r = p ∨ r = q then 1 else 0 :=
    fun r => by
      rw [M.dual.star_dotProduct_pathChain r γ' p q hγ]
      by_cases h1 : r = p
      · subst h1
        rw [if_pos rfl, if_neg hpq, if_pos (Or.inl rfl), add_zero]
      · by_cases h2 : r = q
        · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add]
        · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩), add_zero]
  rw [CombinatorialMapB.toricHamiltonian,
    neg_smul_sum_sub_smul_sum_apply_of_sign Je Jm _ _ _ ∅ {p, q}
      (fun v => by
        rw [apply_comm_of_commute (commute_pauliXString _ _) ψ, hA v,
          if_neg (Finset.notMem_empty v), one_smul])
      (fun r => by
        have h := congrArg
          (fun O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) => O ψ)
          (pauliZString_mul_pauliXString (M.dual.star r) (M.dual.pathChain γ'))
        simp only [mul_apply_eq_comp, smul_apply, hB r] at h
        rw [h, hdot r]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hr : r = p ∨ r = q
        · rw [if_pos hr, if_neg one_ne_zero, if_pos hr]
        · rw [if_neg hr, if_pos rfl, if_neg hr]),
    Finset.card_pair hpq]
  simp only [Finset.card_empty, Nat.cast_zero, Nat.cast_ofNat]
  congr 2
  ring

/-- The positions of the electric charges. Let `ψ` be a ground state of the toric code
Hamiltonian with positive couplings and `γ` an edge path with different ends. In the state
`σᶻ(γ) ψ` the vertex term `A_v` has the eigenvalue `-1` at the two ends of `γ`, where the
charges are, and `1` at every other vertex. -/
theorem pauliXString_star_apply_pauliZString_pathChain_of_mem_groundSpace
    (M : CombinatorialMapB D V E F) (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : ψ ∈ groundSpace (M.toricHamiltonian Je Jm))
    (γ : List D) (u w : V) (hγ : M.IsPath γ u w) (huw : u ≠ w) (v : V) :
    pauliXString (M.star v) (pauliZString (M.pathChain γ) ψ) =
      (if v = u ∨ v = w then -1 else 1 : ℂ) • pauliZString (M.pathChain γ) ψ := by
  have hψ' : ψ ∈ (groundSpace (M.toricHamiltonian Je Jm) :
      Set (EuclideanSpace ℂ (E → ZMod 2))) := hψ
  rw [coe_groundSpace_toricHamiltonian M Je Jm hJe hJm] at hψ'
  have h := congrArg
    (fun O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) => O ψ)
    (pauliXString_mul_pauliZString (M.star v) (M.pathChain γ))
  simp only [mul_apply_eq_comp, smul_apply, hψ'.1 v] at h
  rw [h, M.star_dotProduct_pathChain v γ u w hγ]
  by_cases h1 : v = u
  · subst h1
    rw [if_pos rfl, if_neg huw, add_zero, if_neg one_ne_zero, if_pos (Or.inl rfl)]
  · by_cases h2 : v = w
    · rw [if_neg h1, if_pos h2, zero_add, if_neg one_ne_zero, if_pos (Or.inr h2)]
    · rw [if_neg h1, if_neg h2, add_zero, if_pos rfl, if_neg (not_or.mpr ⟨h1, h2⟩)]

/-- The positions of the vortices, and the sign `-1` of a charge carried around a vortex. Let
`ψ` be a ground state of the toric code Hamiltonian with positive couplings and `γ'` a path of
the dual map with different end faces. In the state `σˣ(γ') ψ` the face term `B_r` has the
eigenvalue `-1` at the two end faces of `γ'`, where the vortices are, and `1` at every other
face. The face term `B_r` is the product of `σᶻ` along the boundary of `r`, the operator that
carries a charge once around `r`: around a vortex it multiplies the state by `-1`. -/
theorem pauliZString_dual_star_apply_pauliXString_dual_pathChain_of_mem_groundSpace
    (M : CombinatorialMapB D V E F) (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : ψ ∈ groundSpace (M.toricHamiltonian Je Jm))
    (γ' : List D) (p q : F) (hγ : M.dual.IsPath γ' p q) (hpq : p ≠ q) (r : F) :
    pauliZString (M.dual.star r) (pauliXString (M.dual.pathChain γ') ψ) =
      (if r = p ∨ r = q then -1 else 1 : ℂ) • pauliXString (M.dual.pathChain γ') ψ := by
  have hψ' : ψ ∈ (groundSpace (M.toricHamiltonian Je Jm) :
      Set (EuclideanSpace ℂ (E → ZMod 2))) := hψ
  rw [coe_groundSpace_toricHamiltonian M Je Jm hJe hJm] at hψ'
  have h := congrArg
    (fun O : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) => O ψ)
    (pauliZString_mul_pauliXString (M.dual.star r) (M.dual.pathChain γ'))
  simp only [mul_apply_eq_comp, smul_apply, hψ'.2 r] at h
  rw [h, M.dual.star_dotProduct_pathChain r γ' p q hγ]
  by_cases h1 : r = p
  · subst h1
    rw [if_pos rfl, if_neg hpq, add_zero, if_neg one_ne_zero, if_pos (Or.inl rfl)]
  · by_cases h2 : r = q
    · rw [if_neg h1, if_pos h2, zero_add, if_neg one_ne_zero, if_pos (Or.inr h2)]
    · rw [if_neg h1, if_neg h2, add_zero, if_pos rfl, if_neg (not_or.mpr ⟨h1, h2⟩)]

/-- The Levin–Wen Hamiltonian of a map and the toric code Hamiltonian of the dual map with
positive couplings have the same ground states: the states fixed by the products of `σᶻ` over
the stars of the vertices and by the products of `σˣ` around the faces. -/
theorem coe_groundSpace_toricHamiltonian_dual (M : CombinatorialMapB D V E F) (Je Jm : ℝ)
    (hJe : 0 < Je) (hJm : 0 < Jm) :
    (groundSpace (M.dual.toricHamiltonian Je Jm) : Set (EuclideanSpace ℂ (E → ZMod 2))) =
      {ψ | (∀ v, pauliZString (M.star v) ψ = ψ) ∧ ∀ p, pauliXString (M.dual.star p) ψ = ψ} := by
  rw [coe_groundSpace_toricHamiltonian M.dual Je Jm hJe hJm]
  simp only [M.dual_dual_star]
  exact Set.ext fun ψ => and_comm

/-- The ground states of the Levin–Wen Hamiltonian are the states fixed by every vertex projector
and every plaquette operator: a ground state minimises each term separately. -/
theorem coe_groundSpace_hamiltonian (M : CombinatorialMapB D V E F) :
    (groundSpace (hamiltonian M) : Set (EuclideanSpace ℂ (E → ZMod 2))) =
      {ψ | (∀ v, vertexProj M v ψ = ψ) ∧ ∀ p, plaquetteOp M p ψ = ψ} :=
  _root_.LevinWen.coe_groundSpace_hamiltonian M

/-- On a map of genus `g` the space of ground states of the Levin–Wen Hamiltonian has dimension
`4 ^ g`. -/
theorem finrank_groundSpace_hamiltonian (M : CombinatorialMapB D V E F) (g : ℕ)
    (hg : M.HasGenus g) : Module.finrank ℂ (groundSpace (hamiltonian M)) = 4 ^ g :=
  _root_.LevinWen.finrank_groundSpace_hamiltonian M g hg

/-- The Levin–Wen Hamiltonian of a map and the toric code Hamiltonian of the dual map with
positive couplings have the same space of ground states. -/
theorem groundSpace_hamiltonian_eq (M : CombinatorialMapB D V E F) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    groundSpace (hamiltonian M) = groundSpace (M.dual.toricHamiltonian Je Jm) :=
  _root_.LevinWen.groundSpace_hamiltonian_eq M Je Jm hJe hJm

/-- On a map of genus `g` the space of ground states of the toric code Hamiltonian with positive
couplings has dimension `4 ^ g`: it is the space of ground states of the Levin–Wen Hamiltonian of
the dual map. -/
theorem finrank_groundSpace_toricHamiltonian (M : CombinatorialMapB D V E F) (g : ℕ)
    (hg : M.HasGenus g) (Je Jm : ℝ) (hJe : 0 < Je) (hJm : 0 < Jm) :
    Module.finrank ℂ (groundSpace (M.dual.toricHamiltonian Je Jm)) = 4 ^ g := by
  rw [← groundSpace_hamiltonian_eq M Je Jm hJe hJm]
  exact finrank_groundSpace_hamiltonian M g hg

end Ground

/-- On the theta graph on the sphere the Levin–Wen Hamiltonian has a single ground state up to a
scalar. -/
theorem finrank_groundSpace_hamiltonian_theta :
    Module.finrank ℂ (groundSpace (hamiltonian theta)) = 1 := by
  simpa using finrank_groundSpace_hamiltonian theta 0 theta_hasGenus

/-- On the theta graph on the torus the space of ground states of the Levin–Wen Hamiltonian has
dimension `4`: it is spanned by the basis vectors of the four cycles. -/
theorem finrank_groundSpace_hamiltonian_thetaOnTorus :
    Module.finrank ℂ (groundSpace (hamiltonian thetaOnTorus)) = 4 := by
  simpa using finrank_groundSpace_hamiltonian thetaOnTorus 1 thetaOnTorus_hasGenus

/-- On the tetrahedron the labelling with the edge `0` alone labelled `1` breaks the fusion rule
at the two ends of that edge and satisfies it at the other two vertices. Every face has one of
the two ends as a corner, so every plaquette operator kills its basis vector, and the Levin–Wen
Hamiltonian multiplies it by `-2`: one unit for each vertex at which the rule holds. -/
theorem hamiltonian_tetra_single :
    hamiltonian tetra (EuclideanSpace.single (Pi.single 0 1) 1) =
      (-2 : ℂ) • EuclideanSpace.single (Pi.single 0 1) 1 := by
  have hstar : ∀ v, tetra.star v ⬝ᵥ (Pi.single 0 1 : Fin 6 → ZMod 2) =
      if v = 0 ∨ v = 1 then 1 else 0 := by
    decide
  have hB : ∀ p, plaquetteOp tetra p (EuclideanSpace.single (Pi.single 0 1) 1) = 0 := by
    intro p
    have h : tetra.face (![0, 1, 2, 4] p) = p ∧
        tetra.star (tetra.vert (![0, 1, 2, 4] p)) ⬝ᵥ
          (Pi.single 0 1 : Fin 6 → ZMod 2) ≠ 0 := by
      revert p
      decide
    exact plaquetteOp_apply_single_of_ne tetra p _ _ h.1 h.2
  have hQ : ∀ v, vertexProj tetra v (EuclideanSpace.single (Pi.single 0 1) 1) =
      if v = 0 ∨ v = 1 then 0 else EuclideanSpace.single (Pi.single 0 1) 1 := by
    intro v
    rw [vertexProj_apply_single, hstar]
    fin_cases v <;> simp
  simp only [hamiltonian, sub_apply, neg_apply, sum_apply, hQ, hB, Finset.sum_const_zero,
    sub_zero]
  rw [Fin.sum_univ_four, if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_neg (by decide),
    if_neg (by decide)]
  module

/-- The toric code Hamiltonian on the `L × L` torus, with its two couplings, is the toric code
Hamiltonian of the square lattice on the torus with the same couplings: the vertex terms are the
products of `σˣ` over the stars and the face terms the products of `σᶻ` around the squares. -/
theorem hamiltonian_eq_toricHamiltonian_squareTorus (L : ℕ) [NeZero L] (Je Jm : ℝ) :
    ToricCode.hamiltonian L Je Jm = (CombinatorialMapB.squareTorus L).toricHamiltonian Je Jm := by
  have h1 : ∀ p, (CombinatorialMapB.squareTorus L).dual.star p = ToricCode.faceVec L p :=
    fun p => CombinatorialMapB.squareTorus_dual_star L p
  have h2 : ∀ v, (CombinatorialMapB.squareTorus L).star v = ToricCode.starVec L v :=
    fun v => CombinatorialMapB.squareTorus_star L v
  simp only [ToricCode.hamiltonian, ToricCode.vertexOp_eq_pauliXString,
    ToricCode.plaquetteOp_eq_pauliZString, CombinatorialMapB.toricHamiltonian, h1, h2]

/-! ### The model of a general fusion theory, for the group of order two -/

section General

open FusionTheory (zmodTwo)

open FusionTheory.FullRegister (exists_roots apply_edgeConfig_zmodTwo card_zmodTwoChoice
  edgeConfig_dartLabel edgeConfig_injective isCompression_fullVertexProj isCompression_fullLoopOp
  isCompression_fullPlaquetteOp isCompression_fullHamiltonian
  fullVertexProj_zmodTwo_edgeEmbedding fullLoopOp_zmodTwo_edgeEmbedding
  fullPlaquetteOp_zmodTwo_edgeEmbedding fullHamiltonian_zmodTwo_edgeEmbedding)

variable {D : Type} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {dir : E → D}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In the Levin–Wen model of a general fusion theory, taken for the theory of the group of
order two, no vertex carries a state, so the configurations are those of the labellings of the
edges: every configuration is the configuration `edgeConfig` of exactly one labelling. The
basis of the Hilbert space of the general model is thus the basis of the space of the model of
this file. -/
theorem existsUnique_edgeConfig_zmodTwo (hdir : ∀ e, Γ.edge (dir e) = e)
    (c : (x : E ⊕ V) → zmodTwo.SiteBasis Γ x) :
    ∃! x : E → ZMod 2, zmodTwo.edgeConfig Γ dir hdir x = c :=
  ⟨fun e => zmodTwo.dartLabel Γ c (dir e),
    edgeConfig_dartLabel zmodTwo Γ dir hdir
      (fun a b c => inferInstanceAs (Subsingleton (PLift (a + b = c)))) c,
    fun _ h => edgeConfig_injective zmodTwo Γ dir hdir
      (h.trans (edgeConfig_dartLabel zmodTwo Γ dir hdir
        (fun a b c => inferInstanceAs (Subsingleton (PLift (a + b = c)))) c).symm)⟩

/-- On a trivalent map with a branching, the vertex projector of the Levin–Wen model of a
general fusion theory, taken for the theory of the group of order two, is the vertex projector
`vertexProj` of this file: its matrix entry between the configurations of two labellings of the
edges is the entry of `vertexProj` between the labellings. -/
theorem fusionTheory_vertexProj_zmodTwo (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (v : V)
    (x' x : E → ZMod 2) :
    (zmodTwo.vertexProj Γ ⟨dir, hdir⟩ v
        (EuclideanSpace.single (zmodTwo.edgeConfig Γ dir hdir.1 x) 1)).ofLp
        (zmodTwo.edgeConfig Γ dir hdir.1 x') =
      (vertexProj Γ v (EuclideanSpace.single x 1)).ofLp x' := by
  obtain ⟨ρ, hρ⟩ := exists_roots Γ dir hΓ hdir
  exact apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
    (isCompression_fullVertexProj zmodTwo Γ dir _ hΓ hdir hρ
      card_zmodTwoChoice v)
    (fullVertexProj_zmodTwo_edgeEmbedding Γ dir hΓ hdir v) x' x

/-- On a trivalent map with a branching, the operator `B_p^s` of the Levin–Wen model of a
general fusion theory, with its sum over the ways of fusing the loop into the edges and its
F-symbols with weights, taken for the theory of the group of order two, is the operator
`loopOp` of this file, with one F-symbol of `ℤ/2` for each corner: the matrix entries between
the configurations of two labellings are those of `loopOp` between the labellings. -/
theorem fusionTheory_loopOp_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (s : ZMod 2) (x' x : E → ZMod 2) :
    (zmodTwo.loopOp Γ dir p s
        (EuclideanSpace.single (zmodTwo.edgeConfig Γ dir hdir.1 x) 1)).ofLp
        (zmodTwo.edgeConfig Γ dir hdir.1 x') =
      (loopOp Γ p s (EuclideanSpace.single x 1)).ofLp x' := by
  obtain ⟨ρ, hρ⟩ := exists_roots Γ dir hΓ hdir
  exact apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
    (isCompression_fullLoopOp zmodTwo Γ dir _ hΓ hdir hρ
      card_zmodTwoChoice p s)
    (fullLoopOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir p s) x' x

/-- On a trivalent map with a branching, the plaquette operator of the Levin–Wen model of a
general fusion theory, taken for the theory of the group of order two, is the plaquette
operator `plaquetteOp` of this file: the matrix entries between the configurations of two
labellings are those of `plaquetteOp` between the labellings. -/
theorem fusionTheory_plaquetteOp_zmodTwo [DecidableEq F] (hΓ : Γ.IsTrivalent)
    (hdir : Γ.IsBranching dir) (p : F) (x' x : E → ZMod 2) :
    (zmodTwo.plaquetteOp Γ ⟨dir, hdir⟩ p
        (EuclideanSpace.single (zmodTwo.edgeConfig Γ dir hdir.1 x) 1)).ofLp
        (zmodTwo.edgeConfig Γ dir hdir.1 x') =
      (plaquetteOp Γ p (EuclideanSpace.single x 1)).ofLp x' := by
  obtain ⟨ρ, hρ⟩ := exists_roots Γ dir hΓ hdir
  exact apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
    (isCompression_fullPlaquetteOp zmodTwo Γ dir _ hΓ hdir hρ
      card_zmodTwoChoice p)
    (fullPlaquetteOp_zmodTwo_edgeEmbedding Γ dir hΓ hdir p) x' x

/-- On a trivalent map with a branching, the Levin–Wen Hamiltonian of a general fusion theory,
taken for the theory of the group of order two, is the Hamiltonian `hamiltonian` of this file:
the matrix entries between the configurations of two labellings are those of `hamiltonian`
between the labellings. -/
theorem fusionTheory_levinWenHamiltonian_zmodTwo [Fintype F] [DecidableEq F]
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) (x' x : E → ZMod 2) :
    (zmodTwo.levinWenHamiltonian Γ ⟨dir, hdir⟩
        (EuclideanSpace.single (zmodTwo.edgeConfig Γ dir hdir.1 x) 1)).ofLp
        (zmodTwo.edgeConfig Γ dir hdir.1 x') =
      (hamiltonian Γ (EuclideanSpace.single x 1)).ofLp x' := by
  obtain ⟨ρ, hρ⟩ := exists_roots Γ dir hΓ hdir
  exact apply_edgeConfig_zmodTwo Γ dir hΓ hdir hρ
    (isCompression_fullHamiltonian zmodTwo Γ dir _ hΓ hdir hρ
      card_zmodTwoChoice)
    (fullHamiltonian_zmodTwo_edgeEmbedding Γ dir hΓ hdir) x' x

end General

end ZModTwoTest

end LevinWen
