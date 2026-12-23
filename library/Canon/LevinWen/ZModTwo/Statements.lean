import Canon.LevinWen.ZModTwo
import Canon.Quantum.GroundSpace
import Canon.TensorCat.VecG
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Levin–Wen model of `ℤ/2`-graded vector spaces is the toric code: statement
-/

open CategoryTheory MonoidalCategory Quantum

namespace LevinWen

open ZModTwo

/-- The Levin–Wen model of the category of `ℤ/2`-graded vector spaces on a cell decomposition `M` of
a closed oriented surface of genus `g` is the toric code on `M`, with `A v` the product of `σᶻ` over
the star of the vertex `v` and `B p` the product of `σˣ` over the boundary of the face `p`. The
toric code Hamiltonian `-∑ A v - ∑ B p` with these terms is `M.dual.toricHamiltonian 1 1`, with both
couplings equal to `1`: the toric code Hamiltonian of a map has the products of `σˣ` at its vertices
and of `σᶻ` around its faces, and the vertices of the dual map are the faces of `M`. Both models act
on the space `Quantum.QubitSpace E` of the register with one qubit on each edge, the two labels `0`
and `1` of an edge being its two basis states.

* The vertex projector is `(1 + A v) / 2`. On the subspace `W` where every vertex constraint holds,
  the common eigenspace of all vertex projectors for the eigenvalue `1`, the plaquette operator is
  `(1 + B p) / 2` and the Levin–Wen Hamiltonian is half the toric code Hamiltonian minus half the
  number of vertices and faces; this subspace contains the ground spaces of both Hamiltonians.
* The space of ground states of the Levin–Wen Hamiltonian has dimension `4 ^ g`.
* For an edge path `γ` with different ends, the product `X γ` of `σˣ` along `γ` commutes with every
  `B p`, and it anticommutes with `A v` at the two ends of `γ` and commutes with it elsewhere. For a
  path `γ'` in the dual map with different end faces, the product `Z γ'` of `σᶻ` over the edges that
  it crosses commutes with every `A v`, and it anticommutes with `B p` at the two end faces and
  commutes with it elsewhere.
* The string operators `S t γ γ' = (X γ)^a (Z γ')^b` of the four types `t = (a, b)` in `ℤ/2 × ℤ/2`
  (vacuum, charge, flux and their composite) multiply, up to sign, by adding the types; applied to a
  ground state of the toric code, `S t γ γ'` gives a state with `A v = -1` exactly at the ends of
  `γ` when `a = 1`, and `B p = -1` exactly at the end faces of `γ'` when `b = 1`.
* If `γ` is closed and `γ'` crosses it an odd number of times, `X γ` and `Z γ'` anticommute.
* The composite of a charge and a flux is a fermion: exchanging two particles of the type `t` gives
  the sign `-1` for the composite and the sign `1` for the other three types. They are exchanged on
  the lattice, along three strings that start at one corner and end at three places; the operator
  `m i j` moves a particle from the end of the string `j` to the end of the string `i`. So one
  particle goes from the first end to the third, another one from the second end to the first, and
  then the one at the third end goes on to the second. The edge paths `γ i` of the strings leave the
  vertex of a dart `d` in clockwise order and never come back to it. Their dual paths `γ' i` start
  in the face of `d` and turn clockwise round this vertex up to the first edge of `γ i`; from there
  on they cross no edge of the other two edge paths. For instance, three edges that lead from a
  vertex to other vertices are such strings (`LevinWen.exists_strings`).
* The four types are in bijection with the isomorphism classes of simple objects of the Drinfeld
  centre of the `ℤ/2`-graded vector spaces, the vacuum going to the unit object and the sum of types
  to the tensor product; there is exactly one twist of the centre whose component at each of the
  four simple objects, tensored with the identity of that object, is the braiding of the object with
  itself, and it is the identity on three of them and minus the identity on the composite of the
  charge and the flux, the signs of the exchanges above; the braiding of each of the four objects
  with itself is this same sign; and the double braiding of the charge and the flux is minus the
  identity. Here the centre has an additive structure and a complex linear structure inherited from
  the graded vector spaces, in which sums and scalar multiples of morphisms of the centre are those
  of graded vector spaces (`TensorCat.DrinfeldCenter.IsInherited`), and simple objects and negatives
  of morphisms of the centre are taken in every such pair of structures.

The twists are stated in the centre. That a charge with a flux is a fermion on the lattice itself,
as an exchange of strings, isn't stated.

Catalogue: qt-thm-newst-092
Convention: the toric code Hamiltonian with σᶻ at the vertices of M is that of the dual map (Kitaev's convention: σˣ at vertices); the centre's additive and linear structure is the inherited one, which exists and is unique; its twist is the one equal to the self-braiding on each simple object.
First proved or stated (we believe): Kitaev (1997), Fault-tolerant quantum computation by anyons; Levin, Wen (2005), String-net condensation. -/
theorem levinWen_zmodTwo_toricCode {D V E F : Type*} [Fintype D] [Fintype V] [Fintype E]
    [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (g : ℕ) (hg : M.HasGenus g) :
    (let A := fun v => pauliZString (M.star v)
      let B := fun p => pauliXString (M.dual.star p)
      let W : Submodule ℂ (QubitSpace E) :=
        ⨅ v, Module.End.eigenspace (vertexProj M v).toLinearMap 1
      let X := fun γ => pauliXString (M.pathChain γ)
      let Z := fun γ' => pauliZString (M.dual.pathChain γ')
      let S := fun (t : ZMod 2 × ZMod 2) γ γ' => X γ ^ t.1.val * Z γ' ^ t.2.val
      ((∀ v, vertexProj M v = (1 / 2 : ℂ) • (1 + A v)) ∧
        (∀ p, ∀ ψ ∈ W, plaquetteOp M p ψ = (1 / 2 : ℂ) • (ψ + B p ψ)) ∧
        (∀ ψ ∈ W, hamiltonian M ψ = (1 / 2 : ℂ) • M.dual.toricHamiltonian 1 1 ψ -
          (((Fintype.card V : ℂ) + Fintype.card F) / 2) • ψ) ∧
        groundSpace (hamiltonian M) ≤ W ∧ groundSpace (M.dual.toricHamiltonian 1 1) ≤ W) ∧
      Module.finrank ℂ (groundSpace (hamiltonian M)) = 4 ^ g ∧
      (∀ (γ : List D) (u w : V), M.IsPath γ u w → u ≠ w → (∀ p, Commute (X γ) (B p)) ∧
        ∀ v, if v = u ∨ v = w then X γ * A v = -(A v * X γ) else Commute (X γ) (A v)) ∧
      (∀ (γ' : List D) (p q : F), M.dual.IsPath γ' p q → p ≠ q → (∀ v, Commute (Z γ') (A v)) ∧
        ∀ r, if r = p ∨ r = q then Z γ' * B r = -(B r * Z γ') else Commute (Z γ') (B r)) ∧
      (∀ (γ γ' : List D) (u w : V) (p q : F), M.IsPath γ u w → u ≠ w → M.dual.IsPath γ' p q →
        p ≠ q →
        (∀ s t, S (s + t) γ γ' = S s γ γ' * S t γ γ' ∨ S (s + t) γ γ' = -(S s γ γ' * S t γ γ')) ∧
          ∀ ψ ∈ groundSpace (M.dual.toricHamiltonian 1 1), ∀ t,
            (∀ v, A v (S t γ γ' ψ) =
              (if t.1 = 1 ∧ (v = u ∨ v = w) then -1 else 1 : ℂ) • S t γ γ' ψ) ∧
            ∀ r, B r (S t γ γ' ψ) =
              (if t.2 = 1 ∧ (r = p ∨ r = q) then -1 else 1 : ℂ) • S t γ γ' ψ) ∧
      (∀ (γ γ' : List D) (u : V) (p q : F), M.IsPath γ u u → M.dual.IsPath γ' p q →
        M.pathChain γ ⬝ᵥ M.dual.pathChain γ' = 1 → X γ * Z γ' = -(Z γ' * X γ)) ∧
      ∀ (d : D) (n : Fin 3 → ℕ) (γ γ' : Fin 3 → List D),
        StrictMono n ∧ (List.iterate M.rot.symm d (n 2 + 1)).Nodup ∧
          (∀ i, (∃ w, M.IsPath (γ i) (M.vert d) w) ∧ [M.rot.symm^[n i] d] <+: γ i ∧
            (∃ q, M.dual.IsPath (γ' i) (M.face d) q) ∧ List.iterate M.rot.symm d (n i) <+: γ' i ∧
            ∀ a ∈ γ i, M.vert (M.flip a) ≠ M.vert d ∧
              ∀ j ≠ i, ∀ b ∈ (γ' j).drop (n j), M.edge b ≠ M.edge a) →
        ∀ t, let m := fun i j => S t (γ i) (γ' i) * star (S t (γ j) (γ' j))
          m 1 2 * m 0 1 * m 2 0 = if t = (1, 1) then -1 else 1) ∧
    (let C := TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ);
      let Z := TensorCat.DrinfeldCenter C;
      (∃ (_ : Preadditive Z) (_ : Linear ℂ Z), TensorCat.DrinfeldCenter.IsInherited ℂ C) ∧
      ∀ [Preadditive Z] [Linear ℂ Z], TensorCat.DrinfeldCenter.IsInherited ℂ C →
        ∃ X : ZMod 2 × ZMod 2 → Z,
          (∀ t, Simple (X t)) ∧ (∀ Y, Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
          Nonempty (X 0 ≅ 𝟙_ Z) ∧ (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
          (∃! θ : 𝟭 Z ≅ 𝟭 Z, TensorCat.IsTwist θ ∧
            ∀ t, θ.hom.app (X t) ▷ X t = (β_ (X t) (X t)).hom) ∧
          (∀ θ : 𝟭 Z ≅ 𝟭 Z, TensorCat.IsTwist θ →
            (∀ t, θ.hom.app (X t) ▷ X t = (β_ (X t) (X t)).hom) →
            ∀ t, θ.hom.app (X t) = if t = (1, 1) then -𝟙 (X t) else 𝟙 (X t)) ∧
          (∀ t, (β_ (X t) (X t)).hom = if t = (1, 1) then -𝟙 (X t ⊗ X t) else 𝟙 (X t ⊗ X t)) ∧
          (β_ (X (1, 0)) (X (0, 1))).hom ≫ (β_ (X (0, 1)) (X (1, 0))).hom =
            -𝟙 (X (1, 0) ⊗ X (0, 1))) :=
  sorry

end LevinWen
