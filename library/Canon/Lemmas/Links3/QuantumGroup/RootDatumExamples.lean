/-
Root data for examples of weight representations: rank one, `GL_N`, and the lattice of all
coweights.
-/
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.GlVector

/-!
# Examples of root data

A root datum is given here by simple roots `α i` in an abelian group `X` and simple coroots
`h i : X →+ ℤ` with `h i (α j) = a i j`.

* `Published3.QuantumGroup.rankOne_pairing d`: the root datum of `SL₂`, with a symmetrizer `d`.
* `Published3.QuantumGroup.gl_pairing`: the root datum of `GL_N`.
* `Published3.QuantumGroup.coweightLattice D`: the lattice data of the quantum group with one
  group-like element `K_μ` for every coweight `μ : X →+ ℤ`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- The root datum of `SL₂` with the symmetrizer `d`: the weights are the integers, the simple root
is `2` and the simple coroot is the identity. -/
theorem rankOne_pairing (d : ℕ) (hd : 0 < d) : ∀ i j : Unit,
    (fun _ : Unit => AddMonoidHom.id ℤ) i ((fun _ : Unit => (2 : ℤ)) j) =
      (CartanDatum.rankOne d hd).cartan i j :=
  fun _ _ => rfl

/-- The root datum of `GL_N`: the weights are `ℤ^N`, the simple roots are `e_i - e_(i+1)` and the
simple coroots are the differences of two consecutive coordinates. -/
theorem gl_pairing (N : ℕ) (i j : Fin (N - 1)) :
    (glLattice N).pairing i ((glLattice N).root j) = (glCartan N).cartan i j := by
  rw [(glLattice N).pairing_root, (glCartan N).symm j i]
  exact one_mul _

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}

/-- The lattice data of the quantum group of a root datum with one group-like element `K_μ` for
every coweight `μ : X →+ ℤ`; the element `K_i` is that of the coweight `d i • h i`. -/
def coweightLattice (D : ∀ i j, h i (α j) = C.cartan i j) : LatticeDatum C (X →+ ℤ) :=
  LatticeDatum.ofCoroots C h (fun i => AddMonoidHom.eval (α i)) D

end Published3.QuantumGroup
