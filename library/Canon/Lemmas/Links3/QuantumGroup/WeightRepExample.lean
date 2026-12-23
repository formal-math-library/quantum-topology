/-
Examples of weight representations: the vector representation of the quantum group of `sl₂`, and
the representations of a torus.
-/
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Published3.QuantumGroup.WeightRep

/-!
# Examples of weight representations

**Quantum `sl₂`.** Over any commutative ring `k` and at any unit `q`, the module `k²` with the basis
`v₀`, `v₁` of weights `1`, `-1`, where `F v₀ = v₁`, `E v₁ = v₀`, and `E v₀ = F v₁ = 0`.

* `WeightRep.slTwo_pairing`: the root datum with the weights `ℤ`, the root `2` and the coroot `1`.
* `WeightRep.vectorRep k q`: the vector representation.
* `WeightRep.vectorRep_E`, `WeightRep.vectorRep_F`, `WeightRep.mem_vectorRep_weight`: its operators
  and its weight spaces.

**A torus.** Without simple roots there are no operators `E_i` and `F_i`, and a weight
representation is a graded module.

* `WeightRep.noRoots`: the Cartan datum without simple roots.
* `WeightRep.torusRep k q w`: the module `kⁿ` whose basis vectors have the weights `w j`.
-/

universe u

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

/-- The root datum of `sl₂`: the weights are the integers, the simple root is `2` and the simple
coroot is the identity. -/
theorem slTwo_pairing : ∀ i j : Unit, (fun _ : Unit => AddMonoidHom.id ℤ) i
    ((fun _ : Unit => (2 : ℤ)) j) = (CartanDatum.rankOne 1 Nat.one_pos).cartan i j := fun _ _ => rfl

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The **vector representation** of quantum `sl₂`: the basis vectors of `k²` have the weights `1`
and `-1`, and `F` sends the first to the second, `E` the second to the first. -/
noncomputable def vectorRep : WeightRep slTwo_pairing k q where
  V := Fin 2 → k
  weight := coordDegree k ![1, -1]
  iSupIndep_weight := iSupIndep_coordDegree k _
  iSup_weight := iSup_coordDegree k _
  E _ := Matrix.toLin' !![0, 1; 0, 0]
  F _ := Matrix.toLin' !![0, 0; 1, 0]
  E_mem _ x v hv := by
    rw [mem_coordDegree, Fin.forall_fin_two] at hv ⊢
    refine ⟨fun hx => ?_, fun _ => by simp [Matrix.mulVec, dotProduct]⟩
    have h1 : v 1 = 0 := hv.2 fun h => hx (by simp at h ⊢; omega)
    simp [Matrix.mulVec, dotProduct, h1]
  F_mem _ x v hv := by
    rw [mem_coordDegree, Fin.forall_fin_two] at hv ⊢
    refine ⟨fun _ => by simp [Matrix.mulVec, dotProduct], fun hx => ?_⟩
    have h0 : v 0 = 0 := hv.1 fun h => hx (by simp at h ⊢; omega)
    simp [Matrix.mulVec, dotProduct, h0]
  lie_self _ x v hv := by
    rw [mem_coordDegree, Fin.forall_fin_two] at hv
    funext j
    fin_cases j
    · rcases eq_or_ne x 1 with rfl | hx
      · simp [dotProduct]
      · have h0 : v 0 = 0 := hv.1 fun h => hx h.symm
        simp [dotProduct, h0]
    · rcases eq_or_ne x (-1) with rfl | hx
      · simp [dotProduct, qInt_neg]
      · have h1 : v 1 = 0 := hv.2 fun h => hx h.symm
        simp [dotProduct, h1]
  lie_of_ne i j hij := (hij (Subsingleton.elim i j)).elim
  serre_E i j hij := (hij (Subsingleton.elim i j)).elim
  serre_F i j hij := (hij (Subsingleton.elim i j)).elim

/-- In the vector representation `E (a, b) = (b, 0)`. -/
theorem vectorRep_E (i : Unit) (v : Fin 2 → k) : (vectorRep k q).E i v = ![v 1, 0] := by
  change Matrix.toLin' !![0, 1; 0, 0] v = _
  funext j
  fin_cases j <;> simp [dotProduct]

/-- In the vector representation `F (a, b) = (0, a)`. -/
theorem vectorRep_F (i : Unit) (v : Fin 2 → k) : (vectorRep k q).F i v = ![0, v 0] := by
  change Matrix.toLin' !![0, 0; 1, 0] v = _
  funext j
  fin_cases j <;> simp [dotProduct]

/-- The vectors of weight `x` of the vector representation: the first coordinate is `0` unless
`x = 1`, and the second unless `x = -1`. -/
theorem mem_vectorRep_weight {x : ℤ} {v : Fin 2 → k} :
    v ∈ (vectorRep k q).weight x ↔ (1 ≠ x → v 0 = 0) ∧ (-1 ≠ x → v 1 = 0) :=
  Fin.forall_fin_two

/-- The Cartan datum without simple roots, that of a torus. -/
def noRoots : CartanDatum Empty where
  cartan := fun i => i.elim
  d := fun i => i.elim
  cartan_diag := fun i => i.elim
  cartan_nonpos := fun i => i.elim
  d_pos := fun i => i.elim
  symm := fun i => i.elim

/-- The weight representation `kⁿ` of a torus with the weights `w 0, …, w (n - 1)`. -/
def torusRep {X : Type*} [AddCommGroup X] {n : ℕ} (w : Fin n → X) :
    WeightRep (C := noRoots) (α := fun i : Empty => (i.elim : X)) (h := fun i => i.elim)
      (fun i => i.elim) k q where
  V := Fin n → k
  weight := coordDegree k w
  iSupIndep_weight := iSupIndep_coordDegree k w
  iSup_weight := iSup_coordDegree k w
  E i := i.elim
  F i := i.elim
  E_mem i := i.elim
  F_mem i := i.elim
  lie_self i := i.elim
  lie_of_ne i := i.elim
  serre_E i := i.elim
  serre_F i := i.elim

end Published3.QuantumGroup.WeightRep
