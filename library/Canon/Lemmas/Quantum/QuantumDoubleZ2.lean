import Canon.Lemmas.Quantum.GroundSpace
import Canon.Quantum.KitaevModel
import Canon.Quantum.ToricCodeSchema
import Canon.Lemmas.Quantum.KitaevModel
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.HamiltonianSchema

/-!
# The quantum double model of `ℤ/2` is the toric code

Kitaev's quantum double model of the group with two elements on a triangulation `T` lives on the
labellings of the edges of `T` by the group, and the toric code on the bit strings indexed by
the edges of the complex of `T`. Reading the generator of the group as the bit `1` identifies
the two Hilbert spaces. Under this identification a gauge transformation by the generator at a
vertex flips the bits of the edges at the vertex, so the vertex term `A(v)` becomes the projector
`(1 + A_v) / 2` of the star operator; the holonomy around a triangle is the sum of the bits of
its three edges, so the face term `B(f)` becomes the projector `(1 + B_f) / 2` of the plaquette
operator. The orientations of the edges and of the triangles play no role, since every element
of the group is its own inverse.

## Main definitions

* `Quantum.QuantumDouble.edgeEquiv`, `Quantum.QuantumDouble.triangleEquiv`: the edges and the
  triangles of a triangulation as sites of its complex.
* `Quantum.QuantumDouble.bitsIsometry`: the identification of the two Hilbert spaces.

## Main results

* `Quantum.groundEnergy_eq_of_intertwine`, `Quantum.mem_groundSpace_iff_of_intertwine`: an
  isomorphism that intertwines two operators preserves the ground energy and, when it is
  isometric, the ground states.
* `Quantum.QuantumDouble.bitsIsometry_vertexTerm`, `Quantum.QuantumDouble.bitsIsometry_faceTerm`:
  the vertex and face terms are the projectors of the star and plaquette operators.
* `Quantum.QuantumDouble.bitsIsometry_quantumDoubleHamiltonian`: the Hamiltonian of the quantum
  double model of `ℤ/2` is the quantum-double Hamiltonian in Pauli form.
* `Quantum.QuantumDouble.bitsIsometry_mem_groundSpace_iff`: the two models have the same ground
  states.
-/

namespace Quantum

section Intertwine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- Two operators intertwined by a linear isomorphism have the same eigenvalues. -/
theorem hasEigenvalue_iff_of_intertwine (U : E ≃ₗ[ℂ] F) (H : E →L[ℂ] E) (H' : F →L[ℂ] F)
    (h : ∀ ψ, U (H ψ) = H' (U ψ)) (μ : ℂ) :
    Module.End.HasEigenvalue (H' : F →ₗ[ℂ] F) μ ↔ Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) μ := by
  constructor
  · intro hμ
    obtain ⟨φ, hφ⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := U.symm φ)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => hφ.2 ((U.symm.map_eq_zero_iff).mp h0)⟩
    apply U.injective
    rw [ContinuousLinearMap.coe_coe, h, U.apply_symm_apply, map_smul, U.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.mp hφ.1
  · intro hμ
    obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := U ψ)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h0 => hψ.2 ((U.map_eq_zero_iff).mp h0)⟩
    have h1 : H ψ = μ • ψ := Module.End.mem_eigenspace_iff.mp hψ.1
    rw [ContinuousLinearMap.coe_coe, ← h, h1, map_smul]

/-- Two operators intertwined by a linear isomorphism have the same ground energy. -/
theorem groundEnergy_eq_of_intertwine (U : E ≃ₗ[ℂ] F) (H : E →L[ℂ] E) (H' : F →L[ℂ] F)
    (h : ∀ ψ, U (H ψ) = H' (U ψ)) : groundEnergy H' = groundEnergy H := by
  unfold groundEnergy
  congr 1
  ext μ
  exact hasEigenvalue_iff_of_intertwine U H H' h μ

/-- An isometric isomorphism of `ℂ^ι` onto `ℂ^κ` that intertwines two operators carries the
ground states of the first onto the ground states of the second. -/
theorem mem_groundSpace_iff_of_intertwine {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H' : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (h : ∀ ψ, U (H ψ) = H' (U ψ))
    (ψ : EuclideanSpace ℂ ι) : U ψ ∈ groundSpace H' ↔ ψ ∈ groundSpace H := by
  by_cases hH : IsSelfAdjoint H
  · rw [mem_groundSpace_iff ((isSelfAdjoint_iff_of_intertwine U H H' h).mpr hH),
      mem_groundSpace_iff hH, groundEnergy_eq_of_intertwine U.toLinearEquiv H H' h, ← h,
      ← map_smul, U.injective.eq_iff]
  · rw [groundSpace_of_not_isSelfAdjoint hH,
      groundSpace_of_not_isSelfAdjoint (mt (isSelfAdjoint_iff_of_intertwine U H H' h).mp hH),
      Submodule.mem_bot, Submodule.mem_bot, map_eq_zero_iff U U.injective]

end Intertwine

namespace QuantumDouble

open HamiltonianSchema TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The edges of a triangulation are the sites with two vertices of its complex. -/
def edgeEquiv : T.Simplex 1 ≃ sites {2} T.complex :=
  Equiv.subtypeEquivRight fun _ => by rw [mem_sites]; exact Iff.rfl

/-- The triangles of a triangulation are the sites with three vertices of its complex. -/
def triangleEquiv : T.Simplex 2 ≃ sites {3} T.complex :=
  Equiv.subtypeEquivRight fun _ => by rw [mem_sites]; exact Iff.rfl

/-- The labellings of the edges by the group with two elements are the bit strings on the
edges: the generator is the bit `1`. -/
def bitsEquiv : (T.Simplex 1 → Multiplicative (ZMod 2)) ≃ (sites {2} T.complex → ZMod 2) :=
  (edgeEquiv T).arrowCongr Multiplicative.toAdd

/-- The isometry between the Hilbert space of the quantum double model of the group with two
elements and the Hilbert space of the qubits on the edges, which sends the basis vector of a
labelling to the basis vector of its bit string. -/
noncomputable def bitsIsometry :
    EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (sites {2} T.complex → ZMod 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitsEquiv T)

/-- The coefficient of the image of a vector at a bit string is its coefficient at the labelling
with this bit string. -/
theorem bitsIsometry_apply (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2)))
    (y : sites {2} T.complex → ZMod 2) :
    (bitsIsometry T ψ).ofLp y = ψ.ofLp ((bitsEquiv T).symm y) :=
  rfl

/-- The labelling with a given bit string. -/
theorem bitsEquiv_symm_apply (y : sites {2} T.complex → ZMod 2) (e : T.Simplex 1) :
    (bitsEquiv T).symm y e = Multiplicative.ofAdd (y (edgeEquiv T e)) :=
  rfl

/-- The bit string of a labelling. -/
theorem bitsEquiv_apply (x : T.Simplex 1 → Multiplicative (ZMod 2)) (e : T.Simplex 1) :
    bitsEquiv T x (edgeEquiv T e) = Multiplicative.toAdd (x e) := by
  simp [bitsEquiv, Equiv.arrowCongr]

/-! ### Stars -/

/-- The vertices of an edge are the vertex where it starts and the vertex where it ends. -/
theorem mem_edge_iff (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) (v : Fin T.numVertices) :
    v ∈ e.1 ↔ v = tail rev e ∨ v = head rev e := by
  have hr : Set.range e.vertex = e.1 := Finset.range_orderEmbOfFin e.1 e.2.2
  have h : v ∈ e.1 ↔ ∃ i, e.vertex i = v := by
    rw [← Finset.mem_coe, ← hr]
    rfl
  rw [h, Fin.exists_fin_two]
  unfold tail head
  cases rev e <;> simp [eq_comm, or_comm]

/-- Flipping the bits of the edges at a vertex is the gauge transformation by the generator of
the group with two elements at this vertex. -/
theorem bitsEquiv_symm_add_star (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (y : sites {2} T.complex → ZMod 2) :
    (bitsEquiv T).symm (y + fun e : sites {2} T.complex =>
        if v ∈ (e : Finset (Fin T.numVertices)) then (1 : ZMod 2) else 0) =
      act rev v (Multiplicative.ofAdd (1 : ZMod 2)) ((bitsEquiv T).symm y) := by
  funext e
  have hmem := mem_edge_iff T rev e v
  have hv : ((edgeEquiv T e : sites {2} T.complex) : Finset (Fin T.numVertices)) = e.1 := rfl
  unfold act
  simp only [bitsEquiv_symm_apply, Pi.add_apply]
  rw [hv]
  by_cases h1 : v = tail rev e
  · rw [if_pos h1, if_pos (hmem.mpr (Or.inl h1)), ofAdd_add, mul_comm]
  · rw [if_neg h1]
    by_cases h2 : v = head rev e
    · rw [if_pos h2, if_pos (hmem.mpr (Or.inr h2)), ofAdd_add]
      congr 1
    · rw [if_neg h2, if_neg fun h => (hmem.mp h).elim h1 h2, add_zero]

/-- The relabelling carries the vertex term of the quantum double model of the group with two
elements to the projector `(1 + A_v) / 2` of the star operator of the toric code. -/
theorem bitsIsometry_vertexTerm (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    bitsIsometry T (vertexTerm rev v ψ) =
      ((1 / 2 : ℝ) • (1 + toricCode.starOp T.complex v)) (bitsIsometry T ψ) := by
  have hu : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
    decide
  have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
  ext y
  rw [bitsIsometry_apply, vertexTerm_apply, hu, Finset.sum_pair (by decide), act_one, hc]
  simp only [smul_apply, add_apply, one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply,
    toricCode.starOp, pauliXString_apply, bitsIsometry_apply]
  rw [bitsEquiv_symm_add_star T rev, Complex.real_smul]
  push_cast
  ring

/-! ### Plaquettes -/

/-- A sum over the edges of a triangle, written out. -/
theorem sum_ite_subset (f : T.Simplex 2) {M : Type*} [AddCommMonoid M] (g : T.Simplex 1 → M) :
    ∑ e : T.Simplex 1, (if e.1 ⊆ f.1 then g e else 0) =
      g (f.edge 0 1 (by decide)) + g (f.edge 1 2 (by decide)) + g (f.edge 0 2 (by decide)) := by
  classical
  have h01 : f.vertex 0 ≠ f.vertex 1 := f.vertex.injective.ne (by decide)
  have h02 : f.vertex 0 ≠ f.vertex 2 := f.vertex.injective.ne (by decide)
  have h12 : f.vertex 1 ≠ f.vertex 2 := f.vertex.injective.ne (by decide)
  have hr : Set.range f.vertex = f.1 := Finset.range_orderEmbOfFin f.1 f.2.2
  have hmemf : ∀ i, f.vertex i ∈ f.1 := fun i => Finset.orderEmbOfFin_mem _ _ _
  have hsub : ∀ e : T.Simplex 1, e.1 ⊆ f.1 ↔
      e = f.edge 0 1 (by decide) ∨ e = f.edge 1 2 (by decide) ∨ e = f.edge 0 2 (by decide) := by
    intro e
    constructor
    · intro he
      obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.mp e.2.2
      have hmem : ∀ w ∈ e.1, ∃ i, f.vertex i = w := by
        intro w hw
        have hw' : w ∈ Set.range f.vertex := by
          rw [hr]
          exact he hw
        exact hw'
      have ha : a ∈ e.1 := by
        rw [hE]
        exact Finset.mem_insert_self _ _
      have hb : b ∈ e.1 := by
        rw [hE]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      obtain ⟨i, rfl⟩ := hmem a ha
      obtain ⟨j, rfl⟩ := hmem b hb
      have hE' := hE.trans (Finset.pair_comm _ _)
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hab
        | exact Or.inl (Subtype.ext hE)
        | exact Or.inl (Subtype.ext hE')
        | exact Or.inr (Or.inl (Subtype.ext hE))
        | exact Or.inr (Or.inl (Subtype.ext hE'))
        | exact Or.inr (Or.inr (Subtype.ext hE))
        | exact Or.inr (Or.inr (Subtype.ext hE'))
    · rintro (rfl | rfl | rfl) <;> intro w hw <;>
        rcases Finset.mem_insert.mp hw with rfl | hw <;>
        first
        | exact hmemf _
        | (rw [Finset.mem_singleton.mp hw]; exact hmemf _)
  have d1 : f.edge 0 1 (by decide) ≠ f.edge 1 2 (by decide) := by
    intro h
    have h' : ({f.vertex 0, f.vertex 1} : Finset _) = {f.vertex 1, f.vertex 2} :=
      congrArg Subtype.val h
    have h0 : f.vertex 0 ∈ ({f.vertex 1, f.vertex 2} : Finset _) :=
      h' ▸ Finset.mem_insert_self _ _
    simp [h01, h02] at h0
  have d2 : f.edge 0 1 (by decide) ≠ f.edge 0 2 (by decide) := by
    intro h
    have h' : ({f.vertex 0, f.vertex 1} : Finset _) = {f.vertex 0, f.vertex 2} :=
      congrArg Subtype.val h
    have h0 : f.vertex 1 ∈ ({f.vertex 0, f.vertex 2} : Finset _) :=
      h' ▸ Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    simp [h01.symm, h12] at h0
  have d3 : f.edge 1 2 (by decide) ≠ f.edge 0 2 (by decide) := by
    intro h
    have h' : ({f.vertex 1, f.vertex 2} : Finset _) = {f.vertex 0, f.vertex 2} :=
      congrArg Subtype.val h
    have h0 : f.vertex 1 ∈ ({f.vertex 0, f.vertex 2} : Finset _) :=
      h' ▸ Finset.mem_insert_self _ _
    simp [h01.symm, h12] at h0
  have hfilter : (Finset.univ.filter fun e : T.Simplex 1 => e.1 ⊆ f.1) =
      {f.edge 0 1 (by decide), f.edge 1 2 (by decide), f.edge 0 2 (by decide)} := by
    ext e
    rw [Finset.mem_filter, hsub]
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_insert, Finset.sum_pair d3, add_assoc]
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact fun h => h.elim d1 d2

/-- For the group with two elements the holonomy around a triangle is trivial exactly when the
bit string has an even number of bits `1` on the edges of the triangle. -/
theorem upHolonomy_eq_one_iff (rev : T.Simplex 1 → Bool)
    (x : T.Simplex 1 → Multiplicative (ZMod 2)) (f : T.Simplex 2) :
    upHolonomy rev x f = 1 ↔
      (fun e : sites {2} T.complex => if (e : Finset (Fin T.numVertices)) ⊆
        (triangleEquiv T f : sites {3} T.complex) then (1 : ZMod 2) else 0) ⬝ᵥ bitsEquiv T x = 0 := by
  have hinv : ∀ g : Multiplicative (ZMod 2), g⁻¹ = g := by decide
  have hup : ∀ e : T.Simplex 1, upLabel rev x e = x e := by
    intro e
    unfold upLabel
    split_ifs
    · exact hinv _
    · rfl
  have hsum : (fun e : sites {2} T.complex => if (e : Finset (Fin T.numVertices)) ⊆
        (triangleEquiv T f : sites {3} T.complex) then (1 : ZMod 2) else 0) ⬝ᵥ bitsEquiv T x =
      ∑ e : T.Simplex 1, (if e.1 ⊆ f.1 then Multiplicative.toAdd (x e) else 0) := by
    rw [dotProduct]
    refine (Fintype.sum_equiv (edgeEquiv T) _ _ fun e => ?_).symm
    rw [bitsEquiv_apply]
    have hv : ((edgeEquiv T e : sites {2} T.complex) : Finset (Fin T.numVertices)) = e.1 := rfl
    have hf : ((triangleEquiv T f : sites {3} T.complex) : Finset (Fin T.numVertices)) = f.1 := rfl
    rw [hv, hf, ite_mul, one_mul, zero_mul]
  rw [hsum, sum_ite_subset, upHolonomy, hup, hup, hup, hinv, ← toAdd_mul, ← toAdd_mul,
    toAdd_eq_zero]

/-- The relabelling carries the face term of the quantum double model of the group with two
elements to the projector `(1 + B_f) / 2` of the plaquette operator of the toric code. -/
theorem bitsIsometry_faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    bitsIsometry T (faceTerm o rev f ψ) =
      ((1 / 2 : ℝ) • (1 + toricCode.plaquetteOp T.complex (triangleEquiv T f)))
        (bitsIsometry T ψ) := by
  ext y
  have hiff : holonomy o rev ((bitsEquiv T).symm y) f = 1 ↔
      (fun e : sites {2} T.complex => if (e : Finset (Fin T.numVertices)) ⊆
        (triangleEquiv T f : sites {3} T.complex) then (1 : ZMod 2) else 0) ⬝ᵥ y = 0 := by
    rw [holonomy_eq_one_iff, upHolonomy_eq_one_iff, Equiv.apply_symm_apply]
  rw [bitsIsometry_apply, faceTerm_apply]
  simp only [smul_apply, add_apply, one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply,
    toricCode.plaquetteOp, pauliZString_apply, bitsIsometry_apply]
  by_cases h : (fun e : sites {2} T.complex => if (e : Finset (Fin T.numVertices)) ⊆
      (triangleEquiv T f : sites {3} T.complex) then (1 : ZMod 2) else 0) ⬝ᵥ y = 0
  · rw [if_pos (hiff.mpr h), if_pos h, one_mul, Complex.real_smul]
    push_cast
    ring
  · rw [if_neg fun h' => h (hiff.mp h'), if_neg h, zero_mul, Complex.real_smul]
    ring

/-! ### The Hamiltonian -/

/-- **The quantum double model of the group with two elements is the toric code**: the
relabelling of the basis carries the Hamiltonian of Kitaev's model to the quantum-double
Hamiltonian in Pauli form, the sum of the projectors of the star and plaquette operators. -/
theorem bitsIsometry_quantumDoubleHamiltonian (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    bitsIsometry T (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2)) ψ) =
      toricCode.doubleHamiltonian T.complex (bitsIsometry T ψ) := by
  simp only [quantumDoubleHamiltonian, toricCode.doubleHamiltonian, sub_apply, neg_apply,
    sum_apply, map_sub, map_neg, map_sum, bitsIsometry_vertexTerm, bitsIsometry_faceTerm]
  congr 1
  exact Fintype.sum_equiv (triangleEquiv T) _ _ fun f => rfl

/-- The quantum double model of the group with two elements and the quantum-double Hamiltonian
in Pauli form have the same ground energy. -/
theorem groundEnergy_doubleHamiltonian_eq (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) :
    groundEnergy (toricCode.doubleHamiltonian T.complex) =
      groundEnergy (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2))) :=
  groundEnergy_eq_of_intertwine (bitsIsometry T).toLinearEquiv _ _
    (bitsIsometry_quantumDoubleHamiltonian T o rev)

/-- The relabelling carries the ground states of the quantum double model of the group with two
elements onto the ground states of the quantum-double Hamiltonian in Pauli form. -/
theorem bitsIsometry_mem_groundSpace_iff (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → Multiplicative (ZMod 2))) :
    bitsIsometry T ψ ∈ groundSpace (toricCode.doubleHamiltonian T.complex) ↔
      ψ ∈ groundSpace (quantumDoubleHamiltonian T o rev (Multiplicative (ZMod 2))) :=
  mem_groundSpace_iff_of_intertwine (bitsIsometry T) _ _
    (bitsIsometry_quantumDoubleHamiltonian T o rev) ψ

end QuantumDouble

end Quantum
