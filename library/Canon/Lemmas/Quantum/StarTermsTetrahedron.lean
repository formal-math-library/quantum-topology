import Canon.Quantum.ToricCodeSchema
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.HamiltonianSchema
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.SiteString
import Canon.Lemmas.Quantum.SurfaceComplex
import Canon.Lemmas.Triangulation.SimplexBoundary

/-!
# The star terms of the toric code, and the boundary of the tetrahedron

The toric code without its plaquette terms is the Hamiltonian schema with the term `-A_v` at
each vertex `v`, for the star operator `A_v`, on qubits placed on the edges. Its ground states
are the states fixed by every star operator. On a complex with a triangle this ground space is
degenerate, and the plaquette operator of the triangle tells two ground states apart: it is a
product of Pauli operators `σᶻ` that commutes with every star operator and carries the uniform
superposition of all bit strings to a ground state orthogonal to it.

On the boundary of the tetrahedron any two vertices are joined by an edge. So the disk of radius
`0` about a vertex contains no edge, and the disk of every radius `r ≥ 1` contains all six edges.

## Main results

* `Quantum.siteDisk_two_zero`: no edge lies in the disk of radius `0` about a vertex.
* `Quantum.exists_matrix_forall_exists_inner_ne`: a subspace with a vector `ψ` whose image under
  a product of Pauli operators `σᶻ` in a region lies in the subspace and is orthogonal to `ψ`
  carries an operator of the region that is no multiple of the identity on it.
* `Quantum.HamiltonianSchema.toricCode.mem_groundSpace_neg_sum_starOp`: the ground space of the
  star terms.
* `Quantum.HamiltonianSchema.toricCode.exists_matrix_forall_exists_inner_ne_starSchema`: the
  ground space of the star terms is told apart on every region that contains the edges of a
  triangle.
* `Quantum.siteDisk_simplexBoundary`: the disks of radius `r ≥ 1` on the boundary of the
  tetrahedron.
-/

namespace Quantum

section Strings

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform superposition of all bit strings is orthogonal to its image under a product of
Pauli operators `σᶻ` over a nonempty set of qubits. -/
theorem inner_uniform_pauliZString_uniform (b : ι → ZMod 2) (e : ι) (he : b e = 1) :
    inner ℂ (WithLp.toLp 2 fun _ : ι → ZMod 2 => (1 : ℂ))
      (pauliZString b (WithLp.toLp 2 fun _ : ι → ZMod 2 => (1 : ℂ))) = 0 := by
  have hsum : ∑ x : ι → ZMod 2, (if b ⬝ᵥ x = 0 then (1 : ℂ) else -1) = 0 := by
    have h := Fintype.sum_equiv (Equiv.addRight (Pi.single e (1 : ZMod 2)))
      (fun x : ι → ZMod 2 => if b ⬝ᵥ x = 0 then (1 : ℂ) else -1)
      (fun x : ι → ZMod 2 => -(if b ⬝ᵥ x = 0 then (1 : ℂ) else -1)) (fun x => by
        have hx : b ⬝ᵥ (x + Pi.single e 1) = b ⬝ᵥ x + 1 := by
          rw [dotProduct_add, dotProduct_single, he, mul_one]
        rw [Equiv.coe_addRight, hx]
        rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b ⬝ᵥ x) with h | h <;>
          simp [h, (by decide : (1 : ZMod 2) + 1 = 0)])
    rw [Finset.sum_neg_distrib] at h
    linear_combination (1 / 2 : ℂ) * h
  rw [PiLp.inner_apply, ← hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pauliZString_apply]
  simp

/-- A subspace `G` of a register of qubits is told apart by an operator of the region `S` when
it contains a non-zero vector `ψ` and its image under a product of Pauli operators `σᶻ` over
qubits of `S`, and the two are orthogonal: for that operator `O = M ⊗ Id` no complex number `z`
satisfies `⟪ψ, O φ⟫ = z ⟪ψ, φ⟫` for all `ψ`, `φ` in `G`. -/
theorem exists_matrix_forall_exists_inner_ne (S : Finset ι)
    (G : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod 2))) (b : ι → ZMod 2)
    (hb : ∀ i, i ∉ S → b i = 0) (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (hψ : ψ ∈ G) (hψ0 : ψ ≠ 0)
    (hZ : pauliZString b ψ ∈ G) (horth : inner ℂ ψ (pauliZString b ψ) = 0) :
    ∃ M : Matrix (S → ZMod 2) (S → ZMod 2) ℂ, ∀ z : ℂ, ∃ ψ ∈ G, ∃ φ ∈ G,
      inner ℂ ψ (localOpOn (L := fun _ : ι => ZMod 2) S M φ) ≠ z * inner ℂ ψ φ := by
  refine ⟨(Matrix.toEuclideanCLM (n := S → ZMod 2) (𝕜 := ℂ)).symm
    (pauliZString fun i : S => b i), fun z => ?_⟩
  rw [SiteString.localOpOn_symm_pauliZString S b hb]
  have hn : ((‖ψ‖ : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.2 hψ0)
  by_cases hz : z = 0
  · refine ⟨pauliZString b ψ, hZ, ψ, hψ, ?_⟩
    rw [hz, zero_mul, inner_self_eq_norm_sq_to_K, norm_pauliZString_apply]
    exact hn
  · refine ⟨ψ, hψ, ψ, hψ, ?_⟩
    rw [horth, inner_self_eq_norm_sq_to_K]
    exact (mul_ne_zero hz hn).symm

end Strings

/-- A sum of terms `0 - A s` and of terms `0 + 0 B p`, each a real combination of the identity
and one operator, is minus the sum of the `A s`. -/
theorem sum_zero_smul_one_add_neg_one_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {σ π : Type*} [Fintype σ] [Fintype π] (A : σ → E →L[ℂ] E)
    (B : π → E →L[ℂ] E) :
    ∑ s, ((0 : ℝ) • (1 : E →L[ℂ] E) + (-1 : ℝ) • A s) +
        ∑ p, ((0 : ℝ) • (1 : E →L[ℂ] E) + (0 : ℝ) • B p) = -∑ s, (((1 : ℝ) : ℂ)) • A s := by
  simp only [zero_smul, zero_add, add_zero, neg_smul, one_smul, Finset.sum_neg_distrib,
    Finset.sum_const_zero, Complex.ofReal_one]

section Complex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- No edge lies in the disk of radius `0` about a vertex: an edge has two vertices, and only
the vertex itself is at distance `0`. -/
theorem siteDisk_two_zero (v : Fin n) : siteDisk {2} K v 0 = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
  have h2 : (t : Finset (Fin n)).card = 2 := (mem_sites.1 t.2).2
  have hsub : (t : Finset (Fin n)) ⊆ {v} := fun x hx => by
    have h0 := mem_siteDisk.1 ht x hx
    rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at h0
    exact Finset.mem_singleton.2 h0.symm
  have h1 := Finset.card_le_card hsub
  rw [h2, Finset.card_singleton] at h1
  omega

namespace HamiltonianSchema.toricCode

/-- The toric code without its plaquette terms: the Hamiltonian schema on qubits placed on the
edges with the term `-A_v` at each vertex `v`, for the star operator `A_v`. -/
noncomputable abbrev starSchema : HamiltonianSchema 2 {2} := schema 0 (-1) 0 0

/-- The Hamiltonian of the star terms on a triangulation of a closed surface is minus the sum
of the star operators. -/
theorem starSchema_hamiltonian (hK : IsSurfaceComplex K) :
    starSchema.hamiltonian K = -∑ v, (((1 : ℝ) : ℂ)) • starOp K v :=
  (schema_hamiltonian K hK 0 (-1) 0 0).trans (sum_zero_smul_one_add_neg_one_smul _ _)

/-- The uniform superposition of all bit strings on the edges is fixed by every star
operator. -/
theorem starOp_uniform (v : Fin n) :
    starOp K v (WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ)) =
      WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ) :=
  (pauliXString_apply_eq_self_iff _ _).2 fun _ => rfl

/-- The uniform superposition of all bit strings on the edges is not zero. -/
theorem uniform_ne_zero :
    (WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ)) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2) => ψ.ofLp 0) h)

/-- A star operator preserves the norm. -/
theorem norm_starOp_apply (v : Fin n) (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2)) :
    ‖starOp K v ψ‖ = ‖ψ‖ :=
  norm_pauliXString_apply _ ψ

/-- The ground states of minus the sum of the star operators are the states fixed by every star
operator. -/
theorem mem_groundSpace_neg_sum_starOp (ψ : EuclideanSpace ℂ (sites {2} K → ZMod 2)) :
    ψ ∈ groundSpace (-∑ v, (((1 : ℝ) : ℂ)) • starOp K v) ↔ ∀ v, starOp K v ψ = ψ := by
  have h := groundSpace_neg_sum_smul (fun _ : Fin n => (1 : ℝ)) (fun _ => one_pos) (starOp K)
    (norm_starOp_apply K) (fun _ => star_pauliXString _)
    ⟨WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ), uniform_ne_zero K, starOp_uniform K⟩
  exact Set.ext_iff.1 h ψ

/-- The plaquette operator of a triangle carries the uniform superposition to a state fixed by
every star operator: a triangle and the edges at a vertex have an even number of edges in
common, so the two operators commute. -/
theorem starOp_plaquetteOp_uniform (f : sites {3} K) (v : Fin n) :
    starOp K v (plaquetteOp K f (WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ))) =
      plaquetteOp K f (WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ)) := by
  have hcomm : starOp K v * plaquetteOp K f = plaquetteOp K f * starOp K v :=
    (commute_pauliXString_pauliZString
      ((dotProduct_comm _ _).trans (boundary_dotProduct_star K f v))).eq
  have h1 := DFunLike.congr_fun hcomm (WithLp.toLp 2 fun _ : sites {2} K → ZMod 2 => (1 : ℂ))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, starOp_uniform] at h1
  exact h1

/-- A triangle of a complex has an edge. -/
theorem exists_edge_subset (f : sites {3} K) :
    ∃ e : sites {2} K, (e : Finset (Fin n)) ⊆ f := by
  have hf := mem_sites.1 f.2
  have hf3 : (f : Finset (Fin n)).card = 3 := hf.2
  obtain ⟨a, b, c, hab, -, -, hfabc⟩ := Finset.card_eq_three.1 hf3
  have hsub : ({a, b} : Finset (Fin n)) ⊆ f := by
    rw [hfabc]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 hx]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  exact ⟨⟨{a, b}, mem_sites.2 ⟨subset_mem_faces hf.1 hsub (Finset.insert_nonempty _ _),
    Finset.card_pair hab⟩⟩, hsub⟩

/-- On a complex with a triangle `f`, the space of the states fixed by every star operator is
told apart on every region `S` that contains the three edges of `f`, by the plaquette operator
of `f`. -/
theorem exists_matrix_forall_exists_inner_ne_neg_sum_starOp (f : sites {3} K)
    (S : Finset (sites {2} K)) (hS : ∀ e : sites {2} K, (e : Finset (Fin n)) ⊆ f → e ∈ S) :
    ∃ M : Matrix (S → ZMod 2) (S → ZMod 2) ℂ, ∀ z : ℂ,
      ∃ ψ ∈ groundSpace (-∑ v, (((1 : ℝ) : ℂ)) • starOp K v),
        ∃ φ ∈ groundSpace (-∑ v, (((1 : ℝ) : ℂ)) • starOp K v),
          inner ℂ ψ (localOpOn (L := fun _ : sites {2} K => ZMod 2) S M φ) ≠
            z * inner ℂ ψ φ := by
  classical
  obtain ⟨e, he⟩ := exists_edge_subset K f
  exact exists_matrix_forall_exists_inner_ne S
    (groundSpace (-∑ v, (((1 : ℝ) : ℂ)) • starOp K v))
    (fun e : sites {2} K => if (e : Finset (Fin n)) ⊆ f then 1 else 0)
    (fun e heS => if_neg fun hef => heS (hS e hef)) (WithLp.toLp 2 fun _ => 1)
    ((mem_groundSpace_neg_sum_starOp K _).2 (starOp_uniform K)) (uniform_ne_zero K)
    ((mem_groundSpace_neg_sum_starOp K _).2 (starOp_plaquetteOp_uniform K f))
    (inner_uniform_pauliZString_uniform _ e (if_pos he))

/-- On a triangulation `K` of a closed surface, with a triangle `f`, the ground space of the star
terms is told apart on every
region `S` that contains the three edges of `f`: for the plaquette operator `O` of `f`, an
operator of the region, no complex number `z` satisfies `⟪ψ, O φ⟫ = z ⟪ψ, φ⟫` for all ground
states `ψ`, `φ`. The plaquette operator carries the uniform superposition, a ground state, to a
ground state orthogonal to it. -/
theorem exists_matrix_forall_exists_inner_ne_starSchema (hK : IsSurfaceComplex K)
    (f : sites {3} K)
    (S : Finset (sites {2} K)) (hS : ∀ e : sites {2} K, (e : Finset (Fin n)) ⊆ f → e ∈ S) :
    ∃ M : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ z : ℂ,
      ∃ ψ ∈ groundSpace (starSchema.hamiltonian K),
        ∃ φ ∈ groundSpace (starSchema.hamiltonian K),
          inner ℂ ψ (localOpOn (L := fun _ : sites {2} K => Fin 2) S M φ) ≠ z * inner ℂ ψ φ := by
  have key := exists_matrix_forall_exists_inner_ne_neg_sum_starOp K f S hS
  rw [← starSchema_hamiltonian K hK] at key
  exact key

/-- The star terms have a non-zero ground state on every triangulation of a closed surface. -/
theorem groundSpace_starSchema_ne_bot (hK : IsSurfaceComplex K) :
    groundSpace (starSchema.hamiltonian K) ≠ ⊥ := by
  rw [starSchema_hamiltonian K hK]
  exact fun h => uniform_ne_zero K ((Submodule.eq_bot_iff _).1 h _
    ((mem_groundSpace_neg_sum_starOp K _).2 (starOp_uniform K)))

end HamiltonianSchema.toricCode

end Complex

section Tetrahedron

open AbstractSimplicialComplex

/-- On the boundary of the tetrahedron any two vertices are equal or joined by an edge. -/
theorem edist_simplexBoundary_le_one (v w : Fin 4) :
    (skeleton (simplexBoundaryB 2)).edist v w ≤ 1 := by
  refine edist_le_one_of_mem_faces (s := {v, w})
    (mem_faces_simplexBoundary.2 ⟨Finset.insert_nonempty _ _, fun h => ?_⟩)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h4 := congrArg Finset.card h
  rw [Finset.card_univ, Fintype.card_fin] at h4
  have h2 := Finset.card_le_two (a := v) (b := w)
  omega

/-- On the boundary of the tetrahedron the disk of radius `r ≥ 1` about a vertex contains every
site. -/
theorem siteDisk_simplexBoundary (c : Set ℕ) (v : Fin 4) {r : ℕ} (hr : 1 ≤ r) :
    siteDisk c (simplexBoundaryB 2) v r = Finset.univ :=
  Finset.eq_univ_of_forall fun _ => mem_siteDisk.2 fun x _ =>
    (edist_simplexBoundary_le_one v x).trans (by exact_mod_cast hr)

/-- A triangle of the boundary of the tetrahedron. -/
theorem exists_triangle_simplexBoundary : Nonempty (sites {3} (simplexBoundaryB 2)) := by
  refine ⟨⟨Finset.univ.erase 0, mem_sites.2 ⟨erase_univ_mem_faces_simplexBoundary 0, ?_⟩⟩⟩
  exact card_erase_univ (n := 2) 0

end Tetrahedron

end Quantum
