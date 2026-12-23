import Canon.LinearAlgebra.Basis.Elementary
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Module.Basis.Sanity

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a nontrivial ring, a family containing the zero element of `M` is linearly
dependent, i.e. not linearly independent.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(i).
Catalogue: nt-def-linearly-dependent-set. -/
theorem not_linearIndependent_of_eq_zero [Nontrivial R] {ι : Type*} (v : ι → M) (i : ι)
    (hi : v i = 0) : ¬ LinearIndependent R v :=
  fun hv => hv.ne_zero i hi

/-- Over a nontrivial ring, a family with a repeated entry, `v i = v j` with `i ≠ j`, is linearly
dependent, i.e. not linearly independent.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(i).
Catalogue: nt-def-linearly-dependent-set. -/
theorem not_linearIndependent_of_eq [Nontrivial R] {ι : Type*} (v : ι → M) {i j : ι}
    (hij : i ≠ j) (h : v i = v j) : ¬ LinearIndependent R v :=
  fun hv => hij (hv.injective h)

/-- Degenerate case: over the zero ring every family is linearly independent, so no family is
dependent; the nontriviality hypothesis of the two dependence checks above is necessary.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(i).
Catalogue: nt-def-linearly-dependent-set. -/
theorem linearIndependent_of_subsingleton_ring [Subsingleton R] {ι : Type*} (v : ι → M) :
    LinearIndependent R v :=
  linearIndependent_of_subsingleton

/-- The empty family of elements of any `R`-module is linearly independent.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(ii).
Catalogue: nt-def-linearly-independent-set. -/
theorem linearIndependent_fin_zero (v : Fin 0 → M) : LinearIndependent R v :=
  linearIndependent_empty_type

/-- Over a nontrivial ring, the family `x, x` with a repeated entry is not linearly independent.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(ii).
Catalogue: nt-def-linearly-independent-set. -/
theorem not_linearIndependent_fin_two_self [Nontrivial R] (x : M) :
    ¬ LinearIndependent R ![x, x] :=
  fun hv => (by decide : (0 : Fin 2) ≠ 1) (hv.injective rfl)

/-- The empty family spans the trivial submodule `{0_M}`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(iii).
Catalogue: nt-def-spanning-set. -/
theorem coe_span_range_fin_zero (v : Fin 0 → M) :
    (Submodule.span R (Set.range v) : Set M) = {0} := by
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.bot_coe]

/-- Degenerate case: the empty family spans `M` if and only if `M` is the zero module.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(iii).
Catalogue: nt-def-spanning-set. -/
theorem span_range_fin_zero_eq_top_iff (v : Fin 0 → M) :
    Submodule.span R (Set.range v) = ⊤ ↔ Subsingleton M := by
  rw [Set.range_eq_empty, Submodule.span_empty]
  exact ⟨fun h => ⟨fun x y => by
      have hx : x ∈ (⊥ : Submodule R M) := h ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule R M) := h ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      rw [hx, hy]⟩,
    fun _ => Subsingleton.elim _ _⟩

/-- The standard family `e₁, …, eₙ` of coordinate tuples of `R^n` is linearly independent
and spans `R^n`, so it is a basis in the source's sense, and it is the family of Mathlib's
standard basis `Pi.basisFun R (Fin n)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(iv).
See more: Webb, *A Course in Finite Group Representation Theory*, §7.1, prose.
Catalogue: nt-def-basis-of-a-module. -/
theorem stdFamily_isBasis (n : ℕ) :
    LinearIndependent R (fun i : Fin n => (Pi.single i 1 : Fin n → R)) ∧
      Submodule.span R (Set.range fun i : Fin n => (Pi.single i 1 : Fin n → R)) = ⊤ ∧
      ⇑(Pi.basisFun R (Fin n)) = fun i : Fin n => (Pi.single i 1 : Fin n → R) := by
  have h : ⇑(Pi.basisFun R (Fin n)) = fun i : Fin n => (Pi.single i 1 : Fin n → R) :=
    funext (Pi.basisFun_apply R (Fin n))
  refine ⟨?_, ?_, h⟩
  · rw [← h]; exact (Pi.basisFun R (Fin n)).linearIndependent
  · rw [← h]; exact (Pi.basisFun R (Fin n)).span_eq

/-- Degenerate case: the zero module has a basis indexed by `Fin 0`, the empty basis.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.4, Definition 13.13(iv).
See more: Webb, *A Course in Finite Group Representation Theory*, §7.1, prose.
Catalogue: nt-def-basis-of-a-module. -/
theorem nonempty_basis_fin_zero_of_subsingleton [Subsingleton M] :
    Nonempty (Module.Basis (Fin 0) R M) :=
  ⟨Module.Basis.empty M⟩

/-- The coordinate vector of the basis element `bᵢ` is `Row_i(I)`, the `i`th row of the
identity matrix.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered.
Catalogue: nt-def-coordinate-vector. -/
theorem equivFun_self_eq_row_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (i : ι) : b.equivFun (b i) = (1 : Matrix ι ι R) i := by
  funext j
  rw [Module.Basis.equivFun_self, Matrix.one_apply]

/-- The inverse of the coordinate map is Shoup's isomorphism `ε : (c₁, …, c_m) ↦ Σ cᵢ bᵢ`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §14.2, unnumbered.
Catalogue: nt-def-coordinate-vector. -/
theorem equivFun_symm_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R M) (c : ι → R) :
    b.equivFun.symm c = ∑ i, c i • b i :=
  b.equivFun_symm_apply c

/-- A finite-dimensional vector space has dimension `0` if and only if it is the zero
space `{0_V}`, i.e. every vector is `0`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.5, Definition 13.21.
Catalogue: nt-def-dimension-of-a-vector-space. -/
theorem finrank_eq_zero_iff_forall_eq_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] : Module.finrank F V = 0 ↔ ∀ x : V, x = 0 := by
  rw [Module.finrank_zero_iff]
  exact ⟨fun _ x => Subsingleton.elim x 0, fun h => ⟨fun x y => (h x).trans (h y).symm⟩⟩

/-- The dimension of `F^n = Fin n → F` is `n`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.5, Definition 13.21.
Catalogue: nt-def-dimension-of-a-vector-space. -/
theorem finrank_fin_fun_eq {F : Type*} [Field F] (n : ℕ) : Module.finrank F (Fin n → F) = n :=
  Module.finrank_fin_fun F

/-- Junk value: Mathlib's `finrank` is `0` on a vector space that is not finite-dimensional, so
every use of `Module.finrank` in Shoup's sense must carry `[Module.Finite F V]`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*,
§13.5, Definition 13.21.
Catalogue: nt-def-dimension-of-a-vector-space. -/
theorem finrank_eq_zero_of_not_finite {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (h : ¬ Module.Finite F V) : Module.finrank F V = 0 :=
  Module.finrank_of_not_finite h

end Module.Basis.Sanity
