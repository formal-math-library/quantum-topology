/-
The matrix of the differentials of a complex of free modules in bases of its terms.
-/
import Canon.Lemmas.Torsion.ContractionTorsion.Unique

/-!
# The matrix of the differentials of a based complex

For a complex `C` of modules over a ring `S` with bases `b n` of its terms and a ring
homomorphism `f : S → R` to a commutative ring, `HomologicalComplex.totalMatrix C b f` is the
matrix over `R` of all the differentials.  It has square zero, for a chain complex it lowers
degrees by one, and a rescaling of the basis vectors by units of `S` conjugates it by a diagonal
matrix.

## Main results

* `Module.Basis.repr_of_apply_eq_units_smul`: coordinates in a rescaled basis over a ring that
  need not be commutative.
* `HomologicalComplex.totalMatrix_mul_totalMatrix`: the matrix has square zero.
* `HomologicalComplex.totalMatrix_of_apply_eq_units_smul`: the matrix in rescaled bases.
* `ChainComplex.totalMatrix_shiftsDegree`: the matrix lowers degrees by one.
-/

universe v

namespace Module.Basis

variable {ι S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- The coordinates of a vector in a basis rescaled by units `v i`, over a ring that need not
be commutative: the coordinate at `i` is multiplied on the right by `(v i)⁻¹`. -/
theorem repr_of_apply_eq_units_smul (b b' : Module.Basis ι S M) (v : ι → Sˣ)
    (h : ∀ i, b' i = v i • b i) (m : M) (i : ι) :
    b'.repr m i = b.repr m i * ((v i)⁻¹ : Sˣ) := by
  classical
  have key : (Finsupp.lapply i ∘ₗ b'.repr.toLinearMap : M →ₗ[S] S) =
      LinearMap.toSpanSingleton S S (((v i)⁻¹ : Sˣ) : S) ∘ₗ Finsupp.lapply i ∘ₗ
        b.repr.toLinearMap := by
    refine b.ext fun j => ?_
    have hbj : b j = (((v j)⁻¹ : Sˣ) : S) • b' j := by
      rw [h, ← Units.smul_def, inv_smul_smul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
      LinearMap.toSpanSingleton_apply, repr_self, smul_eq_mul]
    rw [hbj, map_smul, repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  exact congrArg (fun φ => φ m) key

end Module.Basis

namespace HomologicalComplex

open CategoryTheory

variable {S : Type*} [Ring S] {R : Type*} [CommRing R] {α : Type*} {c : ComplexShape α}
  (C : HomologicalComplex (ModuleCat.{v} S) c) {ι : α → Type*}
  (b : ∀ n, Module.Basis (ι n) S (C.X n)) (f : S →+* R)

/-- The entries of the matrix of the differentials of a complex. -/
theorem totalMatrix_apply (x y : Σ n, ι n) :
    C.totalMatrix b f x y = f ((b x.1).repr ((C.d y.1 x.1).hom (b y.1 y.2)) x.2) :=
  rfl

/-- The matrix of the differentials of a complex, with coefficients in a commutative ring, has
square zero. -/
theorem totalMatrix_mul_totalMatrix [Fintype (Σ n, ι n)] :
    C.totalMatrix b f * C.totalMatrix b f = 0 := by
  classical
  have : ∀ n, Finite (ι n) := fun n => Finite.of_injective (Sigma.mk n) sigma_mk_injective
  let _ : ∀ n, Fintype (ι n) := fun n => Fintype.ofFinite _
  ext x z
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have key : ∀ m, ∑ i : ι m, C.totalMatrix b f x ⟨m, i⟩ * C.totalMatrix b f ⟨m, i⟩ z = 0 := by
    intro m
    have h0 : (C.d m x.1).hom ((C.d z.1 m).hom (b z.1 z.2)) = 0 := by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.d_comp_d]
      rfl
    rw [← (b m).sum_repr ((C.d z.1 m).hom (b z.1 z.2)), map_sum] at h0
    have h2 := congrArg (fun w => f ((b x.1).repr w x.2)) h0
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_mul, map_zero, Finsupp.zero_apply] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have huniv : (Finset.univ : Finset (Σ n, ι n)) =
      ((Finset.univ : Finset (Σ n, ι n)).image Sigma.fst).sigma fun _ => Finset.univ := by
    ext ⟨n, i⟩
    simp only [Finset.mem_univ, Finset.mem_sigma, Finset.mem_image, true_and, and_true,
      true_iff]
    exact ⟨⟨n, i⟩, rfl⟩
  rw [huniv, Finset.sum_sigma]
  exact Finset.sum_eq_zero fun m _ => key m

/-- The matrix of the differentials of a complex in bases rescaled by units `v n i`: the entry
in the row of `x` and the column of `y` is multiplied by `f (v y)` and divided by `f (v x)`. -/
theorem totalMatrix_of_apply_eq_units_smul (b' : ∀ n, Module.Basis (ι n) S (C.X n))
    (v : ∀ n, ι n → Sˣ) (h : ∀ n i, b' n i = v n i • b n i) (x y : Σ n, ι n) :
    C.totalMatrix b' f x y = ↑(Units.map (f : S →* R) (v x.1 x.2))⁻¹ * C.totalMatrix b f x y *
      ↑(Units.map (f : S →* R) (v y.1 y.2)) := by
  rw [totalMatrix_apply, totalMatrix_apply,
    Module.Basis.repr_of_apply_eq_units_smul (b x.1) (b' x.1) (v x.1) (h x.1), h, Units.smul_def,
    map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_mul, ← map_inv,
    Units.coe_map, Units.coe_map]
  simp only [MonoidHom.coe_coe]
  ring

end HomologicalComplex

namespace ChainComplex

variable {S : Type*} [Ring S] {R : Type*} [CommRing R]
  (C : ChainComplex (ModuleCat.{v} S) ℕ) {ι : ℕ → Type*}
  (b : ∀ n, Module.Basis (ι n) S (C.X n)) (f : S →+* R)

/-- The matrix of the differentials of a chain complex lowers degrees by one. -/
theorem totalMatrix_shiftsDegree :
    Matrix.ShiftsDegree (fun x : Σ n, ι n => (x.1 : ℤ)) (-1) (C.totalMatrix b f) := by
  intro x y h
  by_contra hne
  apply h
  have hrel : ¬ (ComplexShape.down ℕ).Rel y.1 x.1 := by
    rw [ComplexShape.down_Rel]
    intro h'
    apply hne
    change (x.1 : ℤ) = (y.1 : ℤ) + -1
    rw [← h']
    push_cast
    ring
  rw [HomologicalComplex.totalMatrix_apply, C.shape _ _ hrel]
  simp

end ChainComplex
