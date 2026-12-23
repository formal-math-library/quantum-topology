/-
The invariant in the normalisation of the Killing form for sums of the representations of odd
dimension of sl₂.
-/
import Canon.Lemmas.QuantumInvariant.EvenWeylSum
import Canon.Lemmas.QuantumInvariant.SixteenthBraiding
import Canon.Lemmas.QuantumGroup.UhStandardConj
import Canon.Lemmas.Algebra.Lie.Sl2IrreducibleBasis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The Killing normalised invariant of `sl₂` for sums of representations of odd dimension

For irreducible representations of `sl₂` of the dimensions `1, 3, …, 2 J - 1`, every value of
`QuantumInvariant.IsKillingWordValue` on their sum is the state sum of a braid word for the module
`V_0 ⊕ V_2 ⊕ … ⊕ V_(2 J - 2)` of quantum `sl₂` at `s = e^{h/16}`, all colours together: the
deformation of every summand is conjugate to the standard representation.

* `QuantumInvariant.evenStdRep`: the sum of the standard representations of `U_h(sl₂)`.
* `QuantumInvariant.exists_actionHom_conj_evenStdRep`: the conjugation.
* `QuantumInvariant.exists_eq_braidValue_of_isKillingWordValue_sum`: the comparison.
-/

open scoped Manifold Kronecker

open PowerSeries

noncomputable section

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue IsKillingWordValue IsKillingLinkValue

attribute [local instance 100] LieRing.ofAssociativeRing

section EvenStd

variable (C : CartanDatum (Fin 1)) {t : ℂ⟦X⟧} (i : Fin 1)
  (hu : t * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) = PowerSeries.C (16⁻¹ : ℂ))
  (ht : constantCoeff t ≠ 0) (J : ℕ)

/-- The sum of the standard representations of `U_h(sl₂)` of highest weights `0, 2, …, 2 J - 2`. -/
def evenStdRep :
    UhB ℂ C t →ₐ[ℂ⟦X⟧] Matrix (Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
      (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) ℂ⟦X⟧ :=
  Matrix.blockDiagonalAlgHom fun j : Fin J => UhB.stdRep ℂ C t (2 * (j : ℕ)) ht

/-- The weights of the basis of the sum of the standard representations. -/
def evenStdWeight (a : Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) : ℤ :=
  ((2 * (a.1 : ℕ) : ℕ) : ℤ) - 2 * ((a.2 : ℕ) : ℤ)

/-- `H` is the diagonal of the weights. -/
theorem evenStdRep_H :
    evenStdRep C ht J (UhB.H ℂ C t i) =
      Matrix.diagonal fun a => PowerSeries.C ((evenStdWeight J a : ℤ) : ℂ) := by
  simp only [evenStdRep, Matrix.blockDiagonalAlgHom_apply, UhB.stdRep_H, UhB.stdH,
    Matrix.blockDiagonal'_diagonal]
  rfl

include hu in
/-- The parameter `q_i` of `U_h(sl₂)` at `e^{h/16}` is `s ^ 2`. -/
theorem units_map_q_pow_d :
    Units.map ((HahnSeries.ofPowerSeries ℤ ℂ : ℂ⟦X⟧ →+* LaurentSeries ℂ) : ℂ⟦X⟧ →* LaurentSeries ℂ)
        (UhB.q ℂ t ^ C.d i) = sixteenthExp ^ 2 := by
  rw [← UhB.q_half_sq, hu, map_pow]
  rfl

include hu in
/-- `E` of the sum of the standard representations is `E` of the sum of the modules of odd
dimension. -/
theorem map_evenStdRep_E :
    (evenStdRep C ht J (UhB.E ℂ C t i)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J (Uq.E (LaurentSeries ℂ)
        (sixteenthExp ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) := by
  rw [evenStdRep, Matrix.blockDiagonalAlgHom_apply, evenWeylSum_apply,
    Matrix.blockDiagonal'_map _ _ (map_zero _)]
  congr 1
  funext j
  rw [UhB.stdRep_E, weylRep_E]
  ext1 a b
  rw [Matrix.map_apply, UhB.stdE_apply, Sl2Weyl.E_apply, apply_ite (HahnSeries.ofPowerSeries ℤ ℂ),
    map_zero, map_qInt, units_map_q_pow_d C i hu, Nat.cast_sub (Nat.le_of_lt_succ a.2)]

include hu in
/-- `F` of the sum of the standard representations is `F` of the sum of the modules of odd
dimension. -/
theorem map_evenStdRep_F :
    (evenStdRep C ht J (UhB.F ℂ C t i)).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J (Uq.F (LaurentSeries ℂ)
        (sixteenthExp ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) := by
  rw [evenStdRep, Matrix.blockDiagonalAlgHom_apply, evenWeylSum_apply,
    Matrix.blockDiagonal'_map _ _ (map_zero _)]
  congr 1
  funext j
  rw [UhB.stdRep_F, weylRep_F]
  ext1 a b
  rw [Matrix.map_apply, UhB.stdF_apply, Sl2Weyl.F_apply, apply_ite (HahnSeries.ofPowerSeries ℤ ℂ),
    map_zero, map_qInt, units_map_q_pow_d C i hu]

/-- `F ⊗ E` is nilpotent on the square of the sum of the standard representations. -/
theorem evenStdRep_F_kronecker_E_pow :
    (evenStdRep C ht J (UhB.F ℂ C t i) ⊗ₖ evenStdRep C ht J (UhB.E ℂ C t i)) ^ (2 * J + 1) =
      0 := by
  refine Matrix.pow_eq_zero_of_weight _ (fun x => 2 * J - (x.1.2 : ℕ)) (2 * J)
    (fun _ => Nat.sub_le _ _) fun x y hxy => ?_
  obtain ⟨⟨j, a⟩, x₂⟩ := x
  obtain ⟨⟨j', b⟩, y₂⟩ := y
  rw [Matrix.kroneckerMap_apply, evenStdRep, Matrix.blockDiagonalAlgHom_apply]
  by_cases hj : j = j'
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq, UhB.stdRep_F, UhB.stdF_apply, if_neg, zero_mul]
    intro h
    apply hxy
    have := a.2
    have := j.2
    simp only
    omega
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, zero_mul]

include hu in
/-- The R-matrix followed by the exchange of the factors, in the sum of the standard
representations, is the braiding of the sum of the modules of odd dimension. -/
theorem map_tensorRep_evenStdRep_rMatrixOp (hC : C.IsFiniteType) :
    ((Hadic.tensorRep ℂ (evenStdRep C ht J) (evenStdRep C ht J)
        (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      braiding (typeA 1) sixteenthExp (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J)
        (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J) [0] := by
  have hsum := isHighestWeightSum_evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J
    not_isOfFinOrder_sixteenthExp
  refine IsBraiding.unique (typeA 1) sixteenthExp _ sixteenthExp_index_pow_ne_one _ hsum
    (isBraiding_map_tensorRep_rMatrixOp C i hu (evenStdRep C ht J) (evenStdWeight J)
      (evenStdRep_H C i ht J) _ (evenWeylSum_K _ _ _) hC (map_evenStdRep_E C i hu ht J)
      (map_evenStdRep_F C i hu ht J) _ (evenStdRep_F_kronecker_E_pow C i ht J))
    (isBraiding_braiding (typeA 1) sixteenthExp sixteenthExp_index_pow_ne_one _ _ hsum [0]
      isLongestWord_typeA_one)

include hu in
/-- `K_{-2ρ}` of the sum of the standard representations is that of the sum of the modules of odd
dimension. -/
theorem map_evenStdRep_rootK :
    (evenStdRep C ht J (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)).map
        (HahnSeries.ofPowerSeries ℤ ℂ) =
      evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J (Uq.K (LaurentSeries ℂ)
        (sixteenthExp ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
        (-(typeA 1).twoRho)) := by
  have h : -C.twoRho = Finsupp.single i (-1 : ℤ) := Finsupp.ext fun a => by
    rw [Subsingleton.elim a i, Finsupp.neg_apply, C.twoRho_apply_rank_one i, Finsupp.single_eq_same]
  rw [h, UhB.rootK_lattice_single,
    map_K_eq_of_map_H_diagonal C i hu _ (evenStdWeight J) (evenStdRep_H C i ht J), evenWeylSum_K,
    Finsupp.neg_apply, twoRho_typeA_one]
  rfl

end EvenStd

section Classical

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

/-- The action of `U_h` through a representation of the enveloping algebra by matrices, read
through an isomorphism onto `U(g)⟦h⟧`. -/
def envelopeAction {I : Type} {C : CartanDatum I} {t : ℂ⟦X⟧} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (env : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Matrix κ κ ℂ)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)) :
    UhB ℂ C t →ₐ[ℂ⟦X⟧] Matrix κ κ ℂ⟦X⟧ :=
  (seriesMatrixHom κ).comp ((Hadic.FormalSeries.map env).comp ψ.toAlgHom)

/-- The coefficients of the action are the images of the coefficients. -/
theorem coeff_envelopeAction {I : Type} {C : CartanDatum I} {t : ℂ⟦X⟧} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (env : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Matrix κ κ ℂ)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (u : UhB ℂ C t) (a b : κ) (d : ℕ) :
    coeff d (envelopeAction env ψ u a b) =
      env (coeff d (Hadic.FormalSeries.toPowerSeries (ψ u))) a b := by
  change coeff d (seriesMatrix (Hadic.FormalSeries.map env (ψ u)) a b) = _
  rw [coeff_seriesMatrix, Hadic.FormalSeries.toPowerSeries_map, coeff_map]
  rfl

/-- Matrices of power series with constant entries on both sides act on the coefficients. -/
theorem coeff_map_C_mul_mul_map_C {κ : Type*} [Fintype κ] (P Q : Matrix κ κ ℂ)
    (M : Matrix κ κ ℂ⟦X⟧) (a b : κ) (d : ℕ) :
    coeff d ((P.map PowerSeries.C * M * Q.map PowerSeries.C) a b) =
      (P * M.map (coeff d) * Q) a b := by
  simp [Matrix.mul_apply, map_sum, Finset.sum_mul]

variable {J : Type*} [Fintype J] [DecidableEq J] {V : J → Type} [∀ j, AddCommGroup (V j)]
  [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)] (ρ : ∀ j, g →ₗ⁅ℂ⁆ Module.End ℂ (V j))
  {W : Type} [AddCommGroup W] [Module ℂ W] (Φ : W ≃ₗ[ℂ] ∀ j, V j)
  (ρsum : g →ₗ⁅ℂ⁆ Module.End ℂ W) (hsum : ∀ x v j, Φ (ρsum x v) j = ρ j x (Φ v j))
  {β : J → Type*} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
  (bs : ∀ j, Module.Basis (β j) ℂ (V j))

include hsum in
omit [∀ j, FiniteDimensional ℂ (V j)] in
/-- In the basis of a product, the enveloping algebra acts block diagonally. -/
theorem toMatrixAlgEquiv_piBasis_lift :
    (LinearMap.toMatrixAlgEquiv ((Pi.basis bs).map Φ.symm)).toAlgHom.comp
        (UniversalEnvelopingAlgebra.lift ℂ ρsum) =
      Matrix.blockDiagonalAlgHom fun j => (LinearMap.toMatrixAlgEquiv (bs j)).toAlgHom.comp
        (UniversalEnvelopingAlgebra.lift ℂ (ρ j)) := by
  refine UniversalEnvelopingAlgebra.hom_ext ℂ (LieHom.ext fun x => ?_)
  change LinearMap.toMatrixAlgEquiv ((Pi.basis bs).map Φ.symm)
      (UniversalEnvelopingAlgebra.lift ℂ ρsum (UniversalEnvelopingAlgebra.ι ℂ x)) =
    Matrix.blockDiagonal' fun j => LinearMap.toMatrixAlgEquiv (bs j)
      (UniversalEnvelopingAlgebra.lift ℂ (ρ j) (UniversalEnvelopingAlgebra.ι ℂ x))
  simp only [UniversalEnvelopingAlgebra.lift_ι_apply]
  ext ⟨j, a⟩ ⟨j', b⟩
  rw [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply, Pi.basis_repr, Pi.basis_apply, hsum,
    LinearEquiv.apply_symm_apply]
  by_cases h : j = j'
  · subst h
    rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq, LinearMap.toMatrixAlgEquiv_apply]
  · rw [Pi.single_eq_of_ne h, map_zero, map_zero, Finsupp.zero_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ h]

end Classical

section Conj

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {𝔥 : LieSubalgebra ℂ g} {C : CartanDatum (Fin 1)} {t : ℂ⟦X⟧}

omit [FiniteDimensional ℂ g] in
/-- In any basis the action is conjugate, by constant matrices, to the action of that basis. -/
theorem exists_reindex_actionHom_eq (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℂ W) :
    ∃ (ε : Fin (Module.finrank ℂ W) ≃ κ) (P : (Matrix κ κ ℂ⟦X⟧)ˣ), ∀ u,
      (actionHom σ ψ u).submatrix ε.symm ε.symm =
        P.val * envelopeAction ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u * P.inv := by
  let e₀ := Module.finBasis ℂ W
  let ε := e₀.indexEquiv b
  let e := e₀.reindex ε
  have hC : ∀ P Q : Matrix κ κ ℂ, P * Q = 1 →
      P.map (PowerSeries.C : ℂ →+* ℂ⟦X⟧) * Q.map PowerSeries.C = 1 := fun P Q h => by
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨ε, ⟨(e.toMatrix b).map PowerSeries.C, (b.toMatrix e).map PowerSeries.C,
    hC _ _ (e.toMatrix_mul_toMatrix_flip b), hC _ _ (b.toMatrix_mul_toMatrix_flip e)⟩,
    fun u => ?_⟩
  ext a a' d
  rw [coeff_map_C_mul_mul_map_C, Matrix.submatrix_apply]
  change coeff d (envelopeAction (envelopingMatrix σ) ψ u (ε.symm a) (ε.symm a')) = _
  rw [coeff_envelopeAction, show (envelopeAction ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u).map (coeff d) =
    LinearMap.toMatrix b b (UniversalEnvelopingAlgebra.lift ℂ σ
      (coeff d (Hadic.FormalSeries.toPowerSeries (ψ u)))) from
    Matrix.ext fun p q => by rw [Matrix.map_apply, coeff_envelopeAction]; rfl,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix, LinearMap.toMatrix_apply]
  simp [envelopingMatrix, LinearMap.toMatrixAlgEquiv_apply, e, e₀]

variable (C) in
omit [FiniteDimensional ℂ g] in
/-- The deformation of an irreducible representation of dimension `n + 1` is conjugate to the
standard representation, in a basis adapted to the generators. -/
theorem exists_envelopeAction_conj_stdRep (b : LieAlgebra.Basis (Fin 1) 𝔥) (i : Fin 1)
    (ht : constantCoeff t ≠ 0)
    {ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (hψ : IsLift b ψ) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W) {n : ℕ} (hdim : Module.finrank ℂ W = n + 1)
    (hirr : ∀ U : Submodule ℂ W, (∀ x, ∀ v ∈ U, σ x v ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ (β : Module.Basis (Fin (n + 1)) ℂ W) (T : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ⟦X⟧)ˣ),
      ∀ u, envelopeAction ((LinearMap.toMatrixAlgEquiv β).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u =
        T.val * UhB.stdRep ℂ C t n ht u * T.inv := by
  have hgen : LieSubalgebra.lieSpan ℂ g {b.e i, b.f i} = ⊤ := by
    rw [← b.span_ef, Set.range_unique, Set.range_unique, Subsingleton.elim default i]
    rfl
  obtain ⟨β, hβh, hβf⟩ := (b.sl2 i).exists_basis_toMatrix_of_irreducible hgen σ hdim hirr
  have h0 : ∀ (u : UhB ℂ C t) (x : g),
      constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ u)) = UniversalEnvelopingAlgebra.ι ℂ x →
      (envelopeAction ((LinearMap.toMatrixAlgEquiv β).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ u).map constantCoeff =
        LinearMap.toMatrix β β (σ x) := fun u x hu => by
    ext a a'
    rw [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_envelopeAction,
      coeff_zero_eq_constantCoeff_apply, hu]
    simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  obtain ⟨T, hT⟩ := UhB.exists_stdRep_conj ht i
    (envelopeAction ((LinearMap.toMatrixAlgEquiv β).toAlgHom.comp
      (UniversalEnvelopingAlgebra.lift ℂ σ)) ψ)
    (by rw [h0 _ _ (hψ.2.2 i), hβh, UhB.map_constantCoeff_stdH])
    (by
      rw [h0 _ _ (hψ.2.1 i), hβf]
      ext a a'
      rw [Matrix.map_apply, Matrix.of_apply, UhB.stdF_apply, apply_ite constantCoeff,
        UhB.constantCoeff_qInt_q_pow, map_zero, Int.cast_natCast])
  exact ⟨β, T, hT⟩

variable {J : ℕ} {V : Fin J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, FiniteDimensional ℂ (V j)] (ρ : ∀ j, g →ₗ⁅ℂ⁆ Module.End ℂ (V j))
  (hirr : ∀ j, ∀ U : Submodule ℂ (V j), (∀ x, ∀ v ∈ U, ρ j x v ∈ U) → U = ⊥ ∨ U = ⊤)
  (hdim : ∀ j, Module.finrank ℂ (V j) = 2 * (j : ℕ) + 1)
  (Φ : W ≃ₗ[ℂ] ∀ j, V j)
  (ρsum : g →ₗ⁅ℂ⁆ Module.End ℂ W) (hsum : ∀ x v j, Φ (ρsum x v) j = ρ j x (Φ v j))

include hirr hdim hsum in
omit [FiniteDimensional ℂ g] in
/-- The deformation of a sum of irreducible representations of odd dimensions is conjugate to the
sum of the standard representations. -/
theorem exists_actionHom_conj_evenStdRep (b : LieAlgebra.Basis (Fin 1) 𝔥) (i : Fin 1)
    (ht : constantCoeff t ≠ 0)
    {ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g)}
    (hψ : IsLift b ψ) :
    ∃ (ε : Fin (Module.finrank ℂ W) ≃ Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
      (T : (Matrix (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) (Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
        ℂ⟦X⟧)ˣ),
      (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ ε).toAlgHom.comp (actionHom ρsum ψ) =
        (conjAlgHom T).comp (evenStdRep C ht J) := by
  choose β T hT using fun j => exists_envelopeAction_conj_stdRep C b i ht hψ (ρ j) (hdim j)
    (hirr j)
  obtain ⟨ε, P, hP⟩ := exists_reindex_actionHom_eq ρsum ψ ((Pi.basis β).map Φ.symm)
  let D : (Matrix (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) (Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
      ℂ⟦X⟧)ˣ :=
    ⟨Matrix.blockDiagonal' fun j => (T j).val, Matrix.blockDiagonal' fun j => (T j).inv,
      by
        rw [← Matrix.blockDiagonal'_mul, show (fun j => (T j).val * (T j).inv) = 1 from
          funext fun j => (T j).val_inv, Matrix.blockDiagonal'_one],
      by
        rw [← Matrix.blockDiagonal'_mul, show (fun j => (T j).inv * (T j).val) = 1 from
          funext fun j => (T j).inv_val, Matrix.blockDiagonal'_one]⟩
  refine ⟨ε, P * D, AlgHom.ext fun u => ?_⟩
  change (actionHom ρsum ψ u).submatrix ε.symm ε.symm =
    (P * D).val * evenStdRep C ht J u * (P * D).inv
  rw [hP, toMatrixAlgEquiv_piBasis_lift ρ Φ ρsum hsum β,
    show envelopeAction (Matrix.blockDiagonalAlgHom fun j =>
        (LinearMap.toMatrixAlgEquiv (β j)).toAlgHom.comp
          (UniversalEnvelopingAlgebra.lift ℂ (ρ j))) ψ u =
      D.val * evenStdRep C ht J u * D.inv from ?_]
  · change P.val * _ * P.inv = P.val * D.val * _ * (D.inv * P.inv)
    simp only [Matrix.mul_assoc]
  change _ = Matrix.blockDiagonal' (fun j => (T j).val) *
    Matrix.blockDiagonal' (fun j : Fin J => UhB.stdRep ℂ C t (2 * (j : ℕ)) ht u) *
    Matrix.blockDiagonal' (fun j => (T j).inv)
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  simp only [← hT]
  ext ⟨j, a⟩ ⟨j', a'⟩ d
  rw [coeff_envelopeAction, Matrix.blockDiagonalAlgHom_apply]
  by_cases h : j = j'
  · subst h
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, coeff_envelopeAction]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.blockDiagonal'_apply_ne _ _ _ h, map_zero]

omit [FiniteDimensional ℂ g] in
/-- When the action is conjugate to the sum of the standard representations, the trace of a word
is that of the sum of the modules of odd dimension. -/
theorem trace_eq_of_conj_evenStdRep
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (hC : C.IsFiniteType) (i : Fin 1)
    (hu : t * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) = PowerSeries.C (16⁻¹ : ℂ))
    (ht : constantCoeff t ≠ 0)
    (ε : Fin (Module.finrank ℂ W) ≃ Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
    (T : (Matrix (Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) (Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
      ℂ⟦X⟧)ˣ)
    (hT : (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ ε).toAlgHom.comp (actionHom σ ψ) =
      (conjAlgHom T).comp (evenStdRep C ht J)) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (powOp (actionMatrix σ ψ (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)) *
        wordOp (braidingMatrix σ ψ (UhB.rMatrixOp ℂ C t hC [i])) w :
      Matrix (Fin n → Fin (Module.finrank ℂ W)) (Fin n → Fin (Module.finrank ℂ W))
        (LaurentSeries ℂ)).trace =
      (powOp (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J
          (Uq.K (LaurentSeries ℂ) (sixteenthExp ^ (typeA 1).index)
            (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))) *
        wordOp (braiding (typeA 1) sixteenthExp
          (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J)
          (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J) [0]) w :
      Matrix (Fin n → Σ j : Fin J, Fin (2 * (j : ℕ) + 1))
        (Fin n → Σ j : Fin J, Fin (2 * (j : ℕ) + 1)) (LaurentSeries ℂ)).trace := by
  rw [← map_evenStdRep_rootK C i hu ht J, ← map_tensorRep_evenStdRep_rMatrixOp C i hu ht J hC]
  set φ := HahnSeries.ofPowerSeries ℤ ℂ
  set R := UhB.rMatrixOp ℂ C t hC [i]
  set K₀ : UhB ℂ C t := ((UhB.rootK ℂ C t (-C.twoRho) : (UhB ℂ C t)ˣ) : UhB ℂ C t)
  have hTinv : T.inv.map φ * T.val.map φ = 1 := by
    rw [← Matrix.map_mul, T.inv_val]
    simp
  have h3 := tensorRep_comp (actionHom σ ψ) (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ ε).toAlgHom
    (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ (ε.prodCongr ε)).toAlgHom (fun M N => rfl)
  rw [hT, tensorRep_comp (evenStdRep C ht J) (conjAlgHom T) (conjSquare T)
    (conjSquare_kronecker T)] at h3
  have hb : (braidingMatrix σ ψ R).submatrix (Prod.map ε.symm ε.symm)
      (Prod.map ε.symm ε.symm) = ((conjSquare T (Hadic.tensorRep ℂ (evenStdRep C ht J)
        (evenStdRep C ht J) R)).submatrix Prod.swap id).map φ := by
    rw [← AlgHom.comp_apply, h3, AlgHom.comp_apply, ← seriesMatrix_pairMatrix_completedTensorMap]
    rfl
  have hg : (actionMatrix σ ψ K₀).submatrix ε.symm ε.symm =
      (conjAlgHom T (evenStdRep C ht J K₀)).map φ := by
    rw [← AlgHom.comp_apply, ← hT]
    rfl
  rw [← trace_powOp_mul_wordOp_submatrix ε.symm, hb, hg]
  refine (trace_powOp_mul_wordOp_conj (T := T.val.map φ) (T' := T.inv.map φ) hTinv ?_ ?_ ?_ w).symm
  · rw [← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    change _ = T.val * _ * T.inv * T.val
    rw [Matrix.mul_assoc _ T.inv, T.inv_val, Matrix.mul_one]
  · rw [← map_ofPowerSeries_kronecker, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun M => M.map φ) (conjSquare_submatrix_swap_mul T _).symm
  · rw [map_tensorRep_evenStdRep_rMatrixOp C i hu ht J hC]
    exact (braiding_exchange_and_isUnit (typeA 1) sixteenthExp _ sixteenthExp_index_pow_ne_one
      (isHighestWeightSum_evenWeylSum _ _ J not_isOfFinOrder_sixteenthExp) [0]
      isLongestWord_typeA_one).2

end Conj

variable {J : ℕ} {V : Fin J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  [∀ j, FiniteDimensional ℂ (V j)] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- **The Killing normalised invariant of a sum of irreducible representations of `sl₂` of odd
dimensions** is the state sum, over all colours, of the sum of the modules of odd dimension of
quantum `sl₂` at `s = e^{h/16}`. -/
theorem exists_eq_braidValue_of_isKillingWordValue_sum
    (ρ : ∀ j, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (V j))
    (hirr : ∀ j, ∀ U : Submodule ℂ (V j), (∀ x, ∀ v ∈ U, ρ j x v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hdim : ∀ j, Module.finrank ℂ (V j) = 2 * (j : ℕ) + 1)
    (Φ : W ≃ₗ[ℂ] ∀ j, V j)
    (ρsum : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hsum : ∀ x v j, Φ (ρsum x v) j = ρ j x (Φ v j)) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingWordValue ρsum L x) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → ReshetikhinTuraev.Component w),
      Braid.IsFramedClosure w L e ∧
        HahnSeries.ofPowerSeries ℤ ℂ x =
          IsLinkValue.braidValue (typeA 1) sixteenthExp
            (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J) (evenWeylColour J)
            (braiding (typeA 1) sixteenthExp
              (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J)
              (evenWeylSum sixteenthExp sixteenthExp_pow_four_ne_one J) [0]) w
            (fun _ _ => 1) := by
  obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, ew, hw, hxw⟩ := hx
  have hsub := b.sl_two_subsingleton
  obtain rfl : r = 1 := by
    have h1 : r ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.2 hsub
    have := i.pos
    omega
  obtain rfl := hw₀.eq_singleton i
  have hu : UhB.killingParameter b C i * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) =
      PowerSeries.C (16⁻¹ : ℂ) := by
    rw [UhB.killingParameter, b.sl_two_killingForm_h i, ← map_mul]
    congr 1
    have : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [map_div₀, map_natCast, map_ofNat]
    field_simp
    norm_num
  have ht := constantCoeff_parameter_ne_zero C i hu
  obtain ⟨ε, T, hT⟩ := exists_actionHom_conj_evenStdRep ρ hirr hdim Φ ρsum hsum b i ht hψ
  refine ⟨n, w, ew, hw,
    (hxw.trans (trace_eq_of_conj_evenStdRep ψ ρsum hC i hu ht ε T hT w)).trans ?_⟩
  unfold IsLinkValue.braidValue Matrix.trace
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply, Finset.prod_eq_one fun j _ => by split_ifs <;> rfl, one_mul]

end QuantumInvariant

end
