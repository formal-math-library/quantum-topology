/-
The class of base changes of lattice modules of the restricted quantum group: closure under
tensor products, duals, direct sums and isomorphisms.
-/
import Canon.Lemmas.Tilting.Ribbon.LatticeBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedTensorBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedDualBaseChange
import Canon.Lemmas.QuantumGroup.RestrictedDualFinite
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.Tilting.Representation

/-!
# The class of base changes of lattice modules

The modules of the restricted quantum group at `q = s ^ D`, over a field `k` of characteristic
zero, that are base changes of lattice modules (`QuantumGroup.RestrictedUq.IsLatticeBaseChange`)
are of type 1, and they form a class closed under tensor products, duals, direct sums and
isomorphisms, which contains the zero module.

* `map_laurentT`, `map_laurentT_zpow`: the evaluation `T ↦ s` on the powers of `T`.
* `laurentT_index_pow_ne_one`: in finite type `T ^ D` is not a root of unity of `ℚ[T, T⁻¹]`.
* `isLatticeBaseChange_of_basis`: the lattice may be any free module with a basis indexed by a
  finite type.
* `IsLatticeBaseChange.isTypeOne`: they are of type 1.
* `IsLatticeBaseChange.tensorRep`, `IsLatticeBaseChange.dualRep`,
  `IsLatticeBaseChange.prodRep`, `isLatticeBaseChange_of_subsingleton`,
  `IsLatticeBaseChange.of_linearEquiv`: the closure properties.
-/

universe u

namespace QuantumGroup.RestrictedUq

open TensorProduct Module

section Matrices

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The matrix of an endomorphism in a reindexed basis is the reindexed matrix. -/
theorem toMatrixAlgEquiv_reindex (b : Basis ι R M) (e : ι ≃ ι') (f : Module.End R M) :
    LinearMap.toMatrixAlgEquiv (b.reindex e) f =
      (LinearMap.toMatrixAlgEquiv b f).submatrix e.symm e.symm := by
  ext i j
  rw [Matrix.submatrix_apply, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply,
    Basis.reindex_apply, Basis.repr_reindex_apply]

/-- The matrix of an endomorphism `g`, in the image of a basis under a linear equivalence that
intertwines an endomorphism `f` with `g`, is the matrix of `f` in the basis. -/
theorem toMatrixAlgEquiv_map (b : Basis ι R M) (e : M ≃ₗ[R] N) {f : Module.End R M}
    {g : Module.End R N} (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) :
    LinearMap.toMatrixAlgEquiv (b.map e) g = LinearMap.toMatrixAlgEquiv b f := by
  ext i j
  have h1 : g (e (b j)) = e (f (b j)) := (LinearMap.congr_fun h (b j)).symm
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_apply, Basis.map_apply, h1,
    Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- The matrix of a direct sum of two endomorphisms, in the direct sum of two bases, is block
diagonal. -/
theorem toMatrixAlgEquiv_prodMap (b : Basis ι R M) (c : Basis ι' R N) (f : Module.End R M)
    (g : Module.End R N) :
    LinearMap.toMatrixAlgEquiv (b.prod c) (f.prodMap g) =
      Matrix.fromBlocks (LinearMap.toMatrixAlgEquiv b f) 0 0 (LinearMap.toMatrixAlgEquiv c g) :=
  LinearMap.toMatrix_prodMap b c f g

end Matrices

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- The evaluation `T ↦ s` sends the unit `T` of `ℚ[T, T⁻¹]` to `s`. -/
theorem map_laurentT : Units.map (laurentEvalAt s : LaurentPolynomial ℚ →* k) laurentT = s := by
  ext
  simp [laurentT, laurentEvalAt]

/-- The evaluation `T ↦ s` sends the power `T ^ z` to `s ^ z`. -/
theorem map_laurentT_zpow (z : ℤ) :
    Units.map (laurentEvalAt s : LaurentPolynomial ℚ →* k) (laurentT ^ z) = s ^ z := by
  rw [map_zpow, map_laurentT]

/-- `T ^ D` is not a root of unity in `ℚ[T, T⁻¹]`, for a Cartan datum of finite type
(`D = C.index ≠ 0`). -/
theorem laurentT_index_pow_ne_one (hC : C.IsFiniteType) (n : ℕ) (hn : n ≠ 0) :
    (laurentT ^ C.index) ^ n ≠ 1 := by
  intro h
  have h1 := congrArg (Units.map (laurentEvalAt (Units.mk0 (2 : ℚ) two_ne_zero) :
    LaurentPolynomial ℚ →* ℚ)) h
  rw [map_pow, map_laurentT_zpow, map_one, ← zpow_natCast, ← zpow_mul] at h1
  have h2 := congrArg Units.val h1
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one] at h2
  have h3 := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).1 h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hC.det_cartan_pos.ne' h4
  · exact hn (by exact_mod_cast h4)

variable {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

variable {C s}
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- A module with a basis `b`, indexed by a finite type, in which the matrices of the `1 ⊗ u`,
`u` in Lusztig's integral form, are the images under `T ↦ s` of their matrices on a module of
type 1 over `ℚ[T, T⁻¹]` with a basis `b₀` indexed by the same type, is a base change of a
lattice module. -/
theorem isLatticeBaseChange_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι] {U₀ : Type*}
    [AddCommGroup U₀] [Module (LaurentPolynomial ℚ) U₀]
    {ρ₀ : RestrictedUq (RootDatum.rootLattice C) (LaurentPolynomial ℚ) (laurentT ^ C.index)
      →ₐ[LaurentPolynomial ℚ] Module.End (LaurentPolynomial ℚ) U₀}
    (b₀ : Basis ι (LaurentPolynomial ℚ) U₀) (b : Basis ι k U) (hρ₀ : IsTypeOne ρ₀)
    (hb : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ k (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀
          (ρ₀ (ofLusztigForm _ (LaurentPolynomial ℚ) (laurentT ^ C.index) u))).map
          (laurentEvalAt s)) :
    IsLatticeBaseChange C s ρ := by
  have hid : Units.map ((RingHom.id (LaurentPolynomial ℚ) : LaurentPolynomial ℚ →+*
      LaurentPolynomial ℚ) : LaurentPolynomial ℚ →* LaurentPolynomial ℚ) (laurentT ^ C.index) =
      laurentT ^ C.index := Units.ext rfl
  have h1 := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C)
    (RingHom.id (LaurentPolynomial ℚ)) hid ρ₀ (b₀.reindex (Fintype.equivFin ι))
  refine ⟨Fintype.card ι, baseChangeRep (RootDatum.rootLattice C)
    (RingHom.id (LaurentPolynomial ℚ)) hid ρ₀ (b₀.reindex (Fintype.equivFin ι)),
    b.reindex (Fintype.equivFin ι), isTypeOne_of_baseChange hid h1 hρ₀, fun u => ?_⟩
  rw [h1, toMatrixAlgEquiv_reindex, toMatrixAlgEquiv_reindex, hb]
  rfl

/-- A base change of a lattice module is of type 1. -/
theorem IsLatticeBaseChange.isTypeOne (h : IsLatticeBaseChange C s ρ) : IsTypeOne ρ := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := h
  exact isTypeOne_of_baseChange (map_laurentT_zpow s C.index) hb hρ₀

/-- The tensor product of two lattice base changes is one. -/
theorem IsLatticeBaseChange.tensorRep (hρ : IsLatticeBaseChange C s ρ)
    (hσ : IsLatticeBaseChange C s σ) : IsLatticeBaseChange C s (Hopf.tensorRep ρ σ) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  exact isLatticeBaseChange_of_basis
    ((Pi.basisFun (LaurentPolynomial ℚ) (Fin n)).tensorProduct
      (Pi.basisFun (LaurentPolynomial ℚ) (Fin m)))
    (b.tensorProduct c) (isTypeOne_tensorRep hρ₀ hσ₀)
    (toMatrixAlgEquiv_tensorRep_of_baseChange _ _ (map_laurentT_zpow s C.index) hb hc)

/-- The dual of a lattice base change is one. -/
theorem IsLatticeBaseChange.dualRep (hρ : IsLatticeBaseChange C s ρ) :
    IsLatticeBaseChange C s (Hopf.dualRep ρ) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  exact isLatticeBaseChange_of_basis (Pi.basisFun (LaurentPolynomial ℚ) (Fin n)).dualBasis
    b.dualBasis hρ₀.dualRep_of_finite (toMatrixAlgEquiv_dualRep_of_baseChange _ _ hb)

/-- The direct sum of two lattice base changes is one. -/
theorem IsLatticeBaseChange.prodRep (hρ : IsLatticeBaseChange C s ρ)
    (hσ : IsLatticeBaseChange C s σ) : IsLatticeBaseChange C s (Hopf.prodRep ρ σ) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  refine isLatticeBaseChange_of_basis
    ((Pi.basisFun (LaurentPolynomial ℚ) (Fin n)).prod
      (Pi.basisFun (LaurentPolynomial ℚ) (Fin m)))
    (b.prod c) (hρ₀.prod hσ₀) fun u => ?_
  rw [Hopf.prodRep_apply, Hopf.prodRep_apply, toMatrixAlgEquiv_prodMap,
    toMatrixAlgEquiv_prodMap, Matrix.fromBlocks_map, hb, hc,
    Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

/-- A module on a space with one point is a base change of a lattice module, of rank `0`. -/
theorem isLatticeBaseChange_of_subsingleton [Subsingleton U] : IsLatticeBaseChange C s ρ :=
  ⟨0, (Algebra.ofId _ _).comp (Bialgebra.counitAlgHom (LaurentPolynomial ℚ) _),
    Basis.empty U, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- A module isomorphic to a lattice base change is one. -/
theorem IsLatticeBaseChange.of_linearEquiv (hρ : IsLatticeBaseChange C s ρ) (e : U ≃ₗ[k] V)
    (he : Hopf.IsRepHom ρ σ e.toLinearMap) : IsLatticeBaseChange C s σ := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  refine ⟨n, ρ₀, b.map e, hρ₀, fun u => ?_⟩
  rw [toMatrixAlgEquiv_map b e (he _), hb]

end QuantumGroup.RestrictedUq
