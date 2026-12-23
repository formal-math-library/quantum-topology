import Canon.Lemmas.Unicity.DimBound
import Canon.RepresentationTheory.CentralCharacter
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Matrix representations and modules

A matrix representation `ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k` makes the space of column vectors
`Fin n → k` a module over `R`; `MatrixRep.asModule ρ` is that space with that module structure.
This file translates the notions of `Canon.RepresentationTheory.MatrixRep` and
`Canon.RepresentationTheory.Irrep` into Mathlib's language of modules:

* `MatrixRep.isIrreducible_iff_isSimpleModule`: irreducible means that `asModule ρ` is simple;
* `MatrixRep.isEquivalent_iff_nonempty_linearEquiv`: equivalent means isomorphic modules;
* `MatrixRep.hasCentralCharacter_iff_smul`: the central character is the scalar by which the
  centre acts;
* `MatrixRep.exists_isIrreducible_linearEquiv`: every simple module of finite dimension is
  `asModule ρ` for an irreducible `ρ`;
* `MatrixRep.isIrreducible_iff_surjective`: Burnside's theorem;
* `MatrixRep.Irrep.mk_eq_mk_iff_nonempty_linearEquiv` and
  `MatrixRep.Irrep.centralCharacter_mk_eq_iff`: the same for classes of irreducible
  representations.
-/

namespace MatrixRep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R] {n : ℕ}

/-- The space of column vectors `Fin n → k`, regarded as a module over `R` through the matrix
representation `ρ`: an element `a` acts by the matrix `ρ a`. -/
def asModule (_ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Type _ := Fin n → k

/-- The addition of column vectors. -/
instance (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : AddCommGroup (asModule ρ) :=
  inferInstanceAs (AddCommGroup (Fin n → k))

/-- The scalar multiplication of column vectors. -/
instance (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Module k (asModule ρ) :=
  inferInstanceAs (Module k (Fin n → k))

/-- The action of `R` on column vectors through the matrices `ρ a`. -/
instance (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : Module R (asModule ρ) :=
  Module.compHom (Fin n → k) (ρ : R →+* Matrix (Fin n) (Fin n) k)

/-- An element `a` of `R` acts on a column vector by the matrix `ρ a`. -/
theorem asModule.smul_def (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (a : R) (v : asModule ρ) :
    a • v = (ρ a).mulVec v := rfl

/-- The action of `R` on column vectors is compatible with the scalar multiplication. -/
instance (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : IsScalarTower k R (asModule ρ) where
  smul_assoc c a v := by
    rw [asModule.smul_def, asModule.smul_def, map_smul]
    exact Matrix.smul_mulVec c (ρ a) v

/-- The space of column vectors is finite-dimensional. -/
instance (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) : FiniteDimensional k (asModule ρ) :=
  inferInstanceAs (FiniteDimensional k (Fin n → k))

/-- The dimension of the space of column vectors of an `n`-dimensional matrix representation
is `n`. -/
theorem asModule.finrank_eq (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    Module.finrank k (asModule ρ) = n := by
  show Module.finrank k (Fin n → k) = n
  simp

/-- A module with coordinates in which each `a : R` acts by the matrix `ρ a` is isomorphic, through
the coordinates, to the space of column vectors of `ρ`. -/
def asModule.ofCoordinates (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) {M : Type*} [AddCommGroup M]
    [Module k M] [Module R M] (e : M ≃ₗ[k] (Fin n → k))
    (he : ∀ (a : R) (m : M), e (a • m) = (ρ a).mulVec (e m)) : M ≃ₗ[R] asModule ρ :=
  { toFun := fun m => e m
    invFun := fun v => e.symm v
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a m => he a m }

/-- A matrix representation is irreducible exactly when its space of column vectors is a simple
module. -/
theorem isIrreducible_iff_isSimpleModule (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    IsIrreducible ρ ↔ IsSimpleModule R (asModule ρ) := by
  constructor
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hnt : Nontrivial (asModule ρ) := inferInstanceAs (Nontrivial (Fin n → k))
    refine { toNontrivial := (Submodule.nontrivial_iff R).2 hnt
             eq_bot_or_eq_top := fun N => ?_ }
    rcases h (N.restrictScalars k) (fun a v hv => N.smul_mem a hv) with h0 | h0
    · left
      exact (Submodule.restrictScalars_eq_bot_iff k R (asModule ρ)).1 h0
    · right
      exact (Submodule.restrictScalars_eq_top_iff k R (asModule ρ)).1 h0
  · intro h
    have hnt : Nontrivial (Fin n → k) := IsSimpleModule.nontrivial R (asModule ρ)
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact (not_subsingleton (Fin 0 → k) inferInstance).elim
      · exact h0
    refine ⟨hn, fun W hW => ?_⟩
    let N : Submodule R (asModule ρ) :=
      { carrier := (W : Set (Fin n → k))
        add_mem' := fun ha hb => W.add_mem ha hb
        zero_mem' := W.zero_mem
        smul_mem' := fun a v hv => hW a v hv }
    rcases eq_bot_or_eq_top N with h0 | h0
    · left
      rw [eq_bot_iff]
      intro v hv
      have : v ∈ N := hv
      rw [h0] at this
      exact this
    · right
      rw [eq_top_iff]
      intro v _
      have : v ∈ N := by rw [h0]; trivial
      exact this

/-- A matrix representation has central character `τ` exactly when every central element `z`
acts on the space of column vectors as the scalar `τ z`. -/
theorem hasCentralCharacter_iff_smul (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (τ : Subalgebra.center k R →ₐ[k] k) :
    HasCentralCharacter ρ τ ↔
      ∀ (z : Subalgebra.center k R) (m : asModule ρ), (z : R) • m = τ z • m := by
  constructor
  · intro h z m
    have h1 : ∀ v : Fin n → k, (τ z • (1 : Matrix (Fin n) (Fin n) k)).mulVec v = τ z • v :=
      fun v => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [asModule.smul_def, h z]
    exact h1 m
  · intro h z
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact h z v

section OfModule

variable {M : Type*} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]

/-- The matrix representation of a module with a finite basis: `a` goes to the matrix of the
multiplication by `a` in that basis. -/
noncomputable def ofBasis (b : Module.Basis (Fin n) k M) : R →ₐ[k] Matrix (Fin n) (Fin n) k :=
  (LinearMap.toMatrixAlgEquiv b : Module.End k M →ₐ[k] Matrix (Fin n) (Fin n) k).comp
    (Algebra.lsmul k k M : R →ₐ[k] Module.End k M)

/-- The matrix of `a` in a basis, applied to the coordinates of `m`, gives the coordinates of
`a • m`. -/
theorem ofBasis_mulVec_repr (b : Module.Basis (Fin n) k M) (a : R) (m : M) :
    (ofBasis b a).mulVec (b.repr m) = b.repr (a • m) := by
  have := LinearMap.toMatrix_mulVec_repr b b
    ((Algebra.lsmul k k M : R →ₐ[k] Module.End k M) a) m
  simpa [ofBasis, LinearMap.toMatrixAlgEquiv] using this

/-- A module with a finite basis is isomorphic to the space of column vectors of its matrix
representation in that basis, through the coordinates. -/
noncomputable def ofBasisEquiv (b : Module.Basis (Fin n) k M) :
    M ≃ₗ[R] asModule (ofBasis b : R →ₐ[k] Matrix (Fin n) (Fin n) k) :=
  { b.equivFun with
    map_smul' := fun a m => (ofBasis_mulVec_repr b a m).symm }

/-- If the centre acts on a module through the character `τ`, it does so on every isomorphic
module. -/
theorem smul_eq_of_linearEquiv {M' : Type*} [AddCommGroup M'] [Module k M'] [Module R M']
    [IsScalarTower k R M'] (e : M ≃ₗ[R] M') (τ : Subalgebra.center k R →ₐ[k] k)
    (h : ∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m)
    (z : Subalgebra.center k R) (m : M') : (z : R) • m = τ z • m := by
  have h1 := h z (e.symm m)
  rw [← algebraMap_smul R (τ z) (e.symm m)] at h1
  have h2 := congrArg e h1
  rw [map_smul, map_smul, e.apply_symm_apply] at h2
  rw [h2, algebraMap_smul]

end OfModule

/-- Every simple module of finite dimension over `k` is isomorphic to the space of column vectors
of an irreducible matrix representation, of dimension the dimension of the module. -/
theorem exists_isIrreducible_linearEquiv (M : Type*) [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] [IsSimpleModule R M] [FiniteDimensional k M] :
    ∃ ρ : R →ₐ[k] Matrix (Fin (Module.finrank k M)) (Fin (Module.finrank k M)) k,
      IsIrreducible ρ ∧ Nonempty (M ≃ₗ[R] asModule ρ) := by
  refine ⟨ofBasis (Module.finBasis k M), ?_, ⟨ofBasisEquiv (Module.finBasis k M)⟩⟩
  rw [isIrreducible_iff_isSimpleModule]
  exact IsSimpleModule.congr (ofBasisEquiv (Module.finBasis k M)).symm

/-- A linear isomorphism between the column spaces of two matrix representations forces equal
dimensions. -/
theorem eq_of_linearEquiv {n₁ n₂ : ℕ} {ρ₁ : R →ₐ[k] Matrix (Fin n₁) (Fin n₁) k}
    {ρ₂ : R →ₐ[k] Matrix (Fin n₂) (Fin n₂) k} (e : asModule ρ₁ ≃ₗ[R] asModule ρ₂) :
    n₁ = n₂ := by
  have h := LinearEquiv.finrank_eq (e.restrictScalars k)
  rwa [asModule.finrank_eq, asModule.finrank_eq] at h

/-- Two matrix representations of the same dimension are equivalent exactly when their spaces of
column vectors are isomorphic modules. -/
theorem isEquivalent_iff_nonempty_linearEquiv (ρ₁ ρ₂ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    IsEquivalent ρ₁ ρ₂ ↔ Nonempty (asModule ρ₁ ≃ₗ[R] asModule ρ₂) := by
  constructor
  · rintro ⟨x, hx⟩
    have hxx : ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *
        (x : Matrix (Fin n) (Fin n) k) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hxx' : (x : Matrix (Fin n) (Fin n) k) *
        ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 : ∀ (a : R) (v : Fin n → k),
        ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec ((ρ₁ a).mulVec v) =
          (ρ₂ a).mulVec (((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v) := by
      intro a v
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hx a, ← mul_assoc, ← mul_assoc, hxx,
        one_mul]
    have h2 : ∀ v : Fin n → k, (x : Matrix (Fin n) (Fin n) k).mulVec
        (((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, hxx', Matrix.one_mulVec]
    have h3 : ∀ v : Fin n → k, ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec
        ((x : Matrix (Fin n) (Fin n) k).mulVec v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, hxx, Matrix.one_mulVec]
    exact ⟨{ toFun := fun v => ((x⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec v
             map_add' := fun v w => Matrix.mulVec_add _ v w
             map_smul' := fun a v => h1 a v
             invFun := fun v => (x : Matrix (Fin n) (Fin n) k).mulVec v
             left_inv := fun v => h2 v
             right_inv := fun v => h3 v }⟩
  · rintro ⟨e⟩
    let f : (Fin n → k) ≃ₗ[k] (Fin n → k) := e.restrictScalars k
    have hf : ∀ (a : R) (v : Fin n → k), f ((ρ₁ a).mulVec v) = (ρ₂ a).mulVec (f v) :=
      fun a v => e.map_smul a v
    have hXY : LinearMap.toMatrix' f.toLinearMap *
        LinearMap.toMatrix' f.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
    have hYX : LinearMap.toMatrix' f.symm.toLinearMap *
        LinearMap.toMatrix' f.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    have hcomm : ∀ a : R, LinearMap.toMatrix' f.toLinearMap * ρ₁ a =
        ρ₂ a * LinearMap.toMatrix' f.toLinearMap := by
      intro a
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      exact hf a v
    refine ⟨⟨LinearMap.toMatrix' f.symm.toLinearMap, LinearMap.toMatrix' f.toLinearMap,
      hYX, hXY⟩, fun a => ?_⟩
    show ρ₁ a =
      LinearMap.toMatrix' f.symm.toLinearMap * ρ₂ a * LinearMap.toMatrix' f.toLinearMap
    rw [mul_assoc, ← hcomm a, ← mul_assoc, hYX, one_mul]

/-- A surjective matrix representation of positive dimension is irreducible. -/
theorem isIrreducible_of_surjective (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (hn : 0 < n)
    (hρ : Function.Surjective ρ) : IsIrreducible ρ := by
  refine ⟨hn, fun W hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      exact hv0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    rw [eq_top_iff]
    intro w _
    obtain ⟨a, ha⟩ := hρ (Matrix.of fun j l => if l = i then w j * (v i)⁻¹ else 0)
    have := hW a v hvW
    rw [ha] at this
    convert this using 1
    funext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_ite_eq', mul_assoc, inv_mul_cancel₀ hi]

/-- Burnside's theorem for matrix representations: over an algebraically closed field, a matrix
representation is irreducible exactly when it has positive dimension and is surjective. -/
theorem isIrreducible_iff_surjective [IsAlgClosed k] (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) :
    IsIrreducible ρ ↔ 0 < n ∧ Function.Surjective ρ := by
  constructor
  · intro h
    refine ⟨h.1, fun A => ?_⟩
    have hs : IsSimpleModule R (asModule ρ) := (isIrreducible_iff_isSimpleModule ρ).1 h
    let g : Module.End k (asModule ρ) := Matrix.toLin' A
    obtain ⟨a, ha⟩ := Unicity.exists_smul_eq_of_isSimpleModule (R := R) k g
    refine ⟨a, ?_⟩
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply]
    exact (ha v).symm
  · rintro ⟨hn, hρ⟩
    exact isIrreducible_of_surjective ρ hn hρ

namespace Irrep

/-- The dimension of the class of an irreducible matrix representation is the size of its
matrices. -/
theorem dim_mk (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    (mk ρ h).dim = n := rfl

/-- Two irreducible matrix representations, possibly of different dimensions, have the same
class exactly when their spaces of column vectors are isomorphic modules. -/
theorem mk_eq_mk_iff_nonempty_linearEquiv {n₁ n₂ : ℕ}
    {ρ₁ : R →ₐ[k] Matrix (Fin n₁) (Fin n₁) k} {ρ₂ : R →ₐ[k] Matrix (Fin n₂) (Fin n₂) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂) :
    mk ρ₁ h₁ = mk ρ₂ h₂ ↔ Nonempty (asModule ρ₁ ≃ₗ[R] asModule ρ₂) := by
  constructor
  · intro h
    have hn : n₁ = n₂ := congrArg Sigma.fst h
    subst hn
    exact (isEquivalent_iff_nonempty_linearEquiv ρ₁ ρ₂).1 ((mk_eq_mk_iff h₁ h₂).1 h)
  · rintro ⟨e⟩
    have hn : n₁ = n₂ := eq_of_linearEquiv e
    subst hn
    exact (mk_eq_mk_iff h₁ h₂).2 ((isEquivalent_iff_nonempty_linearEquiv ρ₁ ρ₂).2 ⟨e⟩)

/-- The central character of the class of an irreducible matrix representation `ρ` is a central
character of `ρ`. -/
theorem hasCentralCharacter_centralCharacter_mk [IsAlgClosed k]
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ) :
    HasCentralCharacter ρ (mk ρ h).centralCharacter :=
  (Classical.choose_spec (existsUnique_centralCharacter (mk ρ h)).exists) n ρ h rfl

/-- The class of an irreducible matrix representation `ρ` has central character `τ` exactly when
`ρ` has central character `τ`. -/
theorem centralCharacter_mk_eq_iff [IsAlgClosed k] (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (τ : Subalgebra.center k R →ₐ[k] k) :
    (mk ρ h).centralCharacter = τ ↔ HasCentralCharacter ρ τ := by
  constructor
  · rintro rfl
    exact hasCentralCharacter_centralCharacter_mk ρ h
  · intro hτ
    exact HasCentralCharacter.unique h.1 (hasCentralCharacter_centralCharacter_mk ρ h) hτ

end Irrep

end MatrixRep
