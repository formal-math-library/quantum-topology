/-
The hexagon identities for the braiding of the restricted quantum group, on lattice modules and
on their base changes.
-/
import Canon.Lemmas.QuantumGroup.RestrictedHexagonField
import Canon.Lemmas.QuantumGroup.RestrictedWord

/-!
# The hexagon identities on lattice modules and their base changes

Let `B₀` be a domain over `ℚ` and `s₀` a unit of `B₀` such that `q₀ = s₀ ^ D` is not a root of
unity, and let `ρ₀`, `σ₀`, `τ₀` be modules of type 1 of the restricted quantum group at `q₀` on
free `B₀`-modules with finite bases (lattice modules).  Along a reduced word of the longest
element of the Weyl group, the braiding of the R-matrix satisfies the two hexagon identities

* on `ρ₀`, `σ₀`, `τ₀` (`braiding_tensorRep_left_of_isDomain`,
  `braiding_tensorRep_right_of_isDomain`), and
* on all base changes `ρ`, `σ`, `τ` of them along any homomorphism `φ : B₀ →+* B` of
  `ℚ`-algebras, where `q = s ^ D` may be a root of unity
  (`braiding_tensorRep_left_of_baseChange`, `braiding_tensorRep_right_of_baseChange`).

The identities hold over the algebraic closure of the field of fractions of `B₀`
(`Canon.Lemmas.QuantumGroup.RestrictedHexagonField`).  They travel through the matrices: the
matrix of the braiding of two base changes, in the tensor products of the bases, is the image
under `φ` of the matrix of the braiding of the lattice modules (`isBaseChangeAlong_braiding`),
and this relation between linear maps over `B₀` and over `B`
(`LinearMap.IsBaseChangeAlong`) is stable under composition and tensor products and holds for
the associativity isomorphisms.
-/

namespace LinearMap

open Module

variable {B₀ B : Type*} [CommRing B₀] [CommRing B] (φ : B₀ →+* B)
  {ι κ τ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
  [DecidableEq τ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {M₀ N₀ P₀ M₀' N₀' M N P M' N' : Type*}
  [AddCommGroup M₀] [Module B₀ M₀] [AddCommGroup N₀] [Module B₀ N₀] [AddCommGroup P₀]
  [Module B₀ P₀] [AddCommGroup M₀'] [Module B₀ M₀'] [AddCommGroup N₀'] [Module B₀ N₀']
  [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P]
  [AddCommGroup M'] [Module B M'] [AddCommGroup N'] [Module B N']

/-- A linear map `f` over `B`, between free modules with finite bases `b` and `c`, is a base
change along `φ : B₀ →+* B` of a linear map `f₀` over `B₀`, between free modules with bases
`b₀` and `c₀` indexed by the same types, when the matrix of `f` is the image under `φ` of the
matrix of `f₀`. -/
def IsBaseChangeAlong (b₀ : Basis ι B₀ M₀) (c₀ : Basis κ B₀ N₀) (b : Basis ι B M)
    (c : Basis κ B N) (f₀ : M₀ →ₗ[B₀] N₀) (f : M →ₗ[B] N) : Prop :=
  LinearMap.toMatrix b c f = (LinearMap.toMatrix b₀ c₀ f₀).map φ

variable {φ} {b₀ : Basis ι B₀ M₀} {c₀ : Basis κ B₀ N₀} {d₀ : Basis τ B₀ P₀} {b : Basis ι B M}
  {c : Basis κ B N} {d : Basis τ B P} {b₀' : Basis ι' B₀ M₀'} {c₀' : Basis κ' B₀ N₀'}
  {b' : Basis ι' B M'} {c' : Basis κ' B N'}

omit [DecidableEq τ] in
/-- Base changes of linear maps compose. -/
theorem IsBaseChangeAlong.comp {g₀ : N₀ →ₗ[B₀] P₀} {g : N →ₗ[B] P} {f₀ : M₀ →ₗ[B₀] N₀}
    {f : M →ₗ[B] N} (hg : IsBaseChangeAlong φ c₀ d₀ c d g₀ g)
    (hf : IsBaseChangeAlong φ b₀ c₀ b c f₀ f) :
    IsBaseChangeAlong φ b₀ d₀ b d (g₀ ∘ₗ f₀) (g ∘ₗ f) := by
  unfold IsBaseChangeAlong at *
  rw [LinearMap.toMatrix_comp b c d, LinearMap.toMatrix_comp b₀ c₀ d₀, Matrix.map_mul, hg, hf]

omit [DecidableEq κ] [DecidableEq κ'] in
/-- The tensor product of two base changes of linear maps is a base change of the tensor
product, in the tensor products of the bases. -/
theorem IsBaseChangeAlong.tensorMap {f₀ : M₀ →ₗ[B₀] N₀} {f : M →ₗ[B] N} {g₀ : M₀' →ₗ[B₀] N₀'}
    {g : M' →ₗ[B] N'} (hf : IsBaseChangeAlong φ b₀ c₀ b c f₀ f)
    (hg : IsBaseChangeAlong φ b₀' c₀' b' c' g₀ g) :
    IsBaseChangeAlong φ (b₀.tensorProduct b₀') (c₀.tensorProduct c₀') (b.tensorProduct b')
      (c.tensorProduct c') (TensorProduct.map f₀ g₀) (TensorProduct.map f g) := by
  unfold IsBaseChangeAlong at *
  rw [TensorProduct.toMatrix_map, TensorProduct.toMatrix_map, hf, hg]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.kroneckerMap_apply]

/-- Two linear maps that send the basis vectors to basis vectors, by the same map of the
indices, are base changes of each other. -/
theorem isBaseChangeAlong_of_apply_basis {f₀ : M₀ →ₗ[B₀] N₀} {f : M →ₗ[B] N} (e : ι → κ)
    (h₀ : ∀ i, f₀ (b₀ i) = c₀ (e i)) (h : ∀ i, f (b i) = c (e i)) :
    IsBaseChangeAlong φ b₀ c₀ b c f₀ f := by
  unfold IsBaseChangeAlong
  ext j i
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, h, h₀,
    Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

omit [DecidableEq κ] in
/-- Two base changes of the same linear map are equal. -/
theorem IsBaseChangeAlong.eq {f₀ : M₀ →ₗ[B₀] N₀} {f f' : M →ₗ[B] N}
    (h : IsBaseChangeAlong φ b₀ c₀ b c f₀ f) (h' : IsBaseChangeAlong φ b₀ c₀ b c f₀ f') :
    f = f' :=
  (LinearMap.toMatrix b c).injective (h.trans h'.symm)

omit [DecidableEq κ] in
/-- Along an injective homomorphism, two linear maps with the same base change are equal. -/
theorem IsBaseChangeAlong.eq_of_injective (hφ : Function.Injective φ) {f₀ f₀' : M₀ →ₗ[B₀] N₀}
    {f : M →ₗ[B] N} (h : IsBaseChangeAlong φ b₀ c₀ b c f₀ f)
    (h' : IsBaseChangeAlong φ b₀ c₀ b c f₀' f) : f₀ = f₀' :=
  (LinearMap.toMatrix b₀ c₀).injective (Matrix.map_injective hφ (h.symm.trans h'))

variable (φ)

/-- The identity maps are base changes of each other. -/
theorem isBaseChangeAlong_id (b₀ : Basis ι B₀ M₀) (b : Basis ι B M) :
    IsBaseChangeAlong φ b₀ b₀ b b LinearMap.id LinearMap.id :=
  isBaseChangeAlong_of_apply_basis (fun i => i) (fun _ => rfl) fun _ => rfl

/-- The associativity isomorphisms of the tensor product are base changes of each other. -/
theorem isBaseChangeAlong_assoc (b₀ : Basis ι B₀ M₀) (c₀ : Basis κ B₀ N₀) (d₀ : Basis τ B₀ P₀)
    (b : Basis ι B M) (c : Basis κ B N) (d : Basis τ B P) :
    IsBaseChangeAlong φ ((b₀.tensorProduct c₀).tensorProduct d₀)
      (b₀.tensorProduct (c₀.tensorProduct d₀)) ((b.tensorProduct c).tensorProduct d)
      (b.tensorProduct (c.tensorProduct d)) (TensorProduct.assoc B₀ M₀ N₀ P₀).toLinearMap
      (TensorProduct.assoc B M N P).toLinearMap :=
  isBaseChangeAlong_of_apply_basis (Equiv.prodAssoc ι κ τ)
    (fun ⟨⟨i, j⟩, l⟩ => by simp [Basis.tensorProduct_apply])
    fun ⟨⟨i, j⟩, l⟩ => by simp [Basis.tensorProduct_apply]

/-- The inverses of the associativity isomorphisms of the tensor product are base changes of
each other. -/
theorem isBaseChangeAlong_assoc_symm (b₀ : Basis ι B₀ M₀) (c₀ : Basis κ B₀ N₀)
    (d₀ : Basis τ B₀ P₀) (b : Basis ι B M) (c : Basis κ B N) (d : Basis τ B P) :
    IsBaseChangeAlong φ (b₀.tensorProduct (c₀.tensorProduct d₀))
      ((b₀.tensorProduct c₀).tensorProduct d₀) (b.tensorProduct (c.tensorProduct d))
      ((b.tensorProduct c).tensorProduct d) (TensorProduct.assoc B₀ M₀ N₀ P₀).symm.toLinearMap
      (TensorProduct.assoc B M N P).symm.toLinearMap :=
  isBaseChangeAlong_of_apply_basis (Equiv.prodAssoc ι κ τ).symm
    (fun ⟨i, j, l⟩ => by simp [Basis.tensorProduct_apply])
    fun ⟨i, j, l⟩ => by simp [Basis.tensorProduct_apply]

/-- The exchanges of the factors of the tensor product are base changes of each other. -/
theorem isBaseChangeAlong_comm (b₀ : Basis ι B₀ M₀) (c₀ : Basis κ B₀ N₀) (b : Basis ι B M)
    (c : Basis κ B N) :
    IsBaseChangeAlong φ (b₀.tensorProduct c₀) (c₀.tensorProduct b₀) (b.tensorProduct c)
      (c.tensorProduct b) (TensorProduct.comm B₀ M₀ N₀).toLinearMap
      (TensorProduct.comm B M N).toLinearMap :=
  isBaseChangeAlong_of_apply_basis Prod.swap
    (fun ⟨i, j⟩ => by simp [Basis.tensorProduct_apply])
    fun ⟨i, j⟩ => by simp [Basis.tensorProduct_apply]

end LinearMap

namespace QuantumGroup

namespace RestrictedUq

open TensorProduct Module

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {B₀ : Type*} [CommRing B₀] [IsDomain B₀] {B : Type*} [CommRing B] {φ : B₀ →+* B}
  {s₀ : B₀ˣ} {s : Bˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ V W₀ W : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup V] [Module B V]
  [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}
  {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ V₀} {b : Basis ι B V} {c₀ : Basis ι' B₀ W₀} {c : Basis ι' B W}

/-- **The braiding commutes with base change.**  Let `B₀` be a domain, `q₀ = s₀ ^ D` not a root
of unity, and `ρ₀`, `σ₀` modules of type 1 of the restricted quantum group at `q₀` on free
`B₀`-modules with finite bases.  For base changes `ρ`, `σ` of them along `φ : B₀ →+* B`, the
matrix of the braiding of `ρ` and `σ`, in the tensor products of the bases, is the image under
`φ` of the matrix of the braiding of `ρ₀` and `σ₀`. -/
theorem isBaseChangeAlong_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) :
    LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct c₀) (c₀.tensorProduct b₀)
      (b.tensorProduct c) (c.tensorProduct b) (braiding C s₀ ρ₀ σ₀ w) (braiding C s ρ σ w) := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hρ₀ b₀
  obtain ⟨N₂, hN₂⟩ := exists_forall_E_F_eq_zero_of_isDomain hq hσ₀ c₀
  have key := mapMatrixTensor_rMatrixAlong hs hρ hσ hρ₀ hσ₀ (max N₁ N₂)
    (fun i t ht => hN₁ i t ((le_max_left _ _).trans ht))
    (fun i t ht => hN₂ i t ((le_max_right _ _).trans ht))
    (finite_support_weightProj_of_isDomain hρ₀ b₀)
    (finite_support_weightProj_of_isDomain hσ₀ c₀) w
  have hR : LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct c₀) (b₀.tensorProduct c₀)
      (b.tensorProduct c) (b.tensorProduct c)
      (Module.endTensorEndAlgHom (R := B₀) (S := B₀) (A := B₀) (rMatrix C s₀ ρ₀ σ₀ w))
      (Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (rMatrix C s ρ σ w)) := by
    by_cases hw : C.IsLongestWord w
    · rw [rMatrix_eq_rMatrixAlong _ _ _ hw, rMatrix_eq_rMatrixAlong _ _ _ hw]
      change LinearMap.toMatrixAlgEquiv (b.tensorProduct c) _ =
        (LinearMap.toMatrixAlgEquiv (b₀.tensorProduct c₀) _).map φ
      rw [toMatrixAlgEquiv_endTensorEndAlgHom, toMatrixAlgEquiv_endTensorEndAlgHom,
        ← kroneckerAlgEquiv_mapMatrixTensor]
      exact congrArg _ key.symm
    · rw [rMatrix_of_not_isLongestWord _ _ _ hw, rMatrix_of_not_isLongestWord _ _ _ hw,
        map_zero, map_zero]
      unfold LinearMap.IsBaseChangeAlong
      rw [map_zero, map_zero, Matrix.map_zero _ (map_zero φ)]
  exact (LinearMap.isBaseChangeAlong_comm φ b₀ c₀ b c).comp hR

end Braiding

section Hexagon

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {B₀ : Type*} [CommRing B₀] [IsDomain B₀] [Algebra ℚ B₀] {B : Type*} [CommRing B] [Algebra ℚ B]
  {φ : B₀ →+* B} {s₀ : B₀ˣ} {s : Bˣ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {U₀ V₀ W₀ U V W : Type*} [AddCommGroup U₀] [Module B₀ U₀] [AddCommGroup V₀] [Module B₀ V₀]
  [AddCommGroup W₀] [Module B₀ W₀] [AddCommGroup U] [Module B U] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module B W]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ U₀}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {τ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B U}
  {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
  {τ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
  {b₀ : Basis ι B₀ U₀} {c₀ : Basis ι' B₀ V₀} {d₀ : Basis ι'' B₀ W₀} {b : Basis ι B U}
  {c : Basis ι' B V} {d : Basis ι'' B W}

/-- The braiding of a tensor product of two base changes of lattice modules with a third one is
a base change of the braiding of the lattice modules. -/
theorem isBaseChangeAlong_braiding_tensorRep_left (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀)
    (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hτ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv d (τ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv d₀ (τ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) :
    LinearMap.IsBaseChangeAlong φ ((b₀.tensorProduct c₀).tensorProduct d₀)
      (d₀.tensorProduct (b₀.tensorProduct c₀)) ((b.tensorProduct c).tensorProduct d)
      (d.tensorProduct (b.tensorProduct c)) (braiding C s₀ (Hopf.tensorRep ρ₀ σ₀) τ₀ w)
      (braiding C s (Hopf.tensorRep ρ σ) τ w) :=
  isBaseChangeAlong_braiding hq (isTypeOne_tensorRep hρ₀ hσ₀) hτ₀ hs
    (toMatrixAlgEquiv_tensorRep_of_baseChange _ φ (by rw [map_zpow, hs]) hρ hσ) hτ w

/-- The braiding of a base change of a lattice module with a tensor product of two others is a
base change of the braiding of the lattice modules. -/
theorem isBaseChangeAlong_braiding_tensorRep_right (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀)
    (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hτ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv d (τ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv d₀ (τ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) :
    LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct (c₀.tensorProduct d₀))
      ((c₀.tensorProduct d₀).tensorProduct b₀) (b.tensorProduct (c.tensorProduct d))
      ((c.tensorProduct d).tensorProduct b) (braiding C s₀ ρ₀ (Hopf.tensorRep σ₀ τ₀) w)
      (braiding C s ρ (Hopf.tensorRep σ τ) w) :=
  isBaseChangeAlong_braiding hq hρ₀ (isTypeOne_tensorRep hσ₀ hτ₀) hs hρ
    (toMatrixAlgEquiv_tensorRep_of_baseChange _ φ (by rw [map_zpow, hs]) hσ hτ) w

omit [Algebra ℚ B₀] [Algebra ℚ B] in
/-- The composite of braidings in the first hexagon identity, on base changes of lattice
modules, is a base change of the composite on the lattice modules. -/
theorem isBaseChangeAlong_hexagon_left (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀)
    (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hτ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv d (τ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv d₀ (τ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) :
    LinearMap.IsBaseChangeAlong φ ((b₀.tensorProduct c₀).tensorProduct d₀)
      (d₀.tensorProduct (b₀.tensorProduct c₀)) ((b.tensorProduct c).tensorProduct d)
      (d.tensorProduct (b.tensorProduct c))
      ((TensorProduct.assoc B₀ W₀ U₀ V₀).toLinearMap ∘ₗ
        (braiding C s₀ ρ₀ τ₀ w).rTensor V₀ ∘ₗ
        (TensorProduct.assoc B₀ U₀ W₀ V₀).symm.toLinearMap ∘ₗ
        (braiding C s₀ σ₀ τ₀ w).lTensor U₀ ∘ₗ
        (TensorProduct.assoc B₀ U₀ V₀ W₀).toLinearMap)
      ((TensorProduct.assoc B W U V).toLinearMap ∘ₗ
        (braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc B U W V).symm.toLinearMap ∘ₗ
        (braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc B U V W).toLinearMap) :=
  (LinearMap.isBaseChangeAlong_assoc φ d₀ b₀ c₀ d b c).comp
    (((isBaseChangeAlong_braiding hq hρ₀ hτ₀ hs hρ hτ w).tensorMap
        (LinearMap.isBaseChangeAlong_id φ c₀ c)).comp
      ((LinearMap.isBaseChangeAlong_assoc_symm φ b₀ d₀ c₀ b d c).comp
        (((LinearMap.isBaseChangeAlong_id φ b₀ b).tensorMap
            (isBaseChangeAlong_braiding hq hσ₀ hτ₀ hs hσ hτ w)).comp
          (LinearMap.isBaseChangeAlong_assoc φ b₀ c₀ d₀ b c d))))

omit [Algebra ℚ B₀] [Algebra ℚ B] in
/-- The composite of braidings in the second hexagon identity, on base changes of lattice
modules, is a base change of the composite on the lattice modules. -/
theorem isBaseChangeAlong_hexagon_right (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀)
    (hs : Units.map (φ : B₀ →* B) s₀ = s)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hτ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv d (τ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv d₀ (τ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (w : List I) :
    LinearMap.IsBaseChangeAlong φ (b₀.tensorProduct (c₀.tensorProduct d₀))
      ((c₀.tensorProduct d₀).tensorProduct b₀) (b.tensorProduct (c.tensorProduct d))
      ((c.tensorProduct d).tensorProduct b)
      ((TensorProduct.assoc B₀ V₀ W₀ U₀).symm.toLinearMap ∘ₗ
        (braiding C s₀ ρ₀ τ₀ w).lTensor V₀ ∘ₗ
        (TensorProduct.assoc B₀ V₀ U₀ W₀).toLinearMap ∘ₗ
        (braiding C s₀ ρ₀ σ₀ w).rTensor W₀ ∘ₗ
        (TensorProduct.assoc B₀ U₀ V₀ W₀).symm.toLinearMap)
      ((TensorProduct.assoc B V W U).symm.toLinearMap ∘ₗ
        (braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc B V U W).toLinearMap ∘ₗ
        (braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc B U V W).symm.toLinearMap) :=
  (LinearMap.isBaseChangeAlong_assoc_symm φ c₀ d₀ b₀ c d b).comp
    (((LinearMap.isBaseChangeAlong_id φ c₀ c).tensorMap
        (isBaseChangeAlong_braiding hq hρ₀ hτ₀ hs hρ hτ w)).comp
      ((LinearMap.isBaseChangeAlong_assoc φ c₀ b₀ d₀ c b d).comp
        (((isBaseChangeAlong_braiding hq hρ₀ hσ₀ hs hρ hσ w).tensorMap
            (LinearMap.isBaseChangeAlong_id φ d₀ d)).comp
          (LinearMap.isBaseChangeAlong_assoc_symm φ b₀ c₀ d₀ b c d))))

/-- **The first hexagon identity on lattice modules.**  Let `B₀` be a domain over `ℚ`,
`q₀ = s₀ ^ D` not a root of unity, and `ρ₀`, `σ₀`, `τ₀` modules of type 1 of the restricted
quantum group at `q₀` on free `B₀`-modules with finite bases.  Along a reduced word of the
longest element of the Weyl group, the braiding of `ρ₀ ⊗ σ₀` and `τ₀` is the braiding of `σ₀`
and `τ₀` followed by the braiding of `ρ₀` and `τ₀`, up to the associativity isomorphisms. -/
theorem braiding_tensorRep_left_of_isDomain (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀) (b₀ : Basis ι B₀ U₀)
    (c₀ : Basis ι' B₀ V₀) (d₀ : Basis ι'' B₀ W₀) {w : List I} (hw : C.IsLongestWord w) :
    braiding C s₀ (Hopf.tensorRep ρ₀ σ₀) τ₀ w =
      (TensorProduct.assoc B₀ W₀ U₀ V₀).toLinearMap ∘ₗ
        (braiding C s₀ ρ₀ τ₀ w).rTensor V₀ ∘ₗ
        (TensorProduct.assoc B₀ U₀ W₀ V₀).symm.toLinearMap ∘ₗ
        (braiding C s₀ σ₀ τ₀ w).lTensor U₀ ∘ₗ
        (TensorProduct.assoc B₀ U₀ V₀ W₀).toLinearMap := by
  let : Algebra ℚ (AlgebraicClosure (FractionRing B₀)) :=
    ((toAlgClosure B₀).comp (algebraMap ℚ B₀)).toAlgebra
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ σ₀ c₀
  have hbτ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ τ₀ d₀
  have h2L : (2 : AlgebraicClosure (FractionRing B₀)) ≠ 0 := by
    intro h
    have h0 : (algebraMap ℚ B₀) 2 = (algebraMap ℚ B₀) 0 := by
      refine toAlgClosure_injective B₀ ?_
      rw [map_ofNat, map_ofNat, map_zero, map_zero, h]
    exact two_ne_zero ((algebraMap ℚ B₀).injective h0)
  have hL := braiding_tensorRep_left_of_field h2L (map_toAlgClosure_pow_ne_one hq)
    (isTypeOne_of_baseChange hζ hbρ hρ₀) (isTypeOne_of_baseChange hζ hbσ hσ₀)
    (isTypeOne_of_baseChange hζ hbτ hτ₀) (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι')
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι'') hw
  have h1 := isBaseChangeAlong_braiding_tensorRep_left (φ := toAlgClosure B₀) hq hρ₀ hσ₀ hτ₀ rfl
    hbρ hbσ hbτ w
  have h2 := isBaseChangeAlong_hexagon_left (φ := toAlgClosure B₀) hq hρ₀ hσ₀ hτ₀ rfl
    hbρ hbσ hbτ w
  rw [hL] at h1
  exact h1.eq_of_injective (toAlgClosure_injective B₀) h2

/-- **The second hexagon identity on lattice modules.**  Let `B₀` be a domain over `ℚ`,
`q₀ = s₀ ^ D` not a root of unity, and `ρ₀`, `σ₀`, `τ₀` modules of type 1 of the restricted
quantum group at `q₀` on free `B₀`-modules with finite bases.  Along a reduced word of the
longest element of the Weyl group, the braiding of `ρ₀` and `σ₀ ⊗ τ₀` is the braiding of `ρ₀`
and `σ₀` followed by the braiding of `ρ₀` and `τ₀`, up to the associativity isomorphisms. -/
theorem braiding_tensorRep_right_of_isDomain (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀) (b₀ : Basis ι B₀ U₀)
    (c₀ : Basis ι' B₀ V₀) (d₀ : Basis ι'' B₀ W₀) {w : List I} (hw : C.IsLongestWord w) :
    braiding C s₀ ρ₀ (Hopf.tensorRep σ₀ τ₀) w =
      (TensorProduct.assoc B₀ V₀ W₀ U₀).symm.toLinearMap ∘ₗ
        (braiding C s₀ ρ₀ τ₀ w).lTensor V₀ ∘ₗ
        (TensorProduct.assoc B₀ V₀ U₀ W₀).toLinearMap ∘ₗ
        (braiding C s₀ ρ₀ σ₀ w).rTensor W₀ ∘ₗ
        (TensorProduct.assoc B₀ U₀ V₀ W₀).symm.toLinearMap := by
  let : Algebra ℚ (AlgebraicClosure (FractionRing B₀)) :=
    ((toAlgClosure B₀).comp (algebraMap ℚ B₀)).toAlgebra
  have hζ : Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀))
      (s₀ ^ C.index) =
      Units.map (toAlgClosure B₀ : B₀ →* AlgebraicClosure (FractionRing B₀)) s₀ ^ C.index :=
    map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ σ₀ c₀
  have hbτ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) (toAlgClosure B₀) hζ τ₀ d₀
  have h2L : (2 : AlgebraicClosure (FractionRing B₀)) ≠ 0 := by
    intro h
    have h0 : (algebraMap ℚ B₀) 2 = (algebraMap ℚ B₀) 0 := by
      refine toAlgClosure_injective B₀ ?_
      rw [map_ofNat, map_ofNat, map_zero, map_zero, h]
    exact two_ne_zero ((algebraMap ℚ B₀).injective h0)
  have hL := braiding_tensorRep_right_of_field h2L (map_toAlgClosure_pow_ne_one hq)
    (isTypeOne_of_baseChange hζ hbρ hρ₀) (isTypeOne_of_baseChange hζ hbσ hσ₀)
    (isTypeOne_of_baseChange hζ hbτ hτ₀) (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι)
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι')
    (Pi.basisFun (AlgebraicClosure (FractionRing B₀)) ι'') hw
  have h1 := isBaseChangeAlong_braiding_tensorRep_right (φ := toAlgClosure B₀) hq hρ₀ hσ₀ hτ₀ rfl
    hbρ hbσ hbτ w
  have h2 := isBaseChangeAlong_hexagon_right (φ := toAlgClosure B₀) hq hρ₀ hσ₀ hτ₀ rfl
    hbρ hbσ hbτ w
  rw [hL] at h1
  exact h1.eq_of_injective (toAlgClosure_injective B₀) h2

/-- **The first hexagon identity on base changes of lattice modules.**  Let `B₀` be a domain
over `ℚ`, `q₀ = s₀ ^ D` not a root of unity, and `ρ₀`, `σ₀`, `τ₀` modules of type 1 of the
restricted quantum group at `q₀` on free `B₀`-modules with finite bases.  Let `φ : B₀ →+* B` be
a homomorphism to a commutative `ℚ`-algebra, `s` the image of `s₀`, and `ρ`, `σ`, `τ` modules of
the restricted quantum group at `q = s ^ D` over `B` that are base changes of `ρ₀`, `σ₀`, `τ₀`.
Along a reduced word of the longest element of the Weyl group, the braiding of `ρ ⊗ σ` and `τ`
is the braiding of `σ` and `τ` followed by the braiding of `ρ` and `τ`, up to the associativity
isomorphisms.  Here `q` may be a root of unity. -/
theorem braiding_tensorRep_left_of_baseChange (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀) (b₀ : Basis ι B₀ U₀)
    (c₀ : Basis ι' B₀ V₀) (d₀ : Basis ι'' B₀ W₀) (φ : B₀ →+* B)
    (hs : Units.map (φ : B₀ →* B) s₀ = s) (b : Basis ι B U) (c : Basis ι' B V)
    (d : Basis ι'' B W)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hτ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv d (τ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv d₀ (τ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    {w : List I} (hw : C.IsLongestWord w) :
    braiding C s (Hopf.tensorRep ρ σ) τ w =
      (TensorProduct.assoc B W U V).toLinearMap ∘ₗ
        (braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc B U W V).symm.toLinearMap ∘ₗ
        (braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc B U V W).toLinearMap := by
  refine (isBaseChangeAlong_braiding_tensorRep_left hq hρ₀ hσ₀ hτ₀ hs hρ hσ hτ w).eq ?_
  rw [braiding_tensorRep_left_of_isDomain hq hρ₀ hσ₀ hτ₀ b₀ c₀ d₀ hw]
  exact isBaseChangeAlong_hexagon_left hq hρ₀ hσ₀ hτ₀ hs hρ hσ hτ w

/-- **The second hexagon identity on base changes of lattice modules.**  Let `B₀` be a domain
over `ℚ`, `q₀ = s₀ ^ D` not a root of unity, and `ρ₀`, `σ₀`, `τ₀` modules of type 1 of the
restricted quantum group at `q₀` on free `B₀`-modules with finite bases.  Let `φ : B₀ →+* B` be
a homomorphism to a commutative `ℚ`-algebra, `s` the image of `s₀`, and `ρ`, `σ`, `τ` modules of
the restricted quantum group at `q = s ^ D` over `B` that are base changes of `ρ₀`, `σ₀`, `τ₀`.
Along a reduced word of the longest element of the Weyl group, the braiding of `ρ` and `σ ⊗ τ`
is the braiding of `ρ` and `σ` followed by the braiding of `ρ` and `τ`, up to the associativity
isomorphisms.  Here `q` may be a root of unity. -/
theorem braiding_tensorRep_right_of_baseChange (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1)
    (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀) (hτ₀ : IsTypeOne τ₀) (b₀ : Basis ι B₀ U₀)
    (c₀ : Basis ι' B₀ V₀) (d₀ : Basis ι'' B₀ W₀) (φ : B₀ →+* B)
    (hs : Units.map (φ : B₀ →* B) s₀ = s) (b : Basis ι B U) (c : Basis ι' B V)
    (d : Basis ι'' B W)
    (hρ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hσ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv c (σ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    (hτ : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      LinearMap.toMatrixAlgEquiv d (τ (ofLusztigForm _ B (s ^ C.index) u)) =
        (LinearMap.toMatrixAlgEquiv d₀ (τ₀ (ofLusztigForm _ B₀ (s₀ ^ C.index) u))).map φ)
    {w : List I} (hw : C.IsLongestWord w) :
    braiding C s ρ (Hopf.tensorRep σ τ) w =
      (TensorProduct.assoc B V W U).symm.toLinearMap ∘ₗ
        (braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc B V U W).toLinearMap ∘ₗ
        (braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc B U V W).symm.toLinearMap := by
  refine (isBaseChangeAlong_braiding_tensorRep_right hq hρ₀ hσ₀ hτ₀ hs hρ hσ hτ w).eq ?_
  rw [braiding_tensorRep_right_of_isDomain hq hρ₀ hσ₀ hτ₀ b₀ c₀ d₀ hw]
  exact isBaseChangeAlong_hexagon_right hq hρ₀ hσ₀ hτ₀ hs hρ hσ hτ w

end Hexagon

end RestrictedUq

end QuantumGroup
