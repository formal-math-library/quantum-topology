/-
Graded tensor products with endomorphism algebras as matrix superalgebras.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Graded tensor products with endomorphism algebras as matrix superalgebras

For a superalgebra `A` and parities `ε : n → ZMod 2`, the matrix algebra `Mat_n(A)` is a
superalgebra by `Matrix.parityGrading 𝒜 ε`: the entry `(i, j)` of a matrix of degree `d` has
degree `d + ε i + ε j`. For a super vector space `V` with a homogeneous basis of parities `ε`,
the graded tensor product `A ⊗ End V` is isomorphic to it as a graded algebra.

## Main definitions

* `BrauerWall.parityVector ε`: the super vector space `k^ε`, the grading of `ι → k` in which
  the `i`-th basis vector has parity `ε i`.

## Main results

* `BrauerWall.isomorphic_tensor_endGrading_parityGrading`: `A ⊗ End V ≅ Mat_ε(A)` for a
  homogeneous basis of `V` of parities `ε`.
* `BrauerWall.exists_isomorphic_tensor_endGrading_parityGrading`: every finite-dimensional super
  vector space has such a basis.
* `BrauerWall.isomorphic_tensor_endGrading_parityVector`: `A ⊗ End (k^ε) ≅ Mat_ε(A)`.
* `BrauerWall.exists_isomorphic_tensor_endGrading`: every matrix superalgebra `Mat_ε(A)` of
  nonzero size is some `A ⊗ End V`.
* `BrauerWall.IsCentralSimple.of_isomorphic`: being central simple is invariant under
  isomorphisms of graded algebras.
* `BrauerWall.isomorphic_endGrading_of_linearEquiv`: isomorphic super vector spaces have
  isomorphic graded algebras of endomorphisms.
-/

universe u v w x y

open scoped TensorProduct

namespace GradedAlgebra

section CommRing

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {B : Type w} [Ring B]
  [Algebra k B] {𝒜 : ZMod 2 → Submodule k A} {ℬ : ZMod 2 → Submodule k B} {n : Type x}
  {m : Type y}

/-- Matrix superalgebras, for the same parities, over isomorphic graded algebras are
isomorphic. -/
theorem Isomorphic.matrix (h : Isomorphic 𝒜 ℬ) (ε : n → ZMod 2) [Fintype n] [DecidableEq n] :
    Isomorphic (Matrix.parityGrading 𝒜 ε) (Matrix.parityGrading ℬ ε) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.mapMatrix, fun d M hM i j => he _ _ (hM i j)⟩

/-- Renumbering the rows and columns is an isomorphism of matrix superalgebras. -/
theorem isomorphic_parityGrading_reindex (𝒜 : ZMod 2 → Submodule k A) (ε : n → ZMod 2)
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (σ : n ≃ m) :
    Isomorphic (Matrix.parityGrading 𝒜 ε) (Matrix.parityGrading 𝒜 (ε ∘ σ.symm)) :=
  ⟨Matrix.reindexAlgEquiv k A σ, fun _ _ hM i j => hM (σ.symm i) (σ.symm j)⟩

end CommRing

/-- `Mat_ε(k) ⊗ A` and `Mat_ε(A)` are isomorphic as graded algebras. -/
theorem isomorphic_parityGrading_tensor {k : Type u} [Field k] {A : Type v} [Ring A]
    [Algebra k A] (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] {n : Type x} [Fintype n]
    [DecidableEq n] (ε : n → ZMod 2) :
    Isomorphic
      (TenfoldWay.tensorGrading (Matrix.parityGrading (TenfoldWay.pureEvenGrading k k) ε) 𝒜)
      (Matrix.parityGrading 𝒜 ε) :=
  Isomorphic.trans (ℬ := Matrix.parityGrading
      (TenfoldWay.tensorGrading (TenfoldWay.pureEvenGrading k k) 𝒜) ε)
    ⟨Matrix.gradedTensorEquiv _ 𝒜 ε, Matrix.gradedTensorEquiv_mem _ 𝒜 ε⟩
    ((isomorphic_pureEven_tensor 𝒜).matrix ε)

end GradedAlgebra

namespace BrauerWall

variable {k : Type u} [Field k]

section Transport

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ZMod 2 → Submodule k A} {ℬ : ZMod 2 → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A graded algebra that is isomorphic to a central simple superalgebra is central simple. -/
theorem IsCentralSimple.of_isomorphic (hA : IsCentralSimple 𝒜)
    (h : GradedAlgebra.Isomorphic 𝒜 ℬ) : IsCentralSimple ℬ := by
  obtain ⟨e, he⟩ := h
  have he' := GradedTensorProduct.symm_mem 𝒜 ℬ e he
  have := hA.nontrivial
  have := hA.finite
  refine ⟨e.injective.nontrivial, Module.Finite.equiv e.toLinearEquiv, fun J hJ hJh => ?_,
    fun i z hz hc => ?_⟩
  · have hI : (J.comap (e : A →+* B)).IsHomogeneous 𝒜 := fun i x hx => by
      change e (DirectSum.decompose 𝒜 x i : A) ∈ J
      have h1 := GradedTensorProduct.map_proj 𝒜 ℬ e.toAlgHom he i x
      rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply] at h1
      exact h1 ▸ hJh i hx
    rcases hA.simple _ inferInstance hI with h0 | h1
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun b hb => ?_)
      have hb' : e.symm b ∈ J.comap (e : A →+* B) := by
        change e (e.symm b) ∈ J
        rwa [e.apply_symm_apply]
      rw [h0, Ideal.mem_bot] at hb'
      rw [← e.apply_symm_apply b, hb', map_zero]
    · refine Or.inr ((Ideal.eq_top_iff_one _).2 ?_)
      have h1' : (1 : A) ∈ J.comap (e : A →+* B) := by rw [h1]; exact Submodule.mem_top
      have h1'' : e 1 ∈ J := h1'
      rwa [map_one] at h1''
  · obtain ⟨c, hc'⟩ := hA.2.2.2 i (e.symm z) (he' i z hz) fun j a ha => by
      have h2 := congrArg e.symm (hc j (e a) (he j a ha))
      rwa [map_mul, map_smul, map_mul, e.symm_apply_apply] at h2
    refine ⟨c, ?_⟩
    rw [← e.apply_symm_apply z, ← hc', e.commutes]

end Transport

section LinearEquiv

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (𝒱 : ZMod 2 → Submodule k V) (𝒲 : ZMod 2 → Submodule k W) [DirectSum.Decomposition 𝒱]
  [DirectSum.Decomposition 𝒲]

/-- The inverse of a linear equivalence of super vector spaces that carries each part into the
part of the same degree does so too. -/
theorem symm_mem_of_linearEquiv (e : V ≃ₗ[k] W) (he : ∀ i, ∀ v ∈ 𝒱 i, e v ∈ 𝒲 i) {j : ZMod 2}
    {w : W} (hw : w ∈ 𝒲 j) : e.symm w ∈ 𝒱 j := by
  have h1 := componentEnd_zero_add_one 𝒱 (e.symm w)
  have h2 : e (componentEnd 𝒱 0 (e.symm w)) + e (componentEnd 𝒱 1 (e.symm w)) = w := by
    rw [← map_add, h1, e.apply_symm_apply]
  have m0 := he 0 _ (componentEnd_mem 𝒱 0 (e.symm w))
  have m1 := he 1 _ (componentEnd_mem 𝒱 1 (e.symm w))
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · have h0 : e (componentEnd 𝒱 1 (e.symm w)) = 0 :=
      eq_zero_of_mem_of_mem_add_one 𝒲 (j := 0) (by rw [eq_sub_of_add_eq' h2]; exact sub_mem hw m0)
        m1
    rw [← h1, (map_eq_zero_iff e e.injective).1 h0, add_zero]
    exact componentEnd_mem 𝒱 0 _
  · have h0 : e (componentEnd 𝒱 0 (e.symm w)) = 0 :=
      eq_zero_of_mem_of_mem_add_one 𝒲 (j := 1) (by rw [eq_sub_of_add_eq h2]; exact sub_mem hw m1)
        m0
    rw [← h1, (map_eq_zero_iff e e.injective).1 h0, zero_add]
    exact componentEnd_mem 𝒱 1 _

/-- A linear equivalence of super vector spaces that carries each part into the part of the same
degree induces an isomorphism of the graded algebras of their endomorphisms. -/
theorem isomorphic_endGrading_of_linearEquiv (e : V ≃ₗ[k] W)
    (he : ∀ i, ∀ v ∈ 𝒱 i, e v ∈ 𝒲 i) :
    GradedAlgebra.Isomorphic (endGrading 𝒱) (endGrading 𝒲) :=
  ⟨e.conjAlgEquiv k, fun _ _ hf j _ hw =>
    he _ _ (hf j _ (symm_mem_of_linearEquiv 𝒱 𝒲 e he hw))⟩

end LinearEquiv

section Basis

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [DirectSum.Decomposition 𝒱] {ι : Type x} (b : Module.Basis ι k V) {ε : ι → ZMod 2}

/-- In a homogeneous basis, a vector of degree `c` has no coordinate at the basis vectors of the
other degree. -/
theorem repr_eq_zero_of_mem (hb : ∀ i, b i ∈ 𝒱 (ε i)) {c : ZMod 2} {v : V} (hv : v ∈ 𝒱 c)
    {i : ι} (hi : ε i ≠ c) : b.repr v i = 0 := by
  classical
  have key : b.coord i ∘ₗ componentEnd 𝒱 (ε i) = b.coord i := by
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, componentEnd_of_mem 𝒱 (hb j)]
    split_ifs with h
    · rfl
    · have hij : j ≠ i := fun hji => h (by rw [hji])
      rw [map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, if_neg hij]
  have h := LinearMap.congr_fun key v
  rw [LinearMap.comp_apply, componentEnd_of_mem 𝒱 hv, if_neg hi, map_zero] at h
  exact h.symm

variable [Fintype ι] [DecidableEq ι]

/-- The endomorphisms of a super vector space with a homogeneous basis of parities `ε` are
isomorphic, as a graded algebra, to the matrix superalgebra `Mat_ε(k)`. -/
theorem isomorphic_endGrading_parityGrading (hb : ∀ i, b i ∈ 𝒱 (ε i)) :
    GradedAlgebra.Isomorphic (endGrading 𝒱)
      (Matrix.parityGrading (TenfoldWay.pureEvenGrading k k) ε) := by
  refine ⟨LinearMap.toMatrixAlgEquiv b, fun d f hf i j => ?_⟩
  rw [LinearMap.toMatrixAlgEquiv_apply]
  by_cases h : d + ε i + ε j = 0
  · rw [h, TenfoldWay.pureEvenGrading, if_pos rfl]
    exact Submodule.mem_top
  · have hne : ε i ≠ d + ε j := fun h' => h (by
      rw [h']
      exact (show ∀ a b : ZMod 2, a + (a + b) + b = 0 by decide) d (ε j))
    rw [repr_eq_zero_of_mem 𝒱 b hb (hf _ _ (hb j)) hne]
    exact Submodule.zero_mem _

/-- For a super vector space `V` with a homogeneous basis of parities `ε`, the graded tensor
product `A ⊗ End V` is isomorphic, as a graded algebra, to the matrix superalgebra
`Mat_ε(A)`. -/
theorem isomorphic_tensor_endGrading_parityGrading {A : Type v} [Ring A] [Algebra k A]
    (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] (hb : ∀ i, b i ∈ 𝒱 (ε i)) :
    GradedAlgebra.Isomorphic (TenfoldWay.tensorGrading 𝒜 (endGrading 𝒱))
      (Matrix.parityGrading 𝒜 ε) :=
  (GradedAlgebra.isomorphic_tensor_comm 𝒜 (endGrading 𝒱)).trans
    (((isomorphic_endGrading_parityGrading 𝒱 b hb).tensor (GradedAlgebra.Isomorphic.refl 𝒜)).trans
      (GradedAlgebra.isomorphic_parityGrading_tensor 𝒜 ε))

omit [Fintype ι] [DecidableEq ι] in
/-- A finite-dimensional super vector space has a homogeneous basis. -/
theorem exists_basis_mem [Module.Finite k V] :
    ∃ (ε : Fin (Module.finrank k V) → ZMod 2) (b : Module.Basis (Fin (Module.finrank k V)) k V),
      ∀ i, b i ∈ 𝒱 (ε i) := by
  classical
  let c := (DirectSum.Decomposition.isInternal 𝒱).collectedBasis fun i =>
    Module.Basis.ofVectorSpace k (𝒱 i)
  let _ := FiniteDimensional.fintypeBasisIndex c
  let σ := (Fintype.equivFin (Σ i : ZMod 2, Module.Basis.ofVectorSpaceIndex k (𝒱 i))).trans
    (finCongr (Module.finrank_eq_card_basis c).symm)
  refine ⟨fun i => (σ.symm i).1, c.reindex σ, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact (DirectSum.Decomposition.isInternal 𝒱).collectedBasis_mem _ _

omit [Fintype ι] [DecidableEq ι] in
/-- For a finite-dimensional super vector space `V`, the graded tensor product `A ⊗ End V` is
isomorphic, as a graded algebra, to a matrix superalgebra `Mat_ε(A)` of size `dim V`. -/
theorem exists_isomorphic_tensor_endGrading_parityGrading {A : Type v} [Ring A] [Algebra k A]
    (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] [Module.Finite k V] :
    ∃ ε : Fin (Module.finrank k V) → ZMod 2,
      GradedAlgebra.Isomorphic (TenfoldWay.tensorGrading 𝒜 (endGrading 𝒱))
        (Matrix.parityGrading 𝒜 ε) := by
  obtain ⟨ε, b, hb⟩ := exists_basis_mem 𝒱
  exact ⟨ε, isomorphic_tensor_endGrading_parityGrading 𝒱 b 𝒜 hb⟩

end Basis

section ParityVector

variable {ι : Type u} (ε : ι → ZMod 2)

/-- The super vector space `k^ε` of the parities `ε : ι → ZMod 2`: the vectors of degree `c` of
`ι → k` are those that vanish at the indices of the other parity. -/
def parityVector (c : ZMod 2) : Submodule k (ι → k) where
  carrier := {v | ∀ i, ε i ≠ c → v i = 0}
  add_mem' hv hw i hi := by rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r _ hv i hi := by rw [Pi.smul_apply, hv i hi, smul_zero]

/-- The even and the odd part of `k^ε` are complementary. -/
theorem isInternal_parityVector : DirectSum.IsInternal (parityVector (k := k) ε) := by
  rw [DirectSum.isInternal_submodule_iff_isCompl (parityVector (k := k) ε) (i := 0) (j := 1)
    (by decide)
    (Set.ext fun x => ⟨fun _ => (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x, fun _ => trivial⟩)]
  refine ⟨Submodule.disjoint_def.2 fun v h0 h1 => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun v =>
      ⟨fun i => if ε i = 0 then v i else 0, fun i => if ε i = 1 then v i else 0,
        fun i hi => if_neg hi, fun i hi => if_neg hi, ?_⟩⟩
  · funext i
    obtain h | h := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (ε i)
    · exact h1 i (by rw [h]; decide)
    · exact h0 i (by rw [h]; decide)
  · funext i
    obtain h | h := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (ε i)
    · rw [Pi.add_apply, if_pos h, if_neg (by rw [h]; decide), add_zero]
    · rw [Pi.add_apply, if_neg (by rw [h]; decide), if_pos h, zero_add]

/-- The decomposition of `k^ε` into its even and its odd part. -/
noncomputable abbrev parityVectorDecomposition :
    DirectSum.Decomposition (parityVector (k := k) ε) :=
  (isInternal_parityVector ε).chooseDecomposition

attribute [local instance] parityVectorDecomposition

variable [Fintype ι] [DecidableEq ι]

/-- The graded tensor product of a superalgebra `A` with the endomorphisms of `k^ε` is
isomorphic, as a graded algebra, to the matrix superalgebra `Mat_ε(A)`. -/
theorem isomorphic_tensor_endGrading_parityVector {A : Type v} [Ring A] [Algebra k A]
    (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] :
    GradedAlgebra.Isomorphic
      (TenfoldWay.tensorGrading 𝒜 (endGrading (parityVector (k := k) ε)))
      (Matrix.parityGrading 𝒜 ε) :=
  isomorphic_tensor_endGrading_parityGrading (parityVector (k := k) ε) (Pi.basisFun k ι) 𝒜
    fun i j hj => by
      rw [Pi.basisFun_apply, Pi.single_apply, if_neg fun h => hj (by rw [h])]

omit [Fintype ι] [DecidableEq ι] in
/-- For parities `ε : Fin n → ZMod 2` with `n ≠ 0`, the matrix superalgebra `Mat_ε(A)` is
isomorphic, as a graded algebra, to `A ⊗ End V` for a super vector space `V` that is
finite-dimensional and not zero. -/
theorem exists_isomorphic_tensor_endGrading {A : Type v} [Ring A] [Algebra k A]
    (𝒜 : ZMod 2 → Submodule k A) [GradedAlgebra 𝒜] {n : ℕ} (hn : n ≠ 0) (δ : Fin n → ZMod 2) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (𝒱 : ZMod 2 → Submodule k V)
      (_ : DirectSum.Decomposition 𝒱), Module.Finite k V ∧ Nontrivial V ∧
        GradedAlgebra.Isomorphic (TenfoldWay.tensorGrading 𝒜 (endGrading 𝒱))
          (Matrix.parityGrading 𝒜 δ) := by
  have : Nonempty (ULift.{u} (Fin n)) := ⟨⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩⟩
  exact ⟨ULift.{u} (Fin n) → k, inferInstance, inferInstance,
    parityVector (k := k) fun i : ULift.{u} (Fin n) => δ i.down, inferInstance, inferInstance,
    inferInstance,
    (isomorphic_tensor_endGrading_parityVector (k := k)
      (fun i : ULift.{u} (Fin n) => δ i.down) 𝒜).trans
        (GradedAlgebra.isomorphic_parityGrading_reindex 𝒜 _ Equiv.ulift)⟩

end ParityVector

end BrauerWall
