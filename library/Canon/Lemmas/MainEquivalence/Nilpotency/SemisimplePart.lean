import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Nilpotency.TorusPart
import Canon.Lemmas.Unicity.Density

/-!
# The semisimple part of a tangent vector over a large field

Let `K` be an algebraically closed field over the algebraically closed ground field `k`.  A tangent
vector of a reductive group with values in `K` is conjugate to the sum of a vector of the torus and
a nilpotent one that commutes with it.  Over `k` this is the Jordan decomposition; the conjugating
elements form a scheme of finite type over the Lie algebra, so points over `k` suffice.

## Main results

* `AlgHom.exists_comp_eq_of_forall_exists`: from points over `k` to points over `K`.
* `HopfAlgebra.IsReductive.exists_tangentAdjoint_eq_add`: the decomposition.
-/

noncomputable section

open Matrix Module TensorProduct

universe u

/-- **Points over larger fields.**  If every character of `A` factors through `f : A → B`, then so
does every embedding of `A` into an algebraically closed field. -/
theorem AlgHom.exists_comp_eq_of_forall_exists {k A B K : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Field K] [IsAlgClosed K] [Algebra k K] {f : A →ₐ[k] B}
    (h : ∀ a : A →ₐ[k] k, ∃ b : B →ₐ[k] k, b.comp f = a) {j : A →ₐ[k] K}
    (hj : Function.Injective j) : ∃ b : B →ₐ[k] K, b.comp f = j := by
  have : IsDomain A := hj.isDomain j
  let := f.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algHom f
  have : IsScalarTower k A K := .of_algHom j
  have hB : Function.Injective (algebraMap A B) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ by_contra fun h0 ↦ ?_
    obtain ⟨a, ha⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) h0
    obtain ⟨b, rfl⟩ := h a
    exact ha ((congrArg b hc).trans (map_zero b))
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 hj
  let := FractionRing.liftAlgebra A K
  have : Module.Flat A K := Module.Flat.trans A (FractionRing A) K
  have : Algebra.FiniteType A B := .of_restrictScalars_finiteType k A B
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left A K B hB
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[A] B)
  obtain ⟨b, -⟩ := Unicity.exists_algHom_ker_eq (k := K) m
  let b' : B →ₐ[A] K := (b.restrictScalars A).comp Algebra.TensorProduct.includeRight
  exact ⟨b'.restrictScalars k, AlgHom.ext b'.commutes⟩

/-- A nilpotent matrix over a domain has a power of bounded exponent that vanishes. -/
theorem IsNilpotent.matrix_pow_card {R n : Type*} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] {N : Matrix n n R} (hN : IsNilpotent N) : N ^ Fintype.card n = 0 := by
  have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  have h' := N.aeval_self_charpoly
  rwa [sub_eq_zero.1 h, map_pow, Polynomial.aeval_X] at h'

namespace HopfAlgebra

variable {k H K X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [AddCommGroup X]

/-- A tangent vector has its values in a subalgebra of finite type. -/
theorem exists_tangentBaseChange_val_eq [Algebra.FiniteType k H] (v : tangentSpace k H K) :
    ∃ (A : Subalgebra k K) (w : tangentSpace k H A), A.FG ∧ tangentBaseChange A.val w = v := by
  classical
  obtain ⟨S, hS⟩ := ‹Algebra.FiniteType k H›.out
  let A := Algebra.adjoin k ((v : H →ₗ[k] K) '' S)
  have hA (h : H) : (v : H →ₗ[k] K) h ∈ A := by
    have hh : h ∈ Algebra.adjoin k (S : Set H) := hS ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, tangentSpace_apply_one, smul_zero]
      exact zero_mem A
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [v.2]
      exact add_mem (mul_mem (A.algebraMap_mem _) hy) (mul_mem hx (A.algebraMap_mem _))
  refine ⟨A, ⟨(v : H →ₗ[k] K).codRestrict A.toSubmodule hA, fun a b ↦ Subtype.ext (v.2 a b)⟩,
    ⟨S.image (v : H →ₗ[k] K), by rw [Finset.coe_image]⟩, rfl⟩

/-- Points of the group and additive maps have a universal family. -/
theorem exists_universal_points [Algebra.FiniteType k H] [Free ℤ X] [Module.Finite ℤ X]
    (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra.FiniteType k C) (i : A →ₐ[k] C)
      (g : Points k H C) (s : X →+ C), ∀ {R : Type u} [CommRing R] [Algebra k R] (a : A →ₐ[k] R)
        (g' : Points k H R) (s' : X →+ R), ∃ φ : C →ₐ[k] R, φ.comp i = a ∧
          pointsMap k H φ g = g' ∧ ∀ x, φ (s x) = s' x := by
  let b := Module.Free.chooseBasis ℤ X
  let F := H ⊗[k] MvPolynomial (Module.Free.ChooseBasisIndex ℤ X) k
  have : Algebra.FiniteType k F := .trans (S := H) inferInstance inferInstance
  have : Algebra.FiniteType k (A ⊗[k] F) := .trans (S := A) inferInstance inferInstance
  let i₂ : F →ₐ[k] A ⊗[k] F := Algebra.TensorProduct.includeRight
  refine ⟨A ⊗[k] F, inferInstance, inferInstance, this, Algebra.TensorProduct.includeLeft,
    Points.ofAlgHom k H (i₂.comp Algebra.TensorProduct.includeLeft),
    (b.constr ℤ fun i ↦ i₂ (Algebra.TensorProduct.includeRight
      (MvPolynomial.X i))).toAddMonoidHom, fun a g s ↦ ?_⟩
  let ψ := Algebra.TensorProduct.productMap g.toAlgHom (MvPolynomial.aeval fun i ↦ s (b i))
  let φ := Algebra.TensorProduct.productMap a ψ
  have hφ : φ.comp i₂ = ψ := Algebra.TensorProduct.productMap_right _ _
  refine ⟨φ, Algebra.TensorProduct.productMap_left _ _, ?_, ?_⟩
  · rw [Points.pointsMap_ofAlgHom, ← AlgHom.comp_assoc, hφ,
      Algebra.TensorProduct.productMap_left, Points.ofAlgHom_toAlgHom]
  · refine DFunLike.congr_fun (f := (AddMonoidHomClass.toAddMonoidHom φ).comp _) (g := s)
      (AddMonoidHom.toIntLinearMap_injective (b.ext fun i ↦ ?_))
    change φ (b.constr ℤ _ (b i)) = s (b i)
    rw [b.constr_basis]
    refine (AlgHom.congr_fun hφ _).trans ((AlgHom.congr_fun
      (Algebra.TensorProduct.productMap_right _ _) (MvPolynomial.X i)).trans ?_)
    exact MvPolynomial.aeval_X _ i

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsAlgClosed K] [Module.Finite ℤ X] {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  {D : CellDatum k H ι X Y}

/-- **Jordan decomposition of tangent vectors.**  A tangent vector with values in an algebraically
closed field is conjugate to the sum of a vector of the torus and a nilpotent matrix without entries
between different eigenvalues. -/
theorem IsReductive.exists_tangentAdjoint_eq_add (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) {n : ℕ} (V : WeightRep D.torus n) (v : tangentSpace k H K) :
    ∃ (g : Points k H K) (s : X →+ K) (N : Matrix (Fin n) (Fin n) K),
      V.tangentMat (tangentAdjoint g v) = diagonal (fun i ↦ s (V.χ i)) + N ∧ IsNilpotent N ∧
        ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0 := by
  have : IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
  have : IsTorsionFree ℤ X := inferInstance
  obtain ⟨A, w, hA, rfl⟩ := exists_tangentBaseChange_val_eq v
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.1 hA
  obtain ⟨C, _, _, _, i, g, s, h⟩ := exists_universal_points (k := k) (H := H) (X := X) A
  let M := V.tangentMat (tangentAdjoint g (tangentBaseChange i w)) - diagonal fun i ↦ s (V.χ i)
  have hM {R : Type u} [CommRing R] [Algebra k R] (φ : C →ₐ[k] R) : M.map φ =
      V.tangentMat (tangentAdjoint (pointsMap k H φ g) (tangentBaseChange (φ.comp i) w)) -
        diagonal fun i ↦ φ (s (V.χ i)) := by
    have h1 := V.map_tangentMat φ (tangentAdjoint g (tangentBaseChange i w))
    rw [tangentMap_tangentAdjoint, tangentBaseChange_comp] at h1
    rw [h1, Matrix.map_sub _ (map_sub φ), Matrix.diagonal_map (map_zero φ)]
  let J : Ideal C := Ideal.span ((Set.range fun p : Fin n × Fin n ↦ (M ^ n) p.1 p.2) ∪
    Set.range fun p : Fin n × Fin n ↦ (s (V.χ p.1) - s (V.χ p.2)) * M p.1 p.2)
  have hJ {R : Type u} [CommRing R] [Algebra k R] (φ : C →ₐ[k] R) : (∀ x ∈ J, φ x = 0) ↔
      M.map φ ^ n = 0 ∧ ∀ p q, (φ (s (V.χ p)) - φ (s (V.χ q))) * M.map φ p q = 0 := by
    change J ≤ RingHom.ker φ ↔ _
    have hp : M.map φ ^ n = (M ^ n).map φ := (map_pow φ.mapMatrix M n).symm
    rw [Ideal.span_le, Set.union_subset_iff, Set.range_subset_iff, Set.range_subset_iff, hp]
    simp [← Matrix.ext_iff]
  obtain ⟨β, hβ⟩ := AlgHom.exists_comp_eq_of_forall_exists (f := (Ideal.Quotient.mkₐ k J).comp i)
    (j := A.val) (fun a ↦ by
      obtain ⟨g₀, s₀, N, h1, h2, h3⟩ := hG.exists_tangentAdjoint_eq_add_commute hD V
        (tangentBaseChange a w)
      obtain ⟨φ, rfl, rfl, hφ⟩ := h a g₀ s₀
      have hN : M.map φ = N := by
        rw [hM, h1]
        simp only [hφ, add_sub_cancel_left]
      refine ⟨Ideal.Quotient.liftₐ J φ ((hJ φ).2 ⟨?_, fun p q ↦ ?_⟩), rfl⟩
      · simpa [hN] using h2.matrix_pow_card
      · have h4 := congrFun (congrFun h3.eq p) q
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h4
        rw [hN, hφ, hφ, sub_mul, h4, mul_comm, sub_self]) Subtype.val_injective
  let ψ : C →ₐ[k] K := β.comp (Ideal.Quotient.mkₐ k J)
  obtain ⟨h1, h2⟩ := (hJ ψ).1 fun x hx ↦
    (congrArg β (Ideal.Quotient.eq_zero_iff_mem.2 hx)).trans (map_zero β)
  refine ⟨pointsMap k H ψ g, (AddMonoidHomClass.toAddMonoidHom ψ).comp s, M.map ψ, ?_, ⟨n, h1⟩,
    fun i j hij ↦ (mul_eq_zero.1 (h2 i j)).resolve_left (sub_ne_zero.2 hij)⟩
  rw [hM, ← hβ]
  exact (add_sub_cancel _ _).symm

end HopfAlgebra
