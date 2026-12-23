/-
Cohomology of roots of unity of products with the line and the punctured line.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Constants
import Canon.Lemmas.StatementNotions.EtaleCohomology.ConstantExtension

/-!
# Products with the line and the punctured line

Let `k` be an algebraically closed field and `B` a `k`-algebra whose cohomology of roots of unity
does not change under base change to strictly local algebras. Then the cohomology of a product with
`B` is, locally on the other factor, the cohomology of `B`. The line and the punctured line over `k`
have this property, and the line has no cohomology.

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionEquiv_includeLeft`: the projection from a product with
  an algebra without cohomology is an equivalence.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_CAlgHom`: the projection from the line over a ring
  is an equivalence.
-/

universe u v

open CategoryTheory Polynomial TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}

/-- Strictly local algebras over an algebraically closed field have no cohomology. -/
theorem isTorsionEquiv_ofId_of_isLocalRing (hN : (N : k) ≠ 0) (C : Type u) [CommRing C]
    [IsLocalRing C] [HasEtaleSections C] [Algebra k C] :
    J.IsTorsionEquiv N (Algebra.ofId k C) := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  have hNC : IsUnit (N : C) := by simpa using hN.isUnit.map (algebraMap k C)
  refine isTorsionEquiv_of_isTorsionAcyclic hN0
    (J.isTorsionAcyclic_of_hasEtaleSections hN0 hN.isUnit)
    (J.isTorsionAcyclic_of_hasEtaleSections hN0 hNC)
    (fun x _ h => (algebraMap k C).injective (h.trans (map_one _).symm)) fun y hy => ?_
  obtain ⟨x, hx, h⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq k k
    (monic_X_pow_sub_C 1 hN0) (x := IsLocalRing.residue C y) (by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← map_pow, hy, map_one, sub_self])
  have hx : x ^ N = 1 := by simpa [sub_eq_zero] using hx
  refine ⟨x, hx, eq_of_pow_eq_one_of_sub_mem_jacobson hN0 hNC ?_ hy ?_⟩
  · rw [← map_pow, hx, map_one]
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, ← Ideal.Quotient.eq]
    exact h

section Product

variable {B : Type u} [CommRing B] [Algebra k B]
  (hB : ∀ (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra k C],
    J.IsTorsionEquiv N (includeRight : B →ₐ[k] C ⊗[k] B))

include hB

/-- If `B` has no cohomology, neither has the projection from a product with `B`. -/
theorem isTorsionEquiv_includeLeft (hN : (N : k) ≠ 0) (hk : J.IsTorsionEquiv N (Algebra.ofId k B))
    (A : Type u) [CommRing A] [Algebra k A] :
    J.IsTorsionEquiv N (includeLeft : A →ₐ[k] A ⊗[k] B) := by
  refine FlasqueComplex.isTorsionEquiv_of_isStrictLocalization
    fun E C _ _ _ _ _ _ _ _ _ hC m hm hCm => ?_
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  have h : J.IsTorsionEquiv N (includeLeft : C →ₐ[k] C ⊗[k] B) := by
    refine (J.isTorsionEquiv_ofId_of_isLocalRing hN C).of_comp_right ?_
    rw [show (includeLeft : C →ₐ[k] C ⊗[k] B).comp (Algebra.ofId k C) =
      includeRight.comp (Algebra.ofId k B) from Subsingleton.elim _ _]
    exact (hB C).comp hk
  let e : C ⊗[k] B ≃ₐ[k] C ⊗[A] (A ⊗[k] B) :=
    (Algebra.TensorProduct.cancelBaseChange k A A C B).symm.restrictScalars k
  convert (FlasqueComplex.isTorsionEquiv_algEquiv e).comp h
  exact AlgHom.ext fun c => (Algebra.TensorProduct.cancelBaseChange_symm_tmul k A A C B c 1).symm

omit [IsAlgClosed k] in
/-- If the cohomology of `B` vanishes in a positive degree, classes of that degree on a product
with `B` vanish on an étale cover of the other factor. -/
theorem exists_cover_isTorsionBoundary {n : ℕ} (hn : ∀ x : J.obj (n + 1) B, N • x = 0 →
      J.d (n + 1) B x = 0 → J.IsTorsionBoundary N (n + 1) x) (A : Type u) [CommRing A] [Algebra k A]
    {z : J.obj (n + 1) (A ⊗[k] B)} (hNz : N • z = 0) (hz : J.d (n + 1) _ z = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (_ : Algebra A E) (_ : IsScalarTower k A E)
      (_ : Algebra.Etale A E) (_ : Module.FaithfullyFlat A E), J.IsTorsionBoundary N (n + 1)
        (J.map (n + 1) (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A E) (AlgHom.id k B))
          z) := by
  have hF (n : ℕ) := ((J.isFlasque n).torsion N).tensorRight (.of k B)
  have := (hF n).preservesFilteredColimits
  have := (hF (n + 1)).preservesFilteredColimits
  let T (C : Type u) [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] :
      A ⊗[k] B →ₐ[k] C ⊗[k] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A C) (AlgHom.id k B)
  obtain ⟨E, _, _, _, _, _, _, y, hy⟩ := exists_etale_app_eq_of_forall_isStrictLocalization
    (Functor.whiskerLeft (MonoidalCategory.tensorRight (CommAlgCat.of k B)) (J.torsionD N n))
    (fun A _ _ => (FunctorComplex.bijective_pi_of_isFlasque (hF n) A).2)
    (fun A _ _ => (FunctorComplex.bijective_pi_of_isFlasque (hF (n + 1)) A).1) ⟨z, hNz⟩
    fun C _ _ _ _ hC m hm hCm => by
      have := hC.isLocalRing
      have := hC.hasEtaleSections
      obtain ⟨x, hNx, hx, h⟩ := (hB C).surjective (n + 1) (J.map _ (T C) z)
        (by rw [← map_nsmul, hNz, map_zero]) (by rw [J.d_map, hz, map_zero])
      obtain ⟨y, hNy, hy⟩ := h.add ((hn x hNx hx).map includeRight)
      exact ⟨⟨y, hNy⟩, Subtype.ext (hy.trans (sub_add_cancel _ _))⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, y.1, y.2, congr_arg Subtype.val hy⟩

omit [IsAlgClosed k] in
/-- If the classes of `B` in a positive degree are the multiples of one class, the classes of that
degree on a product with `B` are, locally on the other factor, multiples of its inverse image. -/
theorem exists_etale_isTorsionBoundary_sub {n : ℕ} {c : J.obj (n + 1) B} (hNc : N • c = 0)
    (hn : ∀ x : J.obj (n + 1) B, N • x = 0 → J.d (n + 1) B x = 0 →
      ∃ m : ℤ, J.IsTorsionBoundary N (n + 1) (x - m • c)) {A : Type u} [CommRing A] [Algebra k A]
    {z : J.obj (n + 1) (A ⊗[k] B)} (hNz : N • z = 0) (hz : J.d (n + 1) _ z = 0)
    (p : PrimeSpectrum A) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra k E) (_ : Algebra A E) (_ : IsScalarTower k A E)
      (_ : Algebra.Etale A E), p ∈ Set.range (PrimeSpectrum.comap (algebraMap A E)) ∧
      ∃ m : ℤ, J.IsTorsionBoundary N (n + 1)
        (J.map (n + 1) (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A E) (AlgHom.id k B)) z
          - m • J.map (n + 1) (includeRight : B →ₐ[k] E ⊗[k] B) c) := by
  have hF (n : ℕ) := ((J.isFlasque n).torsion N).tensorRight (.of k B)
  have := (hF n).preservesFilteredColimits
  have := (hF (n + 1)).preservesFilteredColimits
  let T (C : Type u) [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] :
      A ⊗[k] B →ₐ[k] C ⊗[k] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A C) (AlgHom.id k B)
  obtain ⟨C, _, _, hC, hp⟩ := exists_isStrictLocalization p.asIdeal
  let := ((algebraMap A C).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq' rfl
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  obtain ⟨x, hNx, hx, h⟩ := (hB C).surjective (n + 1) (J.map _ (T C) z)
    (by rw [← map_nsmul, hNz, map_zero]) (by rw [J.d_map, hz, map_zero])
  obtain ⟨m, hm⟩ := hn x hNx hx
  let c' : J.obj (n + 1) (A ⊗[k] B) := J.map (n + 1) includeRight c
  have hc' : N • (z - m • c') = 0 := by
    rw [smul_sub, hNz, smul_comm, ← map_nsmul, hNc, map_zero, smul_zero, sub_zero]
  have hT (E : Type u) [CommRing E] [Algebra k E] [Algebra A E] [IsScalarTower k A E] :
      J.map (n + 1) (T E) (z - m • c') =
        J.map (n + 1) (T E) z - m • J.map (n + 1) includeRight c := by
    rw [map_sub, map_zsmul, ← J.map_comp, show (T E).comp includeRight = includeRight from
      AlgHom.ext fun b => congr_arg (· ⊗ₜ[k] b) (map_one (algebraMap A E))]
  obtain ⟨E, _, _, _, _, _, hE, y, hy⟩ := hC.exists_etale_app_eq
    (Functor.whiskerLeft (MonoidalCategory.tensorRight (CommAlgCat.of k B)) (J.torsionD N n))
    (x := ⟨z - m • c', hc'⟩) hp (by
      obtain ⟨y, hNy, hy⟩ := h.add (hm.map includeRight)
      refine ⟨⟨y, hNy⟩, Subtype.ext (hy.trans ?_)⟩
      refine Eq.trans ?_ (hT C).symm
      rw [map_sub, map_zsmul]
      abel)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hE, m, y.1,
    y.2, (congr_arg Subtype.val hy).trans (hT E)⟩

end Product

section Line

variable (hN : (N : k) ≠ 0)

include hN

/-- If the cohomology of an étale algebra over the line does not change under extension of the
constants to algebraically closed fields, then it does not change under extension of the constants
to strictly local algebras. -/
theorem isTorsionEquiv_includeRight_of_hasEtaleSections {B : Type u} [CommRing B] [Algebra k B]
    [Algebra k[X] B] [IsScalarTower k k[X] B] [Algebra.Etale k[X] B]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K],
      J.IsTorsionEquiv N (includeRight : B →ₐ[k] K ⊗[k] B))
    (C : Type u) [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra k C] :
    J.IsTorsionEquiv N (includeRight : B →ₐ[k] C ⊗[k] B) :=
  isTorsionEquiv_includeRight_of_isLocalRing
    (fun V _ _ _ _ _ => J.isTorsionEquiv_includeRight_of_isAlgClosed hN V (h (FractionRing V)))
    (fun h => hN (by rw [h, Nat.cast_zero])) hN.isUnit C

/-- The projection from the product with the line is an equivalence. -/
theorem isTorsionEquiv_includeLeft_polynomial (A : Type u) [CommRing A] [Algebra k A] :
    J.IsTorsionEquiv N (includeLeft : A →ₐ[k] A ⊗[k] k[X]) := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  refine J.isTorsionEquiv_includeLeft (J.isTorsionEquiv_includeRight_of_hasEtaleSections hN
    (J.isTorsionEquiv_includeRight_polynomial hN)) hN (isTorsionEquiv_of_isTorsionAcyclic hN0
      (J.isTorsionAcyclic_of_hasEtaleSections hN0 hN.isUnit) (J.isTorsionAcyclic_polynomial hN)
      (fun x _ h => C_injective (h.trans C_1.symm)) fun y hy => ?_) A
  obtain ⟨x, -, rfl⟩ := Polynomial.isUnit_iff.1 (.of_pow_eq_one hy hN0)
  exact ⟨x, C_injective (by rw [C_pow, hy, C_1]), rfl⟩

/-- **Homotopy invariance**: a ring and the line over it have the same cohomology of roots of
unity. -/
theorem isTorsionEquiv_CAlgHom (A : Type u) [CommRing A] [Algebra k A] :
    J.IsTorsionEquiv N (CAlgHom : A →ₐ[k] A[X]) := by
  convert (FlasqueComplex.isTorsionEquiv_algEquiv (polyEquivTensor k A).symm).comp
    (J.isTorsionEquiv_includeLeft_polynomial hN A)
  exact AlgHom.ext fun a => by simp [smul_eq_C_mul]

end Line

end StatementNotions.EtaleCohomology.UnitsResolution
