/-
Torsion cohomology of base changes to strictly local rings.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Devissage
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Connected

/-!
# Strictly local rings of constants

Let `B` be a `k`-algebra whose torsion cohomology does not change under base change to integrally
closed domains with algebraically closed field of fractions. Then it does not change under base
change to strictly local rings.

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionEquiv_of_isNilpotent`: quotients by nil ideals are
  equivalences.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_includeRight_of_isLocalRing`: base change to
  strictly local rings.
-/

universe u v

open TensorProduct IsLocalRing

namespace StatementNotions

/-- The kernel of a homomorphism from a local integral algebra to a domain over a field that is
integral over the local base ring is the maximal ideal. -/
theorem IsLocalRing.ker_eq_maximalIdeal_of_isIntegral {C K V D : Type*} [CommRing C] [IsLocalRing C]
    [Field K] [Algebra C K] [Algebra.IsIntegral C K] [CommRing V] [IsLocalRing V] [Algebra C V]
    [Algebra.IsIntegral C V] [CommRing D] [IsDomain D] [Algebra C D] (a : V →ₐ[C] D)
    (b : K →ₐ[C] D) : RingHom.ker a = maximalIdeal V := by
  have : (RingHom.ker a).IsPrime := RingHom.ker_isPrime a
  refine eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := C) _ ?_)
  have h : (RingHom.ker a).comap (algebraMap C V) = RingHom.ker (algebraMap C K) := by
    ext c
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, AlgHom.commutes, ← b.commutes,
      map_eq_zero_iff b b.toRingHom.injective]
  rw [h, HasEtaleSections.ker_algebraMap_of_isIntegral]
  infer_instance

/-- Let `K` be a field and `V` a local ring, both integral over a local ring `C` with étale
sections. Every map from `V` to a domain over `K` factors through every map from `V` to `K`. -/
theorem HasEtaleSections.algHom_apply_eq {C K V D : Type*} [CommRing C] [IsLocalRing C]
    [HasEtaleSections C] [Field K] [Algebra C K] [Algebra.IsIntegral C K] [CommRing V]
    [IsLocalRing V] [Algebra C V] [Algebra.IsIntegral C V] [CommRing D] [IsDomain D] [Algebra C D]
    (φ : V →ₐ[C] K) (a : V →ₐ[C] D) (b : K →ₐ[C] D) (v : V) : a v = b (φ v) := by
  obtain ⟨q, _⟩ := ExpChar.exists K
  have : ExpChar D q := expChar_of_injective_ringHom b.toRingHom.injective q
  obtain ⟨n, c, hc⟩ := exists_pow_expChar_pow_eq C K q (φ v)
  have h : v ^ q ^ n - algebraMap C V c ∈ RingHom.ker a := by
    rw [IsLocalRing.ker_eq_maximalIdeal_of_isIntegral a b,
      ← IsLocalRing.ker_eq_maximalIdeal_of_isIntegral φ (.id C K)]
    simp [hc]
  have h' : (a v - b (φ v)) ^ q ^ n = 0 := by
    rw [sub_pow_expChar_pow, ← map_pow b, hc, b.commutes]
    simpa using h
  exact sub_eq_zero.1 (pow_eq_zero_iff (expChar_pow_pos D q n).ne' |>.1 h')

namespace EtaleCohomology.UnitsResolution

variable {k : Type u} [CommRing k] {J : UnitsResolution.{u, v} k} {N : ℕ}

/-- Quotients by nil ideals are equivalences of torsion cohomology. -/
theorem isTorsionEquiv_of_isNilpotent (hN0 : N ≠ 0) {R S : Type u} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (hN : IsUnit (N : R)) (f : R →ₐ[k] S) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → IsNilpotent x) : J.IsTorsionEquiv N f := by
  let := f.toAlgebra
  refine isTorsionEquiv_of_forall_isAlgClosed hN0 (Algebra.ofId R S) hN fun V _ _ _ _ _ _ _ _ ↦ ?_
  let σ : S →ₐ[R] V := AlgHom.liftOfSurjective (Algebra.ofId R S) hf (Algebra.ofId R V)
    fun x hx ↦ ((hker x hx).map (algebraMap R V)).eq_zero
  let g : V ⊗[R] R →ₐ[V] V ⊗[R] S := Algebra.TensorProduct.map (.id V V) (Algebra.ofId R S)
  let h : V ⊗[R] S →ₐ[V] V := Algebra.TensorProduct.lift (.id V V) σ fun _ _ ↦ .all _ _
  have hg : Function.Bijective g := by
    refine ⟨.of_comp (f := h) ?_, LinearMap.lTensor_surjective V hf⟩
    have hhg : h.comp g = Algebra.TensorProduct.rid R V V := by ext
    rw [← AlgHom.coe_comp, hhg]
    exact (Algebra.TensorProduct.rid R V V).injective
  exact FlasqueComplex.isTorsionEquiv_algEquiv ((AlgEquiv.ofBijective g hg).restrictScalars k)

variable {B : Type u} [CommRing B] [Algebra k B]
  (hB : ∀ (V : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
    [IsAlgClosed (FractionRing V)] [Algebra k V],
    J.IsTorsionEquiv N (Algebra.TensorProduct.includeRight : B →ₐ[k] V ⊗[k] B))

include hB

/-- If the torsion cohomology of `B` does not change under base change to integrally closed domains
with algebraically closed field of fractions, it does not change under base change to strictly local
rings. -/
theorem isTorsionEquiv_includeRight_of_isLocalRing (hN0 : N ≠ 0) (hN : IsUnit (N : k)) (C : Type u)
    [CommRing C] [IsLocalRing C] [HasEtaleSections C] [Algebra k C] :
    J.IsTorsionEquiv N (Algebra.TensorProduct.includeRight : B →ₐ[k] C ⊗[k] B) := by
  obtain ⟨K, _, _, _, _⟩ : ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra C K),
      Algebra.IsIntegral C K :=
    ⟨AlgebraicClosure (ResidueField C), inferInstance, inferInstance, inferInstance,
      .trans (ResidueField C)⟩
  let := ((algebraMap C K).comp (algebraMap k C)).toAlgebra
  have : IsScalarTower k C K := .of_algebraMap_eq' rfl
  have : IsAlgClosed (FractionRing K) :=
    .of_ringEquiv K _ (FractionRing.algEquiv K K).symm.toRingEquiv
  let f : C ⊗[k] B →ₐ[C] K ⊗[k] B := Algebra.TensorProduct.map (Algebra.ofId C K) (.id k B)
  have hf : J.IsTorsionEquiv N (f.restrictScalars k) := by
    refine isTorsionEquiv_of_forall_isAlgClosed hN0 f (by simpa using hN.map (algebraMap k C))
      fun V _ _ _ _ _ _ _ _ ↦ ?_
    have := HasEtaleSections.isLocalRing_of_isDomain C V
    obtain ⟨φ⟩ := IsAlgClosed.nonempty_algHom_of_isIntegral V K (A := C) (by
      rintro _ ⟨q, rfl⟩
      obtain rfl : q = ⊥ := Subsingleton.elim _ _
      have h : ((closedPoint V).asIdeal.comap (algebraMap C V)).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal V)
      exact ⟨closedPoint V, PrimeSpectrum.ext ((eq_maximalIdeal h).trans
        (HasEtaleSections.ker_algebraMap_of_isIntegral C K).symm)⟩)
    let e : V ⊗[C] (C ⊗[k] B) ≃ₐ[k] V ⊗[k] B :=
      (Algebra.TensorProduct.cancelBaseChange k C V V B).restrictScalars k
    let P : V ⊗[C] (K ⊗[k] B) →ₐ[C] K ⊗[k] B :=
      Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp φ) (.id C _)
        fun _ _ ↦ .all _ _
    have hP : J.IsTorsionEquiv N (P.restrictScalars k) := by
      refine isTorsionEquiv_of_isNilpotent hN0 (by simpa using hN.map (algebraMap k _)) _
        (fun x ↦ ⟨1 ⊗ₜ x, by simp [P, ← Algebra.TensorProduct.one_def]⟩)
        fun x hx ↦ nilpotent_iff_mem_prime.2 fun p hp ↦ ?_
      let mk := Ideal.Quotient.mkₐ C p
      have key (x) : mk x = mk (1 ⊗ₜ P x) := by
        induction x with
        | zero => simp
        | add x y hx hy => rw [map_add, hx, hy, map_add, TensorProduct.tmul_add, map_add]
        | tmul v s =>
          have h := HasEtaleSections.algHom_apply_eq (D := V ⊗[C] (K ⊗[k] B) ⧸ p) φ
            (mk.comp Algebra.TensorProduct.includeLeft)
            (mk.comp (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)) v
          have h1 : v ⊗ₜ[C] s = (v ⊗ₜ 1) * (1 ⊗ₜ s) := by simp
          have h2 : (1 : V) ⊗ₜ[C] P (v ⊗ₜ s) = (1 ⊗ₜ (φ v ⊗ₜ 1)) * (1 ⊗ₜ s) := by simp [P]
          rw [h2, h1, map_mul, map_mul]
          exact congr_arg (· * mk (1 ⊗ₜ s)) h
      have hx : P x = 0 := hx
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact (key x).trans (by rw [hx, TensorProduct.tmul_zero, map_zero])
    refine hP.of_comp_left (.of_comp_right ((FlasqueComplex.isTorsionEquiv_algEquiv e.symm).comp
      (hB V)) ?_)
    convert hB K
    ext b
    simp [f, e, P]
  refine hf.of_comp_left ?_
  convert hB K
  ext b
  simp [f]

end EtaleCohomology.UnitsResolution

end StatementNotions
