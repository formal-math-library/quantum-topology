import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.MainEquivalence.Connected.Elimination
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Elimination over a smooth algebra

Let `S` be a smooth algebra over `R`.  Homogeneous equations with coefficients in `S` for unknowns
in a field over `R` have a solution other than zero, over an algebraically closed field, exactly
over a closed subset of the spectrum of `R`.  In fact smooth morphisms are open and have reduced
fibres, so the solutions are the zeros of polynomials with coefficients in `R`, and the homogeneous
components of these polynomials vanish at the solutions, too.

## Main results

* `MvPolynomial.exists_opens_forall_eq_zero_iff`
-/

universe u

open TensorProduct

namespace MvPolynomial

attribute [local instance] algebraMvPolynomial

/-- The homogeneous components of a polynomial that vanishes on a line through zero vanish on this
line. -/
theorem aeval_homogeneousComponent_eq_zero {σ R K : Type*} [CommRing R] [Field K] [Infinite K]
    [Algebra R K] {g : MvPolynomial σ R} {v : σ → K} (h : ∀ t : K, aeval (t • v) g = 0) (e : ℕ) :
    aeval v (homogeneousComponent e g) = 0 := by
  have key (c : ℕ → K) (N : ℕ) (hc : ∀ t : K, ∑ i ∈ Finset.range N, c i * t ^ i = 0) (i : ℕ)
      (hi : i < N) : c i = 0 := by
    have hP : ∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i = 0 :=
      Polynomial.funext fun t ↦ by simpa [Polynomial.eval_finsetSum] using hc t
    simpa [Polynomial.coeff_X_pow, hi] using congrArg (Polynomial.coeff · i) hP
  by_cases he : e < g.totalDegree + 1
  · refine key (fun i ↦ aeval v (homogeneousComponent i g)) _ (fun t ↦ ?_) e he
    rw [← h t, ← congrArg (aeval (t • v)) (sum_homogeneousComponent g), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, eval_smul_of_isHomogeneous
      ((homogeneousComponent_isHomogeneous i g).map _), mul_comm]
  · rw [homogeneousComponent_eq_zero e g (by lia), map_zero]

/-- Whether homogeneous equations have a solution other than zero over an algebraically closed field
depends only on the point of the spectrum of the coefficients. -/
theorem forall_eq_zero_iff_of_isAlgClosed {R K : Type*} [CommRing R] [Field K] [IsAlgClosed K]
    [Algebra R K] {n : ℕ} {ι : Type*} (F : ι → MvPolynomial (Fin n) R) {d : ι → ℕ}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    (∀ v : Fin n → AlgebraicClosure
      (PrimeSpectrum.comap (algebraMap R K) ⊥).asIdeal.ResidueField,
        (∀ i, aeval v (F i) = 0) → v = 0) ↔
      ∀ v : Fin n → K, (∀ i, aeval v (F i) = 0) → v = 0 := by
  let p := PrimeSpectrum.comap (algebraMap R K) ⊥
  let κ := p.asIdeal.ResidueField
  constructor
  · intro h v hv
    obtain ⟨s, hs, N, h⟩ := exists_mul_X_pow_mem F hF p h
    refine funext fun j ↦ ?_
    have : Ideal.span (Set.range F) ≤ RingHom.ker (aeval (R := R) v) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 hv)
    have := this (h j)
    rw [RingHom.mem_ker, _root_.map_mul, map_pow, aeval_X, aeval_C, mul_eq_zero] at this
    exact eq_zero_of_pow_eq_zero (this.resolve_left hs)
  · intro h v hv
    let σ : κ →ₐ[R] K := Ideal.ResidueField.liftₐ _ (Algebra.ofId R K)
      (fun a ha ↦ ha) fun a ha ↦ IsUnit.mk0 _ ha
    let _ : Algebra κ K := σ.toAlgebra
    have : IsScalarTower R κ K := .of_algebraMap_eq' σ.comp_algebraMap.symm
    let τ : AlgebraicClosure κ →ₐ[R] K := (IsAlgClosed.lift : _ →ₐ[κ] K).restrictScalars R
    have := h (τ ∘ v) fun i ↦
      (comp_aeval_apply v τ (F i)).symm.trans ((congrArg τ (hv i)).trans (map_zero τ))
    exact funext fun j ↦ τ.toRingHom.injective ((congrFun this j).trans (map_zero _).symm)

section Image

variable {R S K : Type u} [CommRing R] [CommRing S] [Algebra R S] [Field K] [Algebra R K] {n : ℕ}

/-- The value in `K ⊗[R] S` of a polynomial with coefficients in `S` at a point over `K`. -/
noncomputable abbrev tensorEval (v : Fin n → K) : MvPolynomial (Fin n) S →+* K ⊗[R] S :=
  eval₂Hom (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom fun j ↦ v j ⊗ₜ[R] 1

/-- Values of homogeneous polynomials on a line through zero. -/
theorem tensorEval_smul {F : MvPolynomial (Fin n) S} {d : ℕ} (hF : F.IsHomogeneous d) (t : K)
    (v : Fin n → K) :
    tensorEval (R := R) (t • v) F = (t ⊗ₜ[R] 1) ^ d * tensorEval (R := R) v F := by
  have := eval_smul_of_isHomogeneous (hF.map
    (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom) (t ⊗ₜ[R] 1)
      fun j ↦ v j ⊗ₜ[R] 1
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map] at this
  refine Eq.trans (congrArg (eval₂ _ · F) (funext fun j ↦ ?_)) this
  simp

/-- The value of a polynomial with coefficients in `R` comes from the field. -/
theorem tensorEval_comp_algebraMap (v : Fin n → K) :
    (tensorEval (R := R) (S := S) v).comp (algebraMap (MvPolynomial (Fin n) R) _) =
      (algebraMap K (K ⊗[R] S)).comp (aeval v).toRingHom := by
  rw [algebraMap_def]
  exact ringHom_ext (fun r ↦ by simp [Algebra.TensorProduct.algebraMap_apply]) fun j ↦ by
    simp [Algebra.TensorProduct.algebraMap_apply]

/-- A point over a field lies in the image of the locus of a polynomial with coefficients in a
smooth algebra exactly when the value of the polynomial is not zero. -/
theorem mem_image_comap_basicOpen_iff [Algebra.Smooth R S] (F : MvPolynomial (Fin n) S)
    (v : Fin n → K) :
    PrimeSpectrum.comap (aeval (R := R) v).toRingHom ⊥ ∈ PrimeSpectrum.comap
      (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) S)) ''
        (PrimeSpectrum.basicOpen F : Set (PrimeSpectrum (MvPolynomial (Fin n) S))) ↔
      tensorEval (R := R) v F ≠ 0 := by
  have : IsReduced (K ⊗[R] S) := SatakeTheory.isReduced_of_smooth K (K ⊗[R] S)
  constructor
  · intro h h₀
    refine (PrimeSpectrum.mem_image_comap_basicOpen F _).1 h ?_
    let A := MvPolynomial (Fin n) R
    let B := MvPolynomial (Fin n) S
    let x : PrimeSpectrum A := PrimeSpectrum.comap (aeval (R := R) v).toRingHom ⊥
    let _ : Algebra A K := (aeval v).toAlgebra
    have : IsScalarTower R A K := .of_algebraMap_eq' (aeval v).comp_algebraMap.symm
    have : Algebra.Smooth A B := .of_equiv (Algebra.IsPushout.equiv R A S B)
    let ρ : x.asIdeal.ResidueField →ₐ[A] K := Ideal.ResidueField.liftₐ _ (Algebra.ofId A K)
      (fun a ha ↦ ha) fun a ha ↦ IsUnit.mk0 _ ha
    have hρ : Function.Injective (Algebra.TensorProduct.map (AlgHom.id B B) ρ) :=
      Module.Flat.lTensor_preserves_injective_linearMap ρ.toLinearMap ρ.toRingHom.injective
    let χ : K ⊗[R] S →ₐ[R] B ⊗[A] K := Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeRight : K →ₐ[A] B ⊗[A] K).restrictScalars R)
      (((Algebra.ofId B (B ⊗[A] K)).restrictScalars R).comp ((Algebra.ofId S B).restrictScalars R))
      fun _ _ ↦ .all _ _
    have hX (j : Fin n) : (1 : B) ⊗ₜ[A] v j = (X j : B) ⊗ₜ[A] (1 : K) := by
      have h := Algebra.TensorProduct.tmul_one_eq_one_tmul (A := B) (B := K) (X j : A)
      rw [show algebraMap A B (X j) = X j from map_X _ j,
        show algebraMap A K (X j) = v j from aeval_X v j] at h
      exact h.symm
    have hχ : χ.toRingHom.comp (tensorEval v) = algebraMap B (B ⊗[A] K) :=
      ringHom_ext (fun s ↦ (congrArg χ (eval₂_C _ _ s)).trans
        ((Algebra.TensorProduct.lift_tmul _ _ _ 1 s).trans ((congrArg (· * _) (map_one _)).trans
          (one_mul _)))) fun j ↦ (congrArg χ (eval₂_X _ _ j)).trans
        ((Algebra.TensorProduct.lift_tmul _ _ _ (v j) 1).trans ((congrArg (_ * ·) (map_one _)).trans
          ((mul_one _).trans (hX j))))
    have : algebraMap B (B ⊗[A] x.asIdeal.ResidueField) F = 0 := hρ (by
      rw [AlgHom.commutes, map_zero, ← hχ]
      exact (congrArg χ h₀).trans (map_zero χ))
    exact this ▸ .zero
  · intro h
    rw [Ne, ← isNilpotent_iff_eq_zero, ← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf] at h
    push Not at h
    obtain ⟨P, hP, hF⟩ := h
    refine ⟨PrimeSpectrum.comap (tensorEval (R := R) v) ⟨P, hP⟩, hF, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, tensorEval_comp_algebraMap,
      PrimeSpectrum.comap_comp_apply]
    exact congrArg _ (Subsingleton.elim _ _)

end Image

/-- **Elimination over a smooth algebra**: homogeneous equations with coefficients in a smooth
algebra over `R` have only the solution zero over an open subset of the spectrum of `R`. -/
theorem exists_opens_forall_eq_zero_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] {n : ℕ} {ι : Type*} (F : ι → MvPolynomial (Fin n) S) {d : ι → ℕ}
    (hF : ∀ i, (F i).IsHomogeneous (d i)) :
    ∃ U : TopologicalSpace.Opens (PrimeSpectrum R), ∀ (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra R K], PrimeSpectrum.comap (algebraMap R K) ⊥ ∈ U ↔ ∀ v : Fin n → K,
        (∀ i, (F i).eval₂ (Algebra.TensorProduct.includeRight : S →ₐ[R] K ⊗[R] S).toRingHom
          (fun j ↦ v j ⊗ₜ[R] 1) = 0) → v = 0 := by
  let A := MvPolynomial (Fin n) R
  let B := MvPolynomial (Fin n) S
  have : Algebra.Smooth A B := .of_equiv (Algebra.IsPushout.equiv R A S B)
  let Y : Set (PrimeSpectrum A) := (⋃ i, PrimeSpectrum.comap (algebraMap A B) ''
    (PrimeSpectrum.basicOpen (F i) : Set (PrimeSpectrum B)))ᶜ
  have hY : IsClosed Y := isClosed_compl_iff.2 (isOpen_iUnion fun i ↦
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation _
      (PrimeSpectrum.basicOpen (F i)).isOpen)
  let J := PrimeSpectrum.vanishingIdeal Y
  have hvY (K : Type u) [Field K] [Algebra R K] (v : Fin n → K) :
      (∀ i, tensorEval (R := R) v (F i) = 0) ↔
        PrimeSpectrum.comap (aeval (R := R) v).toRingHom ⊥ ∈ Y := by
    simp only [Y, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact forall_congr' fun i ↦ ((mem_image_comap_basicOpen_iff (F i) v).not_left).symm
  have hJ (K : Type u) [Field K] [Algebra R K] (v : Fin n → K) :
      (∀ i, tensorEval (R := R) v (F i) = 0) ↔ ∀ g ∈ J, aeval v g = 0 := by
    rw [hvY, ← hY.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    rfl
  have hJh {g : A} (hg : g ∈ J) (e : ℕ) : homogeneousComponent e g ∈ J := by
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).2 fun p hp ↦ ?_
    let K := AlgebraicClosure p.asIdeal.ResidueField
    let v (j : Fin n) : K := algebraMap A K (X j)
    have hp' : PrimeSpectrum.comap (aeval (R := R) v).toRingHom ⊥ = p := by
      rw [show aeval v = (Algebra.ofId A K).restrictScalars R from algHom_ext fun j ↦ aeval_X v j]
      ext a
      change algebraMap A K a = 0 ↔ _
      rw [IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField K, map_eq_zero,
        Ideal.algebraMap_residueField_eq_zero]
    have hv := (hvY K v).2 (hp'.symm ▸ hp)
    rw [← hp']
    exact aeval_homogeneousComponent_eq_zero (fun t ↦ (hJ K (t • v)).1
      (fun i ↦ by rw [tensorEval_smul (hF i), hv, mul_zero]) g hg) e
  let H := {h : A × ℕ // h.1 ∈ J ∧ h.1.IsHomogeneous h.2}
  have hH (h : H) : h.1.1.IsHomogeneous h.1.2 := h.2.2
  refine ⟨⟨_, isOpen_setOf_forall_eq_zero (fun h : H ↦ h.1.1) hH⟩, fun K _ _ _ ↦
    (forall_eq_zero_iff_of_isAlgClosed _ hH).trans (forall_congr' fun v ↦ ?_)⟩
  refine imp_congr_left ⟨fun h ↦ (hJ K v).2 fun g hg ↦ ?_, fun h g ↦ (hJ K v).1 h _ g.2.1⟩
  rw [← sum_homogeneousComponent g, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ h ⟨(_, i), hJh hg i, homogeneousComponent_isHomogeneous i g⟩

end MvPolynomial
