import Canon.Lemmas.Soergel.Singular.Step.DoubleResidue
import Canon.Lemmas.Soergel.Singular.Step.Linearity

/-!
# The maps of the step on the generators over both ends

Over the values of the variables of both ends the rings of the step are spanned by the polynomials
in the coefficients of the common alphabet, times the powers of `β` for two crossings; maps that
are linear over both ends agree when they agree there.  On these elements every map of the step is
an explicit residue.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.eq_of_zeroFree`, `eq_of_oneFree`, `eq_of_targetFree`: the test on generators.
* `Soergel.Singular.psiOne_free`, `psiTwo_free`, `phiOne_free`, `phiTwo_free`, `targetDown_free`,
  `zeroDown_free`, `oneDown_free`, `stepVertical_free`: the values.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a c i : ℕ}

section Test

variable {N : Type*} [CommRing N] [Algebra k N]

/-- The elements `β ^ m ξ(Y)` span the subalgebra of the common alphabet and `β`. -/
theorem stepFree_le_span (r : MvPolynomial (StepGen a c i) k) :
    ∀ u ∈ stepFree r, u ∈ Submodule.span k
      (Set.range fun p : ℕ × MvPolynomial (Fin i) k =>
        stepBeta r ^ p.1 * commonValue k (stepPoly r SquareGen.common) p.2) := by
  set S := Submodule.span k (Set.range fun p : ℕ × MvPolynomial (Fin i) k =>
    stepBeta r ^ p.1 * commonValue k (stepPoly r SquareGen.common) p.2)
  have h1 : (1 : StepRing k a c i r) ∈ S :=
    Submodule.subset_span ⟨(0, 1), by simp [commonValue]⟩
  suffices h : ∀ u ∈ stepFree r, ∀ x ∈ S, u * x ∈ S from fun u hu => mul_one u ▸ h u hu 1 h1
  intro u hu
  induction hu using Algebra.adjoin_induction with
  | mem v hv =>
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨m, ξ⟩, rfl⟩ := hx
      rcases hv with ⟨t, rfl⟩ | rfl
      · refine Submodule.subset_span ⟨(m, MvPolynomial.X t * ξ), ?_⟩
        simp only [commonValue, map_mul, MvPolynomial.aeval_X]
        ring
      · refine Submodule.subset_span ⟨(m + 1, ξ), ?_⟩
        simp only [pow_succ']
        ring
    | zero => rw [mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul t x _ hx => rw [mul_smul_comm]; exact S.smul_mem t hx
  | algebraMap t => intro x hx; rw [← Algebra.smul_def]; exact S.smul_mem t hx
  | add u v _ _ hu hv => intro x hx; rw [add_mul]; exact add_mem (hu x hx) (hv x hx)
  | mul u v _ _ hu hv => intro x hx; rw [mul_assoc]; exact hu _ (hv x hx)

/-- Maps that are linear over both ends and agree on `β ^ m ξ(Y)` are equal, in either ring of two
crossings. -/
theorem eq_of_stepFree {r : MvPolynomial (StepGen a c i) k} {s : StepVar a c → StepRing k a c i r}
    (htop : Algebra.adjoin k (Set.range s) ⊔ stepFree r = ⊤) {f g : StepRing k a c i r →ₗ[k] N}
    (t : StepVar a c → N) (hf : ∀ x y, f (s x * y) = t x * f y)
    (hg : ∀ x y, g (s x * y) = t x * g y)
    (h : ∀ (m : ℕ) (ξ : MvPolynomial (Fin i) k),
      f (stepBeta r ^ m * commonValue k (stepPoly r SquareGen.common) ξ) =
        g (stepBeta r ^ m * commonValue k (stepPoly r SquareGen.common) ξ)) : f = g := by
  refine linearMap_eq_of_mul htop (fun u hu => ?_) ?_
  · have hle : Submodule.span k (Set.range fun p : ℕ × MvPolynomial (Fin i) k =>
        stepBeta r ^ p.1 * commonValue k (stepPoly r SquareGen.common) p.2) ≤
          LinearMap.eqLocus f g :=
      Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2)
    exact hle (stepFree_le_span r u hu)
  · rintro _ ⟨x, rfl⟩
    exact ⟨(t x * ·), hf x, hg x⟩

/-- The test in the ring at `j = 0`. -/
theorem eq_of_zeroFree (ha : i ≤ a) (hc : i ≤ c) {f g : StepZero k a c i →ₗ[k] N}
    (t : StepVar a c → N) (hf : ∀ x y, f (zeroScalar x * y) = t x * f y)
    (hg : ∀ x y, g (zeroScalar x * y) = t x * g y)
    (h : ∀ (m : ℕ) (ξ : MvPolynomial (Fin i) k),
      f (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ) =
        g (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ)) : f = g :=
  eq_of_stepFree (adjoin_zeroScalar_sup_stepFree k ha hc) t hf hg h

/-- The test in the ring at `j = 1`, also in the last term. -/
theorem eq_of_oneFree_le (ha₀ : 0 < a) (ha : i ≤ a) (hc : i ≤ c) {f g : StepOne k a c i →ₗ[k] N}
    (t : StepVar a c → N) (hf : ∀ x y, f (oneScalar x * y) = t x * f y)
    (hg : ∀ x y, g (oneScalar x * y) = t x * g y)
    (h : ∀ (m : ℕ) (ξ : MvPolynomial (Fin i) k),
      f (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ) =
        g (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ)) : f = g :=
  eq_of_stepFree (adjoin_oneScalar_sup_stepFree k ha₀ ha hc) t hf hg h

/-- The test in the ring at `j = 1`. -/
theorem eq_of_oneFree (ha : i < a) (hc : i ≤ c) {f g : StepOne k a c i →ₗ[k] N}
    (t : StepVar a c → N) (hf : ∀ x y, f (oneScalar x * y) = t x * f y)
    (hg : ∀ x y, g (oneScalar x * y) = t x * g y)
    (h : ∀ (m : ℕ) (ξ : MvPolynomial (Fin i) k),
      f (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ) =
        g (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ)) : f = g :=
  eq_of_oneFree_le (by omega) ha.le hc t hf hg h

/-- The test on the single crossing with the root. -/
theorem eq_of_targetFree (ha : i ≤ a) (hc : i ≤ c + 1) {f g : StepTarget k a c i →ₗ[k] N}
    (t : StepVar a c → N) (hf : ∀ x y, f (targetScalar k a c i x * y) = t x * f y)
    (hg : ∀ x y, g (targetScalar k a c i x * y) = t x * g y)
    (h : ∀ ξ : MvPolynomial (Fin i) k,
      f (commonValue k (targetPoly k SquareGen.common) ξ) =
        g (commonValue k (targetPoly k SquareGen.common) ξ)) : f = g := by
  refine linearMap_eq_of_mul (adjoin_targetScalar_sup_targetFree k ha hc) (fun u hu => ?_) ?_
  · rw [targetFree, Algebra.adjoin_range_eq_range_aeval] at hu
    obtain ⟨ξ, rfl⟩ := hu
    exact h ξ
  · rintro _ ⟨x, rfl⟩
    exact ⟨(t x * ·), hf x, hg x⟩

end Test

/-! ### Values -/

/-- The common polynomial with one more root, the free point. -/
def joinCommon {U : Type*} [CommRing U] (Y : U[X]) : U[X][X] :=
  Y.map C * (X - C X)

theorem map_joinCommon {U V : Type*} [CommRing U] [CommRing V] (φ : U →+* V) (Y : U[X]) :
    (joinCommon Y).map (mapRingHom φ) = joinCommon (Y.map φ) := by
  rw [joinCommon, joinCommon, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, map_X]

theorem map_joinCommon_toClass {U : Type*} [CommRing U] (Y P cl : U[X]) :
    (joinCommon Y).map (toClass P cl) =
      Y.map (scalarClass P cl) * (X - C (toClass P cl X)) := by
  rw [joinCommon, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map]

theorem map_divided_toClass {U : Type*} [CommRing U] (f P cl : U[X]) :
    (divided f).map (toClass P cl) = f.map (scalarClass P cl) /ₘ (X - C (toClass P cl X)) := by
  rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub, map_X,
    map_C]

variable {R : Type*} [CommRing R] [Algebra k R] {T : Type*} [CommRing T] [Algebra k T]

/-- A pullback on the polynomials in the coefficients of a polynomial. -/
theorem map_commonValue_toClass {P cl : R[X]} (H : T →ₐ[k] classRing P cl) {Y : T[X]}
    {J : R[X][X]} (h : Y.map H.toRingHom = J.map (toClass P cl)) {n : ℕ}
    (ξ : MvPolynomial (Fin n) k) :
    H (commonValue k Y ξ) = toClass P cl (commonValue k J ξ) := by
  rw [map_commonValue k (toClass P cl) toClass_algebraMap J ξ, ← h]
  exact map_commonValue k H.toRingHom H.commutes Y ξ

omit [Algebra k R] in
/-- A residue with a class on a scalar times an element. -/
theorem residue_class_C_mul {P cl : R[X]} (t : R) (f : R[X]) :
    residue P (cl * (C t * f)) = t * residue P (cl * f) := by
  rw [mul_left_comm, residue_C_mul]

/-- `Ψ1` on the common alphabet. -/
theorem psiOne_free (hc : i ≤ c) (ξ : MvPolynomial (Fin i) k) :
    psiOne hc (commonValue k (targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)) ξ) =
      commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ := by
  refine (map_commonValue k (psiOne hc).toRingHom (psiOne hc).commutes _ ξ).trans ?_
  congr 1
  exact (map_targetHom' _ _ _ _).trans (isSquare_zeroJoined hc).map_hom.1

/-- `Ψ2` on the common alphabet. -/
theorem psiTwo_free (ha : i < a) (hc : i ≤ c) (ξ : MvPolynomial (Fin (i + 1)) k) :
    psiTwo ha hc (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ) =
      residue oneG (stepPoly (oneRel k a c i) .leftSecond *
        commonValue k (joinCommon (stepPoly (oneRel k a c i) SquareGen.common)) ξ) := by
  refine residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)
  refine ((map_targetHom' _ _ _ _).trans (split_psiTwoClass ha hc).map_hom.1).trans ?_
  exact (map_joinCommon_toClass _ _ _).symm

/-- The pullback of `Φ1` on `β ^ m ξ(Y)`. -/
theorem IsSquare.phiOne_value {Y A B C' D : R[X]} (h : IsSquare a (c + 1) i Y A B C' D)
    (hc : i ≤ c) {γ : R} (hγ : (Y * C').eval γ = 0) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    residueMap h.leftSecond.monic _ (h.phiOneHom k hc hγ)
        (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ) =
      commonValue k Y ξ * residue B (phiOneClass Y C' γ * X ^ m) := by
  obtain ⟨e1, e2, e3⟩ := h.cross_phiOneClass hγ
  rw [residueMap_eq (u := C (commonValue k Y ξ) * X ^ m) _ ?_,
    residue_class_C_mul]
  rw [map_mul, map_mul, map_pow, map_pow, mul_comm]
  refine congrArg₂ (· * ·) ?_ (congrArg (· ^ m) (zeroHom_beta _ _ _ _))
  rw [map_commonValue k (C : R →+* R[X]) (fun t => rfl)]
  refine map_commonValue_toClass _ ?_ ξ
  refine ((map_zeroHom _ _ _ _ _).trans ((h.map _).cross hc e1 e2 e3).map_hom.1).trans ?_
  rw [Polynomial.map_map]

/-- `Φ1` on `β ^ m ξ(Y)`. -/
theorem phiOne_free (hc : i ≤ c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    phiOne hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ) =
      commonValue k (targetPoly k SquareGen.common) ξ *
        residue (targetPoly k SquareGen.leftSecond)
          (phiOneClass (targetPoly k SquareGen.common) (targetPoly k SquareGen.rightFirst)
            (targetGamma k a c i) * X ^ m) :=
  (isSquare_targetPoly k a c i).phiOne_value hc eval_targetGamma_mul m ξ

/-- The pullback of `Φ2` on `β ^ m ξ(Y)`, for a root of the common polynomial. -/
theorem IsSquare.phiTwo_value {Y A B C' D : R[X]} (h : IsSquare a (c + 1) (i + 1) Y A B C' D)
    (ha : i < a) (hc : i ≤ c) {z γ : R} (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) (m : ℕ)
    (ξ : MvPolynomial (Fin i) k) :
    residueMap h.leftSecond.monic _ (h.phiTwoHom k ha hc hz hγ)
        (stepBeta _ ^ m * commonValue k (stepPoly _ SquareGen.common) ξ) =
      commonValue k (Y /ₘ (X - C z)) ξ * (Y /ₘ (X - C z)).eval γ * residue B (C' * X ^ m) := by
  rw [residueMap_eq (u := C (commonValue k (Y /ₘ (X - C z)) ξ) * X ^ m) _ ?_,
    residue_class_C_mul, phiTwoClass, mul_assoc (C _), residue_C_mul, mul_assoc]
  rw [map_mul, map_mul, map_pow, map_pow, mul_comm]
  refine congrArg₂ (· * ·) ?_ (congrArg (· ^ m) (oneHom_beta _ _ _ _))
  rw [map_commonValue k (C : R →+* R[X]) (fun t => rfl)]
  refine map_commonValue_toClass _ ?_ ξ
  refine ((map_oneHom _ _ _ _ _).trans (h.cross_merge_phiTwoClass ha hc hz hγ).map_hom.1).trans ?_
  rw [Polynomial.map_map, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C]

/-- `Φ2` on `β ^ m ξ(Y)`. -/
theorem phiTwo_free (ha : i < a) (hc : i ≤ c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    phiTwo ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ) =
      residue (targetPoly k SquareGen.common)
          (commonValue k (divided (targetPoly k SquareGen.common)) ξ *
            (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c (i + 1))))) *
        residue (targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1)))
          (targetPoly k SquareGen.rightFirst * X ^ m) := by
  nontriviality StepTarget k a c (i + 1)
  set Y := targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))
  have hY : Y.Monic := (hasTop_targetPoly k _).monic
  have hd : (divided Y).map (AdjoinRoot.mk Y) =
      Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y)) := by
    rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub,
      map_X, map_C, AdjoinRoot.mk_X]
    rfl
  refine (congrArg (rootCoeff hY i) (isSquare_commonRoot.phiTwo_value ha hc eval_commonRoot.1
    eval_commonRoot.2 m ξ)).trans ?_
  have e1 : residue
      ((targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1))).map
        (AdjoinRoot.of Y))
      ((targetPoly k SquareGen.rightFirst).map (AdjoinRoot.of Y) * X ^ m) =
      algebraMap (StepTarget k a c (i + 1)) (AdjoinRoot Y) (residue (targetPoly k SquareGen.leftSecond)
        (targetPoly k SquareGen.rightFirst * X ^ m)) := by
    rw [AdjoinRoot.algebraMap_eq, ← residue_map _ (hasTop_targetPoly k _).monic]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X]
  have e2 : commonValue k (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y))) ξ *
      (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y))).eval
        (AdjoinRoot.of Y (targetGamma k a c (i + 1))) =
      AdjoinRoot.mk Y (commonValue k (divided Y) ξ *
        (Y /ₘ (X - C (targetGamma k a c (i + 1))))) := by
    rw [map_mul, ← hd, ← eval_C_divided]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (map_commonValue k (AdjoinRoot.mk Y) (fun t => rfl) _ ξ).symm
    · rw [← AdjoinRoot.mk_C, eval_map_apply]
  rw [e1, e2, mul_comm, rootCoeff_algebraMap_mul, mul_comm, rootCoeff_mk_eq_residue hY]
  rw [(hasTop_targetPoly k _).natDegree_eq, Nat.add_sub_cancel]

/-- The differential of the single crossing on the common alphabet. -/
theorem targetDown_free (ha : i < a) (hc : i ≤ c) (ξ : MvPolynomial (Fin (i + 1)) k) :
    targetDown ha hc (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ) =
      residue (targetPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a (c + 1) i))
        (targetPoly k SquareGen.rightSecond *
          commonValue k (joinCommon (targetPoly k SquareGen.common)) ξ) := by
  refine residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)
  refine ((map_targetHom' _ _ _ _).trans
    ((isSquare_targetPoly k a c i).split_class ha (by omega)).map_hom.1).trans ?_
  exact (map_joinCommon_toClass _ _ _).symm

/-- The differential of the first crossing at `j = 0` on `β ^ m ξ(Y)`. -/
theorem zeroDown_free (ha : i < a) (hc : i < c) (m : ℕ) (ξ : MvPolynomial (Fin (i + 1)) k) :
    zeroDown ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c (i + 1)) SquareGen.common) ξ) =
      stepBeta _ ^ m * residue (stepPoly (zeroRel k a c i) SquareGen.leftFirst)
        (stepPoly _ SquareGen.rightSecond *
          commonValue k (joinCommon (stepPoly _ SquareGen.common)) ξ) := by
  refine (residueMap_mul (t := stepBeta _ ^ m) _ ?_ _).trans (congrArg (_ * ·) ?_)
  · rw [map_pow, map_pow, map_pow]
    exact congrArg (· ^ m) (zeroHom_beta _ _ _ _)
  refine residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)
  refine ((map_zeroHom _ _ _ _ _).trans
    ((isSquare_stepPoly k a c i _).split_class ha hc).map_hom.1).trans ?_
  exact (map_joinCommon_toClass _ _ _).symm

/-- The differential of the first crossing at `j = 1` on `β ^ m ξ(Y)`. -/
theorem oneDown_free (ha : i < a) (hc : i < c) (m : ℕ) (ξ : MvPolynomial (Fin (i + 1)) k) :
    oneDown ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c (i + 1)) SquareGen.common) ξ) =
      stepBeta _ ^ m * residue (stepPoly (oneRel k a c i) SquareGen.leftFirst)
        (stepPoly _ SquareGen.rightSecond *
          commonValue k (joinCommon (stepPoly _ SquareGen.common)) ξ) := by
  refine (residueMap_mul (t := stepBeta _ ^ m) _ ?_ _).trans (congrArg (_ * ·) ?_)
  · rw [map_pow, map_pow, map_pow]
    exact congrArg (· ^ m) (oneHom_beta _ _ _ _)
  refine residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)
  refine ((map_oneHom _ _ _ _ _).trans
    ((isSquare_stepPoly k a c i _).split_class ha hc).map_hom.1).trans ?_
  exact (map_joinCommon_toClass _ _ _).symm

/-- The differential of the second crossing on `β ^ m ξ(Y)`. -/
theorem stepVertical_free (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    stepVertical (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ) =
      (stepGamma _ - stepBeta _) *
        (stepBeta _ ^ m * commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ) := by
  refine classMap_eq_of_mk _ ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  refine congrArg₂ (· * ·) (congrArg (· ^ m) (oneHom_beta _ _ _ _)) ?_
  refine Eq.trans ?_ (map_commonValue k (Ideal.Quotient.mkₐ k
    (killing (stepGamma (zeroRel k a c i) - stepBeta _))).toRingHom (AlgHom.commutes _)
      (stepPoly (zeroRel k a c i) SquareGen.common) ξ).symm
  refine (map_commonValue k (AlgHom.toRingHom _) (AlgHom.commutes _) _ ξ).trans ?_
  congr 1
  refine (map_oneHom _ _ _ _ _).trans ?_
  rw [stepPoly, Polynomial.map_map]
  rfl

end Soergel.Singular
