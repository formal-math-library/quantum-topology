import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Localization.Integral

/-!
# Germs of functions along the eigenvalue pairs

The functions of the eigenvalue pairs of two group elements, up to finitely many lines of constant
`m`, form an algebra over `ℂ(M)`. The representations that realise the pairs make up one
representation over it, and the eigenvalue `ℓ` of the longitude satisfies over `ℂ(M)` only the
multiples of the A-polynomial.

## Main results

* `Canon.CharacterVariety.exists_eigenvalueGermRepresentation`
* `Canon.CharacterVariety.IsAPolynomialOf.dvd_of_aeval_longitudeGerm`
-/

noncomputable section

open Filter Polynomial Matrix
open scoped MatrixGroups nonZeroDivisors

namespace Canon.CharacterVariety

variable {G : Type*} [Group G] (μ lam : G)

/-- The eigenvalue pairs, neglecting finitely many lines of constant `m`. -/
def eigenvalueFilter : Filter (ℂ × ℂ) :=
  comap Prod.snd cofinite ⊓ 𝓟 (eigenvalueSet μ lam)

/-- The germs of functions along the eigenvalue pairs. -/
abbrev EigenvalueGerm : Type := (eigenvalueFilter μ lam).Germ ℂ

variable {μ lam}

/-- A property that holds at the pairs off finitely many lines. -/
theorem eventually_eigenvalueFilter_iff {P : ℂ × ℂ → Prop} :
    (∀ᶠ x in eigenvalueFilter μ lam, P x) ↔
      ∃ S : Finset ℂ, ∀ x ∈ eigenvalueSet μ lam, x.2 ∉ S → P x := by
  rw [eigenvalueFilter, eventually_inf_principal, eventually_comap, eventually_cofinite]
  constructor
  · exact fun h => ⟨h.toFinset, fun x hx hxS =>
      Classical.not_not.1 (fun hP => hxS (h.mem_toFinset.2 fun h' => hP (h' x rfl hx)))⟩
  · rintro ⟨S, hS⟩
    refine S.finite_toSet.subset fun r hr => ?_
    by_contra hrS
    exact hr fun x hxr hx => hS x hx (hxr ▸ hrS)

variable (μ lam)

/-- A polynomial in `M` as a germ along the eigenvalue pairs. -/
def polynomialGerm : ℂ[X] →+* EigenvalueGerm μ lam :=
  (Germ.coeRingHom (eigenvalueFilter μ lam)).comp (RingHom.pi fun x => evalRingHom x.2)

/-- A nonzero polynomial in `M` is a unit along the eigenvalue pairs. -/
theorem isUnit_polynomialGerm (g : ℂ[X]⁰) : IsUnit (polynomialGerm μ lam g) := by
  classical
  refine IsUnit.of_mul_eq_one (Germ.coeRingHom (eigenvalueFilter μ lam) fun x =>
    ((g : ℂ[X]).eval x.2)⁻¹) ?_
  rw [polynomialGerm, RingHom.comp_apply, ← map_mul, ← map_one (Germ.coeRingHom _)]
  refine Germ.coe_eq.2 (eventually_eigenvalueFilter_iff.2
    ⟨(g : ℂ[X]).roots.toFinset, fun x _ hx => mul_inv_cancel₀ fun h => hx ?_⟩)
  rw [Multiset.mem_toFinset, mem_roots (nonZeroDivisors.coe_ne_zero g)]
  exact h

instance : Algebra (RatFunc ℂ) (EigenvalueGerm μ lam) :=
  (IsLocalization.lift (M := ℂ[X]⁰) (S := RatFunc ℂ) (isUnit_polynomialGerm μ lam)).toAlgebra

/-- The germ of a polynomial in `M`. -/
theorem algebraMap_polynomial (g : ℂ[X]) :
    algebraMap (RatFunc ℂ) (EigenvalueGerm μ lam) (algebraMap ℂ[X] (RatFunc ℂ) g) =
      polynomialGerm μ lam g :=
  IsLocalization.lift_eq _ g

/-- The eigenvalue of the longitude as a unit germ along the eigenvalue pairs. -/
def longitudeGerm : (EigenvalueGerm μ lam)ˣ where
  val := Germ.coeRingHom (eigenvalueFilter μ lam) fun x => x.1
  inv := Germ.coeRingHom (eigenvalueFilter μ lam) fun x => x.1⁻¹
  val_inv := by
    rw [← map_mul, ← map_one (Germ.coeRingHom _)]
    exact Germ.coe_eq.2 (eventually_eigenvalueFilter_iff.2
      ⟨∅, fun x hx _ => mul_inv_cancel₀ (ne_zero_of_mem_eigenvalueSet hx).1⟩)
  inv_val := by
    rw [← map_mul, ← map_one (Germ.coeRingHom _)]
    exact Germ.coe_eq.2 (eventually_eigenvalueFilter_iff.2
      ⟨∅, fun x hx _ => inv_mul_cancel₀ (ne_zero_of_mem_eigenvalueSet hx).1⟩)

/-- The germ of the inverse of `M`. -/
theorem algebraMap_X_inv :
    algebraMap (RatFunc ℂ) (EigenvalueGerm μ lam) RatFunc.X⁻¹ =
      Germ.coeRingHom (eigenvalueFilter μ lam) fun x => x.2⁻¹ := by
  refine left_inv_eq_right_inv (a := polynomialGerm μ lam Polynomial.X) ?_ ?_
  · rw [← algebraMap_polynomial, RatFunc.algebraMap_X, ← map_mul,
      inv_mul_cancel₀ RatFunc.X_ne_zero, map_one]
  · rw [polynomialGerm, RingHom.comp_apply, ← map_mul, ← map_one (Germ.coeRingHom _)]
    refine Germ.coe_eq.2 (eventually_eigenvalueFilter_iff.2 ⟨∅, fun x hx _ => ?_⟩)
    simp [(ne_zero_of_mem_eigenvalueSet hx).2]

/-- The representations behind the eigenvalue pairs make up one over the germs, in which `μ` has
the trace `M + M⁻¹` and `lam ^ k * μ ^ j` the trace `ℓ ^ k M ^ j + ℓ ^ (-k) M ^ (-j)`. -/
theorem exists_eigenvalueGermRepresentation :
    ∃ ρ : G →* SL(2, EigenvalueGerm μ lam),
      Matrix.trace (ρ μ).1 = algebraMap (RatFunc ℂ) _ (RatFunc.X + RatFunc.X⁻¹) ∧
      ∀ k j : ℕ, Matrix.trace (ρ (lam ^ k * μ ^ j)).1 =
        (longitudeGerm μ lam : EigenvalueGerm μ lam) ^ k *
            algebraMap (RatFunc ℂ) _ (RatFunc.X ^ j) +
          (((longitudeGerm μ lam)⁻¹ : (EigenvalueGerm μ lam)ˣ) : EigenvalueGerm μ lam) ^ k *
            algebraMap (RatFunc ℂ) _ (RatFunc.X⁻¹ ^ j) := by
  classical
  let r : ℂ × ℂ → (G →* SL(2, ℂ)) := fun x =>
    if h : x ∈ eigenvalueSet μ lam then h.choose else 1
  let φ : ((ℂ × ℂ) → ℂ) →+* EigenvalueGerm μ lam := Germ.coeRingHom _
  let ρ : G →* SL(2, EigenvalueGerm μ lam) :=
    { toFun := fun g => ⟨φ.mapMatrix (Matrix.of fun i j x => (r x g).1 i j), by
        rw [← RingHom.map_det, ← map_one φ]
        refine congrArg φ (funext fun x => ?_)
        have h := (r x g).2
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        exact h⟩
      map_one' := Subtype.ext <| by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          SpecialLinearGroup.coe_one, map_one]
        rcases eq_or_ne i j with rfl | h
        · simp only [Matrix.one_apply_eq]
          exact map_one φ
        · simp only [Matrix.one_apply_ne h]
          exact map_zero φ
      map_mul' := fun g h => Subtype.ext <| by
        show φ.mapMatrix _ = φ.mapMatrix _ * φ.mapMatrix _
        rw [← map_mul]
        refine congrArg φ.mapMatrix ?_
        ext i j x
        simp [Matrix.mul_apply, Finset.sum_apply] }
  have htrace : ∀ k j : ℕ, Matrix.trace (ρ (lam ^ k * μ ^ j)).1 =
      (longitudeGerm μ lam : EigenvalueGerm μ lam) ^ k *
          algebraMap (RatFunc ℂ) _ (RatFunc.X ^ j) +
        (((longitudeGerm μ lam)⁻¹ : (EigenvalueGerm μ lam)ˣ) : EigenvalueGerm μ lam) ^ k *
          algebraMap (RatFunc ℂ) _ (RatFunc.X⁻¹ ^ j) := fun k j => by
    rw [map_pow, map_pow, algebraMap_X_inv, ← RatFunc.algebraMap_X, algebraMap_polynomial,
      Matrix.trace_fin_two]
    change φ _ + φ _ = φ _ ^ k * φ _ ^ j + φ _ ^ k * φ _ ^ j
    simp only [← map_pow, ← map_mul, ← map_add]
    refine Germ.coe_eq.2 (eventually_eigenvalueFilter_iff.2 ⟨∅, fun x hx _ => ?_⟩)
    obtain ⟨v, hv, hl, hm⟩ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (r x lam).1 *ᵥ v = x.1 • v ∧ (r x μ).1 *ᵥ v = x.2 • v := by
      simp only [r, dif_pos hx]
      exact hx.choose_spec
    obtain ⟨hl0, hm0⟩ := ne_zero_of_mem_eigenvalueSet hx
    have hpow : ∀ (g : G) (c : ℂ) (n : ℕ), (r x g).1 *ᵥ v = c • v →
        (r x (g ^ n)).1 *ᵥ v = c ^ n • v := fun g c n hg => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hg,
          mulVec_smul, ih, smul_smul, pow_succ']
    set N := (r x (lam ^ k * μ ^ j)).1 with hN
    set c := x.1 ^ k * x.2 ^ j
    have hNv : N *ᵥ v = c • v := by
      rw [hN, map_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hpow μ _ j hm, mulVec_smul,
        hpow lam _ k hl, smul_smul, mul_comm]
    have h0 : (N - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 :=
      exists_mulVec_eq_zero_iff.1
        ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, hNv, sub_self]⟩
    have hdet : N.det = 1 := (r x (lam ^ k * μ ^ j)).2
    rw [det_fin_two] at hdet h0
    simp at h0
    simp only [RingHom.pi_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Matrix.of_apply,
      coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, ← hN]
    rw [inv_pow, inv_pow, ← mul_inv, show x.1 ^ k * x.2 ^ j = c from rfl]
    have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ hm0)
    field_simp
    linear_combination hdet - h0
  refine ⟨ρ, ?_, htrace⟩
  simpa [map_add] using htrace 0 1

variable {μ lam} {A : ℂ[X][X]}

/-- Where a polynomial is divisible by each irreducible factor of a squarefree one it is divisible
by it. -/
theorem dvd_of_squarefree_of_irreducible {M : Type*} [CommRing M] [IsDomain M]
    [UniqueFactorizationMonoid M] {a N : M} (ha : Squarefree a)
    (h : ∀ p, Irreducible p → p ∣ a → p ∣ N) : a ∣ N := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd ha not_squarefree_zero
  | h₂ a hu => exact hu.dvd
  | h₃ a p _ hp ih =>
    obtain ⟨c, rfl⟩ := ih (ha.squarefree_of_dvd (dvd_mul_left a p))
      fun q hq hqa => h q hq (hqa.mul_left p)
    rw [mul_comm p]
    refine mul_dvd_mul_left a ((hp.dvd_or_dvd (h p hp.irreducible (dvd_mul_right p a))).resolve_left
      fun hpa => hp.not_isUnit (ha p (mul_dvd_mul_left p hpa)))

/-- Over `ℂ(M)` the eigenvalue of the longitude satisfies only multiples of the A-polynomial. -/
theorem IsAPolynomialOf.dvd_of_aeval_longitudeGerm (hA : IsAPolynomialOf μ lam A)
    {f : (RatFunc ℂ)[X]}
    (h : Polynomial.aeval (longitudeGerm μ lam : EigenvalueGerm μ lam) f = 0) :
    A.map (algebraMap ℂ[X] (RatFunc ℂ)) ∣ f := by
  classical
  obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec ℂ[X]⁰ f
  set F := IsLocalization.integerNormalization ℂ[X]⁰ f
  have hbf : F.map (algebraMap ℂ[X] (RatFunc ℂ)) =
      Polynomial.C (algebraMap ℂ[X] (RatFunc ℂ) b) * f := by
    rw [hb, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hev : ∀ P : ℂ[X][X], Polynomial.aeval (longitudeGerm μ lam : EigenvalueGerm μ lam)
      (P.map (algebraMap ℂ[X] (RatFunc ℂ))) =
        Germ.coeRingHom (eigenvalueFilter μ lam) fun x => P.evalEval x.2 x.1 := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      rw [Polynomial.map_add, map_add, hP, hQ, ← map_add]
      refine congrArg _ (funext fun x => ?_)
      simp
    | monomial n g =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, algebraMap_polynomial,
        polynomialGerm, RingHom.comp_apply,
        show (longitudeGerm μ lam : EigenvalueGerm μ lam) =
          Germ.coeRingHom (eigenvalueFilter μ lam) fun x => x.1 from rfl, ← map_pow, ← map_mul]
      refine congrArg _ (funext fun x => ?_)
      simp [evalEval]
  have h0 := hev F
  rw [hbf, map_mul, h, mul_zero] at h0
  obtain ⟨S, hS⟩ := eventually_eigenvalueFilter_iff.1 (Germ.coe_eq.1 (h0.symm.trans
      Germ.coe_zero.symm))
  set q : ℂ[X] := ∏ r ∈ S, (Polynomial.X - Polynomial.C r) with hq
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ => X_sub_C_ne_zero r
  have hvan : ∀ x ∈ eigenvalueSet μ lam, (Polynomial.C q * F).evalEval x.2 x.1 = 0 := fun x hx => by
    rw [evalEval_mul, evalEval_C]
    by_cases hxS : x.2 ∈ S
    · rw [hq, Polynomial.eval_prod, Finset.prod_eq_zero hxS (by simp), zero_mul]
    · rw [show F.evalEval x.2 x.1 = 0 from hS x hx hxS, mul_zero]
  have hdvd : A ∣ Polynomial.C q * F := dvd_of_squarefree_of_irreducible hA.1 fun p hp hpA => by
    have hax := hA.not_dvd_axes_of_dvd hp hpA
    exact PlaneCurve.dvd_of_torus_zeros_subset hp hax fun m l hm hl hml =>
      (hA.2.2.2.1 p hp hax).1 hpA (show (l, m) ∈ torusZeroLocus p from ⟨hl, hm, hml⟩) _ hvan
  have h1 := Polynomial.map_dvd (algebraMap ℂ[X] (RatFunc ℂ)) hdvd
  rw [Polynomial.map_mul, Polynomial.map_C, hbf, ← mul_assoc, ← map_mul, ← map_mul] at h1
  refine (IsUnit.dvd_mul_left ?_).1 h1
  exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _
    (RatFunc.algebraMap_injective ℂ)).2 (mul_ne_zero hq0 (nonZeroDivisors.ne_zero hb0))))

end Canon.CharacterVariety

end
