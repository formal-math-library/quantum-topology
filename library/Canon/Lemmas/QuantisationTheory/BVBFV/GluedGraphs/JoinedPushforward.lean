/-
The witnesses of a fibre integral of a factorised pairing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic

/-!
# Fibre integrals of the exponential of the seam times a factor

When a functional is the exponential of the quadratic function of the seam times a factor without
term quadratic in the residual coordinates at order zero, any fibre integral of it is the Gaussian
average of the restriction of that factor, for the restriction of the form of the seam to the lines.

## Main results

* `QuantisationTheory.BVBFV.eq_seamMatrix_of_factor`: the exponent and what is averaged.
* `QuantisationTheory.BVBFV.exists_frame_of_isResidualPushforward_factor`
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Exponential

variable {W : GradedSpace.{0}}

/-- The exponential of an even functional is cancelled from the left. -/
theorem eq_of_mul_exp_eq {A g h : List W.Point → StateRing} (hA : ∀ b, twist b A = A)
    (e : mul (exp A) g = mul (exp A) h) : g = h := by
  have hneg : ∀ b, twist b (-A) = -A := fun b => funext fun k => by
    have h0 := congrFun (hA b) k
    simp only [twist, Pi.neg_apply, mul_neg] at h0 ⊢
    exact congrArg Neg.neg h0
  have h1 : mul (exp (-A)) (exp A) = one := by
    rw [← exp_add hneg hA, neg_add_cancel]
    exact (eq_exp (fun b => funext fun k => by simp [twist]) (by simp [BVBFV.one])
      (fun x l => by simp [insertion, BVBFV.one, mul])).symm
  rw [← one_mul' g, ← one_mul' h, ← h1, mul_assoc', mul_assoc', e]

/-- An exponential times a functional at two entries, for an exponent without terms on one. -/
theorem mul_exp_pair {A : List W.Point → StateRing} (hA : ∀ a, A [a] = 0)
    (g : List W.Point → StateRing) (a b : W.Point) :
    mul (exp A) g [a, b] = A [a, b] * g [] + g [a, b] := by
  simp [exp, pow, mul, splits, BVBFV.one, Finset.sum_range_succ, hA, GradedSpace.listDegree,
    add_comm]

/-- The coefficient `(i/ħ) t` times a series with non-zero constant term determines `t`. -/
theorem eq_of_coeff_mul_eq {t u : ℝ} {x : StateRing} (hx : PowerSeries.coeff 0 x ≠ 0)
    (h : PowerSeries.coeff 0 (constantCoefficient (Complex.I * (t : ℂ)) (-1) * x) =
      PowerSeries.coeff 0 (constantCoefficient (Complex.I * (u : ℂ)) (-1) * x)) : t = u := by
  simp only [constantCoefficient, hbarMonomial, PowerSeries.coeff_C_mul] at h
  have h' := (LaurentPolynomial.isUnit_T (R := ℂ) (-1)).mul_right_cancel (mul_right_cancel₀ hx h)
  exact Complex.ofReal_injective
    (mul_left_cancel₀ Complex.I_ne_zero (RingHom.injective LaurentPolynomial.C h'))

end Exponential

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]

/-- **The exponent of a fibre integral of a factorised functional is the form of the seam on the
lines**, and what is averaged is the restriction of the factor. -/
theorem eq_seamMatrix_of_factor {b₁ b₂ b Φ} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {m : ℕ}
    {de : Fin m → ℤ} {e : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    (hdeg : ∀ r y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
      e r y = 0)
    {q : Matrix (Fin m) (Fin m) ℝ} (hsymm : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    {g : List ((c.gaugeData.variables ι).prod (lineSpace de)).Point → StateRing}
    (hg₂ : ∀ r s, PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hR₀ : PowerSeries.coeff 0 (R []) ≠ 0)
    (hFg : comap (reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ))
      (mul (exp (seamQuadratic G c₁ c₂)) R) = mul (exp (seriesQuadratic de q _)) g) :
    (∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y') ∧
      g = comap (reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ)) R := by
  classical
  set M := identificationMatrix c₁ c₂ c ι Φ with hMdef
  set L := reductionMap G c₁ c₂ c ι de e M
  have hMdeg : ∀ x y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
      coordinateDegree c.gaugeData.deg x → M x y = 0 := fun x y h => by
    rw [hMdef, identificationMatrix_eq hb₁ hb₂ hΦ]
    exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y
      (by rwa [← c.coordinateVector_degree x.2.1])
  set q₀ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y' with hq₀
  have hL : mul (exp (seriesQuadratic de q₀ _)) (comap L R) =
      mul (exp (seriesQuadratic de q _)) g := by
    rw [← hFg, comap_mul, comap_exp L (twist_seamQuadratic G),
      comap_seamQuadratic G hMdeg hdeg
        (sum_seamMatrix_identificationMatrix G hb₁ hb₂ hΦ) (q := q₀) fun r s => rfl]
  have hnil : g [] = R [] := by
    have h := congrFun hL []
    rw [mul_nil, mul_nil, exp_nil, exp_nil, one_mul, one_mul, comap_nil] at h
    exact h.symm
  have hLR : ∀ r s, PowerSeries.coeff 0
      (comap L R [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0 := fun r s => by
    rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨res, hres, k', hk', rfl⟩ :=
      exists_eq_of_mem_choices_reductionMap G de e M [r, s] [] hk
    obtain rfl : k' = [] := by simpa [GradedMap.choices] using hk'
    obtain ⟨y, y', rfl⟩ := List.length_eq_two.1 hres
    simpa using hR₂ y y'
  have hq : q = q₀ := Matrix.ext fun r s => by
    have h := congrArg (PowerSeries.coeff 0)
      (congrFun hL [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩])
    rw [mul_exp_pair (fun a => seriesQuadratic_eq_zero de _ _ [a] (by simp)),
      mul_exp_pair (fun a => seriesQuadratic_eq_zero de _ _ [a] (by simp)), map_add, map_add] at h
    erw [hLR, hg₂] at h
    rw [add_zero, add_zero, comap_nil, hnil] at h
    simp only [seriesQuadratic, one_mul] at h
    simpa using (eq_of_coeff_mul_eq hR₀ h).symm
  have hgR : g = comap L R := by
    rw [← hq] at hL
    exact (eq_of_mul_exp_eq (twist_seriesQuadratic de _ q hsymm) hL).symm
  exact ⟨fun r s => by rw [hq]; rfl, hgR⟩

/-- **Every fibre integral of a factorised functional averages the restriction of the factor.** -/
theorem exists_frame_of_isResidualPushforward_factor
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hR₀ : PowerSeries.coeff 0 (R []) ≠ 0)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsResidualPushforward G c₁ c₂ c (mul (exp (seamQuadratic G c₁ c₂)) R) Ψ₀) :
    ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
      IsCompatibleIdentification G b₁ b₂ b Φ ∧
      ∃ (m : ℕ) (de : Fin m → ℤ)
        (e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
        (q : Matrix (Fin m) (Fin m) ℝ),
        let deg := Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg
        let M := identificationMatrix c₁ c₂ c ι Φ
        (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
          (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
        (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧ coordinatePairing n deg (f r) (M x) = 0) ∧
        (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
          coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
        Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤ ∧
        (∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y') ∧ q.det ≠ 0 ∧
        IsSeriesExpectation de q _ (comap (reductionMap G c₁ c₂ c ι de e M) R) Ψ₀ := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, g, hdeg, horth, hdual, hspan, hsymm,
    hdet, -, hg₂, hFg, hexp⟩ := hΨ
  obtain ⟨hq, hgR⟩ := eq_seamMatrix_of_factor G c₁ c₂ c hb₁ hb₂ hΦ (fun r y => (hdeg r y).1)
    (fun r s => (hsymm r s).2) hg₂ hR₂ hR₀ hFg
  exact ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, hdeg, horth, hdual, hspan, hq, hdet,
    hgR ▸ hexp⟩

end QuantisationTheory.BVBFV
