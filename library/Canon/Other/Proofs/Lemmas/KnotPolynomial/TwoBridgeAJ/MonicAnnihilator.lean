import Canon.Other.Proofs.Lemmas.Algebra.SpanOfResidue
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CharacteristicVariety
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.ClassicalLimit
import Canon.Other.Proofs.Lemmas.Skein.Localized.TraceForm

/-!
# An annihilator of full degree from the localised skein module

In the localised skein module the parallels `(k, 0)` and `(k, 1)` combine to a class that pairs as
`(-1) ^ k (1 - M ^ 2) L ^ k` and whose trace at `t = -1` is `(-1) ^ k (1 - M ^ 2) ℓ ^ k`, `ℓ` the
eigenvalue of the longitude. If `d` classes span the module and `ℓ` satisfies no equation of
degree less than `d` over `ℂ(M)`, the classes for `k < d` span it, so the paired sequence has an
annihilator that is at `t = -1` the equation of `ℓ` of degree `d`.

## Main results

* `Canon.KnotPolynomial.exists_annihilator_of_relation`
* `Canon.KnotPolynomial.exists_annihilator_minimalEquation`
-/

noncomputable section

open Filter Polynomial LaurentPolynomial Canon.Skein Canon.Skein.Torus Canon.QuantumTorus
open scoped Manifold TensorProduct

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon

/-- What the residue map kills is no unit of `D̄`, and only that. -/
instance LocalizedMeridianRing.isLocalHom_residue : IsLocalHom LocalizedMeridianRing.residue where
  map_nonunit x hx := by
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq onePlusTIdeal.primeCompl x
    refine (IsLocalization.AtPrime.isUnit_mk'_iff _ _ r s).2 fun hr => hx.ne_zero ?_
    rw [LocalizedMeridianRing.residue, IsLocalization.lift_mk', RingHom.comp_apply]
    simp [RingHom.mem_ker.1 hr]

namespace KnotPolynomial

variable {K : Knot}
  {θ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]]
    SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit}
  {Ψ : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}
  {Φ : SkeinAlgebra Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹]}

/-- The class in the localised module of a skein of the complement. -/
def skeinClass (s : SkeinModule K.complementOrientation ℂ[T;T⁻¹] tUnit) : K.LocalizedSkeinModule :=
  Submodule.Quotient.mk ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] s)

variable (θ) in
/-- The combination of the parallels `(k, 0)` and `(k, 1)` that isolates the shift by `k`. -/
def isolatingClass (k : ℤ) : K.LocalizedSkeinModule :=
  skeinClass (θ (threaded tUnit k 0)) +
    algebraMap (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing
        (T 1 * LaurentPolynomial.C ((tUnit ^ (-k) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) •
      skeinClass (θ (threaded tUnit k 1))

/-- The scalar with which the isolating class of `k` pairs. -/
def isolatingFactor (k : ℤ) : (ℂ[T;T⁻¹])[T;T⁻¹] :=
  LaurentPolynomial.C (((-1 : ℂ[T;T⁻¹]ˣ) ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) * (1 - T 2)

/-- The isolating factor at `t = -1`. -/
lemma specializeAtNegOne_isolatingFactor (k : ℤ) :
    laurentToRatFuncComplex (specializeAtNegOne (isolatingFactor k)) =
      (-1 : RatFunc ℂ) ^ k * (1 - RatFunc.X ^ 2) := by
  have hT : specializeAtNegOne (T 2) = T 2 :=
    (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)
  have hC : ∀ r : ℂ[T;T⁻¹], specializeAtNegOne (LaurentPolynomial.C r) =
      LaurentPolynomial.C (evalNegOne r) := fun r => AddMonoidAlgebra.mapRingHom_single _ _ _
  rw [isolatingFactor, map_mul, map_mul, map_sub, map_one, map_sub, map_one, hT, hC]
  rcases Int.even_or_odd k with h | h <;>
    simp [h.neg_one_zpow, laurentToRatFuncComplex]

/-- A relation between isolating classes gives, up to a polynomial in `M` that survives at
`t = -1`, an annihilator of the paired sequence. -/
theorem exists_annihilator_of_relation
    (hmer : ∀ L U, K.IsMeridianExtension L U → ∀ n,
      Ψ (SkeinModule.mk _ _ _ U) n =
        -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
          ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ (SkeinModule.mk _ _ _ L) n)
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y) {n : ℕ}
    (coef : Fin n → (ℂ[T;T⁻¹])[T;T⁻¹])
    (hrel : ∑ k : Fin n, algebraMap _ LocalizedMeridianRing (coef k) • isolatingClass θ (k : ℕ) =
        0) :
    ∃ g : (ℂ[T;T⁻¹])[T;T⁻¹], specializeAtNegOne g ≠ 0 ∧
      ∑ k : Fin n, term variableSquare (g * (coef k * isolatingFactor (k : ℕ))) ((k : ℕ) : ℤ) ∈
        recurrenceIdeal variableSquare (Φ 1) := by
  classical
  set z := ∑ k : Fin n, algebraMap _ LocalizedMeridianRing (coef k) •
    ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] θ (threaded tUnit (k : ℕ) 0) +
      algebraMap (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing
          (T 1 * LaurentPolynomial.C ((tUnit ^ (-((k : ℕ) : ℤ)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) •
        ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] θ (threaded tUnit (k : ℕ) 1))) with hz
  have hzmem : z ∈ K.meridianRelations := by
    rw [← Submodule.Quotient.mk_eq_zero, hz, ← Submodule.mkQ_apply, map_sum]
    exact (Finset.sum_congr rfl fun k _ => map_smul _ _ _).trans hrel
  have h := germPairing_eq_zero_of_mem Ψ hmer hzmem
  have hsplit : ∀ (a : LocalizedMeridianRing) s s',
      germPairing Ψ ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] s +
          a • ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] s')) =
        sequenceGerm (Ψ s) + localizedColourGerm a * sequenceGerm (Ψ s') := fun a s s' => by
    refine (AddMonoidHom.map_add (germPairing Ψ) _ _).trans ?_
    rw [germPairing_smul, germPairing_tmul, germPairing_tmul, map_one, one_mul, one_mul]
  simp only [hz, map_sum, germPairing_smul, hsplit, hθΨ,
    localizedColourGerm, IsLocalization.lift_eq, toColourGerm_apply, sequenceGerm, ← map_mul,
    ← map_add] at h
  simp only [← map_sum] at h
  have hev := Germ.coe_eq.1 (h.trans Germ.coe_zero.symm)
  have hfin : ∀ᶠ j : ℤ in cofinite, ∑ k : Fin n,
      colourValue j (coef k * isolatingFactor (k : ℕ)) * Φ 1 (j + (k : ℕ)) = 0 := by
    filter_upwards [hev] with j hj
    have hA' : IsSMulRegular ℂ[T;T⁻¹] ((tUnit : ℂ[T;T⁻¹]) ^ 2 - (↑tUnit⁻¹ : ℂ[T;T⁻¹]) ^ 2) :=
      fun _ _ e => mul_left_cancel₀ tUnit_sq_sub_ne_zero e
    refine IsFractionRing.injective ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹]) ?_
    rw [map_zero, map_sum]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hj
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) hj
    simp only [← map_mul, ← map_add]
    refine congrArg _ ?_
    have hfac : colourValue j (isolatingFactor (k : ℕ)) =
        (((-1 : ℂ[T;T⁻¹]ˣ) ^ ((k : ℕ) : ℤ) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) *
          (1 - ((tUnit ^ (4 * j) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) := by
      simp only [isolatingFactor, colourValue, map_mul, map_sub, map_one,
        LaurentPolynomial.eval₂_C, eval₂_T, RingHom.id_apply, ← zpow_natCast, ← zpow_mul]
      norm_num
      ring_nf
    rw [map_mul, hfac, mul_assoc, ← parallels_isolate_shift hΦ hA' (k : ℕ) j]
    simp only [colourValue, map_mul, LaurentPolynomial.eval₂_C, eval₂_T, RingHom.id_apply,
      zpow_one, ← zpow_natCast, ← zpow_mul]
    push_cast
    ring
  rw [eventually_cofinite] at hfin
  let g : (ℂ[T;T⁻¹])[T;T⁻¹] :=
    ∏ j ∈ hfin.toFinset, (T 1 - LaurentPolynomial.C ((variableSquare ^ j : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]))
  refine ⟨g, ?_, ?_⟩
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    have hC : ∀ r : ℂ[T;T⁻¹], specializeAtNegOne (LaurentPolynomial.C r) =
        LaurentPolynomial.C (evalNegOne r) := fun r => AddMonoidAlgebra.mapRingHom_single _ _ _
    rw [map_sub, hC, evalNegOne_variableSquare_zpow,
      show specializeAtNegOne (T 1) = T 1 from
        (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl), sub_ne_zero]
    intro e
    have := congrArg (fun p : ℂ[T;T⁻¹] => p.coeff 1) e
    simp only [T, LaurentPolynomial.C_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at this
    norm_num at this
  · change act variableSquare _ (Φ 1) = 0
    funext j
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, act_term, smul_eq_mul, map_mul,
      mul_assoc, ← Finset.mul_sum, Pi.zero_apply]
    by_cases hj : j ∈ hfin.toFinset
    · rw [show LaurentPolynomial.eval₂ (RingHom.id _) (variableSquare ^ j) g = 0 from ?_, zero_mul]
      rw [map_prod]
      exact Finset.prod_eq_zero hj (by
        rw [map_sub, eval₂_T, LaurentPolynomial.eval₂_C, RingHom.id_apply, zpow_one, sub_self])
    · have e : ∑ k : Fin n, colourValue j (coef k * isolatingFactor (k : ℕ)) *
          Φ 1 (j + (k : ℕ)) = 0 :=
        Classical.not_not.1 fun h => hj (hfin.mem_toFinset.2 h)
      simp only [colourValue, tUnit_sq, map_mul, mul_assoc] at e
      rw [e, mul_zero]

variable {R : Type*} [CommRing R] [Algebra (RatFunc ℂ) R] {ψ : K.LocalizedSkeinModule →+ R}
  {ℓ : Rˣ}

/-- The trace of an isolating class at `t = -1`. -/
theorem trace_isolatingClass
    (hψ : ∀ a x, ψ (a • x) = algebraMap (RatFunc ℂ) R (LocalizedMeridianRing.residue a) * ψ x)
    (hψ₀ : ∀ k : ℕ, ψ (skeinClass (θ (threaded tUnit (k : ℤ) 0))) =
      (-1) ^ k * ((ℓ : R) ^ k + ((ℓ⁻¹ : Rˣ) : R) ^ k))
    (hψ₁ : ∀ k : ℕ, ψ (skeinClass (θ (threaded tUnit (k : ℤ) 1))) =
      -((ℓ : R) ^ k * algebraMap (RatFunc ℂ) R RatFunc.X +
        ((ℓ⁻¹ : Rˣ) : R) ^ k * algebraMap (RatFunc ℂ) R RatFunc.X⁻¹)) (k : ℕ) :
    ψ (isolatingClass θ k) =
      (-1) ^ k * algebraMap (RatFunc ℂ) R (1 - RatFunc.X ^ 2) * (ℓ : R) ^ k := by
  have hfac : LocalizedMeridianRing.residue (algebraMap (ℂ[T;T⁻¹])[T;T⁻¹] _
      (T 1 * LaurentPolynomial.C ((tUnit ^ (-(k : ℤ)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]))) =
      RatFunc.X * (-1) ^ k := by
    rw [LocalizedMeridianRing.residue_algebraMap, map_mul, map_mul,
      show specializeAtNegOne (T 1) = T 1 from
        (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl),
      show specializeAtNegOne (LaurentPolynomial.C ((tUnit ^ (-(k : ℤ)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) =
        LaurentPolynomial.C ((-1 : ℂ) ^ k) from
          (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by
            rw [← evalNegOne, evalNegOne_tUnit_zpow, zpow_neg, zpow_natCast, ← inv_pow,
              inv_neg, inv_one]; rfl)]
    simp [laurentToRatFuncComplex]
  have hX : algebraMap (RatFunc ℂ) R RatFunc.X * algebraMap (RatFunc ℂ) R RatFunc.X⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  rw [isolatingClass, map_add ψ, hψ₀, hψ, hψ₁, hfac]
  simp only [map_mul, map_pow, map_neg, map_one, map_sub]
  linear_combination (-((-1 : R) ^ k) * ((ℓ⁻¹ : Rˣ) : R) ^ k) * hX

/-- If `d` classes span the localised skein module and `a`, of degree `d`, divides every equation
of the longitude's eigenvalue over `ℂ(M)`, some annihilator in the `L`-degrees `0, …, d` is at
`t = -1` associated to `a`. -/
theorem exists_annihilator_minimalEquation
    (hmer : ∀ L U, K.IsMeridianExtension L U → ∀ n,
      Ψ (SkeinModule.mk _ _ _ U) n =
        -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
          ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ (SkeinModule.mk _ _ _ L) n)
    (hΦ : IsPeripheralPairing Φ) (hθΨ : ∀ y, Ψ (θ y) = Φ y)
    (hψ : ∀ a x, ψ (a • x) = algebraMap (RatFunc ℂ) R (LocalizedMeridianRing.residue a) * ψ x)
    (hψ₀ : ∀ k : ℕ, ψ (skeinClass (θ (threaded tUnit (k : ℤ) 0))) =
      (-1) ^ k * ((ℓ : R) ^ k + ((ℓ⁻¹ : Rˣ) : R) ^ k))
    (hψ₁ : ∀ k : ℕ, ψ (skeinClass (θ (threaded tUnit (k : ℤ) 1))) =
      -((ℓ : R) ^ k * algebraMap (RatFunc ℂ) R RatFunc.X +
        ((ℓ⁻¹ : Rˣ) : R) ^ k * algebraMap (RatFunc ℂ) R RatFunc.X⁻¹))
    {a : (RatFunc ℂ)[X]} (ha : a ≠ 0) (hmin : ∀ f, Polynomial.aeval (ℓ : R) f = 0 → a ∣ f)
    (g : Fin a.natDegree → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤) :
    ∃ P ∈ recurrenceIdeal variableSquare (Φ 1),
      InWindow variableSquare (a.natDegree + 1) P ∧ ∃ f : (RatFunc ℂ)[X], Associated a f ∧
        AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex (reduceTorusAtNegOne P) =
          toLaurent f := by
  classical
  let _ : Module (RatFunc ℂ) R := Algebra.toModule
  set d := a.natDegree
  set c : RatFunc ℂ := 1 - RatFunc.X ^ 2
  have hc : c ≠ 0 := by
    intro h
    have h' : algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ 2) = 0 := by simpa [c] using h
    rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h'
    simpa using congrArg (Polynomial.eval 0) h'
  have hval := trace_isolatingClass hψ hψ₀ hψ₁
  -- the isolating classes below degree `d` have independent traces
  have hind : LinearIndependent (RatFunc ℂ) fun k : Fin d => ψ (isolatingClass θ (k : ℕ)) := by
    refine Fintype.linearIndependent_iff.2 fun r hr k => ?_
    set f : (RatFunc ℂ)[X] := ∑ j : Fin d, Polynomial.C (r j * ((-1) ^ (j : ℕ) * c)) * Polynomial.X
        ^ (j : ℕ)
      with hf
    have h0 : Polynomial.aeval (ℓ : R) f = 0 := by
      rw [hf, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hr
      rw [hval, Algebra.smul_def]
      simp [c]
      ring
    have hf0 : f = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt (hmin f h0) <| by
      rw [Polynomial.degree_eq_natDegree ha]
      exact Polynomial.degree_sum_fin_lt _
    have := congrArg (Polynomial.coeff · (k : ℕ)) hf0
    simp only [hf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
      at this
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm)) (by simp),
      if_pos rfl] at this
    simpa [hc] using this
  have hspan := span_eq_top_of_linearIndependent_semilinear LocalizedMeridianRing.residue ψ
    (fun x y => by rw [hψ, Algebra.smul_def]) hg hind
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun LocalizedMeridianRing).1
    (hspan ▸ Submodule.mem_top :
      isolatingClass θ (d : ℤ) ∈ Submodule.span _ (Set.range fun k : Fin d =>
        isolatingClass θ ((k : ℕ) : ℤ)))
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite onePlusTIdeal.primeCompl b
  choose b' hb' using hs
  let coef : Fin (d + 1) → (ℂ[T;T⁻¹])[T;T⁻¹] := Fin.snoc (fun j => -b' j) s.1
  have hrel : ∑ k : Fin (d + 1),
      algebraMap _ LocalizedMeridianRing (coef k) • isolatingClass θ (k : ℕ) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [coef, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, map_neg,
      neg_smul, Finset.sum_neg_distrib, hb', Algebra.smul_def, mul_smul]
    rw [← Finset.smul_sum, hb, neg_add_cancel]
  obtain ⟨G, hG, hP⟩ := exists_annihilator_of_relation hmer hΦ hθΨ coef hrel
  set res : (ℂ[T;T⁻¹])[T;T⁻¹] →+* RatFunc ℂ := laurentToRatFuncComplex.comp specializeAtNegOne
  set f : (RatFunc ℂ)[X] :=
    ∑ k : Fin (d + 1), Polynomial.C (res (G * (coef k * isolatingFactor (k : ℕ)))) * Polynomial.X ^
        (k : ℕ)
    with hf
  have hres : ∀ k : Fin (d + 1), res (G * (coef k * isolatingFactor (k : ℕ))) =
      res G * (res (coef k) * ((-1) ^ (k : ℕ) * c)) := fun k => by
    simp only [map_mul, res, RingHom.comp_apply, specializeAtNegOne_isolatingFactor, zpow_natCast,
        c]
  have hzero : Polynomial.aeval (ℓ : R) f = 0 := by
    have h := congrArg ψ hrel
    rw [map_sum, map_zero] at h
    simp only [hψ, hval, LocalizedMeridianRing.residue_algebraMap] at h
    rw [hf, map_sum, ← mul_zero (algebraMap (RatFunc ℂ) R (res G)), ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hres]
    simp [res, c]
    ring
  have hdeg : f.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)
  have htop : f.coeff d ≠ 0 := by
    simp only [hf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Fin.last d) (fun j _ hj => if_neg fun e => hj (Fin.ext (by
      simpa using e.symm))) (by simp), if_pos (Fin.val_last d).symm, hres]
    have hs0 : res s.1 ≠ 0 := fun h => s.2 <| RingHom.mem_ker.2
      (laurentToRatFuncComplex_injective (h.trans (map_zero _).symm))
    have hG0 : res G ≠ 0 := fun h => hG (laurentToRatFuncComplex_injective (h.trans (map_zero
        _).symm))
    simpa [coef, hG0, hs0] using hc
  refine ⟨_, hP, fun x hx => ?_, f, ?_, ?_⟩
  · simp only [term, ← SkewMonoidAlgebra.coeffAddEquiv_apply, map_sum,
      Finsupp.finsetSum_apply] at hx
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    simp only [SkewMonoidAlgebra.coeffAddEquiv_apply, SkewMonoidAlgebra.coeff_single_apply,
      ite_ne_right_iff] at hk
    rw [← hk.1, QShift.exp_of]
    have := k.2
    omega
  · obtain ⟨r, hr⟩ := hmin f hzero
    have hr0 : r ≠ 0 := fun h => htop (by rw [hr, h, mul_zero, Polynomial.coeff_zero])
    have hrd : r.natDegree = 0 := by
      rw [hr, Polynomial.natDegree_mul ha hr0] at hdeg
      omega
    obtain ⟨u, rfl⟩ := Polynomial.natDegree_eq_zero.1 hrd
    refine ⟨((isUnit_iff_ne_zero.2 (show u ≠ 0 from fun h => hr0 (by rw [h,
        map_zero]))).map Polynomial.C).unit, ?_⟩
    rw [IsUnit.unit_spec, hr]
  · simp only [map_sum, hf, reduceTorusAtNegOne_term]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul (AddMonoidAlgebra.mapRingHom ℤ laurentToRatFuncComplex), toLaurent_C_mul_X_pow, T,
        T,
      AddMonoidAlgebra.mapRingHom_single, map_one]
    congr 1
    exact AddMonoidAlgebra.mapRingHom_single _ _ _

end KnotPolynomial

end Canon

end
