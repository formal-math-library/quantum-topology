import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Analytic
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.BraidStateSum

/-!
# The analytic Melvin–Morton–Rozansky theorem from one cut state sum

If a knot has a diagram whose coloured Jones polynomials are quantum integers times cut state sums,
the values of its reduced coloured Jones polynomials at `exp (θ / N)` are the cut sums at
`A = exp (θ / 4N)`, and on a small disc these tend uniformly to the inverse of the Alexander
polynomial at `exp θ`.
-/

noncomputable section

open Filter Topology LaurentPolynomial

namespace Canon.MelvinMorton

open KnotPolynomial (expSubst expUnit expUnit_zpow)

/-- The value of a rational function coming from a Laurent polynomial is that of the
polynomial. -/
theorem eval_intLaurentToRatFunc (x : ℂˣ) (p : ℤ[T;T⁻¹]) :
    RatFunc.eval (Rat.castHom ℂ) (x : ℂ) (intLaurentToRatFunc p) =
      eval₂ (Int.castRingHom ℂ) x p := by
  obtain ⟨m, f, hf⟩ := p.exists_T_pow
  set φ := eval₂ (Int.castRingHom ℂ) x
  set a := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hmap : ∀ g : Polynomial ℤ, intLaurentToRatFunc (Polynomial.toLaurent g) =
      a (g.map (Int.castRingHom ℚ)) := fun g => by
    have h : intLaurentToRatFunc.comp Polynomial.toLaurent =
        a.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
      refine Polynomial.ringHom_ext (fun c => by simp) ?_
      simp [intLaurentToRatFunc, a, RatFunc.algebraMap_X]
    exact RingHom.congr_fun h g
  have hXm : intLaurentToRatFunc (T (m : ℤ)) = a (Polynomial.X ^ m) := by
    rw [← Polynomial.toLaurent_X_pow, hmap, Polynomial.map_pow, Polynomial.map_X]
  have ha : a (Polynomial.X ^ m) ≠ 0 := by
    rw [map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
    exact pow_ne_zero m Polynomial.X_ne_zero
  have hr : intLaurentToRatFunc p * a (Polynomial.X ^ m) = a (f.map (Int.castRingHom ℚ)) := by
    rw [← hXm, ← map_mul, ← hf, hmap]
  have hd : (intLaurentToRatFunc p).denom.eval₂ (Rat.castHom ℂ) (x : ℂ) ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ : (intLaurentToRatFunc p).denom ∣ (Polynomial.X ^ m : Polynomial ℚ) :=
      (eq_div_of_mul_eq ha hr) ▸ RatFunc.denom_div_dvd _ _
    have := congrArg (Polynomial.eval₂ (Rat.castHom ℂ) (x : ℂ)) hu
    rw [Polynomial.eval₂_mul, h0, zero_mul, Polynomial.eval₂_X_pow] at this
    exact pow_ne_zero m x.ne_zero this
  have hd' : (a (Polynomial.X ^ m)).denom.eval₂ (Rat.castHom ℂ) (x : ℂ) ≠ 0 := by
    rw [RatFunc.denom_algebraMap]; simp
  have key := RatFunc.eval_mul (f := Rat.castHom ℂ) (a := (x : ℂ)) hd hd'
  rw [hr, RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at key
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_map] at key
  have hφ : φ (Polynomial.toLaurent f) = φ p * (x : ℂ) ^ m := by
    rw [hf, map_mul]
    simp [φ]
  refine mul_right_cancel₀ (pow_ne_zero m x.ne_zero) (key.symm.trans ?_)
  rw [← hφ, eval₂_toLaurent]
  congr 1

/-- Substituting `T = exp (x / 4)` after squaring the variable is substituting
`T = exp (x / 2)`. -/
theorem expSubst_quarter_sqVar (p : ℤ[T;T⁻¹]) :
    expSubst (1 / 4) (sqVar p) = expSubst (1 / 2) p := by
  rw [KnotPolynomial.expSubst_comp_eq sqVar 2 sqVar_T]
  norm_num

/-- A Laurent polynomial is determined by its series at `T = exp (x / 4)`. -/
theorem expSubst_quarter_injective : Function.Injective (expSubst (1 / 4)) := fun p q h =>
  expSubst_one_injective <| by
    have := congrArg (PowerSeries.rescale (4 : ℚ)) h
    rw [KnotPolynomial.rescale_expSubst, KnotPolynomial.rescale_expSubst] at this
    norm_num at this
    exact this

/-- Substituting `t = T⁴` and `T = exp (θ / 4)` is substituting `t = exp θ`. -/
theorem eval₂_sqVar_sqVar (θ : ℂ) (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℂ) (expC (θ / 4)) (sqVar (sqVar p)) =
      eval₂ (Int.castRingHom ℂ) (expC θ) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [eq_intCast C a, map_mul, map_mul, map_intCast, map_intCast, sqVar_T, sqVar_T, map_mul,
      map_mul, map_intCast, map_intCast, eval₂_T, eval₂_T, expC_zpow, expC_zpow]
    congr 3
    push_cast
    ring

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (D : LinkDiagram) (Z : Rˣ)
  (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool)

/-- A ring homomorphism maps the cut factor to that of the image of the variable. -/
theorem map_cutFactor :
    Units.map f.toMonoidHom (cutFactor D s v₀ Z) =
      cutFactor D s v₀ (Units.map f.toMonoidHom Z) := by
  rw [cutFactor, cutFactor, map_mul, map_prod, map_zpow]
  simp only [map_leadingUnit]

/-- A ring homomorphism maps the cut determinant of the crossings to that of the image of the
variable. -/
theorem map_det_one_sub_leadingMatrix :
    f (1 - (leadingMatrix D Z).updateCol v₀ 0).det =
      (1 - (leadingMatrix D (Units.map f.toMonoidHom Z)).updateCol v₀ 0).det := by
  rw [RingHom.map_det, map_sub, map_one, RingHom.mapMatrix_apply, leadingMatrix,
    map_crossingMatrix_updateCol]
  simp only [leadingMatrix, Function.comp_def, map_sub, map_one, map_pow, ← map_leadingUnit]
  rfl

end Map

variable {D : LinkDiagram} {K : Knot} {Δ : ℤ[T;T⁻¹]} {s : Fin D.numCrossings × Bool → ℤ}
  {v₀ : Fin D.numCrossings × Bool}
  (hD : D.Represents K.1) (hΔ : IsNormalizedAlexanderPolynomial K Δ)
  (h : ∀ N : ℕ, 1 ≤ N → D.coloredJones N = bracketQInt N * ∑ l ∈ cutBox D v₀ N,
    colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l)
include hD hΔ h

/-- The determinant of the crossings is the cut factor times the Alexander polynomial at
`t = T⁴`. -/
theorem det_one_sub_leadingMatrix_eq :
    (1 - (leadingMatrix D laurentVariable).updateCol v₀ 0).det =
      (cutFactor D s v₀ laurentVariable : ℤ[T;T⁻¹]) * sqVar (sqVar Δ) := by
  have hk := hD.isKnotDiagram_iff.2 K.2
  have hK : K.1.numComponents ≠ 0 := by rw [K.2]; exact one_ne_zero
  have hcyc := exists_iterate_nextVisit_eq hk v₀
  obtain ⟨C, hC, -⟩ := existsUnique_isConwayInvariant
  have hspec := fun N hN => reducedColoredJonesSeries_eq_spec hk hN (h N hN)
  obtain ⟨b, hb, hb'⟩ := exists_expansion_of_spec hC K hK hD s v₀ hspec
  have hH := eq_inv_expSubst_of_mul_aeval_eq_one hC K hK hD hΔ hb'
  rw [expansion_unique hb (isMelvinMortonExpansion_of_spec hspec) fun _ _ => rfl,
    highestOrderPart_expansionCoeff] at hH
  have hdet : PowerSeries.constantCoeff
      (1 - (leadingMatrix D (expUnit (1 / 4))).updateCol v₀ 0).det ≠ 0 := by
    have hr : ∀ c, PowerSeries.constantCoeff
        (1 - (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : PowerSeries ℚ) ^ 2) = 0 :=
      fun c => by
      have hu : PowerSeries.constantCoeff
          (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : PowerSeries ℚ) = 1 := by
        rw [leadingUnit, expUnit_zpow, KnotPolynomial.constantCoeff_expUnit]
      rw [map_sub, map_one, map_pow, hu, one_pow, sub_self]
    obtain ⟨rank, -, hrank⟩ := exists_rank_crossingMatrix (σ := D.nextVisit)
      (p := fun c => (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : PowerSeries ℚ))
      (q := fun c => (leadingUnit (expUnit (1 / 4)) (D.isPositive c) : PowerSeries ℚ))
      (v₀ := v₀) hcyc hr
    rw [leadingMatrix, constantCoeff_det_one_sub hrank]
    exact one_ne_zero
  rw [top_cutSeries D s v₀ hcyc (PowerSeries.mul_inv_cancel _ hdet)] at hH
  have hΔ0 : PowerSeries.constantCoeff (expSubst 1 Δ) ≠ 0 := fun h0 => by
    have h1 := congrArg PowerSeries.constantCoeff hH
    rw [map_mul, PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_inv, h0, inv_zero,
      mul_eq_zero, inv_eq_zero] at h1
    exact h1.elim (PowerSeries.isUnit_constantCoeff _ (Units.isUnit _)).ne_zero hdet
  have hu : Units.map (expSubst (1 / 4)).toMonoidHom laurentVariable = expUnit (1 / 4) :=
    Units.ext <| by
      show expSubst (1 / 4) (laurentVariable : ℤ[T;T⁻¹]) = _
      rw [laurentVariable, IsUnit.unit_spec, expSubst, eval₂_T, zpow_one]
  refine expSubst_quarter_injective ?_
  rw [map_det_one_sub_leadingMatrix, hu, map_mul,
    show expSubst (1 / 4) (sqVar (sqVar Δ)) = expSubst 1 Δ by
      rw [← expSubst_sqVar Δ]; exact expSubst_quarter_sqVar _,
    show expSubst (1 / 4) (cutFactor D s v₀ laurentVariable : ℤ[T;T⁻¹]) =
      (cutFactor D s v₀ (expUnit (1 / 4)) : PowerSeries ℚ) by
        rw [← hu, ← map_cutFactor]; rfl]
  set P := (1 - (leadingMatrix D (expUnit (1 / 4))).updateCol v₀ 0).det
  have h1 := congrArg (fun z => z * expSubst 1 Δ * P) hH
  simp only [PowerSeries.inv_mul_cancel _ hΔ0, one_mul] at h1
  rw [← h1]
  linear_combination (cutFactor D s v₀ (expUnit (1 / 4)) : PowerSeries ℚ) * expSubst 1 Δ *
    PowerSeries.inv_mul_cancel P hdet

omit hD hΔ h in
/-- The value of a Laurent polynomial at `exp θ` is continuous in `θ`. -/
theorem continuous_eval₂_expC (p : ℤ[T;T⁻¹]) :
    Continuous fun θ : ℂ => eval₂ (Int.castRingHom ℂ) (expC θ) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n a =>
    simp only [map_mul, eval₂_C, eval₂_T, expC_zpow, val_expC]
    fun_prop

/-- On a small disc around `0` the Alexander polynomial at `exp θ` does not vanish and, for every
diagram of the knot, the reduced coloured Jones values at `exp (θ / N)` tend uniformly in `θ` to
its inverse. -/
theorem exists_tendstoUniformlyOn_reducedColoredJonesValue :
    ∃ ε : ℝ, 0 < ε ∧ (∀ θ : ℂ, ‖θ‖ < ε → eval₂ (Int.castRingHom ℂ) (expC θ) Δ ≠ 0) ∧
      ∀ D' : LinkDiagram, D'.Represents K.1 →
        TendstoUniformlyOn (fun (N : ℕ) θ => D'.reducedColoredJonesValue N (θ / N))
          (fun θ => (eval₂ (Int.castRingHom ℂ) (expC θ) Δ)⁻¹) atTop (Metric.ball 0 ε) := by
  have hk := hD.isKnotDiagram_iff.2 K.2
  obtain ⟨ε, hε, hlim⟩ := exists_tendsto_cutSum (s := s) (exists_iterate_nextVisit_eq hk v₀)
  have hunit : ∀ t : ℂ, Units.map (eval₂ (Int.castRingHom ℂ) (expC t)).toMonoidHom
      laurentVariable = expC t := fun t => Units.ext <| by
    show eval₂ (Int.castRingHom ℂ) (expC t) (laurentVariable : ℤ[T;T⁻¹]) = _
    rw [laurentVariable, IsUnit.unit_spec, eval₂_T, zpow_one]
  have hid : ∀ θ : ℂ, (1 - (leadingMatrix D (expC (θ / 4))).updateCol v₀ 0).det =
      (cutFactor D s v₀ (expC (θ / 4)) : ℂ) * eval₂ (Int.castRingHom ℂ) (expC θ) Δ := fun θ => by
    have hid := congrArg (eval₂ (Int.castRingHom ℂ) (expC (θ / 4)))
      (det_one_sub_leadingMatrix_eq hD hΔ h)
    rwa [map_det_one_sub_leadingMatrix, hunit, map_mul, eval₂_sqVar_sqVar,
      show eval₂ (Int.castRingHom ℂ) (expC (θ / 4)) (cutFactor D s v₀ laurentVariable : ℤ[T;T⁻¹]) =
        (cutFactor D s v₀ (expC (θ / 4)) : ℂ) by rw [← hunit, ← map_cutFactor, hunit]; rfl] at hid
  have hne : ∀ θ : ℂ, ‖θ‖ < ε → eval₂ (Int.castRingHom ℂ) (expC θ) Δ ≠ 0 := fun θ hθ =>
    right_ne_zero_of_mul (hid θ ▸ (hlim θ hθ).1)
  refine ⟨ε / 2, half_pos hε, fun θ hθ => hne θ (hθ.trans (half_lt_self hε)), fun D' hD' => ?_⟩
  have hk' := hD'.isKnotDiagram_iff.2 K.2
  have hval : ∀ θ : ℂ, ‖θ‖ < ε → Tendsto (fun p : ℕ × ℂ => D'.reducedColoredJonesValue p.1
      (p.2 / p.1)) (atTop ×ˢ 𝓝 θ) (𝓝 (eval₂ (Int.castRingHom ℂ) (expC θ) Δ)⁻¹) := fun θ hθ => by
    have htend := (hlim θ hθ).2
    rw [hid, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul] at htend
    refine htend.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with p hN
    have hq : intLaurentToRatFunc (bracketQInt (p.1 : ℤ)) ≠ 0 := by
      rw [map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective]
      exact bracketQInt_natCast_ne_zero hN
    rw [LinkDiagram.reducedColoredJonesValue, show D'.numComponents = 1 from hk',
      LinkDiagram.reducedColoredJones,
      LinkDiagram.coloredJones_eq_of_isIsotopic hD' hD (Link.isIsotopic_refl _) hk',
      h p.1 hN, map_mul, mul_div_cancel_left₀ _ hq,
      show p.2 / (p.1 : ℂ) / 4 = p.2 / (4 * p.1) by ring,
      ← val_expC, eval_intLaurentToRatFunc, map_sum]
    simp only [map_colourStateWeight, map_zpow, hunit]
    simp
  have hsub : ∀ θ ∈ Metric.closedBall (0 : ℂ) (ε / 2), ‖θ‖ < ε := fun θ hθ =>
    (mem_closedBall_zero_iff.1 hθ).trans_lt (half_lt_self hε)
  refine TendstoUniformlyOn.mono ?_ Metric.ball_subset_closedBall
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) (ε / 2)), tendstoLocallyUniformlyOn_iff_filter]
  intro θ hθ
  have hL := ((continuous_eval₂_expC Δ).tendsto θ).inv₀ (hne θ (hsub θ hθ))
  exact (((hL.comp tendsto_snd).prodMk_nhds (hval θ (hsub θ hθ))).mono_right
    (nhds_le_uniformity _)).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end Canon.MelvinMorton

end
