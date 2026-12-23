/-
The amplitudes of torus knots with the functions of Brini, Eynard and Mariño.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Canon.Homfly.TorusKnotCurve
import Canon.Homfly.TorusKnotExpansion
import Canon.Lemmas.Homfly.TorusKnot.InsertionBase
import Canon.Lemmas.Homfly.TorusKnot.IsExpansion
import Canon.Lemmas.Homfly.TorusKnot.LocalCoordinate
import Canon.Lemmas.Homfly.TorusKnot.Recursion
import Canon.Lemmas.Homfly.TorusKnot.RecursionPotential
import Canon.Lemmas.Homfly.TorusKnot.RecursionUnstable
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.GenusZeroScaling
import Canon.Lemmas.StatementNotions.TorusKnotCurve.Exists

/-!
# Torus knots and the curve of Brini, Eynard and Mariño

The coloured HOMFLY-PT invariants of a torus knot are given by the integrals of the forms
`ω_(g,n)` on the curve of Brini, Eynard and Mariño.  With their functions `X` and `Y` and their
recursion kernel there is no sign in this.

## Main results

* `RefinedNotions.TopologicalRecursion.exists_hasSum_neg_log_conifoldV`: the disc.
* `RefinedNotions.TopologicalRecursion.mirrorCurve_amplitudes`: all amplitudes.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter Homfly.TorusKnot FurtherNotions.TopologicalRecursion
open _root_.TopologicalRecursion
open scoped Topology

/-- The integral of a multiple. -/
theorem potential_const_mul {n : ℕ} (m : ℂ) (f : (Fin n → ℂ) → ℂ) (s : Fin n → ℂ) :
    potential (fun p => m * f p) s = m * potential f s := by
  unfold potential
  simp only [MeasureTheory.integral_const_mul]
  ring

/-- A power series that sums to a holomorphic function near `0`, except at `0` itself, is its Taylor
series. -/
theorem taylorSeries_eq_of_hasSum_nhdsNE {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasSum (fun n => c n * z ^ n) (f z)) :
    taylorSeries f = PowerSeries.mk c := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => c n * z ^ n) (Function.update f 0 (c 0) z) := by
    filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz
    rcases eq_or_ne z 0 with rfl | h0
    · rw [Function.update_self]
      simpa using hasSum_single (f := fun n => c n * (0 : ℂ) ^ n) 0 fun n hn => by simp [hn]
    · rw [Function.update_of_ne h0]
      exact hz h0
  have h2 : HasFPowerSeriesAt (Function.update f 0 (c 0))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h1] with z hz
    simpa [mul_comm] using hz
  rw [← taylorSeries_eq_of_hasSum h1]
  refine taylorSeries_congr ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    h2.analyticAt.continuousAt).1 ?_)
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [Function.update_of_ne hz]

/-- **The disc**: the invariants of genus `0` with one trace are the coefficients of `-log V` at the
powers of `X`. -/
theorem exists_hasSum_neg_log_conifoldV {P Q : ℕ} {l : ℂˣ} {c d : ℤ} {R : Finset ℂ}
    {σ : ℂ → ℂ → ℂ} {ins : ℕ → ℤ → List ℕ+ → ℂ}
    (D : RecursionSetting P Q l c d R σ (expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2)) ins)
    {s : ℂ → ℂ} (hs : IsLocalCoordinate P Q l s) :
    ∃ a : ℕ → ℂ, (∀ᶠ z in 𝓝 0, HasSum (fun k => a k * z ^ k) (-Complex.log (conifoldV l (s z)))) ∧
      ∀ w : ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) ![w]).coeff (-1) = a (P * w) := by
  obtain ⟨a, ha, ha'⟩ := D.exists_discSeries_correlator hs
  obtain ⟨hP, hsa, hs0, hs1, hX⟩ := hs
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hlim : Tendsto s (𝓝 0) (𝓝 0) := by simpa [hs0] using hsa.continuousAt.tendsto
  set f : ℂ → ℂ := fun z => -Complex.log (conifoldV l (s z)) with hf
  have hVa : AnalyticAt ℂ (conifoldV l) 0 := by
    unfold conifoldV
    exact (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 1 - (l : ℂ) ^ 2 * s) 0).fun_div (by fun_prop)
      (by simp)
  have hV0 : conifoldV l 0 = 1 := by simp [conifoldV]
  have hfa : AnalyticAt ℂ f 0 := by
    refine (AnalyticAt.clog (f := fun z => conifoldV l (s z))
      (AnalyticAt.fun_comp (by rwa [hs0]) hsa) ?_).neg
    rw [hs0, hV0]
    exact Complex.one_mem_slitPlane
  -- the derivative
  have hd : ∀ᶠ z in 𝓝[≠] 0, deriv f z * (P : ℂ)⁻¹ = spectralDy c d l (s z) * deriv s z - c / z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), conifoldV l (s z) ∈ Complex.slitPlane :=
      hlim.eventually (hVa.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by
        rw [hV0]; exact Complex.one_mem_slitPlane)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds hX.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds hsa.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds (hlim.eventually (eventually_ne_nhds zero_ne_one)),
      mem_nhdsWithin_of_mem_nhds (hlim.eventually
        ((continuousAt_const.mul continuousAt_id).eventually_ne
          (show (l : ℂ) ^ 2 * id (0 : ℂ) ≠ 1 by simp))),
      self_mem_nhdsWithin] with z hV hz hsz h1 h2 (hz0 : z ≠ 0)
    have h2 : (l : ℂ) ^ 2 * s z ≠ 1 := h2
    have h0 : s z ≠ 0 := fun e => pow_ne_zero P hz0 (hz.self_of_nhds.symm.trans (by
      rw [e, spectralX, zpow_natCast, zero_pow hP.ne', mul_zero, zero_mul]))
    have e1 : 1 - s z ≠ 0 := sub_ne_zero.2 h1.symm
    have e2 : 1 - (l : ℂ) ^ 2 * s z ≠ 0 := sub_ne_zero.2 h2.symm
    have hdV : HasDerivAt (conifoldV l)
        ((-(l : ℂ) ^ 2 * (1 - s z) - (1 - (l : ℂ) ^ 2 * s z) * (-1)) / (1 - s z) ^ 2) (s z) := by
      unfold conifoldV
      simpa using (((hasDerivAt_id (s z)).const_mul ((l : ℂ) ^ 2)).const_sub 1).fun_div
        ((hasDerivAt_id (s z)).const_sub 1) e1
    have hV' : conifoldV l (s z) ≠ 0 := Complex.slitPlane_ne_zero hV
    have hdX : DifferentiableAt ℂ (spectralX P Q l) (s z) := by
      unfold spectralX
      exact ((differentiableAt_id.zpow (f := id) (a := s z) (Or.inl h0)).const_mul _).fun_mul
        (hdV.differentiableAt.zpow (Or.inl hV'))
    have h3 : spectralDx P Q l (s z) * deriv s z = P / z := by
      have h4 : logDeriv (spectralX P Q l ∘ s) z = logDeriv (fun z => z ^ P) z := by
        rw [logDeriv_apply, logDeriv_apply]
        exact congrArg₂ _ (EventuallyEq.deriv_eq hz) hz.self_of_nhds
      rw [logDeriv_comp hdX hsz.differentiableAt, logDeriv_apply (fun z : ℂ => z ^ P)] at h4
      rw [spectralDx, h4, deriv_pow_field]
      obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp
    have h4 : deriv f z = (-1 / (1 - s z) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s z)) * deriv s z := by
      have h5 := (hdV.comp z hsz.differentiableAt.hasDerivAt).clog hV
      refine (h5.neg.deriv : deriv f z = _).trans ?_
      rw [Function.comp_apply, conifoldV]
      field_simp
      ring
    rw [spectralDx_eq h0 h1 h2] at h3
    rw [h4, spectralDy_eq h0 h1 h2, ← div_eq_mul_inv, div_eq_iff hP0]
    have hcd : (P : ℂ) * d + (Q : ℂ) * c = 1 := by exact_mod_cast D.bezout
    rw [div_eq_mul_inv (P : ℂ) z] at h3
    linear_combination (-c : ℂ) * h3 - (-1 / (1 - s z) + (l : ℂ) ^ 2 / (1 - (l : ℂ) ^ 2 * s z)) *
      deriv s z * hcd
  have h1 := taylorSeries_eq_of_hasSum_nhdsNE (hfa.deriv.fun_mul analyticAt_const) (c := a) (by
      filter_upwards [ha, hd] with z hz hz'
      rwa [hz'])
  refine ⟨fun k => PowerSeries.coeff k (taylorSeries f), hasSum_taylorSeries hfa, fun w => ?_⟩
  have h2 := congrArg (PowerSeries.coeff (P * w - 1)) h1
  rw [taylorSeries_mul hfa.deriv analyticAt_const, taylorSeries_const, taylorSeries_deriv,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_derivative, PowerSeries.coeff_mk] at h2
  have h3 : P * (w : ℕ) - 1 + 1 = P * w := Nat.sub_add_cancel (Nat.mul_pos hP w.pos)
  have h4 : ((P * (w : ℕ) - 1 : ℕ) : ℂ) + 1 = P * (w : ℕ) := by exact_mod_cast h3
  have hw : ((w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w.ne_zero
  rw [ha' w, ← h2, h3, h4]
  field_simp

/-- **The amplitudes of torus knots** with the functions `X`, `V` and `Y` and the recursion kernel
of Brini, Eynard and Mariño, pp. 9 to 13, in which there is no sign.  The part with `n` traces of
`log ∑_R H_R s_R` has only the powers `ħ^(2g-2+n)`.  Its coefficient `F_(g,n)` is `1/n!` times the
integrals of the form `ω_(g,n)`, expanded in `X = ξ^P` at `0` and summed over the `P` branches of
the root.  The term `(0,1)` is read off from `-log V`, and the term `(0,2)` from the bidifferential.
-/
theorem mirrorCurve_amplitudes :
    ∀ P Q : ℕ, 0 < P → 0 < Q → P.Coprime Q → ∀ c d : ℤ, (P : ℤ) * d - Q * c = 1 → ∀ l : ℂˣ,
      (∀ n : ℕ, 0 < n → ∀ (w : Fin n → ℕ+) (e : ℤ),
        (connectedCorrelator (colouredTorusKnot P Q l) w).coeff e ≠ 0 →
          ∃ g : ℕ, e = 2 * (g : ℤ) - 2 + n) ∧
      ((l : ℂ) ^ 2 ≠ 1 →
        ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 ≠ (P - Q) ^ 2 →
        ∃ T : Set GenusZeroCurve,
          (∀ S, S ∈ T ↔ S.X = spectralX P Q l ∧ S.Y = fun s => s ^ c * conifoldV l s ^ d) ∧
          T.Nonempty ∧ (∃ s, IsLocalCoordinate P Q l s) ∧
          ∀ S ∈ T, ∀ s, IsLocalCoordinate P Q l s →
            (∃ a : ℕ → ℂ,
              (∀ᶠ z in 𝓝 0, HasSum (fun k => a k * z ^ k) (-Complex.log (conifoldV l (s z)))) ∧
              ∀ w : ℕ+,
                (connectedCorrelator (colouredTorusKnot P Q l) ![w]).coeff (-1) = a (P * w)) ∧
            (∃ b : (Fin 2 → ℕ) → ℂ,
              (∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 → HasSum (fun e => b e * ∏ i, ξ i ^ e i)
                (S.form 0 2 (fun i => s (ξ i)) * ∏ i, deriv s (ξ i) - 1 / (ξ 0 - ξ 1) ^ 2)) ∧
              ∀ w : Fin 2 → ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) w).coeff 0 =
                b (fun i => P * w i - 1)) ∧
            ∀ g n : ℕ, 0 < n → 2 < 2 * g + n → ∀ᶠ ξ in 𝓝 (0 : Fin n → ℂ), HasSum
              (fun w : Fin n → ℕ+ => (n.factorial : ℂ)⁻¹ *
                ((connectedCorrelator (colouredTorusKnot P Q l) w).coeff (2 * (g : ℤ) - 2 + n) /
                  ∏ i, (w i : ℂ)) * ∏ i, ξ i ^ (P * (w i : ℕ)))
              ((n.factorial : ℂ)⁻¹ *
                ∑ ζ ∈ Fintype.piFinset fun _ : Fin n => Polynomial.nthRootsFinset P (1 : ℂ),
                  potential (S.form g n) fun i => s (ζ i * ξ i))) := by
  intro P Q hP hQ _ c d hcd l
  have hf : (Q : ℂ) / P ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 hQ.ne') (Nat.cast_ne_zero.2 hP.ne')
  refine ⟨fun h hh w n hn =>
      exists_genus_of_coeff_connectedCorrelator_ne_zero hP hQ l h hh w n hn, fun hl hPQ => ?_⟩
  have hdet : (P : ℤ) * d + Q * -c = 1 := by linear_combination hcd
  have hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0 := by
    have := mul_ne_zero (sub_ne_zero.2 hl.symm) (sub_ne_zero.2 hPQ.symm)
    convert this using 1
    ring
  let Y : ℂ → ℂ := fun s => s ^ c * conifoldV l s ^ d
  have hY : (-1 : ℂ) • logDeriv Y = spectralDy (-c) d l := by
    rw [← logDeriv_inv_eq_neg]
    funext s
    rw [spectralDy]
    congr 1
    funext t
    simp only [Y, Pi.inv_apply, mul_inv, zpow_neg, inv_zpow]
  have hYm : IsMeromorphic Y := isMeromorphic_iff.2 ⟨fun a => by unfold Y conifoldV; fun_prop,
    by unfold Y conifoldV; fun_prop⟩
  obtain ⟨S₀, hX₀, hY₀⟩ := exists_genusZeroCurve hP hQ hl hD (γ := c) (δ := d) (by
    rw [show (P : ℤ) * -d + Q * c = -1 by linear_combination -hcd]
    exact neg_ne_zero.2 one_ne_zero)
  refine ⟨{S | S.X = spectralX P Q l ∧ S.Y = Y}, fun _ => Iff.rfl, ⟨{ S₀ with
      Y := Y
      isMeromorphic_Y := hYm
      dy_eq := by
        have h1 : spectralY c d l = fun s => (l : ℂ) ^ c * Y s := funext fun s => by
          rw [spectralY, mul_zpow, mul_assoc]
        rw [S₀.dy_eq, hY₀, h1]
        exact funext fun s => logDeriv_const_mul s _ (zpow_ne_zero c l.ne_zero) }, hX₀, rfl⟩,
      exists_isLocalCoordinate hP, ?_⟩
  rintro S ⟨hS, hSY⟩ s hs
  have hmem := mem_ramification hS hP hQ hl hD
  have hω := isGenusZeroInvariants_smul S.isGenusZeroInvariants (neg_ne_zero.2 one_ne_zero)
  rw [S.dx_eq, S.dy_eq, hS, hSY, hY] at hω
  have hset : RecursionSetting P Q l (-c) d S.ramification S.conj
      (expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2))
      (insertionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2)) :=
    ⟨hP, hQ, hdet, hl, hmem, fun a ha => (hω.2.1 a ha).2.2.2.2.2.2, hω.2.1,
      isExpansion (isInsertionBase hf) hf l _⟩
  refine ⟨exists_hasSum_neg_log_conifoldV hset hs, ?_, fun g h hh hs' => ?_⟩
  · simpa using hset.exists_annulusSeries_correlator hω hs
  · obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
    obtain ⟨-, h2⟩ := hset.exists_hasSum_potential hω hs (g := g) (n := n) (by omega)
      (A := fun w => (connectedCorrelator (colouredTorusKnot P Q l) w).coeff
        (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) / ∏ i, (w i : ℂ))
      fun w₀ w => by
        simp only [coeff_connectedCorrelator_eq_mul]
        rw [mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
            Nat.cast_ne_zero.2 (PNat.ne_zero _))]
        exact coeff_orderedCorrelator hP hQ l g w₀ w
    have h3 : (-1 : ℂ) ^ (2 - 2 * g - (n + 1 : ℕ) : ℤ) = (-1) ^ (n + 1) := by
      rw [show (2 - 2 * g - (n + 1 : ℕ) : ℤ) = 2 * (1 - g - (n + 1 : ℕ)) + (n + 1 : ℕ) by ring,
        zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
      norm_num
    have h4 : (-1 : ℂ) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    filter_upwards [h2] with ξ h5
    simp only [potential_const_mul, h3, ← Finset.mul_sum] at h5
    have h6 := h5.mul_left (((n + 1).factorial : ℂ)⁻¹ * (-1) ^ (n + 1))
    rw [mul_assoc, ← mul_assoc ((-1 : ℂ) ^ (n + 1)), h4, one_mul] at h6
    refine h6.congr_fun fun w => ?_
    linear_combination (-((n + 1).factorial : ℂ)⁻¹ *
      ((connectedCorrelator (colouredTorusKnot P Q l) w).coeff
        (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) / ∏ i, (w i : ℂ)) * ∏ i, ξ i ^ (P * (w i : ℕ))) * h4

end RefinedNotions.TopologicalRecursion
