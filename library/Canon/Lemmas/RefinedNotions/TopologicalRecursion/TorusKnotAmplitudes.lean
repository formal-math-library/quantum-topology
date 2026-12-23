/-
The amplitudes of torus knots are the integrals of the forms with the kernel of `log Y dlog X`.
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
import Canon.Lemmas.StatementNotions.TorusKnotCurve.Exists

/-!
# Torus knots and the sign of the recursion kernel

The coloured HOMFLY-PT invariants of a torus knot are given by the integrals of `ω_(g,n)` on the
curve of Brini, Eynard and Mariño.  Here `ω_(g,n)` is `(-1)^n` times the form `S.form g n`, whose
recursion kernel is that of `-log Y dlog X`.

## Main results

* `RefinedNotions.TopologicalRecursion.torusKnot_amplitudes`.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open Filter Homfly.TorusKnot FurtherNotions.TopologicalRecursion
open _root_.TopologicalRecursion
open scoped Topology

/-- The integral of an integral multiple. -/
theorem potential_zsmul {n : ℕ} (m : ℤ) (f : (Fin n → ℂ) → ℂ) (s : Fin n → ℂ) :
    potential (m • f) s = m * potential f s := by
  unfold potential
  simp only [Pi.smul_apply, zsmul_eq_mul, MeasureTheory.integral_const_mul]
  ring

/-- **The amplitudes of torus knots**: what `ColoredJones.asymptotics_eq_topologicalRecursion` says
of the torus knot `T(P, Q)` in framing `P Q` holds.  The part with `n` traces of `log ∑_R H_R s_R`
has only the powers `ħ^(2g-2+n)`.  Its coefficient `F_(g,n)` is `1/n!` times the integrals of
`ω_(g,n) = (-1)^n S.form g n` on the curve of Brini, Eynard and Mariño, expanded in `X = ξ^P` at `0`
and summed over the `P` branches of the root.  The terms `(0,1)` and `(0,2)` are read off from
`log Y dlog X` and from the bidifferential. -/
theorem torusKnot_amplitudes :
    ∀ P Q : ℕ, 0 < P → 0 < Q → P.Coprime Q → ∀ c d : ℤ, (P : ℤ) * d + (Q : ℤ) * c = 1 → ∀ l : ℂˣ,
      (∀ n : ℕ, 0 < n → ∀ (w : Fin n → ℕ+) (e : ℤ),
        (connectedCorrelator (colouredTorusKnot P Q l) w).coeff e ≠ 0 →
          ∃ g : ℕ, e = 2 * (g : ℤ) - 2 + n) ∧
      ((l : ℂ) ^ 2 ≠ 1 →
        ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 ≠ (P - Q) ^ 2 →
        ∃ (V : ℂ → ℂ) (T : Set GenusZeroCurve), (∀ s, V s = (1 - s) / (1 - (l : ℂ) ^ 2 * s)) ∧
          (∀ S, S ∈ T ↔ S.Y = (fun s => s ^ c * V s ^ d) ∧
            S.X = fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))) ∧
          T.Nonempty ∧ (∃ s, IsLocalCoordinate P Q l s) ∧
          ∀ S ∈ T, ∀ s, IsLocalCoordinate P Q l s →
            (∃ a : ℕ → ℂ,
              (∀ᶠ z in 𝓝[≠] 0, HasSum (fun k => a k * z ^ k) (S.dy (s z) * deriv s z - c / z)) ∧
              ∀ w : ℕ+, (connectedCorrelator (colouredTorusKnot P Q l) ![w]).coeff (-1) / (w : ℂ) =
                a (P * w - 1) / (w : ℂ) ^ 2) ∧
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
                  potential ((-1) ^ n • S.form g n)
                    fun i => s (ζ i * ξ i))) := by
  intro P Q hP hQ _ c d hcd l
  have hf : (Q : ℂ) / P ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 hQ.ne') (Nat.cast_ne_zero.2 hP.ne')
  refine ⟨fun h hh w n hn =>
      exists_genus_of_coeff_connectedCorrelator_ne_zero hP hQ l h hh w n hn, fun hl hPQ => ?_⟩
  have hdet : (P : ℤ) * d + Q * c ≠ 0 := by rw [hcd]; exact one_ne_zero
  have hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0 := by
    have := mul_ne_zero (sub_ne_zero.2 hl.symm) (sub_ne_zero.2 hPQ.symm)
    convert this using 1
    ring
  let V : ℂ → ℂ := fun s => (1 - s) / (1 - (l : ℂ) ^ 2 * s)
  let X : ℂ → ℂ := fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))
  let Y : ℂ → ℂ := fun s => s ^ c * V s ^ d
  have hV : ∀ s, conifoldV l s = (V s)⁻¹ := fun s => by simp only [conifoldV, V, inv_div]
  have hX : spectralX P Q l = X := by
    funext t
    simp only [spectralX, X, hV, zpow_neg, zpow_natCast, inv_pow]
  have hY : logDeriv Y = spectralDy c d l := by
    funext s
    simp only [spectralDy, Y, hV, inv_inv]
  have hYm : IsMeromorphic Y := isMeromorphic_iff.2 ⟨fun a => by unfold Y V; fun_prop,
    by unfold Y V; fun_prop⟩
  obtain ⟨S₀, hX₀, hY₀⟩ := exists_genusZeroCurve hP hQ hl hD (δ := -d) (by rwa [neg_neg])
  refine ⟨V, {S | S.Y = Y ∧ S.X = X}, fun _ => rfl, fun _ => Iff.rfl, ⟨{ S₀ with
      Y := Y
      isMeromorphic_Y := hYm
      dy_eq := by rw [S₀.dy_eq, hY₀, logDeriv_spectralY, neg_neg, hY] }, rfl, hX₀.trans hX⟩,
      exists_isLocalCoordinate hP, ?_⟩
  rintro S ⟨hSY, hSX⟩ s hs
  have hS : S.X = spectralX P Q l := hSX.trans hX.symm
  have hdx : S.dx = spectralDx P Q l := S.dx_eq.trans (congrArg logDeriv hS)
  have hdy : S.dy = spectralDy c d l := by rw [S.dy_eq, hSY, hY]
  have hmem := mem_ramification hS hP hQ hl hD
  have hω : IsGenusZeroInvariants (spectralDx P Q l) (spectralDy c d l) S.ramification S.conj
      S.form := hdx ▸ hdy ▸ S.isGenusZeroInvariants
  have hset : RecursionSetting P Q l c d S.ramification S.conj
      (expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2))
      (insertionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2)) :=
    ⟨hP, hQ, hcd, hl, hmem, fun a ha => (hω.2.1 a ha).2.2.2.2.2.2, hω.2.1,
      isExpansion (isInsertionBase hf) hf l _⟩
  refine ⟨?_, ?_, fun g h hh hs' => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := hset.exists_discSeries_correlator hs
    refine ⟨a, by rwa [hdy], fun w => ?_⟩
    rw [ha' w, div_div, sq]
  · exact hset.exists_annulusSeries_correlator hω hs
  · obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
    obtain ⟨-, h2⟩ := hset.exists_hasSum_potential hω hs (g := g) (n := n) (by omega)
      (A := fun w => (connectedCorrelator (colouredTorusKnot P Q l) w).coeff
        (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) / ∏ i, (w i : ℂ))
      fun w₀ w => by
        simp only [coeff_connectedCorrelator_eq_mul]
        rw [mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
            Nat.cast_ne_zero.2 (PNat.ne_zero _))]
        exact coeff_orderedCorrelator hP hQ l g w₀ w
    filter_upwards [h2] with ξ h3
    have h4 : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h5 := h3.mul_left (((n + 1).factorial : ℂ)⁻¹ * (-1) ^ (n + 1))
    simp only [potential_zsmul, Int.cast_pow, Int.cast_neg, Int.cast_one, ← Finset.mul_sum]
    rw [← mul_assoc]
    refine h5.congr_fun fun w => ?_
    linear_combination (-((n + 1).factorial : ℂ)⁻¹ *
      ((connectedCorrelator (colouredTorusKnot P Q l) w).coeff
        (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) / ∏ i, (w i : ℂ)) * ∏ i, ξ i ^ (P * (w i : ℕ))) * h4

end RefinedNotions.TopologicalRecursion
