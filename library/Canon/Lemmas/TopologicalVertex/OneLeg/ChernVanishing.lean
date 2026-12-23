/-
The vanishing of the Chern classes of the Hodge bundle above the genus, by one framed leg.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.StringEquation
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Vanishing
import Canon.Lemmas.TopologicalRecursion.Local.FlowLimit
import Canon.Lemmas.Homfly.TorusKnot.FramingBound
import Canon.Lemmas.TopologicalVertex.OneLeg.HodgeNumbers
import Canon.Lemmas.TopologicalVertex.OneLeg.Modes
import Mathlib.LinearAlgebra.Lagrange

/-!
# Vanishing above the genus

The genus `g` coefficient of the framed vertex at `n + 1` exponents `m i` of one leg is the product
of the disc factors times a polynomial in the `m i` whose coefficients are the numbers of the leg.
It is a polynomial in the framing `F` divisible by `F ^ n`, while the coefficient of
`∏ m i ^ K i` is `F ^ (g + n - M)` times a Taylor part that tends to `∫ λ_M ∏ ψ ^ K` as `F` tends
to `0`, `M` the degree left to the classes.  So this integral is zero for `g < M`.

## Main definitions

* `TopologicalVertex.OneLeg.legCoeff`: the coefficient of a monomial in the exponents.

## Main results

* `TopologicalVertex.OneLeg.expansionCoeff_eq_sum_legCoeff`: the framed coefficients.
* `GromovWitten.hodgeNumber_X_eq_zero`: `∫ λ_i ∏ ψ ^ d = 0` in genus less than `i`.
-/

noncomputable section

open Finset Filter SplitProduct GromovWitten TopologicalRecursion TopologicalRecursion.Local
  Homfly.TorusKnot
open scoped Topology Nat

namespace SplitProduct

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Weights scaled by odd powers scale the parts of every function. -/
theorem pow_mul_taylorPart (x : A) (w : ℕ → A) (M : ℕ) (f : Multiset ℕ → A) :
    x ^ M * taylorPart w M f = taylorPart (fun p => x ^ (2 * p + 1) * w p) M f := by
  induction M using Nat.strong_induction_on generalizing f with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp [taylorPart_zero]
    refine eq_of_natCast_mul_eq hM ?_
    rw [mul_left_comm, natCast_mul_taylorPart, natCast_mul_taylorPart, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have := Finset.mem_range.1 hp
    rw [← ih _ (by omega),
      show x ^ M = x ^ (2 * p + 1) * x ^ (M - 1 - 2 * p) by rw [← pow_add]; congr 1; omega]
    ring

/-- The parts are continuous in the weights. -/
theorem tendsto_taylorPart {ι : Type*} {l : Filter ι} {w : ι → ℕ → ℂ} {w₀ : ℕ → ℂ}
    (h : ∀ p, Tendsto (fun i => w i p) l (𝓝 (w₀ p))) (M : ℕ) (f : Multiset ℕ → ℂ) :
    Tendsto (fun i => taylorPart (w i) M f) l (𝓝 (taylorPart w₀ M f)) := by
  induction M using Nat.strong_induction_on generalizing f with
  | _ M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp only [taylorPart_zero]
      exact tendsto_const_nhds
    have e : ∀ v : ℕ → ℂ, taylorPart v M f = (M : ℂ)⁻¹ * ∑ p ∈ range ((M + 1) / 2),
        v p * taylorPart v (M - 1 - 2 * p) fun c => f (p ::ₘ c) := fun v => by
      rw [← natCast_mul_taylorPart, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hM)]
    simp only [fun i => e (w i), e w₀]
    exact (tendsto_finsetSum _ fun p hp =>
      (h p).mul (ih _ (by omega) _)).const_mul _

end SplitProduct

namespace TopologicalVertex.OneLeg

/-- Values on a grid determine the coefficients of a polynomial in several variables. -/
theorem exists_interpolation {n : ℕ} (B : ℕ) (k : Fin n → ℕ) (hk : ∀ i, k i < B) :
    ∃ a : (Fin n → ℕ) → ℂ, ∀ c : (Fin n → ℕ) → ℂ,
      ∑ j ∈ Fintype.piFinset fun _ : Fin n => range B, a j *
        ∑ K ∈ Fintype.piFinset fun _ : Fin n => range B,
          (∏ i, ((j i : ℂ) + 1) ^ K i) * c K = c k := by
  classical
  set v : ℕ → ℂ := fun x => (x : ℂ) + 1
  have hv : Set.InjOn v (range B : Set ℕ) := fun x _ y _ h => by simpa [v] using h
  have h1 : ∀ i, ∀ q < B, ∑ x ∈ range B, (Lagrange.basis (range B) v x).coeff (k i) * v x ^ q =
      if k i = q then 1 else 0 := fun i q hq => by
    have h := congrArg (fun p => Polynomial.coeff p (k i))
      (Lagrange.eq_interpolate (f := (Polynomial.X : Polynomial ℂ) ^ q) hv
        (by rw [Polynomial.degree_X_pow, card_range]; exact_mod_cast hq))
    simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [h]
    exact sum_congr rfl fun x _ => mul_comm _ _
  refine ⟨fun j => ∏ i, (Lagrange.basis (range B) v (j i)).coeff (k i), fun c => ?_⟩
  simp only [mul_sum, ← mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  simp only [← sum_mul]
  have hp : ∀ K : Fin n → ℕ, ∑ j ∈ Fintype.piFinset fun _ : Fin n => range B,
      ∏ i, (Lagrange.basis (range B) v (j i)).coeff (k i) * ((j i : ℂ) + 1) ^ K i =
        ∏ i, ∑ x ∈ range B, (Lagrange.basis (range B) v x).coeff (k i) * v x ^ K i :=
    fun K => (prod_univ_sum (fun _ : Fin n => range B)
      fun i x => (Lagrange.basis (range B) v x).coeff (k i) * v x ^ K i).symm
  rw [sum_eq_single k]
  · rw [hp, prod_eq_one fun i _ => (h1 i (k i) (hk i)).trans (if_pos rfl), one_mul]
  · intro K hK hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [hp, prod_eq_zero (mem_univ i) ((h1 i (K i)
      (mem_range.1 (Fintype.mem_piFinset.1 hK i))).trans (if_neg hi.symm)), zero_mul]
  · exact fun h => absurd (Fintype.mem_piFinset.2 fun i => mem_range.2 (hk i)) h

/-- The coefficient of `∏ m i ^ K i` in a framed coefficient of genus `g`, over the disc
factors. -/
def legCoeff (F : ℂ) (g : ℕ) {n : ℕ} (K : Fin (n + 1) → ℕ) : ℂ :=
  (F / ((1 - F) * curveScale F)) ^ (2 * g + n - 1) * (1 - F) ^ (2 * (n + 1)) *
    (-curveScale F) ^ (∑ i, K i) * legNumber F g (labels K univ)

/-- **The framed coefficients** are the disc factors times polynomials in the exponents. -/
theorem expansionCoeff_eq_sum_legCoeff {F : ℂ} (hF : F ≠ 0) (hF1 : F ≠ 1) {g n : ℕ}
    (h : 2 ≤ 2 * g + n) (w : Fin (n + 1) → ℕ+) :
    expansionCoeff F 1 0 g (w 0 : ℕ) (List.ofFn (Fin.tail w)) =
      (-1) ^ (n + 1) * (∏ i, ((w i : ℕ) : ℂ) * discCoeff F (w i)) *
        ∑ K ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (3 * g + (n + 1)),
          (∏ i, ((w i : ℕ) : ℂ) ^ K i) * legCoeff F g K := by
  obtain ⟨σ, hσ⟩ := exists_framedDeck hF hF1
  obtain ⟨ρ, τ, hτ, hτ1⟩ := exists_frame hF hF1 hσ
  have e : testInvariant (framedDx F) framedDy {framedBranchPoint F} (fun _ => σ) g (n + 1)
      (coordTests F 0 w) =
      candidate (frameSeries F) τ (F / ((1 - F) * curveScale F)) (legNumber F) g
        (coordTests F 0 w) :=
    IsLocalFrame.testInvariant_eq_candidate (σ := fun _ => σ) hτ (isUnitarySeries_frameSeries F)
      (frameSeries_zero F) (taylorCoeff_pull_framedDy hτ hτ1 hF hF1)
      (hasModes_frame hτ hτ1 hF hF1) (isLoopSolution_legNumber F) h _
      fun i => analyticAt_coordTest (analyticAt_zetaCoord F 0) _ (framedBranchPoint_ne_zero hF1)
  have e2 := testInvariant_framedCurve hF hF1 (σ := fun _ => σ) hσ h (w 0) (Fin.tail w)
  rw [Fin.cons_self_tail, e] at e2
  rw [mul_assoc, ← mul_right_inj' (pow_ne_zero (n + 1) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))), ← e2,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, candidate, mul_sum, mul_sum,
    show 2 * g + (n + 1) - 2 = 2 * g + n - 1 by omega]
  refine sum_congr rfl fun K _ => ?_
  simp only [coordTests, movedTest_coordTest hτ hτ1 hF hF1 _ _ (PNat.pos _), legCoeff,
    prod_mul_distrib, pow_succ, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]
  ring

/-- At a positive first exponent the extended cumulant is that of the framed products. -/
theorem fullCumulant_natCast (f : ℂ) (m : ℕ+) (K : List ℕ+) :
    fullCumulant f ((m : ℕ) : ℤ) K = cumulant (framedProduct f) (m : ℤ) (toInts K) := by
  have hm : (0 : ℤ) < ((m : ℕ) : ℤ) := Int.natCast_pos.2 m.pos
  have hneg : negWeight ((m : ℕ) : ℤ) K = 0 := by
    rcases K with _ | ⟨k, _ | ⟨k', A⟩⟩
    · rfl
    · exact if_neg (by omega)
    · rfl
  rw [fullCumulant, if_pos hm, hneg, map_zero, add_zero, toInts,
    cumulant_map (fun k : ℕ+ => (k : ℤ)) _ (framedProduct_nil _) m K]
  congr 1
  rw [Homfly.TorusKnot.posPart, Int.toNat_natCast]
  exact PNat.coe_toPNat' m

/-- The weights of a leg over `(-D / F) ^ (2 p + 1)`. -/
def reducedWeight (F : ℂ) (p : ℕ) : ℂ :=
  ((2 * p + 1)! : ℂ) * ((-F) ^ (2 * p + 1) + 1 + (F / (1 - F)) ^ (2 * p + 1))

/-- The coefficient as a power of the framing times a part that is regular at `0`. -/
theorem legCoeff_mul_pow {F : ℂ} (hF : F ≠ 0) (hF1 : F ≠ 1) {g n M : ℕ} (K : Fin (n + 1) → ℕ)
    (hM : (∑ i, K i) + M + 3 = 3 * g + (n + 1)) :
    legCoeff F g K * F ^ M =
      (-1) ^ ((∑ i, K i) + M) * (1 - F) ^ (2 * (n + 1) + 3 * ((∑ i, K i) + M)) /
          (1 - F) ^ (4 * (2 * g + n - 1)) * F ^ (g + n) *
        taylorPart (reducedWeight F) M fun c => chNumber g c (labels K univ) := by
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF1.symm
  have hw : (fun p => ∑ i, (-(legWeights F i)⁻¹) ^ (2 * p + 1) * (((2 * p + 1)! : ℕ) : ℂ)) =
      fun p => (-curveScale F / F) ^ (2 * p + 1) * reducedWeight F p := funext fun p => by
    have e0 : -(legWeights F 0)⁻¹ = -curveScale F / F * -F := by
      simp [legWeights]
      field_simp
    have e1 : -(legWeights F 1)⁻¹ = -curveScale F / F := by
      simp [legWeights, neg_div]
    have e2 : -(legWeights F 2)⁻¹ = -curveScale F / F * (F / (1 - F)) := by
      simp [legWeights]
      field_simp
    rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, reducedWeight]
    ring
  have hh : legNumber F g (labels K univ) = (-curveScale F / F) ^ M *
      taylorPart (reducedWeight F) M fun c => chNumber g c (labels K univ) := by
    rw [legNumber, hw, pow_mul_taylorPart, sum_labels, card_labels, card_univ, Fintype.card_fin,
      show 3 * g + (n + 1) - (∑ i, K i) - 3 = M by omega]
  have hlam : F / ((1 - F) * curveScale F) = F ^ 2 / (1 - F) ^ 4 := by
    rw [curveScale]
    field_simp
  have hdiv : (-curveScale F / F) ^ M * F ^ M = (-curveScale F) ^ M := by
    rw [← mul_pow, div_mul_cancel₀ _ hF]
  generalize taylorPart (reducedWeight F) M (fun c => chNumber g c (labels K univ)) = T at hh ⊢
  calc legCoeff F g K * F ^ M
      = (F ^ 2 / (1 - F) ^ 4) ^ (2 * g + n - 1) * (1 - F) ^ (2 * (n + 1)) *
          (-curveScale F) ^ ((∑ i, K i) + M) * T := by
        rw [legCoeff, hh, hlam, pow_add (-curveScale F), ← hdiv]
        ring
    _ = _ := by
        rw [neg_pow (curveScale F), curveScale, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          show 2 * (2 * g + n - 1) = (∑ i, K i) + M + (g + n) by omega, pow_add F _ (g + n),
          pow_add (1 - F) (2 * (n + 1))]
        field_simp

/-- The disc factor is continuous in the framing and is `1` without framing. -/
theorem tendsto_discCoeff (m : ℕ) : Tendsto (fun F => discCoeff F m) (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun F => discCoeff F m := by
    unfold discCoeff
    fun_prop
  have h0 : discCoeff 0 m = 1 := by
    have hp : ∀ k : ℕ, ∏ t ∈ Ico 1 (k + 1), (t : ℂ) = k ! := fun k => by
      rw [← Nat.cast_prod, prod_Ico_id_eq_factorial]
    rw [discCoeff]
    rcases m with _ | k
    · simp
    · simp only [zero_mul, sub_zero, hp, Nat.add_sub_cancel]
      exact div_self (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  simpa [h0] using hc.tendsto 0

/-- **The parts of the Chern characters of `λ_M` vanish above the genus** with points present. -/
theorem taylorPart_chNumber_eq_zero {g n M : ℕ} (K : Fin (n + 1) → ℕ)
    (hM : (∑ i, K i) + M + 3 = 3 * g + (n + 1)) (hg : g < M) (h : 2 ≤ 2 * g + n) :
    taylorPart (fun p => ((2 * p + 1)! : ℂ)) M (fun c => chNumber g c (labels K univ)) = 0 := by
  set B := 3 * g + (n + 1)
  have hev : ∀ᶠ F in 𝓝[≠] (0 : ℂ), F ≠ 0 ∧ F ≠ 1 :=
    Filter.Eventually.and self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds zero_ne_one))
  -- at every exponents the polynomial in the exponents has order `n` in the framing
  have hlim : ∀ w : Fin (n + 1) → ℕ+, ∃ l, Tendsto (fun F => ∑ J ∈ Fintype.piFinset fun _ :
      Fin (n + 1) => range B, (∏ i, ((w i : ℕ) : ℂ) ^ J i) * (legCoeff F g J / F ^ n))
      (𝓝[≠] 0) (𝓝 l) := fun w => by
    obtain ⟨Q, hQ⟩ := exists_coeff_evalScaled_cumulant_eq (w 0) (List.ofFn (Fin.tail w))
      (2 * (g : ℤ) - 1 + (List.ofFn (Fin.tail w)).length)
    have hd : Tendsto (fun F => ∏ i, ((w i : ℕ) : ℂ) * discCoeff F (w i)) (𝓝[≠] 0)
        (𝓝 (∏ i, ((w i : ℕ) : ℂ) * 1)) :=
      (tendsto_finsetProd _ fun i _ => (tendsto_discCoeff _).const_mul _).mono_left
        nhdsWithin_le_nhds
    have hd0 : (∏ i, ((w i : ℕ) : ℂ) * 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by simp
    refine ⟨_, ((((Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul
      ((-1) ^ (n + 1))).div hd hd0).congr' ?_⟩
    filter_upwards [hev, hd.eventually_ne hd0] with F hF hne
    have e := expansionCoeff_eq_sum_legCoeff hF.1 hF.2 h w
    rw [expansionCoeff, genusCoeff, fullCumulant_natCast, Units.val_one, one_zpow, one_mul,
      hQ F hF.1, List.length_ofFn] at e
    simp only [mul_div_assoc', ← sum_div, Pi.div_apply]
    rw [div_eq_div_iff hne (pow_ne_zero _ hF.1)]
    have hs : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ (n + 1) * e +
      ((∏ i, ((w i : ℕ) : ℂ) * discCoeff F (w i)) * ∑ J ∈ Fintype.piFinset fun _ : Fin (n + 1) =>
        range B, (∏ i, ((w i : ℕ) : ℂ) ^ J i) * legCoeff F g J) * hs
  choose l hl using hlim
  -- so has each coefficient
  obtain ⟨a, ha⟩ := exists_interpolation B K fun i => by
    have := single_le_sum (fun j _ => Nat.zero_le (K j)) (mem_univ i)
    omega
  have hc : Tendsto (fun F => legCoeff F g K / F ^ n) (𝓝[≠] 0) (𝓝
      (∑ j ∈ Fintype.piFinset fun _ : Fin (n + 1) => range B,
        a j * l fun i => (j i).succPNat)) := by
    refine (tendsto_finsetSum _ fun j _ => (hl fun i => (j i).succPNat).const_mul (a j)).congr
      fun F => ?_
    simpa using ha fun J => legCoeff F g J / F ^ n
  have hθ : Tendsto (fun F => taylorPart (reducedWeight F) M
      fun c => chNumber g c (labels K univ)) (𝓝[≠] 0)
      (𝓝 (taylorPart (fun p => ((2 * p + 1)! : ℂ)) M fun c => chNumber g c (labels K univ))) := by
    refine tendsto_taylorPart (fun p => ?_) M _
    have hc : ContinuousAt (fun F => reducedWeight F p) 0 := by
      unfold reducedWeight
      fun_prop (disch := simp)
    simpa [reducedWeight, zero_pow] using hc.tendsto.mono_left nhdsWithin_le_nhds
  set D₀ := (∑ i, K i) + M
  set u : ℂ → ℂ := fun F =>
    (-1) ^ D₀ * (1 - F) ^ (2 * (n + 1) + 3 * D₀) / (1 - F) ^ (4 * (2 * g + n - 1))
  have hu : Tendsto u (𝓝[≠] 0) (𝓝 (u 0)) := by
    have : ContinuousAt u 0 := by fun_prop (disch := simp)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hu0 : u 0 ≠ 0 := by simp [u]
  refine tendsto_nhds_unique hθ ?_
  have hz : Tendsto (fun F : ℂ => F ^ (M - g)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (show M - g ≠ 0 by omega)] using
      ((tendsto_id.pow (M - g)).mono_left nhdsWithin_le_nhds :
        Tendsto (fun F : ℂ => F ^ (M - g)) (𝓝[≠] 0) (𝓝 ((0 : ℂ) ^ (M - g))))
  have hfin := (hc.mul hz).div hu hu0
  rw [mul_zero, zero_div] at hfin
  refine hfin.congr' ?_
  filter_upwards [hev, hu.eventually_ne hu0] with F hF hne
  have e := legCoeff_mul_pow hF.1 hF.2 K hM
  rw [show F ^ M = F ^ (M - g) * F ^ g by rw [← pow_add, Nat.sub_add_cancel hg.le]] at e
  have hg0 := pow_ne_zero g hF.1
  have hn0 := pow_ne_zero n hF.1
  simp only [Pi.div_apply]
  rw [div_eq_iff hne, div_mul_eq_mul_div, div_eq_iff hn0]
  apply mul_right_cancel₀ hg0
  rw [pow_add] at e
  simp only [u]
  linear_combination e

end TopologicalVertex.OneLeg

namespace GromovWitten

open TopologicalVertex.OneLeg

/-- **The classes `λ_i` above the genus** have no integrals against psi classes. -/
theorem hodgeNumber_X_eq_zero {g i : ℕ} (hi : g < i) (d : Multiset ℕ) :
    hodgeNumber g d (MvPolynomial.X i : MvPolynomial ℕ ℚ) = 0 := by
  have hpts : ∀ d : Multiset ℕ, d ≠ 0 →
      taylorPart (fun p => ((2 * p + 1)! : ℚ)) i (fun c => hodgeCharNumber g c d) = 0 := by
    intro d hd0
    by_cases hs : 2 < 2 * g + d.card
    swap
    · exact taylorPart_eq_zero _ _ fun c _ => hodgeCharNumber_eq_zero_of_unstable g c d hs
    by_cases hM : d.sum + i + 3 = 3 * g + d.card
    swap
    · exact taylorPart_eq_zero _ _ fun c hc => hodgeCharNumber_eq_zero g c d fun h => hM (by
        rw [oddDegree] at hc
        omega)
    obtain ⟨n, K, rfl⟩ := exists_labels_eq d
    rw [card_labels, card_univ, Fintype.card_fin] at hM hs
    rcases n with _ | n
    · exact absurd (by simp [labels]) hd0
    refine (algebraMap ℚ ℂ).injective ?_
    rw [← algebraMap_taylorPart, map_zero]
    rw [sum_labels] at hM
    simpa [chNumber] using taylorPart_chNumber_eq_zero K (M := i) hM hi (by omega)
  rw [hodgeNumber_X]
  simp only [eq_ratCast, Rat.cast_id]
  rcases eq_or_ne d 0 with rfl | hd
  · by_cases hg : 2 ≤ g
    · have h1 := hpts {1} (Multiset.singleton_ne_zero 1)
      simp only [show ({1} : Multiset ℕ) = 1 ::ₘ 0 from rfl, hodgeCharNumber_one_cons,
        show ∀ c, dilatonDefect g c 0 = 0 from fun c => if_neg (by omega), add_zero,
        Multiset.card_zero, Nat.cast_zero, taylorPart_const_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        (by have : (2 : ℚ) ≤ g := by exact_mod_cast hg
            intro h0; linarith)
    · exact taylorPart_eq_zero _ _ fun c _ =>
        hodgeCharNumber_eq_zero_of_unstable g c 0 (by simp; omega)
  · exact hpts d hd

end GromovWitten
