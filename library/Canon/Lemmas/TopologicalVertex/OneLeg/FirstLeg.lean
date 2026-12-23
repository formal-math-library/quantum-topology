/-
The amplitude of markings on one leg is the Hodge amplitude.
-/
import Canon.Lemmas.TopologicalVertex.HodgeSide.Assembly
import Canon.Lemmas.TopologicalVertex.OneLeg.Correlator
import Canon.Lemmas.TopologicalVertex.OneLeg.StableFormula
import Canon.Lemmas.TopologicalVertex.OneLeg.Unstable

/-!
# The first leg

At the weights `(1, f, -1 - f)` the connected vertex times the factors of the legs is the connected
amplitude of the framed leg `F = f + 1`, stable and unstable alike.  Hence with every marking on
the first leg the Hodge amplitude is the framed amplitude of the vertex.

## Main results

* `TopologicalVertex.OneLeg.coeff_connectedCorrelator_framedLeg`: all connected amplitudes.
* `TopologicalVertex.OneLeg.hodgeAmplitude_eq_markingAmplitude_firstLeg`: the equality on the
  first leg.
-/

noncomputable section

open Finset GraphSum GromovWitten Homfly.TorusKnot TopologicalRecursion
  TopologicalVertex.Continuation TopologicalVertex.HodgeSide

namespace TopologicalVertex.OneLeg

/-- A factor for each flag comes out of the sum over gatherings. -/
theorem setPartitionSum_prod_mul {R A H : Type*} [CommRing R] [Algebra ℚ R] [Fintype H] (c : A → R)
    (φ : Multiset A → R) (v : H → A) :
    setPartitionSum (fun M => (M.map c).prod * φ M) v = (∏ h, c (v h)) * setPartitionSum φ v := by
  classical
  have key : ∀ (a : ℕ) (f : H → Fin a),
      weight (fun M => (M.map c).prod * φ M) v f = (∏ h, c (v h)) * weight φ v f := fun a f => by
    rw [weight, prod_mul_distrib, weight, ← prod_fiberwise univ f fun h => c (v h)]
    refine congrArg₂ _ (prod_congr rfl fun p _ => ?_) rfl
    rw [valuesAt, Multiset.map_map, prod_eq_multiset_prod]
    exact congrArg Multiset.prod (congrArg₂ Multiset.map rfl (by congr!))
  simp only [setPartitionSum, labelledSum, key, ← mul_sum]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The contribution does not depend on the order of the last two weights. -/
theorem flagNumber_swap {K : Type*} [Field K] [Algebra ℚ K] (g : ℕ) (a b c : K) {m : ℕ}
    (z : Fin m → K) :
    flagNumber g ![a, b, c] z = flagNumber g ![a, c, b] z := by
  simp only [flagNumber, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show a * b * c = a * c * b by ring,
    show dualHodgePolynomial g a * dualHodgePolynomial g b * dualHodgePolynomial g c =
      dualHodgePolynomial g a * dualHodgePolynomial g c * dualHodgePolynomial g b by ring]

/-- The disc factor is the factor of a leg. -/
theorem discCoeff_eq_legFactor (F : ℂ) (m : ℕ) : discCoeff F m = legFactor (-F) m := by
  rw [discCoeff, legFactor, div_eq_inv_mul, map_inv₀, map_natCast]
  exact congrArg _ (prod_congr rfl fun t _ => by ring)

variable (h : ∀ g i d, g < i → hodgeNumber g d (MvPolynomial.X i : MvPolynomial ℕ ℚ) = 0)

section Amplitude

variable {F : ℂ} (hF : F ≠ 0) (hF1 : F ≠ 1) {σ : ℂ → ℂ → ℂ}
  (hσ : IsDeckInvolution (framedDx F) (framedBranchPoint F) (σ (framedBranchPoint F)))
include h hF hF1 hσ

/-- **All connected amplitudes of the framed leg are localisation vertices.** -/
theorem coeff_connectedCorrelator_framedLeg (g : ℕ) {n : ℕ} (m : Fin (n + 1) → ℕ+) :
    (connectedCorrelator (framedLeg F) m).coeff (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) =
      (-1) ^ (g + n) * (∏ j, discCoeff F (m j : ℕ)) *
        flagNumber g ![-1, F, 1 - F] fun j => -1 / ((m j : ℕ) : ℂ) := by
  by_cases hgn : 2 ≤ 2 * g + n
  · exact coeff_connectedCorrelator_framedLeg_stable h hF hF1 hσ hgn m
  obtain ⟨rfl, hn⟩ : g = 0 ∧ n ≤ 1 := by omega
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rw [show 2 * ((0 : ℕ) : ℤ) - 2 + (0 + 1 : ℕ) = -1 by norm_num,
      coeff_connectedCorrelator_framedLeg_disc hF m, flagNumber_zero_one]
    simp
    ring
  · rw [show 2 * ((0 : ℕ) : ℤ) - 2 + (1 + 1 : ℕ) = 0 by norm_num,
      coeff_connectedCorrelator_framedLeg_annulus hF hF1 hσ m, flagNumber,
      if_neg (by omega), if_pos ⟨rfl, rfl⟩]
    rw [Fin.prod_univ_three ![-1, F, 1 - F]]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, prod_empty, sum_empty,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h0 : ((m 0 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (m 0).ne_zero
    have h1 : ((m 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (m 1).ne_zero
    field_simp
    ring_nf
    rw [show -((m 0 : ℕ) : ℂ) - ((m 1 : ℕ) : ℂ) = -(((m 0 : ℕ) : ℂ) + ((m 1 : ℕ) : ℂ)) by ring,
      inv_neg]
    ring

end Amplitude

include h

/-- **The first leg**: the Hodge amplitude of markings on the first leg is the framed amplitude of
the vertex. -/
theorem hodgeAmplitude_eq_markingAmplitude_firstLeg {f : ℂ} (hf0 : f ≠ 0) (hf1 : f ≠ -1)
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, p.1 = 0 ∧ 0 < p.2) :
    hodgeAmplitude ![1, f, -1 - f] L =
      markingAmplitude (fun i => (![1, f, -1 - f] : Fin 3 → ℂ) (i + 1) / ![1, f, -1 - f] i) L := by
  set w : Fin 3 → ℂ := ![1, f, -1 - f] with hw
  have hF : f + 1 ≠ 0 := fun e => hf1 (eq_neg_of_add_eq_zero_left e)
  have hF1 : f + 1 ≠ 1 := by simpa using hf0
  obtain ⟨σ, hσ⟩ := exists_framedDeck hF hF1
  have hσ' : IsDeckInvolution (framedDx (f + 1)) (framedBranchPoint (f + 1))
      ((fun _ : ℂ => σ) (framedBranchPoint (f + 1))) := hσ
  obtain ⟨k, v, rfl⟩ : ∃ (k : ℕ) (v : Fin k → Fin 3 × ℕ), univ.val.map v = L :=
    ⟨L.toList.length, _, map_univ_toList L⟩
  have hv : ∀ x, (v x).1 = 0 ∧ 0 < (v x).2 := fun x =>
    hL _ (Multiset.mem_map_of_mem v (mem_univ x))
  have hprod : ∀ M : Multiset (Fin 3 × ℕ),
      (M.map fun p => HahnSeries.C (-legWeight w p.1 p.2)).prod =
        (HahnSeries.C (legProduct w M) : LaurentSeries ℂ) := fun M => by
    rw [legProduct, map_multiset_prod, Multiset.map_map]
    rfl
  have hmul : setPartitionSum (fun M : Multiset (Fin 3 × ℕ) =>
      (M.map fun p => HahnSeries.C (-legWeight w p.1 p.2)).prod * HodgeSide.vertexSeries w M) v =
      hodgeAmplitude w (univ.val.map v) := by
    rw [setPartitionSum_prod_mul, hodgeAmplitude_map, ← hprod, Multiset.map_map,
      prod_eq_multiset_prod]
    rfl
  rw [← hmul]
  refine setPartitionSum_eq_markingAmplitude hF _ (by simp [hw]) _
    (by rw [HodgeSide.vertexSeries_zero, mul_zero]) (fun {n} m => ?_) v (fun x => (hv x).1)
    (fun x => (hv x).2)
  have hM : (↑(List.ofFn fun i => ((0 : Fin 3), (m i : ℕ))) : Multiset (Fin 3 × ℕ)) =
      univ.val.map fun i => ((0 : Fin 3), (m i : ℕ)) := (Fin.univ_val_map _).symm
  have hsign : (∏ i, (-1 : LaurentSeries ℂ) ^ (m i : ℕ)) =
      HahnSeries.C (∏ i, (-1 : ℂ) ^ (m i : ℕ)) := by
    simp only [map_prod, map_pow, map_neg, map_one]
  have hcard : (univ.val.map fun i => ((0 : Fin 3), (m i : ℕ))).card = n + 1 := by simp
  have hne : (univ.val.map fun i => ((0 : Fin 3), (m i : ℕ))) ≠ 0 := fun e => by
    rw [e] at hcard
    simp at hcard
  have hlp : legProduct w (univ.val.map fun i => ((0 : Fin 3), (m i : ℕ))) =
      (-1) ^ (n + 1) * ∏ i, legFactor f (m i : ℕ) := by
    rw [legProduct, Multiset.map_map, ← prod_eq_multiset_prod,
      ← Fin.prod_const (n + 1) (-1 : ℂ), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp [legWeight, hw]
  rw [hM, hprod, hsign, hlp, HodgeSide.vertexSeries, if_neg hne, hcard]
  ext q
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
  by_cases hq : ∃ g : ℕ, q = 2 * (g : ℤ) - 2 + (n + 1 : ℕ)
  · obtain ⟨g, rfl⟩ := hq
    rw [coeff_connectedCorrelator_framedLeg h hF hF1 (σ := fun _ => σ) hσ' g m,
      show (2 * (g : ℤ) - 2 + (n + 1 : ℕ)) = ((2 * g : ℕ) : ℤ) + (((n + 1 : ℕ) : ℤ) - 2) by
        push_cast; ring,
      HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe, if_neg (by omega),
      PowerSeries.coeff_mk, Int.natAbs_natCast, if_pos ⟨g, by ring⟩,
      show 2 * g / 2 = g by omega, vertexNumber_eq]
    have hz : flagNumber g w (fun i => flagParameter w ((0 : Fin 3), (m i : ℕ))) =
        (-1) ^ (n + 1) * flagNumber g ![-1, f + 1, 1 - (f + 1)]
          fun j => -1 / ((m j : ℕ) : ℂ) := by
      rw [← flagNumber_smul g _ _ (show (-1 : ℂ) ≠ 0 by norm_num), flagNumber_swap]
      congr 1
      · funext i
        fin_cases i <;> simp; ring
      · funext i
        simp [flagParameter, hw]
        ring
    have hd : ∀ i, discCoeff (f + 1) (m i : ℕ) =
        (-1) ^ ((m i : ℕ) - 1) * legFactor f (m i : ℕ) := fun i => by
      rw [discCoeff_eq_legFactor, show -(f + 1) = -1 - f by ring, legFactor_neg_one_sub]
    have hs : (∏ i, (-1 : ℂ) ^ (m i : ℕ)) * ∏ i, (-1 : ℂ) ^ ((m i : ℕ) - 1) =
        (-1) ^ (n + 1) := by
      rw [← prod_mul_distrib, ← Fin.prod_const (n + 1) (-1 : ℂ)]
      refine prod_congr rfl fun i _ => ?_
      rw [← pow_add, show (m i : ℕ) + ((m i : ℕ) - 1) = 2 * ((m i : ℕ) - 1) + 1 by
        have := (m i).pos; omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hz, prod_congr rfl fun i _ => hd i, prod_mul_distrib, pow_succ (-1 : ℂ) g,
      pow_add (-1 : ℂ) g n]
    rw [pow_succ (-1 : ℂ) n] at hs ⊢
    linear_combination
      -((-1 : ℂ) ^ g * (-1) ^ n * (∏ i, legFactor f (m i : ℕ)) *
          flagNumber g ![-1, f + 1, 1 - (f + 1)]
            fun j => -1 / ((m j : ℕ) : ℂ)) * hs
  · rw [show q = (q - (((n + 1 : ℕ) : ℤ) - 2)) + (((n + 1 : ℕ) : ℤ) - 2) by ring,
      HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
    have hc : (connectedCorrelator (framedLeg (f + 1)) m).coeff q = 0 := by
      by_contra hc
      rw [coeff_connectedCorrelator_eq_mul] at hc
      obtain ⟨m₀, m', rfl⟩ : ∃ (m₀ : ℕ+) (v : Fin n → ℕ+), m = Fin.cons m₀ v :=
        ⟨m 0, Fin.tail m, (Fin.cons_self_tail m).symm⟩
      exact hq (exists_genus_of_coeff_orderedCorrelator_framedLeg_ne_zero hF _ _
        (right_ne_zero_of_mul hc))
    rw [sub_add_cancel, hc, mul_zero]
    split_ifs with h1
    · rw [mul_zero]
    · rw [PowerSeries.coeff_mk, if_neg fun ⟨g, hg⟩ => hq ⟨g, by omega⟩, mul_zero]

end TopologicalVertex.OneLeg
