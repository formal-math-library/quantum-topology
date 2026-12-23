/-
The equality on one leg moved from the complex numbers to every field.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Canon.Lemmas.Combinatorics.GraphSum.Naturality
import Canon.Lemmas.TopologicalVertex.Continuation.AmplitudePolynomial
import Canon.Lemmas.TopologicalVertex.HodgeSide.Assembly
import Canon.Lemmas.TopologicalVertex.HopfLink
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

/-!
# One leg over every field

With all markings on the first leg the Hodge amplitude is unchanged when the weights are scaled and
is then, order by order in the coupling, a rational polynomial in the framing `f` at the weights
`(1, f, -1 - f)`, as the framed amplitude is.  So the equality on the first leg at infinitely many
complex framings gives it over every field, and with it the three-leg equality for generic weights.

## Main results

* `TopologicalVertex.HodgeSide.hodgeAmplitude_smul`: homogeneity.
* `TopologicalVertex.HodgeSide.hodgeAmplitude_eq_markingAmplitude_of_complex`: **the transfer**.
-/

noncomputable section

open Finset GraphSum GromovWitten Homfly.TorusKnot SymmetricFunction TopologicalVertex.Continuation

/-- Only the weights of multisets of values of the flags enter. -/
theorem GraphSum.setPartitionSum_congr_weight {R A H : Type*} [CommRing R] [Algebra ℚ R] [Fintype H]
    {F G : Multiset A → R} (v : H → A) (h : ∀ M, (∀ p ∈ M, ∃ x, v x = p) → F M = G M) :
    setPartitionSum F v = setPartitionSum G v := by
  simp only [setPartitionSum, labelledSum, weight]
  refine sum_congr rfl fun a _ => congrArg _ (sum_congr rfl fun f _ => prod_congr rfl fun y _ =>
    h _ fun p hp => ?_)
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
  exact ⟨x, rfl⟩

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K] [Algebra ℚ K] {w : Fin 3 → K}

/-- The factor of a leg is homogeneous of degree `-1`. -/
theorem legWeight_smul (w : Fin 3 → K) {c : K} (hc : c ≠ 0) (i : Fin 3) (n : ℕ) :
    legWeight (fun j => c * w j) i n = c⁻¹ * legWeight w i n := by
  simp only [legWeight, mul_div_mul_left _ _ hc]
  ring

/-- The contribution is homogeneous of degree the number of markings. -/
theorem vertexNumber_smul (g : ℕ) (w : Fin 3 → K) {c : K} (hc : c ≠ 0) (M : Multiset (Fin 3 × ℕ)) :
    vertexNumber g (fun j => c * w j) M = c ^ M.card * vertexNumber g w M := by
  rw [vertexNumber, vertexNumber, show (fun j : Fin M.toList.length =>
      flagParameter (fun j => c * w j) M.toList[j]) = fun j : Fin M.toList.length =>
        c * flagParameter w M.toList[j] from funext fun j => mul_div_assoc _ _ _,
    flagNumber_smul g w _ hc]
  exact congrArg (fun n => c ^ n * _) (Multiset.length_toList M)

/-- **The Hodge amplitude does not see a common factor of the weights.** -/
theorem hodgeAmplitude_smul (w : Fin 3 → K) {c : K} (hc : c ≠ 0) (L : Multiset (Fin 3 × ℕ)) :
    hodgeAmplitude (fun j => c * w j) L = hodgeAmplitude w L := by
  have hs : ∀ M : Multiset (Fin 3 × ℕ), vertexSeries (fun j => c * w j) M =
      HahnSeries.C (c ^ M.card) * vertexSeries w M := fun M => by
    rw [vertexSeries, vertexSeries]
    split_ifs
    · rw [mul_zero]
    rw [mul_left_comm, ← HahnSeries.ofPowerSeries_C, toLaurent, ← map_mul]
    congr 2
    ext j
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, vertexNumber_smul _ _ hc]
    split_ifs <;> ring
  have hv : ∀ (H : Type) [Fintype H] (v : H → Fin 3 × ℕ),
      setPartitionSum (vertexSeries fun j => c * w j) v =
        HahnSeries.C (c ^ Fintype.card H) * setPartitionSum (vertexSeries w) v := by
    intro H _ v
    classical
    have hcard : ∀ {a : ℕ} (f : H → Fin a), ∑ p, (valuesAt v f p).card = Fintype.card H :=
      fun f => by
        simp only [valuesAt, Multiset.card_map, Finset.card_val, ← card_univ]
        convert! (card_eq_sum_card_fiberwise (s := univ) (t := univ) fun h _ => mem_univ (f h)).symm
    simp only [setPartitionSum, labelledSum, weight, hs, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, hcard]
    ring
  have hp : legProduct (fun j => c * w j) L = c⁻¹ ^ L.card * legProduct w L := by
    rw [legProduct, legProduct]
    induction L using Multiset.induction_on with
    | empty => simp
    | cons p L ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.card_cons, ih, legWeight_smul w hc]
      ring
  rw [hodgeAmplitude, hodgeAmplitude, hv, hp, ← mul_assoc, ← map_mul, Fintype.card_fin]
  congr 2
  rw [Multiset.length_toList, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]

/-- The contribution at the weights `(1, X, -1 - X)` with all markings on the first leg. -/
def firstLegNumber (g : ℕ) (M : Multiset (Fin 3 × ℕ)) : Polynomial ℚ :=
  let d := fun j : Fin M.toList.length => (M.toList[j].2 : ℚ)
  let u : Fin 3 → Polynomial ℚ := ![1, Polynomial.X, -1 - Polynomial.X]
  if g = 0 ∧ M.toList.length = 1 then Polynomial.C (∏ j, (d j)⁻¹)
  else if g = 0 ∧ M.toList.length = 2 then (∏ i, u i) * Polynomial.C ((∏ j, d j) / ∑ j, d j)
  else (∏ i, u i) ^ (M.toList.length - 1) *
    ∑ k : Fin M.toList.length → Fin (3 * g + M.toList.length + 1),
      Polynomial.C (∏ j, d j ^ ((k j : ℕ) + 1)) *
        hodgeNumber g (univ.val.map fun j => (k j : ℕ)) (∏ i, dualHodgePolynomial g (u i))

/-- Its values. -/
theorem aeval_firstLegNumber (g : ℕ) {M : Multiset (Fin 3 × ℕ)} (hM : M ≠ 0)
    (hM0 : ∀ p ∈ M, p.1 = 0) (f : K) :
    Polynomial.aeval f (firstLegNumber g M) = vertexNumber g ![1, f, -1 - f] M := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hj : ∀ j : Fin M.toList.length, flagParameter ![1, f, -1 - f] M.toList[j] =
      algebraMap ℚ K ((M.toList[j].2 : ℚ))⁻¹ := fun j => by
    rw [flagParameter, hM0 M.toList[j] (Multiset.mem_toList.1 (List.getElem_mem _))]
    simp
  have hu : ∀ i : Fin 3, Polynomial.aeval f (![1, Polynomial.X, -1 - Polynomial.X] i : Polynomial ℚ) =
      ![1, f, -1 - f] i := fun i => by
    fin_cases i <;> simp
  have hlen : 0 < M.toList.length := by
    rw [Multiset.length_toList]
    exact Multiset.card_pos.2 hM
  rw [vertexNumber, flagNumber, firstLegNumber]
  split_ifs with h1 h2
  · simp only [hj, Polynomial.aeval_C, map_prod]
  · simp only [hj, map_mul, map_prod, Polynomial.aeval_C, hu, map_inv₀, map_sum, map_div₀, inv_inv,
      mul_div_assoc]
  · simp only [hj, map_mul, map_sum, map_pow, map_prod, Polynomial.aeval_C]
    rw [show ((M.toList.length : ℤ) - 1) = ((M.toList.length - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    simp only [hu]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    simp only [map_inv₀, inv_inv]
    congr 1
    refine (map_hodgeNumber ((Polynomial.aeval f : Polynomial ℚ →ₐ[ℚ] K) : Polynomial ℚ →+* K) g _ _).trans ?_
    congr 1
    simp only [map_prod, map_dualHodgePolynomial]
    exact prod_congr rfl fun i _ => congrArg _ (hu i)

/-- The connected vertex at the weights `(1, X, -1 - X)` with all markings on the first leg. -/
def firstLegSeries (M : Multiset (Fin 3 × ℕ)) : LaurentSeries (Polynomial ℚ) :=
  if M = 0 then 0 else HahnSeries.single ((M.card : ℤ) - 2) 1 *
    HahnSeries.ofPowerSeries ℤ (Polynomial ℚ) (PowerSeries.mk fun j =>
      if Even j then (-1) ^ (j / 2 + 1) * firstLegNumber (j / 2) M else 0)

/-- A map of coefficients acts on monomials by the coefficient. -/
theorem laurentMap_single {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : ℤ) (r : R) :
    laurentMap φ (HahnSeries.single a r) = HahnSeries.single a (φ r) := by
  ext n
  change φ _ = _
  rw [HahnSeries.coeff_single, HahnSeries.coeff_single, apply_ite φ, map_zero]

/-- Its values. -/
theorem laurentMap_firstLegSeries {M : Multiset (Fin 3 × ℕ)} (hM0 : ∀ p ∈ M, p.1 = 0) (f : K) :
    laurentMap ((Polynomial.aeval f : Polynomial ℚ →ₐ[ℚ] K) : Polynomial ℚ →+* K)
      (firstLegSeries M) = vertexSeries ![1, f, -1 - f] M := by
  rw [firstLegSeries, vertexSeries]
  split_ifs with hM
  · rw [map_zero]
  rw [map_mul, laurentMap_ofPowerSeries]
  rw [laurentMap_single, map_one]
  refine congrArg _ (congrArg _ (PowerSeries.ext fun j => ?_))
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs <;> simp [aeval_firstLegNumber _ hM hM0]

/-- The Hodge amplitude of markings on the first leg as a polynomial in the framing. -/
def firstLegAmplitude (L : Multiset (Fin 3 × ℕ)) : LaurentSeries (Polynomial ℚ) :=
  HahnSeries.C (L.map fun p => -legFactor (Polynomial.X : Polynomial ℚ) p.2).prod *
    setPartitionSum firstLegSeries fun j : Fin L.toList.length => L.toList[j]

/-- Its values. -/
theorem laurentMap_firstLegAmplitude {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, p.1 = 0) (f : K) :
    laurentMap ((Polynomial.aeval f : Polynomial ℚ →ₐ[ℚ] K) : Polynomial ℚ →+* K)
      (firstLegAmplitude L) = hodgeAmplitude ![1, f, -1 - f] L := by
  simp only [firstLegAmplitude, hodgeAmplitude, map_mul, map_setPartitionSum]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [HahnSeries.C_apply, HahnSeries.C_apply, laurentMap_single, legProduct, map_multiset_prod,
      Multiset.map_map]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun p hp => ?_))
    simp [legWeight, hL p hp, map_legFactor]
  · refine setPartitionSum_congr_weight _ fun M hM => laurentMap_firstLegSeries (fun p hp => ?_) f
    obtain ⟨x, rfl⟩ := hM p hp
    exact hL _ (Multiset.mem_toList.1 (List.getElem_mem _))

/-- Only the first framing enters the amplitude of markings on the first leg. -/
theorem markingAmplitude_firstLeg (g : Fin 3 → K) {L : Multiset (Fin 3 × ℕ)}
    (hL : ∀ p ∈ L, p.1 = 0) :
    markingAmplitude g L = amplitude ![g 0, 0, 0] (legParts L 0) 0 0 := by
  have h : ∀ i, i ≠ 0 → legParts L i = 0 := fun i hi => by
    rw [legParts, Multiset.filter_eq_nil.2 fun p hp h => hi (h.symm.trans (hL p hp)),
      Multiset.map_zero]
  have hone : ∀ x : K, framing x (powerProduct (0 : Multiset ℕ)) =
      (powerProduct 0 : MvPolynomial ℕ (LaurentSeries K)) := fun x => by
    have hp : (powerProduct 0 : MvPolynomial ℕ (LaurentSeries K)) = schurPower ⊥ := by
      simp [powerProduct, schurPower, schur_empty]
    rw [hp, framing_schurPower, kappa_empty]
    simp [halfPow_zero]
  rw [markingAmplitude, h 1 (by decide), h 2 (by decide), amplitude, amplitude]
  simp only [hone, Matrix.cons_val_zero]

/-- The amplitude of one leg is a rational polynomial in its framing. -/
theorem coeff_amplitude_firstLeg (x : K) (A : Multiset ℕ) (n : ℤ) :
    (amplitude ![x, 0, 0] A 0 0).coeff n = Polynomial.aeval x
      (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℚ), 0, 0] (amplitudePolynomial A 0 0 n)) := by
  rw [coeff_amplitude_eq_aeval, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp

/-- **The transfer**: the equality on the first leg at infinitely many complex framings gives the
equality on all three legs for generic weights in every field. -/
theorem hodgeAmplitude_eq_markingAmplitude_of_complex {T : Set ℂ} (hT : T.Infinite)
    (h : ∀ f ∈ T, ∀ L : Multiset (Fin 3 × ℕ), (∀ p ∈ L, p.1 = 0 ∧ 0 < p.2) →
      hodgeAmplitude (![1, f, -1 - f] : Fin 3 → ℂ) L =
        markingAmplitude (fun i => ![1, f, -1 - f] (i + 1) / ![1, f, -1 - f] i) L)
    (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0) (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r)
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ p ∈ L, 0 < p.2) :
    hodgeAmplitude w L = markingAmplitude (fun i => w (i + 1) / w i) L := by
  refine hodgeAmplitude_eq_markingAmplitude_of_firstLeg hw hs hirr (fun L hL' => ?_) hL
  have hL0 : ∀ p ∈ L, p.1 = 0 := fun p hp => (hL' p hp).1
  set f := w 1 / w 0 with hf
  have hsmul : hodgeAmplitude w L = hodgeAmplitude ![1, f, -1 - f] L := by
    rw [← hodgeAmplitude_smul w (inv_ne_zero (hw 0))]
    congr 1
    funext i
    have := hw 0
    fin_cases i <;> simp only [hf] <;> simp <;> field_simp
    linear_combination hs
  rw [hsmul, ← laurentMap_firstLegAmplitude hL0, markingAmplitude_firstLeg _ hL0]
  ext n
  set P : Polynomial ℚ := (firstLegAmplitude L).coeff n with hP
  set Q : Polynomial ℚ := MvPolynomial.aeval ![Polynomial.X, 0, 0]
    (amplitudePolynomial (legParts L 0) 0 0 n) with hQ
  rw [show w (0 + 1) / w 0 = f from rfl, coeff_amplitude_firstLeg, ← hQ]
  change Polynomial.aeval f P = _
  suffices hPQ : P = Q by rw [hPQ]
  refine Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    (Polynomial.eq_of_infinite_eval_eq _ _ (hT.mono fun x hx => ?_))
  have e := congrArg (fun F : LaurentSeries ℂ => F.coeff n) (h x hx L hL')
  rw [← laurentMap_firstLegAmplitude hL0, markingAmplitude_firstLeg _ hL0] at e
  simp only [Set.mem_ofPred_eq, Polynomial.eval_map_algebraMap]
  refine e.trans ?_
  simpa using coeff_amplitude_firstLeg (![1, x, -1 - x] (0 + 1) / (1 : ℂ)) (legParts L 0) n

end TopologicalVertex.HodgeSide
