/-
One more part on a leg of the framed vertex.
-/
import Canon.Lemmas.TopologicalVertex.Continuation.Amplitude
import Canon.Lemmas.TopologicalVertex.Continuation.SeriesPair

/-!
# One more part

Under the framing a power sum `p_m` becomes a vertex operator at `b = β m`.  The scalar product
between two shifts moves its exponential to the other argument, at the price of the field of the
point, and leaves the shifts by `b` of the two remaining products, whose coefficients are
polynomials in `b`.  Putting the part on the second leg at `b = β' l` gives the same products
against the field of the transposed point, so the two amplitudes are continued along `β`.

## Main results

* `TopologicalVertex.Continuation.shiftedPairing_vertexOp`: the vertex operator in a pairing.
* `TopologicalVertex.Continuation.isSeriesContinued_amplitude`: **the continuation**.
* `TopologicalVertex.Continuation.isContinued_markingAmplitude`: the same for markings, in the
  form of `eq_of_isContinued`.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex.Continuation

section Map

variable {L L' : Type*} [CommRing L] [CommRing L'] (φ : L →+* L')

/-- The product commutes with maps of coefficients. -/
theorem map_hallPairing (G H : MvPolynomial ℕ L) :
    φ (hallPairing G H) = hallPairing (MvPolynomial.map φ G) (MvPolynomial.map φ H) := by
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial μ c =>
    rw [map_monomial, hallPairing_monomial, hallPairing_monomial, coeff_map, map_mul, map_mul,
      map_natCast]

/-- The product between two shifts commutes with maps of coefficients. -/
theorem map_shiftedPairing (x y : ℕ → L) (G H : MvPolynomial ℕ L) :
    φ (shiftedPairing x y G H) = shiftedPairing (fun k => φ (x k)) (fun k => φ (y k))
      (MvPolynomial.map φ G) (MvPolynomial.map φ H) := by
  have h : ∀ (x : ℕ → L) (G : MvPolynomial ℕ L),
      MvPolynomial.map φ (translate x G) = translate (fun k => φ (x k)) (MvPolynomial.map φ G) :=
    fun x G => by
      induction G using MvPolynomial.induction_on with
      | C a => simp [translate]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp => simp only [map_mul, map_X, hp]; simp [translate]
  simp only [shiftedPairing, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, map_hallPairing, h]

end Map

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The coefficients of a shift by `b` are values of polynomials in `b`. -/
theorem coeff_shift_eq_mapCoeff (b : K) (G : MvPolynomial ℕ (LaurentSeries K)) (j : ℕ) :
    (shift b G).coeff j = mapCoeff (Polynomial.evalRingHom b)
      ((shift (Polynomial.X : Polynomial K) (mapCoeff Polynomial.C G)).coeff j) := by
  rw [← Polynomial.coeff_map, map_shift, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  congr 3
  simp only [mapCoeff, MvPolynomial.map_map]
  rw [show (laurentMap (Polynomial.evalRingHom b)).comp (laurentMap Polynomial.C) = RingHom.id _
    from RingHom.ext (laurentMap_eval_C b), MvPolynomial.map_id]

/-- A bound of the degree of a shift that does not depend on the argument. -/
def shiftDegree (G : MvPolynomial ℕ (LaurentSeries K)) : ℕ :=
  (shift (Polynomial.X : Polynomial K) (mapCoeff Polynomial.C G)).natDegree + 1

/-- The coefficients from this bound on vanish. -/
theorem coeff_shift_of_le (b : K) (G : MvPolynomial ℕ (LaurentSeries K)) {j : ℕ}
    (h : shiftDegree G ≤ j) : (shift b G).coeff j = 0 := by
  rw [coeff_shift_eq_mapCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero]

/-- **A vertex operator in the first argument of a product between shifts.** -/
theorem shiftedPairing_vertexOp (ν : YoungDiagram) (y : ℕ → LaurentSeries K) (b : K) (m : ℕ)
    (G H : MvPolynomial ℕ (LaurentSeries K)) :
    shiftedPairing (pointValues ν) y (vertexOp b (m : ℤ) G) H =
      ∑ j ∈ range (shiftDegree G), ∑ i ∈ range (shiftDegree H),
        fieldTerm ν b ((m : ℤ) + j - i) *
          shiftedPairing (pointValues ν) y ((shift b G).coeff j) ((shift b H).coeff i) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hdeg : (shift b G).natDegree < shiftDegree G := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_)
    exact coeff_shift_of_le b G hN
  rw [show vertexOp b (m : ℤ) G = (shift b G).sum fun j c => vertexCoeffInt b (m + j) * c from rfl,
    Polynomial.sum_over_range' _ (fun _ => mul_zero _) _ hdeg, map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [show vertexCoeffInt b ((m : ℤ) + j) = expCoeff (fun k => varsigma ((k : K) * b)) (m + j) by
    rw [vertexCoeffInt, if_pos (by omega), show ((m : ℤ) + j).toNat = m + j by omega]
    rfl, shiftedPairing_expCoeff_mul,
    show shiftBy (fun k => varsigma ((k : K) * b)) = shift b from rfl]
  have hfield : ∀ i, completeOfPowerSum (fun k => varsigma ((k : K) * b) * pointValues ν k) i =
      fieldTerm ν b i := fun i => by
    rw [fieldTerm, if_pos (by omega), Int.toNat_natCast, ringHom_completeOfPowerSum]
    exact completeOfPowerSum_congr (fun k hk => varsigma_mul_pointSum ν
      (Nat.cast_ne_zero.2 hk.ne') b) _
  simp only [hfield]
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.fst_swap, Prod.snd_swap]
  refine (sum_congr rfl fun i hi => ?_).trans ((sum_subset
    (range_mono (le_max_left (m + j + 1) (shiftDegree H))) fun i _ hi => ?_).trans
    (sum_subset (range_mono (le_max_right (m + j + 1) (shiftDegree H))) fun i _ hi => ?_).symm)
  · rw [mem_range] at hi
    rw [show ((m + j - i : ℕ) : ℤ) = (m : ℤ) + j - i by omega]
  · rw [mem_range] at hi
    rw [fieldTerm, if_neg (by omega), zero_mul]
  · rw [coeff_shift_of_le b H (by simpa using hi), map_zero, mul_zero]

/-- The series `b / ς(b)` with the argument as a variable. -/
def invVarsigmaLift : LaurentSeries (Polynomial K) :=
  HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ (Polynomial K)
    (PowerSeries.rescale Polynomial.X
      (PowerSeries.map Polynomial.C (PowerSeries.invOfUnit (sinhSeries 1) 1)))

/-- The values of this series. -/
theorem C_mul_inv_varsigma {b : K} (hb : b ≠ 0) :
    HahnSeries.C b * (varsigma b)⁻¹ = laurentMap (Polynomial.evalRingHom b) invVarsigmaLift := by
  set J : PowerSeries K := PowerSeries.invOfUnit (sinhSeries 1) 1
  have hlift : laurentMap (Polynomial.evalRingHom b) invVarsigmaLift =
      HahnSeries.single (-1 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale b J) := by
    rw [invVarsigmaLift, map_mul, laurentMap_ofPowerSeries]
    congr 1
    · ext n
      change Polynomial.evalRingHom b _ = _
      simp only [HahnSeries.coeff_single, apply_ite (Polynomial.evalRingHom b), map_one, map_zero]
      congr
    · congr 1
      ext n
      simp [PowerSeries.coeff_rescale, J]
      ring
  have hv : varsigma b = HahnSeries.single (1 : ℤ) b *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.rescale b (sinhSeries 1)) := by
    conv_lhs => rw [← mul_one b, ← ofPowerSeries_varsigmaSeries, ← rescale_varsigmaSeries,
      ← X_mul_sinhSeries, map_mul, PowerSeries.rescale_X, map_mul, map_mul,
      HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hlift, mul_inv_eq_iff_eq_mul₀ (varsigma_ne_zero hb), hv, mul_mul_mul_comm,
    HahnSeries.single_mul_single, neg_add_cancel, one_mul, ← map_mul, ← map_mul,
    mul_comm J, PowerSeries.mul_invOfUnit _ _ (by simp), map_one, map_one, mul_one]
  rfl

/-- One more part under the framing. -/
theorem framing_powerProduct_cons {f : K} (hf : f ≠ 0) {m : ℕ} (hm : 0 < m) (A : Multiset ℕ) :
    framing f (powerProduct (m ::ₘ A)) =
      (varsigma (f * (m : K)))⁻¹ • vertexOp (f * (m : K)) (m : ℤ) (framing f (powerProduct A)) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  rw [powerProduct_cons, ← varsigma_mul_framing_X_mul f hm, ← MvPolynomial.smul_eq_C_mul, smul_smul,
    inv_mul_cancel₀ (varsigma_ne_zero (mul_ne_zero hf (Nat.cast_ne_zero.2 hm.ne'))), one_smul]

omit [Algebra ℚ K] in
/-- The framing of the next puncture does not vanish. -/
theorem nextFraming_ne_zero {β : K} (hβ₀ : β ≠ 0) (hβ : 1 + β ≠ 0) : nextFraming β ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 hβ₀) hβ

variable {β : K}

/-- **The products of framed power sums between two shifts are continued** in a part on the
first side and one on the second. -/
theorem isSeriesContinued_shiftedPairing (hβ₀ : β ≠ 0) (hβ : 1 + β ≠ 0) (ν : YoungDiagram)
    (A B : Multiset ℕ) :
    IsSeriesContinued β
      (fun m => HahnSeries.C (β * (m : K)) * shiftedPairing (pointValues ν) (pointValues ν.transpose)
        (framing β (powerProduct (m ::ₘ A))) (framing (nextFraming β) (powerProduct B)))
      fun l => HahnSeries.C (nextFraming β * (l : K)) *
        shiftedPairing (pointValues ν) (pointValues ν.transpose)
          (framing β (powerProduct A)) (framing (nextFraming β) (powerProduct (l ::ₘ B))) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  set x := pointValues (K := K) ν
  set y := pointValues (K := K) ν.transpose
  set G := framing β (powerProduct A)
  set H := framing (nextFraming β) (powerProduct B)
  set P : ℕ → ℕ → LaurentSeries (Polynomial K) := fun j i =>
    shiftedPairing (fun k => laurentMap Polynomial.C (x k))
      (fun k => laurentMap Polynomial.C (y k))
      ((shift (Polynomial.X : Polynomial K) (mapCoeff Polynomial.C G)).coeff j)
      ((shift (Polynomial.X : Polynomial K) (mapCoeff Polynomial.C H)).coeff i) with hP
  have hT : ∀ (b : K) j i, shiftedPairing x y ((shift b G).coeff j) ((shift b H).coeff i) =
      laurentMap (Polynomial.evalRingHom b) (P j i) := fun b j i => by
    rw [hP, map_shiftedPairing, coeff_shift_eq_mapCoeff, coeff_shift_eq_mapCoeff]
    simp only [laurentMap_eval_C]
    rfl
  refine (IsSeriesContinued.sum (range (shiftDegree G)) fun j _ =>
    IsSeriesContinued.sum (range (shiftDegree H)) fun i _ =>
      (isSeriesContinued_fieldTerm hβ ν ((j : ℤ) - i)).mul_laurentMap hβ
        (invVarsigmaLift * P j i)).congr (fun m hm => ?_) fun l hl => ?_
  · rw [framing_powerProduct_cons hβ₀ hm, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
      C_mul_inv_varsigma (mul_ne_zero hβ₀ (Nat.cast_ne_zero.2 hm.ne')), shiftedPairing_vertexOp,
      mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hT, map_mul, add_sub_assoc]
    ring
  · rw [shiftedPairing_comm, framing_powerProduct_cons (nextFraming_ne_zero hβ₀ hβ) hl, map_smul,
      LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
      C_mul_inv_varsigma (mul_ne_zero (nextFraming_ne_zero hβ₀ hβ) (Nat.cast_ne_zero.2 hl.ne')),
      shiftedPairing_vertexOp, mul_sum, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [shiftedPairing_comm y x, hT, map_mul,
      show (l : ℤ) - ((j : ℤ) - i) = (l : ℤ) + i - j by ring]
    ring

omit [Algebra ℚ K] in
/-- The sign of one more part. -/
theorem legSign_cons (m : ℕ) (A : Multiset ℕ) :
    legSign (K := K) (m ::ₘ A) = (-1) ^ (m - 1) * legSign A := by
  rw [legSign, legSign, Multiset.map_cons, Multiset.prod_cons]

/-- **The amplitude is continued** from the first leg to the second. -/
theorem isSeriesContinued_amplitude (f : Fin 3 → K) (hf₀ : f 0 ≠ 0) (hf₀' : f 0 ≠ -1)
    (hf : f 1 = nextFraming (-(1 + f 0))) (A B C : Multiset ℕ) :
    IsSeriesContinued (-(1 + f 0))
      (fun m => HahnSeries.C ((-1) ^ (m - 1) * (-(1 + f 0) * (m : K))) * amplitude f (m ::ₘ A) B C)
      fun l => HahnSeries.C (nextFraming (-(1 + f 0)) * (l : K)) * amplitude f A (l ::ₘ B) C := by
  set β := -(1 + f 0) with hb
  have hβ₀ : β ≠ 0 := neg_ne_zero.2 fun h => hf₀' (eq_neg_of_add_eq_zero_right h)
  have hβ : 1 + β ≠ 0 := by simpa [hb] using hf₀
  refine (IsSeriesContinued.sum (schurPowerBasis.repr (framing (f 2) (powerProduct C))).support
    fun ν _ => (isSeriesContinued_shiftedPairing hβ₀ hβ ν A B).const_mul hβ
      (schurPowerBasis.repr (framing (f 2) (powerProduct C)) ν *
        (halfPow (ν.kappa : K) * specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose)) *
        HahnSeries.C (legSign A))).congr (fun m _ => ?_) fun l _ => ?_
  · rw [amplitude_eq_sum_shiftedPairing, Finsupp.sum, mul_sum, hf]
    refine sum_congr rfl fun ν _ => ?_
    have h1 : ((-1 : K) ^ (m - 1)) * (-1) ^ (m - 1) = 1 := by rw [← mul_pow]; simp
    have h2 := congrArg (HahnSeries.C : K →+* LaurentSeries K) h1
    rw [map_mul, map_one] at h2
    simp only [legSign_cons, map_mul, ← hb]
    linear_combination (schurPowerBasis.repr (framing (f 2) (powerProduct C)) ν *
      (halfPow (ν.kappa : K) * specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose)) *
      (HahnSeries.C β * HahnSeries.C (m : K)) * HahnSeries.C (legSign A) *
      shiftedPairing (pointValues ν) (pointValues ν.transpose)
        (framing β (powerProduct (m ::ₘ A))) (framing (nextFraming β) (powerProduct B))) * h2
  · rw [amplitude_eq_sum_shiftedPairing, Finsupp.sum, mul_sum, hf]
    exact sum_congr rfl fun ν _ => by ring

/-- The parts of a multiset of markings on one leg. -/
def legParts (L : Multiset (Fin 3 × ℕ)) (i : Fin 3) : Multiset ℕ :=
  (L.filter fun p => p.1 = i).map Prod.snd

/-- The amplitude of a multiset of markings. -/
def markingAmplitude (f : Fin 3 → K) (L : Multiset (Fin 3 × ℕ)) : LaurentSeries K :=
  amplitude f (legParts L 0) (legParts L 1) (legParts L 2)

/-- One more marking. -/
theorem legParts_cons (p : Fin 3 × ℕ) (L : Multiset (Fin 3 × ℕ)) (i : Fin 3) :
    legParts (p ::ₘ L) i = if p.1 = i then p.2 ::ₘ legParts L i else legParts L i := by
  rw [legParts, legParts, Multiset.filter_cons]
  split_ifs <;> simp

/-- **The amplitudes of markings are continued** along the first two legs and along the last two,
order by order in the coupling. -/
theorem isContinued_markingAmplitude (f : Fin 3 → K) (hf₀ : ∀ i : Fin 2, f i.castSucc ≠ 0)
    (hf₀' : ∀ i : Fin 2, f i.castSucc ≠ -1)
    (hf : ∀ i : Fin 2, f i.succ = nextFraming (-(1 + f i.castSucc))) (n : ℤ) (i : Fin 2)
    (L : Multiset (Fin 3 × ℕ)) :
    IsContinued (-(1 + f i.castSucc))
      (fun m => (-1) ^ (m - 1) * (-(1 + f i.castSucc) * (m : K)) *
        (markingAmplitude f ((i.castSucc, m) ::ₘ L)).coeff n)
      fun l => nextFraming (-(1 + f i.castSucc)) * (l : K) *
        (markingAmplitude f ((i.succ, l) ::ₘ L)).coeff n := by
  have key : ∀ (g : Fin 3 → K) A B C, g 0 ≠ 0 → g 0 ≠ -1 → g 1 = nextFraming (-(1 + g 0)) →
      IsContinued (-(1 + g 0))
        (fun m => (-1) ^ (m - 1) * (-(1 + g 0) * (m : K)) * (amplitude g (m ::ₘ A) B C).coeff n)
        fun l => nextFraming (-(1 + g 0)) * (l : K) * (amplitude g A (l ::ₘ B) C).coeff n :=
    fun g A B C h h' h'' => by
      obtain ⟨n₀, -, h1⟩ := isSeriesContinued_amplitude g h h' h'' A B C
      refine (h1 n).congr (fun m _ => ?_) fun m _ => ?_ <;>
        simp only <;> rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  fin_cases i
  · simpa [markingAmplitude, legParts_cons] using
      key f (legParts L 0) (legParts L 1) (legParts L 2) (hf₀ 0) (hf₀' 0) (hf 0)
  · simpa [markingAmplitude, legParts_cons, amplitude_rotate f] using
      key ![f 1, f 2, f 0] (legParts L 1) (legParts L 2) (legParts L 0) (hf₀ 1) (hf₀' 1) (hf 1)

end TopologicalVertex.Continuation
