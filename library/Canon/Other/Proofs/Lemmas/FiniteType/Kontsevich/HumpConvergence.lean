import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.Term
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Kontsevich integral of the hump converges

A pairing of the hump with a chord below the level `1` has an isolated chord. Between the levels
`1` and `5/4` a chord with no crossing chord above it does not join neighbours at a maximum, and
one with no crossing chord below it does not join the neighbours at the minimum; this leaves
weights bounded by a product of integrable functions of the separate levels.
-/

noncomputable section

open Real Set MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ}

/-- In the band, which of two points comes first does not change while the levels keep their
order. -/
lemma bandPoint_lt_congr {x y x' y' : ℝ} (hx : x ∈ Ioo 1 (5 / 4 : ℝ))
    (hy : y ∈ Ioo 1 (5 / 4 : ℝ)) (hx' : x' ∈ Ioo 1 (5 / 4 : ℝ)) (hy' : y' ∈ Ioo 1 (5 / 4 : ℝ))
    (h₁ : x < y ↔ x' < y') (h₂ : y < x ↔ y' < x') (i k : Fin 4) :
    bandPoint x i < bandPoint y k ↔ bandPoint x' i < bandPoint y' k := by
  rcases lt_trichotomy x y with h | h | h
  · rw [(bandRank_lt_iff hy hx h i k).1, (bandRank_lt_iff hy' hx' (h₁.1 h) i k).1]
  · subst h
    have : x' = y' := le_antisymm (not_lt.1 fun h => lt_irrefl x (h₂.2 h))
      (not_lt.1 fun h => lt_irrefl x (h₁.2 h))
    subst this
    rw [(bandPoint_strictMono hx).lt_iff_lt, (bandPoint_strictMono hx').lt_iff_lt]
  · rw [(bandRank_lt_iff hx hy h k i).2, (bandRank_lt_iff hx' hy' (h₂.1 h) k i).2]

/-- The band part of the domain of integration. -/
def bandSimplex (m : ℕ) : Set (Fin m → ℝ) := {t | StrictAnti t ∧ ∀ j, t j ∈ Ioo 1 (5 / 4 : ℝ)}

/-- The pairing with given places in the band. -/
def bandPairing (t : Fin m → ℝ) (c : Fin m → Fin 4 × Fin 4) :
    Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  fun j => bandChord (t j) (c j)

lemma bandPairing_mem {t : Fin m → ℝ} (ht : t ∈ bandSimplex m) {c : Fin m → Fin 4 × Fin 4}
    (hc : ∀ j, c j ∈ bandPairs) : bandPairing t c ∈ pairings humpFamily t := fun j =>
  chordsAt_band (ht.2 j) ▸ ⟨c j, hc j, rfl⟩

lemma endpoints_bandPairing (t : Fin m → ℝ) (c : Fin m → Fin 4 × Fin 4) (e : Fin m × Bool) :
    endpoints (bandPairing t c) e =
      ((0 : Fin 1), bandPoint (t e.1) (if e.2 then (c e.1).2 else (c e.1).1)) := by
  unfold endpoints bandPairing bandChord
  split <;> rfl

/-- In the band the diagram depends on the places only. -/
lemma pairingDiagram_bandPairing {t t' : Fin m → ℝ} (ht : t ∈ bandSimplex m)
    (ht' : t' ∈ bandSimplex m) {c : Fin m → Fin 4 × Fin 4} (hc : ∀ j, c j ∈ bandPairs) :
    pairingDiagram (bandPairing t c) = pairingDiagram (bandPairing t' c) := by
  have hinj := fun {s : Fin m → ℝ} (hs : s ∈ bandSimplex m) =>
    endpoints_injective humpFamily hs.1.injective (bandPairing_mem hs hc)
  refine congrArg ChordDiagram.mk (ChordWord.ext (funext fun x => ?_))
  rw [pairingWord_word, pairingWord_word, sortedEnds_eq (hinj ht) x
    (L := sortedEnds (bandPairing t' c) x)]
  · intro e
    simp [mem_sortedEnds, endpoints_bandPairing]
  · refine (pairwise_sortedEnds (hinj ht') x).imp fun {a b} h => ?_
    rw [endpoints_bandPairing, endpoints_bandPairing] at h ⊢
    exact (bandPoint_lt_congr (ht.2 _) (ht.2 _) (ht'.2 _) (ht'.2 _)
      (ht.1.lt_iff_gt.trans ht'.1.lt_iff_gt.symm) (ht.1.lt_iff_gt.trans ht'.1.lt_iff_gt.symm)
      _ _).2 h

/-- A top chord joining neighbours at a maximum is isolated. -/
lemma ofDiagram_eq_zero_of_top {t : Fin m → ℝ} (ht : t ∈ bandSimplex m)
    {c : Fin m → Fin 4 × Fin 4} (hc : ∀ j, c j ∈ bandPairs) {j : Fin m} (hj : ∀ i, j ≤ i)
    (hcj : c j = (0, 1) ∨ c j = (2, 3)) :
    ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t c)) = 0 := by
  refine ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ ?_
  have hP := bandPairing_mem ht hc
  refine hasIsolatedChord_pairingDiagram (endpoints_injective _ ht.1.injective hP) j
    rfl (parameter_lt (hP j)) fun i hi => ?_
  have hlt : t i < t j := ht.1 (lt_of_le_of_ne (hj i) (Ne.symm hi))
  have key : ∀ k, ¬((bandPoint (t j) (c j).1 < bandPoint (t i) k) ∧
      bandPoint (t i) k < bandPoint (t j) (c j).2) := fun k => by
    rw [(bandRank_lt_iff (ht.2 j) (ht.2 i) hlt k (c j).1).2,
      (bandRank_lt_iff (ht.2 j) (ht.2 i) hlt k (c j).2).1]
    rcases hcj with h | h <;> rw [h] <;> revert k <;> decide
  simp only [bandPairing, bandChord, true_and, mem_Ioo]
  exact iff_of_false (key _) (key _)

/-- A bottom chord joining the neighbours at the minimum is isolated. -/
lemma ofDiagram_eq_zero_of_bottom {t : Fin m → ℝ} (ht : t ∈ bandSimplex m)
    {c : Fin m → Fin 4 × Fin 4} (hc : ∀ j, c j ∈ bandPairs) {j : Fin m} (hj : ∀ i, i ≤ j)
    (hcj : c j = (1, 2)) :
    ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t c)) = 0 := by
  refine ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ ?_
  have hP := bandPairing_mem ht hc
  refine hasIsolatedChord_pairingDiagram (endpoints_injective _ ht.1.injective hP) j
    rfl (parameter_lt (hP j)) fun i hi => ?_
  have hlt : t j < t i := ht.1 (lt_of_le_of_ne (hj i) hi)
  have key : ∀ k, ¬((bandPoint (t j) (c j).1 < bandPoint (t i) k) ∧
      bandPoint (t i) k < bandPoint (t j) (c j).2) := fun k => by
    rw [(bandRank_lt_iff (ht.2 i) (ht.2 j) hlt (c j).1 k).1,
      (bandRank_lt_iff (ht.2 i) (ht.2 j) hlt (c j).2 k).2]
    rw [hcj]; revert k; decide
  simp only [bandPairing, bandChord, true_and, mem_Ioo]
  exact iff_of_false (key _) (key _)

/-- In the band the integrand is a sum over the places of the chords. -/
lemma integrand_band {t : Fin m → ℝ} (ht : t ∈ bandSimplex m) :
    integrand humpFamily m t = ∑ c ∈ Fintype.piFinset (fun _ : Fin m => bandPairs),
      (∏ j, bandTerm (t j) (c j).1 (c j).2) •
        ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t c)) := by
  have himg : pairings humpFamily t =
      bandPairing t '' ↑(Fintype.piFinset fun _ : Fin m => bandPairs) := by
    ext P
    simp only [pairings, mem_ofPred_eq, mem_image, Finset.mem_coe, Fintype.mem_piFinset]
    constructor
    · intro h
      choose c hc he using fun j => (chordsAt_band (ht.2 j) ▸ h j :
        P j ∈ bandChord (t j) '' bandPairs)
      exact ⟨c, hc, funext he⟩
    · rintro ⟨c, hc, rfl⟩ j
      exact bandPairing_mem ht hc j
  have hinj : InjOn (bandPairing t) ↑(Fintype.piFinset fun _ : Fin m => bandPairs) := by
    intro c _ c' _ h
    funext j
    have := congrFun h j
    simp [bandPairing, bandChord, (bandPoint_strictMono (ht.2 j)).injective.eq_iff] at this
    exact Prod.ext this.1 this.2
  rw [integrand, himg, finsum_mem_image hinj, finsum_mem_coe_finset]
  rfl

lemma sq_bandPosition {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) :
    1 / 2 ≤ bandPosition t 0 ∧ bandPosition t 0 ≤ 1 ∧ √(t - 1) ≤ bandPosition t 1 ∧
      √(5 / 4 - t) ≤ bandPosition t 0 - bandPosition t 1 := by
  obtain ⟨w0, w1⟩ := sqrt_band_mem ht
  obtain ⟨hq, hpq⟩ := bandPosition_pos ht
  have hw : √(5 / 4 - t) ^ 2 = 5 / 4 - t := sq_sqrt (by linarith [ht.2])
  simp only [bandPosition, Matrix.cons_val_zero, Matrix.cons_val_one] at hq hpq ⊢
  generalize √(5 / 4 - t) = w at *
  have hp2 := sq_sqrt (show 0 ≤ 1 - (1 / 2 - w) ^ 2 by nlinarith)
  have hq2 := sq_sqrt (show 0 ≤ 1 - (1 / 2 + w) ^ 2 by nlinarith)
  have h1 : 1 / 2 ≤ √(1 - (1 / 2 - w) ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have h2 : √(1 - (1 / 2 - w) ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith)
  refine ⟨h1, h2, sqrt_le_sqrt (by nlinarith), ?_⟩
  generalize √(1 - (1 / 2 - w) ^ 2) = p at *
  generalize √(1 - (1 / 2 + w) ^ 2) = q at *
  have h3 : (p - q) * (p + q) = 2 * w := by linear_combination hp2 - hq2
  nlinarith

/-- The size of a chord of the band: harmless except for the neighbours at a maximum near the
top, and for those at the minimum near the bottom of the band. -/
lemma norm_bandTerm_le {t : ℝ} (ht : t ∈ Ioo 1 (5 / 4 : ℝ)) {c : Fin 4 × Fin 4}
    (hc : c ∈ bandPairs) :
    ‖bandTerm t c.1 c.2‖ ≤ 4 / ((5 / 4 - t) * (t - 1)) *
      ((if c = (0, 1) ∨ c = (2, 3) then 1 else √(5 / 4 - t)) *
        (if c = (1, 2) then 1 else √(t - 1))) := by
  obtain ⟨w0, w1⟩ := sqrt_band_mem ht
  obtain ⟨hq, hpq⟩ := bandPosition_pos ht
  obtain ⟨hp1, hp2, hq1, hd⟩ := sq_bandPosition ht
  have hA : √(5 / 4 - t) ^ 2 = 5 / 4 - t := sq_sqrt (by linarith [ht.2])
  have hB : √(t - 1) ^ 2 = t - 1 := sq_sqrt (by linarith [ht.1])
  have b0 : 0 < √(t - 1) := sqrt_pos.2 (by linarith [ht.1])
  have b1 : √(t - 1) ≤ 1 / 2 := (sqrt_le_iff).2 ⟨by norm_num, by linarith [ht.2]⟩
  rw [bandTerm_eq ht, Complex.norm_real, norm_eq_abs, sin_bandPoint ht, sin_bandPoint ht]
  rw [← hA, ← hB, sqrt_sq w0.le, sqrt_sq b0.le]
  set σ : Fin 4 → ℝ := ![1, -1, 1, -1] with hσ
  set S : Fin 4 → ℝ := ![1 / 2 - √(5 / 4 - t), 1 / 2 + √(5 / 4 - t), 1 / 2 + √(5 / 4 - t),
    1 / 2 - √(5 / 4 - t)] with hS
  set x := bandPosition t with hx
  have h2 : x 2 = -x 1 ∧ x 3 = -x 0 := by simp [hx, bandPosition]
  set w := √(5 / 4 - t)
  set b := √(t - 1)
  have hS' : ∀ i, |S i| ≤ 1 ∧ |1 - 2 * S i| = 2 * w ∧ b ≤ |x i| := fun i => by
    refine ⟨?_, ?_, ?_⟩
    · fin_cases i <;> simp [hS, abs_le] <;> constructor <;> linarith
    · fin_cases i <;> norm_num [hS] <;> ring_nf <;> simp [w0.le]
    · fin_cases i <;>
        simp [h2.1, h2.2, abs_of_pos hq, abs_of_pos (hq.trans hpq)] <;> linarith
  have hD : ∀ i, |-S i / (x i * (1 - 2 * S i))| ≤ 1 / (b * (2 * w)) := fun i => by
    rw [abs_div, abs_mul, abs_neg, (hS' i).2.1]
    gcongr
    exacts [(hS' i).1, (hS' i).2.2]
  have hσ' : ∀ i, |σ i| = 1 := fun i => by fin_cases i <;> simp [hσ]
  rw [abs_mul, abs_mul, hσ', hσ', one_mul, one_mul]
  have key : ∀ i k L, 0 < L → L ≤ |x i - x k| →
      |(-S i / (x i * (1 - 2 * S i)) - -S k / (x k * (1 - 2 * S k))) / (x i - x k)| ≤
        1 / (w * b) / L :=
    fun i k L hL hL' => by
      rw [abs_div]
      refine div_le_div₀ (by positivity) ((abs_sub _ _).trans ?_) hL hL'
      calc _ ≤ 1 / (b * (2 * w)) + 1 / (b * (2 * w)) := add_le_add (hD _) (hD _)
        _ = 1 / (w * b) := by field_simp; ring
  simp only [mem_bandPairs] at hc
  obtain ⟨i, k⟩ := c
  fin_cases i <;> fin_cases k <;> simp at hc ⊢
  · refine (key _ _ w w0 ?_).trans ?_
    · simp only [abs_of_pos (sub_pos.2 hpq)]; linarith
    · field_simp; nlinarith [mul_pos w0 b0]
  · refine (key _ _ (1 / 2) (by norm_num) ?_).trans ?_
    · simp only [h2.1]
      exact le_abs.2 (Or.inl (by linarith))
    · field_simp; nlinarith [mul_pos w0 b0]
  · refine (key _ _ (1 / 2) (by norm_num) ?_).trans ?_
    · simp only [h2.2]
      exact le_abs.2 (Or.inl (by linarith))
    · field_simp; nlinarith [mul_pos w0 b0]
  · refine (key _ _ (2 * b) (by positivity) ?_).trans ?_
    · simp only [h2.1]
      exact le_abs.2 (Or.inl (by linarith))
    · field_simp; nlinarith [mul_pos w0 b0]
  · refine (key _ _ (1 / 2) (by norm_num) ?_).trans ?_
    · simp only [h2.2]
      exact le_abs.2 (Or.inl (by linarith))
    · field_simp; nlinarith [mul_pos w0 b0]
  · refine (key _ _ w w0 ?_).trans ?_
    · simp only [h2.1, h2.2]
      exact le_abs.2 (Or.inl (by linarith))
    · field_simp; nlinarith [mul_pos w0 b0]


/-- A function of one level that dominates the weights, for an exponent `e` in `(0, 1]`. -/
def bandBound (e : ℝ) : ℝ → ℝ :=
  (Ioo (1 : ℝ) (5 / 4)).indicator fun x => 4 * ((5 / 4 - x) ^ (e - 1) * (x - 1) ^ (e - 1))

lemma integrable_bandBound {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : Integrable (bandBound e) := by
  rw [bandBound, integrable_indicator_iff measurableSet_Ioo]
  have h1 : IntervalIntegrable (fun x : ℝ => (5 / 4 - x) ^ (e - 1)) volume 1 (5 / 4) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 1 / 4) (b := 0)
      (show -1 < e - 1 by linarith)).comp_sub_left (c := 5 / 4)
    norm_num at this
    exact this
  have h2 : IntervalIntegrable (fun x : ℝ => (x - 1) ^ (e - 1)) volume 1 (5 / 4) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 4)
      (show -1 < e - 1 by linarith)).comp_sub_right (c := 1)
    norm_num at this
    exact this
  have hsub : Ioo (1 : ℝ) (5 / 4) ⊆ Ioc 1 (5 / 4) := Ioo_subset_Ioc_self
  have hi := (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
    (h1.add h2)).mono_set hsub).const_mul (4 * (1 / 8 : ℝ) ^ (e - 1))
  refine hi.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have pa : 0 < 5 / 4 - x := by linarith [hx.2]
  have pb : 0 < x - 1 := by linarith [hx.1]
  rw [norm_of_nonneg (by positivity)]
  rcases le_total (1 / 8) (5 / 4 - x) with h | h
  · have := rpow_le_rpow_of_nonpos (by norm_num) h (show e - 1 ≤ 0 by linarith)
    nlinarith [rpow_pos_of_pos pa (e - 1), rpow_pos_of_pos pb (e - 1),
      rpow_pos_of_pos (show (0 : ℝ) < 1 / 8 by norm_num) (e - 1)]
  · have := rpow_le_rpow_of_nonpos (by norm_num) (show 1 / 8 ≤ x - 1 by linarith)
      (show e - 1 ≤ 0 by linarith)
    nlinarith [rpow_pos_of_pos pa (e - 1), rpow_pos_of_pos pb (e - 1),
      rpow_pos_of_pos (show (0 : ℝ) < 1 / 8 by norm_num) (e - 1)]

lemma measurableSet_bandSimplex (m : ℕ) : MeasurableSet (bandSimplex m) := by
  have h : bandSimplex m = (⋂ (i) (j) (_ : i < j), {t : Fin m → ℝ | t j < t i}) ∩
      ⋂ i, (fun t : Fin m → ℝ => t i) ⁻¹' Ioo 1 (5 / 4) := by
    ext t; simp [bandSimplex, StrictAnti]
  rw [h]
  exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).inter
      (.iInter fun i => measurable_pi_apply i measurableSet_Ioo)

lemma measurableSet_simplex_humpFamily (m : ℕ) : MeasurableSet (simplex humpFamily m) := by
  have h : simplex humpFamily m = (⋂ (i) (j) (_ : i < j), {t : Fin m → ℝ | t j < t i}) ∩
      ⋂ i, (fun t : Fin m → ℝ => t i) ⁻¹' levels humpFamily := by
    ext t; simp [simplex, StrictAnti]
  rw [h, levels_humpFamily]
  exact (MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).inter
      (.iInter fun i => measurable_pi_apply i (measurableSet_Ioo.union measurableSet_Ioo))

/-- The weight of fixed places, with its diagram, is integrable over the band. -/
lemma integrableOn_band_term {m : ℕ} (φ : ChordSpace ℂ (Skeleton.circles 1) (m + 1) →ₗ[ℂ] ℂ)
    {c : Fin (m + 1) → Fin 4 × Fin 4} (hc : ∀ j, c j ∈ bandPairs) :
    IntegrableOn (fun t => (∏ j, bandTerm (t j) (c j).1 (c j).2) *
      φ (ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t c)))) (bandSimplex (m + 1)) := by
  rcases (bandSimplex (m + 1)).eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
  · simp [h0]
  set a := φ (ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t₀ c))) with ha
  refine IntegrableOn.congr_fun (f := fun t => (∏ j, bandTerm (t j) (c j).1 (c j).2) * a)
    ?_ (fun t ht => by rw [ha, pairingDiagram_bandPairing ht₀ ht hc]) (measurableSet_bandSimplex _)
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  have htop : ¬(c 0 = (0, 1) ∨ c 0 = (2, 3)) := fun h' => h (by
    rw [ha, ofDiagram_eq_zero_of_top ht₀ hc (fun i => Fin.zero_le i) h', map_zero])
  have hbot : ¬(c (Fin.last m) = (1, 2)) := fun h' => h (by
    rw [ha, ofDiagram_eq_zero_of_bottom ht₀ hc (fun i => Fin.le_last i) h', map_zero])
  refine Integrable.mul_const ?_ a
  set e : ℝ := 1 / (2 * (m + 1)) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 :=
      by rw [he, div_le_one (by positivity)]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hdom : Integrable fun t : Fin (m + 1) → ℝ => ∏ j, bandBound e (t j) :=
    Integrable.fintype_prod (f := fun _ => bandBound e) fun _ => integrable_bandBound he0 he1
  refine hdom.integrableOn.mono' ?_ ?_
  · refine AEStronglyMeasurable.congr (f := fun t : Fin (m + 1) → ℝ => ∏ j,
      ((![1, -1, 1, -1] (c j).1 * ![1, -1, 1, -1] (c j).2 *
        ((-sin (2 * π * bandPoint (t j) (c j).1) /
            (bandPosition (t j) (c j).1 * (1 - 2 * sin (2 * π * bandPoint (t j) (c j).1))) -
          -sin (2 * π * bandPoint (t j) (c j).2) /
            (bandPosition (t j) (c j).2 * (1 - 2 * sin (2 * π * bandPoint (t j) (c j).2)))) /
          (bandPosition (t j) (c j).1 - bandPosition (t j) (c j).2)) : ℝ) : ℂ)) ?_ ?_
    · refine (Finset.measurable_prod _ fun j _ => ?_).aestronglyMeasurable
      have hb : ∀ i, Measurable (fun x => bandPoint x i) ∧ Measurable (fun x => bandPosition x i) :=
        fun i => by fin_cases i <;> simp [bandPoint, bandPosition] <;> constructor <;> fun_prop
      have hj : Measurable fun t : Fin (m + 1) → ℝ => t j := measurable_pi_apply j
      have := (hb (c j).1).1.comp hj
      have := (hb (c j).1).2.comp hj
      have := (hb (c j).2).1.comp hj
      have := (hb (c j).2).2.comp hj
      simp only [Function.comp_def] at *
      fun_prop
    · filter_upwards [ae_restrict_mem (measurableSet_bandSimplex _)] with t ht
      exact Finset.prod_congr rfl fun j _ => (bandTerm_eq (ht.2 j) _ _).symm
  filter_upwards [ae_restrict_mem (measurableSet_bandSimplex _)] with t ht
  rw [norm_prod]
  set A : Fin (m + 1) → ℝ := fun j => 5 / 4 - t j with hA
  set B : Fin (m + 1) → ℝ := fun j => t j - 1 with hB
  have hA0 : ∀ j, 0 < A j := fun j => by simp [hA]; linarith [(ht.2 j).2]
  have hB0 : ∀ j, 0 < B j := fun j => by simp [hB]; linarith [(ht.2 j).1]
  have hA1 : ∀ j, √(A j) ≤ 1 := fun j => sqrt_le_one.2 (by simp [hA]; linarith [(ht.2 j).1])
  have hB1 : ∀ j, √(B j) ≤ 1 := fun j => sqrt_le_one.2 (by simp [hB]; linarith [(ht.2 j).2])
  calc ∏ j, ‖bandTerm (t j) (c j).1 (c j).2‖
      ≤ ∏ j, 4 / (A j * B j) * ((if j = 0 then √(A j) else 1) *
          (if j = Fin.last m then √(B j) else 1)) := by
        refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
        refine (norm_bandTerm_le (ht.2 j) (hc j)).trans ?_
        show 4 / (A j * B j) * _ ≤ _
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_)
          (div_nonneg (by norm_num) (mul_nonneg (hA0 j).le (hB0 j).le))
        · rcases eq_or_ne j 0 with rfl | hj
          · rw [if_pos rfl, if_neg htop]
          · rw [if_neg hj]; split_ifs <;> first | exact hA1 j | exact le_rfl
        · rcases eq_or_ne j (Fin.last m) with rfl | hj
          · rw [if_pos rfl, if_neg hbot]
          · rw [if_neg hj]; split_ifs <;> first | exact hB1 j | exact le_rfl
        · split_ifs <;> positivity
        · split_ifs <;> positivity
    _ = (∏ j, 4 / (A j * B j)) * (√(A 0) * √(B (Fin.last m))) := by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    _ ≤ (∏ j, 4 / (A j * B j)) * ((∏ j, A j ^ e) * ∏ j, B j ^ e) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sqrt_nonneg _)
          (Finset.prod_nonneg fun j _ => rpow_nonneg (hA0 j).le _))
          (Finset.prod_nonneg fun j _ => (div_pos (by norm_num) (mul_pos (hA0 j) (hB0 j))).le)
        · refine (Eq.le ?_).trans (Finset.prod_le_prod (fun j _ => rpow_nonneg (hA0 0).le e)
            fun j _ => rpow_le_rpow (hA0 0).le
              (by simp only [hA]; linarith [ht.1.antitone (Fin.zero_le j)]) he0.le)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul
            (hA0 0).le, sqrt_eq_rpow, he]
          congr 1; push_cast; field_simp
        · refine (Eq.le ?_).trans (Finset.prod_le_prod (fun j _ => rpow_nonneg (hB0 _).le e)
            fun j _ => rpow_le_rpow (hB0 (Fin.last m)).le
              (by simp only [hB]; linarith [ht.1.antitone (Fin.le_last j)]) he0.le)
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul
            (hB0 _).le, sqrt_eq_rpow, he]
          congr 1; push_cast; field_simp
    _ = ∏ j, bandBound e (t j) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [bandBound, indicator_of_mem (ht.2 j), rpow_sub_one (hA0 j).ne',
          rpow_sub_one (hB0 j).ne']
        ring_nf

/-- Every functional of the integrand of the hump is integrable. -/
lemma integrableOn_integrand_hump (m : ℕ) (φ : ChordSpace ℂ (Skeleton.circles 1) m →ₗ[ℂ] ℂ) :
    IntegrableOn (fun t => φ (integrand humpFamily m t)) (simplex humpFamily m) := by
  have hS := measurableSet_bandSimplex m
  rw [← inter_union_sdiff (simplex humpFamily m) (bandSimplex m), integrableOn_union]
  refine ⟨?_, ?_⟩
  · cases m with
    | zero =>
      refine IntegrableOn.congr_fun (f := fun _ => φ (integrand humpFamily 0 Fin.elim0)) ?_
        (fun t _ => by rw [Subsingleton.elim t Fin.elim0])
        ((measurableSet_simplex_humpFamily 0).inter hS)
      exact integrableOn_const (by simp [volume_pi])
    | succ m =>
      refine IntegrableOn.mono_set ?_ inter_subset_right
      refine IntegrableOn.congr_fun (f := fun t => ∑ c ∈ Fintype.piFinset
          (fun _ : Fin (m + 1) => bandPairs), (∏ j, bandTerm (t j) (c j).1 (c j).2) *
          φ (ChordSpace.ofDiagram ℂ (pairingDiagram (bandPairing t c))))
        (integrable_finsetSum _ fun c hc =>
          integrableOn_band_term φ (Fintype.mem_piFinset.1 hc)) (fun t ht => ?_) hS
      simp [integrand_band ht, map_sum]
  · refine integrableOn_zero.congr_fun (fun t ht => ?_)
        ((measurableSet_simplex_humpFamily m).diff hS)
    obtain ⟨⟨hanti, hlev⟩, hband⟩ := ht
    obtain ⟨j, hj⟩ : ∃ j, t j ∉ Ioo 1 (5 / 4 : ℝ) := by
      by_contra h
      push Not at h
      exact hband ⟨hanti, h⟩
    have hj1 : t j < 1 := by
      have := hlev j
      rw [levels_humpFamily] at this
      exact (this.resolve_right hj).2
    rw [integrand, finsum_mem_eq_zero_of_forall_eq_zero fun P hP => by
      rw [ofDiagram_eq_zero_of_lt_one hanti hlev hj1 hP, smul_zero], map_zero]

/-- The Kontsevich integral of the hump exists in every degree. -/
theorem exists_hasIntegral_hump :
    ∃ H, HasIntegral (fun _ : Fin 1 => hump.curve) H := by
  choose H hH using fun m => exists_hasTerm humpFamily (integrableOn_integrand_hump m)
  exact ⟨H, hH⟩

end Canon.Kontsevich
