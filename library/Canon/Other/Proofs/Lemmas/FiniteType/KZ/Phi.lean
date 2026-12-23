import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Tangential

/-!
# The associator of the KZ equation at nilpotent arguments

For `A` and `B` in a nilpotent space the equation `G' = (A / t + B / (t - 1)) G` on `(0, 1)` has
one solution asymptotic to `t ^ A` at zero and one asymptotic to `(1 - t) ^ B` at one; their
ratio is the associator `phi A B`.
-/

noncomputable section

open Set Filter Topology NormedSpace

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {n : ℕ}

/-- The part of the KZ coefficient that is regular at zero. -/
def kzRegular (B : 𝔸) (t : ℝ) : 𝔸 := ((t : ℂ) - 1)⁻¹ • B

/-- The solution of the KZ equation on `(0, 1)` asymptotic to `t ^ A` at zero. -/
def kzBase (A B : 𝔸) : ℝ → 𝔸 :=
  Classical.epsilon fun G => IsTangentialSolution A (kzRegular B) G 1

/-- The ratio of the solutions of the KZ equation normalised at the two end points. -/
def phi (A B : 𝔸) : 𝔸 := Ring.inverse (kzBase B A (1 / 2)) * kzBase A B (1 / 2)

variable {A B : 𝔸}

omit [CompleteSpace 𝔸] in
theorem continuousOn_kzRegular (B : 𝔸) : ContinuousOn (kzRegular B) (Ico 0 1) := by
  refine ((Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ fun t ht h => ?_).smul
    continuousOn_const
  exact ht.2.ne (by simpa using sub_eq_zero.1 h)

omit [CompleteSpace 𝔸] in
theorem kzRegular_mem (hB : B ∈ I) (t : ℝ) : kzRegular B t ∈ I := I.smul_mem _ hB

omit [CompleteSpace 𝔸] in
theorem continuousOn_poleCoeff_kzRegular (A B : 𝔸) :
    ContinuousOn (poleCoeff A (kzRegular B)) (Ioo 0 1) :=
  ((Complex.continuous_ofReal.continuousOn.inv₀ fun u hu => by simpa using hu.1.ne').smul
    continuousOn_const).add ((continuousOn_kzRegular B).mono Ioo_subset_Ico_self)

theorem isTangentialSolution_kzBase (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    IsTangentialSolution A (kzRegular B) (kzBase A B) 1 :=
  Classical.epsilon_spec (exists_isTangentialSolution h one_pos hA (continuousOn_kzRegular B)
    fun t _ => kzRegular_mem hB t)

theorem isUnit_kzBase (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : IsUnit (kzBase A B t) :=
  (isTangentialSolution_kzBase h hA hB).isUnit h hA (continuousOn_kzRegular B)
    (fun t _ => kzRegular_mem hB t) ht

/-- Reflected in `1 / 2`, the base solution of the exchanged arguments solves the same equation. -/
theorem isSolutionOn_kzBase_reflect (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    IsSolutionOn (poleCoeff A (kzRegular B)) (fun t => kzBase B A (1 - t)) (Ioo 0 1) := by
  have hmaps : MapsTo (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) :=
    fun t ht => ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  intro t ht
  refine ((isTangentialSolution_kzBase h hB hA).1.comp hmaps
    (fun u _ => (hasDerivAt_id' u).const_sub 1) t ht).congr_deriv ?_
  congr 1
  simp only [poleCoeff, kzRegular, neg_one_smul, neg_add, ← neg_smul, ← inv_neg]
  push_cast
  ring_nf
  abel

theorem kzBase_eq_reflect_mul_phi (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : kzBase A B t = kzBase B A (1 - t) * phi A B := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine (isTangentialSolution_kzBase h hA hB).1.eqOn h.pow_eq_bot
    ((isSolutionOn_kzBase_reflect h hA hB).mul_const (phi A B))
    (fun u _ => poleCoeff_mem hA (kzRegular_mem hB u)) isOpen_Ioo isPreconnected_Ioo
    (l := pure (1 / 2 : ℝ)) (mem_pure.2 hm) (tendsto_pure_nhds _ _) ?_ ht
  have : kzBase B A (1 - 1 / 2) * phi A B = kzBase A B (1 / 2) := by
    rw [phi, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_kzBase h hB hA hm), one_mul]
  convert tendsto_pure_nhds (fun u => kzBase B A (1 - u) * phi A B) (1 / 2 : ℝ) using 2
  exact this.symm

/-- Exchanging the arguments inverts the associator. -/
theorem phi_swap_mul_phi (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    phi B A * phi A B = 1 := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [phi, phi, mul_assoc (Ring.inverse (kzBase A B _)), ← mul_assoc (kzBase B A _),
    Ring.mul_inverse_cancel _ (isUnit_kzBase h hB hA hm), one_mul,
    Ring.inverse_mul_cancel _ (isUnit_kzBase h hA hB hm)]

/-- The associator is the limit at one of the base solution divided by `(1 - t) ^ B`. -/
theorem tendsto_phi (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) :
    Tendsto (fun t => logExp (-B) (1 - t) * kzBase A B t) (𝓝[<] 1) (𝓝 (phi A B)) := by
  have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
        sub_pos.2 (mem_Iio.1 ht)⟩
    exact ((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds
  have := ((isTangentialSolution_kzBase h hB hA).2.comp hsub).mul_const (phi A B)
  rw [one_mul] at this
  refine this.congr' (eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun t ht => ?_)
  simp [kzBase_eq_reflect_mul_phi h hA hB ht, mul_assoc]

/-! ### Transport -/

section Map

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]
  {J : Submodule ℂ 𝔹} {m : ℕ} {e : 𝔸 →L[ℂ] 𝔹} {A' B' : 𝔹}

theorem map_exp_smul_mul {C : 𝔸} {C' : 𝔹} (he : ∀ y, e (C * y) = C' * e y) (c : ℂ) (y : 𝔸) :
    e (exp (c • C) * y) = exp (c • C') * e y := by
  have hk : ∀ (k : ℕ) y, e (C ^ k * y) = C' ^ k * e y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro y; rw [pow_succ, mul_assoc, ih, he, ← mul_assoc, ← pow_succ]
  rw [exp_eq_tsum ℂ, exp_eq_tsum ℂ]
  simp only [← Summable.tsum_mul_right _ (expSeries_summable' (c • C)),
    ← Summable.tsum_mul_right _ (expSeries_summable' (c • C'))]
  rw [e.map_tsum ((expSeries_summable' (c • C)).mul_right y)]
  exact tsum_congr fun k => by simp [smul_pow, hk]

theorem map_logExp_mul {C : 𝔸} {C' : 𝔹} (he : ∀ y, e (C * y) = C' * e y) (t : ℝ) (y : 𝔸) :
    e (logExp C t * y) = logExp C' t * e y :=
  map_exp_smul_mul he _ y

/-- A continuous linear map intertwining left multiplication by the arguments carries the base
solution to the base solution. -/
theorem map_kzBase (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I)
    (h' : IsNilpotentSpace J m) (hA' : A' ∈ J) (hB' : B' ∈ J) (he1 : e 1 = 1)
    (heA : ∀ y, e (A * y) = A' * e y) (heB : ∀ y, e (B * y) = B' * e y) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : e (kzBase A B t) = kzBase A' B' t := by
  have hG := isTangentialSolution_kzBase h hA hB
  refine IsTangentialSolution.eqOn (G := fun u => e (kzBase A B u)) h' hA'
    (fun u _ => kzRegular_mem hB' u) ⟨?_, ?_⟩ (isTangentialSolution_kzBase h' hA' hB') ht
  · exact hG.1.map e fun u _ => by simp [poleCoeff, kzRegular, add_mul, heA, heB]
  · have := (e.continuous.tendsto _).comp hG.2
    rw [he1] at this
    exact this.congr fun u =>
      map_logExp_mul (e := e) (C := -A) (C' := -A') (fun y => by simp [heA]) u _

theorem map_phi (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I)
    (h' : IsNilpotentSpace J m) (hA' : A' ∈ J) (hB' : B' ∈ J) (he1 : e 1 = 1)
    (heA : ∀ y, e (A * y) = A' * e y) (heB : ∀ y, e (B * y) = B' * e y) :
    e (phi A B) = phi A' B' := by
  refine tendsto_nhds_unique ?_ (tendsto_phi h' hA' hB')
  refine ((e.continuous.tendsto _).comp (tendsto_phi h hA hB)).congr'
    (eventually_of_mem (Ioo_mem_nhdsLT one_pos) fun t ht => ?_)
  simp [map_logExp_mul (e := e) (C := -B) (C' := -B') (fun y => by simp [heB]),
    map_kzBase h hA hB h' hA' hB' he1 heA heB ht]

end Map

/-! ### Central shifts -/

theorem commute_kzBase (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {x : 𝔸}
    (hxA : Commute x A) (hxB : Commute x B) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Commute x (kzBase A B t) := by
  have hG := isTangentialSolution_kzBase h hA hB
  have hlog : ∀ u, Commute x (logExp (-A) u) := fun u => (hxA.neg_right.smul_right _).exp_right
  have h1 : IsSolutionOn (poleCoeff A (kzRegular B)) (fun u => x * kzBase A B u) (Ioo 0 1) :=
    fun u hu => by
      refine ((hG.1 u hu).const_mul x).congr_deriv ?_
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      exact ((hxA.smul_right _).add_right (hxB.smul_right _)).eq
  have := h1.logGauge.eqOn h.pow_eq_bot (hG.1.mul_const x).logGauge
    (fun u hu => logConj_mem h hA (kzRegular_mem hB u)) isOpen_Ioo isPreconnected_Ioo
    (l := 𝓝[>] 0) (Ioo_mem_nhdsGT one_pos) (c := x) ?_ ?_ ht
  · simpa [Commute, SemiconjBy, ← mul_assoc, logExp_mul_neg] using
      congrArg (logExp A t * ·) this
  · simpa [← mul_assoc, (hlog _).eq] using hG.2.const_mul x
  · simpa [mul_assoc] using hG.2.mul_const x

theorem kzBase_add_central (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {S T : 𝔸}
    (hS : S ∈ I) (hT : T ∈ I) (hSA : Commute S A) (hSB : Commute S B) (hTA : Commute T A)
    (hTB : Commute T B) (hST : Commute S T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kzBase (A + S) (B + T) t = logExp S t * logExp T (1 - t) * kzBase A B t := by
  have hG := isTangentialSolution_kzBase h hA hB
  refine IsTangentialSolution.eqOn (Y := fun u => logExp S u * logExp T (1 - u) * kzBase A B u) h
    (I.add_mem hA hS) (fun u _ => kzRegular_mem (I.add_mem hB hT) u)
    (isTangentialSolution_kzBase h (I.add_mem hA hS) (I.add_mem hB hT)) ⟨fun u hu => ?_, ?_⟩ ht
  · have d1 := hasDerivAt_exp_smul S (Real.hasDerivAt_log hu.1.ne').ofReal_comp
    have d2 := hasDerivAt_exp_smul T
      (((Real.hasDerivAt_log (sub_pos.2 hu.2).ne').comp u
        ((hasDerivAt_id' u).const_sub 1)).ofReal_comp)
    have hT' : Commute T (logExp S u) := (hST.symm.smul_right _).exp_right
    have hc : Commute (logExp S u * logExp T (1 - u)) (poleCoeff A (kzRegular B) u) := by
      refine Commute.mul_left ?_ ?_
      · exact (((hSA.smul_right _).add_right (hSB.smul_right _)).symm.smul_right _).exp_right.symm
      · exact (((hTA.smul_right _).add_right (hTB.smul_right _)).symm.smul_right _).exp_right.symm
    have hW : HasDerivAt (fun v => logExp S v * logExp T (1 - v))
        (((u : ℂ)⁻¹ • S + ((u : ℂ) - 1)⁻¹ • T) * (logExp S u * logExp T (1 - u))) u := by
      refine (d1.mul d2).congr_deriv ?_
      show _ • S * logExp S u * logExp T (1 - u) + logExp S u * (_ • T * logExp T (1 - u)) = _
      rw [← mul_assoc (logExp S u), ← (hT'.smul_left _).eq, add_mul, mul_assoc, mul_assoc]
      congr 3 <;> push_cast <;> [rfl; rw [mul_neg_one, ← inv_neg, neg_sub]]
    refine (hW.mul (hG.1 u hu)).congr_deriv ?_
    show _ + logExp S u * logExp T (1 - u) * (poleCoeff A (kzRegular B) u * kzBase A B u) = _
    rw [← mul_assoc (_ * _) (poleCoeff _ _ u), hc.eq]
    simp only [poleCoeff, kzRegular, add_mul, smul_add, mul_assoc]
    abel
  · have hT1 : Tendsto (fun u => logExp T (1 - u)) (𝓝[>] 0) (𝓝 1) := by
      have := (continuousAt_logExp T (sub_zero (1 : ℝ) ▸ one_ne_zero)).tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) tendsto_id))
      simpa [Function.comp_def, logExp_one] using this
    have := hT1.mul hG.2
    rw [one_mul] at this
    refine this.congr' (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun u hu => ?_)
    have hneg : logExp (-(A + S)) u = logExp (-A) u * logExp (-S) u := by
      let := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
      rw [logExp, neg_add, smul_add]
      exact exp_add_of_commute ((hSA.symm.neg_left.neg_right.smul_left _).smul_right _)
    have hc : Commute (logExp T (1 - u)) (logExp (-A) u) :=
      ((hTA.neg_right.smul_left _).smul_right _).exp
    simp only [hneg, ← mul_assoc]
    rw [mul_assoc (logExp (-A) u), logExp_neg_mul, mul_one, hc.eq]

/-- The associator is unchanged when commuting central elements are added to its arguments. -/
theorem phi_add_central (h : IsNilpotentSpace I n) (hA : A ∈ I) (hB : B ∈ I) {S T : 𝔸}
    (hS : S ∈ I) (hT : T ∈ I) (hSA : Commute S A) (hSB : Commute S B) (hTA : Commute T A)
    (hTB : Commute T B) (hST : Commute S T) : phi (A + S) (B + T) = phi A B := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hu := isUnit_kzBase h hB hA hm
  have hc : Commute (logExp S (1 / 2)) (logExp T (1 / 2)) :=
    ((hST.smul_left _).smul_right _).exp
  have e1 := kzBase_add_central h hA hB hS hT hSA hSB hTA hTB hST hm
  have e2 := kzBase_add_central h hB hA hT hS hTB hTA hSB hSA hST.symm hm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e1 e2
  rw [← hc.eq] at e2
  have hv : IsUnit (logExp S (1 / 2) * logExp T (1 / 2)) :=
    (isUnit_exp_smul S _).mul (isUnit_exp_smul T _)
  refine (isUnit_kzBase h (I.add_mem hB hT) (I.add_mem hA hS) hm).mul_left_cancel ?_
  rw [phi, phi, ← mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_kzBase h (I.add_mem hB hT) (I.add_mem hA hS) hm), one_mul,
    e1, e2, mul_assoc _ (kzBase B A _), ← mul_assoc (kzBase B A _), Ring.mul_inverse_cancel _ hu,
    one_mul]

end Canon.NilpotentODE
