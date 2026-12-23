/-
Systems of signs that do not change when the ends of the normal forms move a little.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingEnds
import Canon.Lemmas.FurtherProofs.SkeinCount.SingleBorder

/-!
# Steady systems of signs

The multiples of `π` cut the ends of the normal forms into chambers.  A diagonal operator whose two
ends lie in one chamber is invertible, so the factors by which moved ends change a system of signs
multiply along each chamber.  A system times the factors between its ends and the middles of their
chambers has all these factors equal to one.

## Main results

* `RefinedNotions.isModelFraming_noBorder_diagTerm`: diagonal operators without crossings.
* `RefinedNotions.endSign_mul_endSign`: the factors multiply.
* `RefinedNotions.isSignSystem_twist`, `RefinedNotions.isNormalised_twist`,
  `RefinedNotions.isTriangleSignSystem_twist`: systems times a sign for each end.
* `RefinedNotions.exists_steady_systems`: **steady systems of signs exist**.
* `RefinedNotions.IsSteady.endSign_eq_one`: they do not see movements in a chamber.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {a b c : Fin d → ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-! ### Diagonal operators without crossings -/

section Diagonal

variable {κ κ' : Fin d → ℝ → ℝ} {T : ℝ}

/-- A diagonal term that is constant near the ends is a potential. -/
theorem isPotential_diagTerm (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T) : IsPotential a b (CR.diagTerm κ) := by
  have h (q : ℝ × ℝ) {l : Fin d → ℝ} (hl : ∀ k, κ k q.2 = l k) : CR.diagTerm κ q = diagI l :=
    ContinuousLinearMap.ext fun v => funext fun k => by simp [diagI, hl]
  refine isPotential_of_endLimits (ContDiff.contDiffOn ?_) ?_ ?_
  · refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun k => ?_
    simp only [CR.diagTerm_apply]
    exact ((Complex.ofRealCLM.contDiff.comp ((hκ k).comp contDiff_snd)).mul contDiff_const).mul
      contDiff_const
  · exact (EndLimit.const (diagI a) (-1)).congr (T₀ := T) fun q _ hq =>
      h q fun k => (hend k).left _ (by simp at hq; linarith)
  · exact (EndLimit.const (diagI b) 1).congr (T₀ := T) fun q _ hq =>
      h q fun k => (hend k).right _ (by simpa using hq)

/-- **Diagonal operators without crossings.**  If the ends lie between the same multiples of `π`,
the operator is invertible. -/
theorem isModelFraming_noBorder_diagTerm (ha : IsGeneric a) (hb : IsGeneric b)
    (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋) (hκ : ∀ k, ContDiff ℝ ∞ (κ k))
    (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T) :
    IsModelFraming (noBorder d) (CR.diagTerm κ) := by
  have hS := isPotential_diagTerm hκ hend
  have hR := (stripModel d).realises a b _ ha hb hS
  have hL := (stripModel d).isFredholm a b _ ha hb hS
  obtain ⟨hc, hbound⟩ := CR.diagTerm_props hend
  obtain ⟨⟨C, hC⟩, -⟩ := CR.hasEquicontinuousReps (d := d) two_lt_four four_ne_top
    (fun _ => CR.realSubspace d) fun _ => CR.realSubspace d
  have hne {l : Fin d → ℝ} (hl : IsGeneric l) (k) (n : ℤ) : Real.pi * n + l k ≠ 0 := fun h =>
    hl k (-n) (by push_cast; linarith)
  have hker := (finrank_ker_diagonal hκ hend (hne ha) (hne hb)
    (fun x v k => by rw [CR.diagTerm_apply, mul_comm Complex.I])
    (CR.isCauchyRiemannOperator_crOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := 4) hc hbound) (fun v => CR.mem_realSubspace)
    fun ξ u hu he => ⟨C * ‖ξ‖, fun x hx => by rw [← CR.rep_eqOn ξ hu he hx]; exact hC ξ x hx⟩)
  simp only [hab, sub_self, Int.toNat_zero, Finset.sum_const_zero] at hker
  have := hker.1
  have hinj : Function.Injective (modelMap d (CR.diagTerm κ)) := by
    rw [modelMap, TR.linOperator_eq_crOperator (fun _ _ v => by simp [Gauge.mulI]) hc hbound]
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker.2)
  have hi : (modelMap d (CR.diagTerm κ)).toLinearMap.index = 0 := by
    rw [modelMap, (isFredholm_index_modelOperator two_lt_four four_ne_top ha hb hS).2]
    simp [hab]
  rw [LinearMap.index_of_injective (f := (modelMap d (CR.diagTerm κ)).toLinearMap) hinj,
    neg_eq_zero, Nat.cast_eq_zero] at hi
  have := hL.finite_coker
  have hsurj : Function.Surjective (modelMap d (CR.diagTerm κ)) := LinearMap.range_eq_top.1
    (Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 hi))
  refine SkeinCount.isFraming_noBorder_iff.2 fun f hf => ?_
  obtain ⟨w, hw⟩ := hsurj ((realisation d).tgt ⟨f, hf⟩)
  obtain ⟨u, rfl⟩ := hR.regular w _ hw
  refine ⟨u, ⟨u.2, congrArg Subtype.val ((realisation d).tgt_injective
    ((hR.comm u).symm.trans hw))⟩, fun v hv => ?_⟩
  exact congrArg Subtype.val ((realisation d).emb_injective (a₁ := ⟨v, hv.1⟩) (hinj (by
    rw [hw, hR.comm]
    exact congrArg _ (Subtype.ext hv.2))))

/-- Two diagonal operators without crossings and with the same ends have the same sign. -/
theorem sign_diagTerm_eq {sgn : SignFunction d} (hsgn : IsModelSign a b sgn) (ha : IsGeneric a)
    (hb : IsGeneric b) (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋)
    (hκ : ∀ k, ContDiff ℝ ∞ (κ k)) (hend : ∀ k, HasEndValues (κ k) (a k) (b k) T)
    (hκ' : ∀ k, ContDiff ℝ ∞ (κ' k)) (hend' : ∀ k, HasEndValues (κ' k) (a k) (b k) T) :
    sgn (CR.diagTerm κ') (noBorder d) = sgn (CR.diagTerm κ) (noBorder d) := by
  let μ (t : ℝ) (k : Fin d) (x : ℝ) : ℝ := (1 - t) * κ k x + t * κ' k x
  have hμ (t : ℝ) (k : Fin d) : ContDiff ℝ ∞ (μ t k) :=
    (contDiff_const.mul (hκ k)).add (contDiff_const.mul (hκ' k))
  have hμe (t : ℝ) (k : Fin d) : HasEndValues (μ t k) (a k) (b k) T :=
    ⟨(hμ t k).continuous, (hend k).nonneg,
      fun x hx => by simp only [μ, (hend k).left x hx, (hend' k).left x hx]; ring,
      fun x hx => by simp only [μ, (hend k).right x hx, (hend' k).right x hx]; ring⟩
  have e : (fun t => CR.diagTerm (μ t)) = fun (t : ℝ) p =>
      (1 - t) • CR.diagTerm κ p + t • CR.diagTerm κ' p := by
    funext t p
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    simp [μ]
    ring
  have h := hsgn.eq_of_framing ha hb (S := fun t => CR.diagTerm (μ t)) (u := 0) (v := 1)
    (fun t _ => isPotential_diagTerm (hμ t) (hμe t)) (by
      rw [e]
      exact IsSupContinuous.combination (u := fun t : ℝ => 1 - t) (v := fun t => t)
        (S := fun _ => CR.diagTerm κ) (S' := fun _ => CR.diagTerm κ') (by fun_prop) (by fun_prop)
        (isSupContinuous_const _) (isSupContinuous_const _)
        (fun _ _ => (isPotential_diagTerm hκ hend).exists_bound)
        fun _ _ => (isPotential_diagTerm hκ' hend').exists_bound)
    fun t _ => isModelFraming_noBorder_diagTerm ha hb hab (hμ t) (hμe t)
  rwa [show μ 0 = κ from funext fun k => funext fun x => by simp [μ],
    show μ 1 = κ' from funext fun k => funext fun x => by simp [μ]] at h

/-- The coefficients of the diagonal potential between two ends. -/
def stdRate (a b : Fin d → ℝ) (k : Fin d) (t : ℝ) : ℝ :=
  a k + (b k - a k) * Real.smoothTransition t

/-- The coefficients are smooth. -/
theorem contDiff_stdRate (a b : Fin d → ℝ) (k : Fin d) : ContDiff ℝ ∞ (stdRate a b k) :=
  contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)

/-- The coefficients are constant beyond the time one. -/
theorem hasEndValues_stdRate (a b : Fin d → ℝ) (hT : 1 ≤ T) (k : Fin d) :
    HasEndValues (stdRate a b k) (a k) (b k) T where
  continuous := (contDiff_stdRate a b k).continuous
  nonneg := zero_le_one.trans hT
  left t ht := by simp [stdRate, Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith)]
  right t ht := by simp [stdRate, Real.smoothTransition.one_of_one_le (hT.trans ht)]

/-- The diagonal potential between two ends as a diagonal term. -/
theorem stdPotential_eq_diagTerm (a b : Fin d → ℝ) :
    stdPotential a b = CR.diagTerm (stdRate a b) := by
  funext p
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp [stdPotential, diagI, stdRate]
  ring

/-- The empty border frames the diagonal potential between two ends in one chamber. -/
theorem isModelFraming_noBorder_stdPotential (ha : IsGeneric a) (hb : IsGeneric b)
    (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋) :
    IsModelFraming (noBorder d) (stdPotential a b) :=
  stdPotential_eq_diagTerm a b ▸ isModelFraming_noBorder_diagTerm ha hb hab (contDiff_stdRate a b)
    (hasEndValues_stdRate a b le_rfl)

/-- **The factors of ends in one chamber multiply.** -/
theorem endSign_mul_endSign (hs : IsSignSystem s) (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋)
    (hbc : ∀ k, ⌊b k / Real.pi⌋ = ⌊c k / Real.pi⌋) :
    endSign s a b * endSign s b c = endSign s a c := by
  obtain ⟨T₀, hT₀⟩ := hs.glue a b c ha hb hc 1 _ _ _ _ (isPotential_stdPotential a b).1
    (isPotential_stdPotential a b).2 (isPotential_stdPotential b c).1
    (isPotential_stdPotential b c).2 (isModelFraming_noBorder_stdPotential ha hb hab)
    (isModelFraming_noBorder_stdPotential hb hc hbc)
  set T := max T₀ 1
  have hT : 1 ≤ T := le_max_right _ _
  have h := (hT₀ T (le_max_left _ _)).2
  let κ (k : Fin d) (t : ℝ) : ℝ := stdRate a b k (t + T) +
    (c k - b k) * Real.smoothTransition (t - T)
  have hκ (k : Fin d) : ContDiff ℝ ∞ (κ k) :=
    ((contDiff_stdRate a b k).comp (contDiff_id.add contDiff_const)).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hκe (k : Fin d) : HasEndValues (κ k) (a k) (c k) (T + 1) := by
    refine ⟨(hκ k).continuous, by linarith, fun t ht => ?_, fun t ht => ?_⟩
    · simp [κ, (hasEndValues_stdRate a b le_rfl k).left (t + T) (by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - T ≤ 0 by linarith)]
    · simp [κ, (hasEndValues_stdRate a b le_rfl k).right (t + T) (by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ t - T by linarith)]
  have e : glueField (stdPotential a b) (stdPotential b c) T = CR.diagTerm κ := by
    funext p
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    simp only [glueField, stdPotential_eq_diagTerm]
    split_ifs with hp
    · simp [κ, Real.smoothTransition.zero_of_nonpos (show p.2 - T ≤ 0 by linarith)]
    · simp only [CR.diagTerm_apply, κ,
        (hasEndValues_stdRate a b le_rfl k).right (p.2 + T) (by linarith)]
      rfl
  rw [e, show gluedBorder (noBorder d) (noBorder d) T = noBorder d from eq_noBorder rfl rfl,
    sign_diagTerm_eq (hs.isModelSign a c ha hc) ha hc (fun k => (hab k).trans (hbc k))
      (contDiff_stdRate a c) (hasEndValues_stdRate a c (by linarith)) hκ hκe,
    ← stdPotential_eq_diagTerm, show (noBorder d).m = 0 from rfl, zero_mul, pow_zero, one_mul] at h
  exact h.symm

end Diagonal

/-! ### Whole turns -/

/-- The diagonal potential turned. -/
theorem turnPotential_stdPotential (n : ℤ) (a b : Fin d → ℝ) :
    turnPotential n (stdPotential a b) = stdPotential (shiftEnd n a) (shiftEnd n b) := by
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  have h (l : Fin d → ℝ) (v : Fin d → ℂ) : diagI (shiftEnd n l) v =
      diagI l v + diagI (shiftEnd n (0 : Fin d → ℝ)) v := by
    rw [shiftEnd_eq_add]
    funext i
    simp [diagI, add_mul]
  simp only [turnPotential, stdPotential, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    map_add, map_smul, diagI_endRotation, turn_inv, h a, h b]
  module

/-- Whole turns keep the factors. -/
theorem endSign_shiftEnd (hs : IsSignSystem s) (ha : IsGeneric a) (hb : IsGeneric b)
    (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋) (n : ℤ) :
    endSign s (shiftEnd n a) (shiftEnd n b) = endSign s a b := by
  have h := hs.turn a b ha hb _ _ n (isPotential_stdPotential a b).1
    (isModelFraming_noBorder_stdPotential ha hb hab)
  rwa [turnPotential_stdPotential, show (noBorder d).transport (turnSection n) (turnSection (-n)) =
    noBorder d from eq_noBorder rfl rfl] at h

/-! ### A sign for each end -/

section Twist

variable {μ : (Fin d → ℝ) → ℤˣ} (hμ : ∀ n a, μ (shiftEnd n a) = μ a)

include hμ

/-- A system of signs on the strip times a sign for each end. -/
theorem isSignSystem_twist (hs : IsSignSystem s) :
    IsSignSystem fun a b S f => μ a * μ b * s a b S f :=
  hs.twist (τ := fun a => (μ a : ℤ)) (fun a => Int.isUnit_iff.1 (μ a).isUnit)
    fun a b n => by rw [hμ, hμ]

/-- Insertions of zeros keep the signs times a sign for each end. -/
theorem isNormalised_twist (hs : IsNormalised s) :
    IsNormalised fun a b S f => μ a * μ b * s a b S f := by
  intro a b ha hb n S S' M p v h f Q hf hQ
  simp only [hμ, hs a b ha hb n S S' M p v h f Q hf hQ, one_mul]

/-- A system of signs on the triangle times a sign for each end. -/
theorem isTriangleSignSystem_twist
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    (h : IsTriangleSignSystem s sgn) : IsTriangleSignSystem (fun a b S f => μ a * μ b * s a b S f)
      fun a b c S f => μ a * μ b * μ c * sgn a b c S f := by
  have hsq (a : Fin d → ℝ) : (μ a : ℤ) * μ a = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine
    { isModelSign := fun a b c ha hb hc => (h.isModelSign a b c ha hb hc).const_mul
        (μ := μ a * μ b * μ c) (Int.isUnit_iff.1 (μ a * μ b * μ c).isUnit)
      incoming := fun a' a b c ha' ha hb hc R S' S f' f h₁ h₂ h₃ h₄ h₅ h₆ => ?_
      outgoing := fun a b c c' ha hb hc hc' R S S' f f' h₁ h₂ h₃ h₄ h₅ h₆ => ?_
      corner := fun b' b a c hb' hb ha hc R S S' f f' h₁ h₂ h₃ h₄ h₅ h₆ => ?_
      turn_sides := fun a b c ha hb hc S f n hS hf => by
        simp only [hμ, h.turn_sides a b c ha hb hc S f n hS hf]
      turn_middle := fun a b c ha hb hc S f n hS hf => by
        simp only [hμ, h.turn_middle a b c ha hb hc S f n hS hf] }
  · obtain ⟨T₀, hT⟩ := h.incoming a' a b c ha' ha hb hc R S' S f' f h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    simp only [(hT T hT').2]
    linear_combination (-(μ a' * μ b * μ c * (-1 : ℤ) ^ (f'.m * (f.m + f.n)) * s a' a S' f' *
      sgn a b c S f)) * hsq a
  · obtain ⟨T₀, hT⟩ := h.outgoing a b c c' ha hb hc hc' R S S' f f' h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    simp only [(hT T hT').2]
    linear_combination (-(μ a * μ b * μ c' * (-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * sgn a b c S f *
      s c c' S' f')) * hsq c
  · obtain ⟨T₀, hT⟩ := h.corner b' b a c hb' hb ha hc R S S' f f' h₁ h₂ h₃ h₄ h₅ h₆
    refine ⟨T₀, fun T hT' => ⟨(hT T hT').1, ?_⟩⟩
    simp only [(hT T hT').2]
    linear_combination (-(μ a * μ b' * μ c * (-1 : ℤ) ^ (f'.m * (f.m + f.n)) *
      (-1 : ℤ) ^ ((endParity a).val * (f'.m + f'.n)) * s b' b S' f' * sgn a b c S f)) * hsq b

end Twist

/-! ### Steady systems -/

/-- The middle of the chamber of an end. -/
def chamberCentre (a : Fin d → ℝ) (k : Fin d) : ℝ := (⌊a k / Real.pi⌋ + 1 / 2) * Real.pi

/-- The middle of a chamber lies in it. -/
theorem floor_chamberCentre (a : Fin d → ℝ) (k : Fin d) :
    ⌊chamberCentre a k / Real.pi⌋ = ⌊a k / Real.pi⌋ := by
  rw [chamberCentre, mul_div_cancel_right₀ _ Real.pi_ne_zero, Int.floor_intCast_add]
  norm_num

/-- The middle of a chamber is generic. -/
theorem isGeneric_chamberCentre (a : Fin d → ℝ) : IsGeneric (chamberCentre a) := fun k n h => by
  have h' : ((2 * ⌊a k / Real.pi⌋ + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by
    push_cast
    linarith [mul_right_cancel₀ Real.pi_ne_zero h]
  have := Int.cast_injective h'
  omega

/-- Whole turns carry the middles of the chambers along. -/
theorem chamberCentre_shiftEnd (n : ℤ) (a : Fin d → ℝ) :
    chamberCentre (shiftEnd n a) = shiftEnd n (chamberCentre a) := by
  funext k
  simp only [chamberCentre, shiftEnd]
  split_ifs
  · rw [add_div, show 2 * Real.pi * (n : ℝ) / Real.pi = ((2 * n : ℤ) : ℝ) by
      push_cast; field_simp, Int.floor_add_intCast]
    push_cast
    ring
  · rfl

/-- Ends near a generic one lie in its chamber. -/
theorem exists_forall_floor_eq (ha : IsGeneric a) :
    ∃ r > 0, ∀ b, dist b a ≤ r → ∀ k, ⌊b k / Real.pi⌋ = ⌊a k / Real.pi⌋ := by
  refine Metric.nhds_basis_closedBall.eventually_iff.1 (Filter.eventually_all.2 fun k => ?_)
  have h : a k / Real.pi ∈ Ioo (⌊a k / Real.pi⌋ : ℝ) (⌊a k / Real.pi⌋ + 1) :=
    ⟨(Int.floor_le _).lt_of_ne fun h => ha k _ ((div_eq_iff Real.pi_ne_zero).1 h.symm),
      Int.lt_floor_add_one _⟩
  filter_upwards [((continuous_apply k).div_const Real.pi).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds h)] with b hb
  exact Int.floor_eq_iff.2 ⟨hb.1.le, hb.2⟩

open Classical in
/-- **Steady systems of signs exist**: on the strip, normalised, and on the triangle. -/
theorem exists_steady_systems (d : ℕ) : ∃ (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d),
    IsSignSystem s ∧ IsNormalised s ∧ IsTriangleSignSystem s sgn ∧ IsSteady s := by
  obtain ⟨s, hs, hn⟩ := exists_isSignSystem_insertion d
  obtain ⟨sgn, h⟩ := exists_isTriangleSignSystem hs hn
  let μ (a : Fin d → ℝ) : ℤˣ :=
    if IsGeneric a ∧ endSign s a (chamberCentre a) = -1 then -1 else 1
  have hc (a : Fin d → ℝ) (k) := (floor_chamberCentre a k).symm
  have hμ (n : ℤ) (a : Fin d → ℝ) : μ (shiftEnd n a) = μ a := by
    have hg : IsGeneric (shiftEnd n a) ↔ IsGeneric a := ⟨fun h => by
      simpa [shiftEnd_add, shiftEnd_zero] using h.shiftEnd (-n), fun h => h.shiftEnd n⟩
    by_cases ha : IsGeneric a
    · simp only [μ, hg, ha, true_and, chamberCentre_shiftEnd,
        endSign_shiftEnd hs ha (isGeneric_chamberCentre a) (hc a)]
    · simp [μ, hg, ha]
  have hμ' {a : Fin d → ℝ} (ha : IsGeneric a) : (μ a : ℤ) = endSign s a (chamberCentre a) := by
    have e : endSign s a (chamberCentre a) = 1 ∨ endSign s a (chamberCentre a) = -1 :=
      (hs.isModelSign a _ ha (isGeneric_chamberCentre a)).eq_one_or _ _
        (isPotential_stdPotential a _).1
        (isModelFraming_noBorder_stdPotential ha (isGeneric_chamberCentre a) (hc a))
    rcases e with e | e <;> simp [μ, ha, e]
  refine ⟨_, _, isSignSystem_twist hμ hs, isNormalised_twist hμ hn, isTriangleSignSystem_twist hμ h,
    fun a₀ ha₀ => ?_⟩
  obtain ⟨r, hr, hfl⟩ := exists_forall_floor_eq ha₀
  refine ⟨r, hr, fun a ha hd => ?_⟩
  have e : chamberCentre a = chamberCentre a₀ := funext fun k => by
    simp only [chamberCentre, hfl a hd k]
  have h' := endSign_mul_endSign hs ha ha₀ (isGeneric_chamberCentre a₀) (hfl a hd) (hc a₀)
  rw [← hμ' ha₀, ← e, ← hμ' ha] at h'
  show (μ a : ℤ) * μ a₀ * endSign s a a₀ = 1
  rw [mul_assoc, mul_comm (μ a₀ : ℤ), h', ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- **A steady system does not see movements in a chamber.** -/
theorem IsSteady.endSign_eq_one (h : IsSteady s) (hs : IsSignSystem s) (ha : IsGeneric a)
    (hb : IsGeneric b) (hab : ∀ k, ⌊a k / Real.pi⌋ = ⌊b k / Real.pi⌋) : endSign s a b = 1 := by
  let γ (t : ℝ) (k : Fin d) : ℝ := a k + t * (b k - a k)
  have hI {l : Fin d → ℝ} (hl : IsGeneric l) (k : Fin d) :
      l k ∈ Ioo (⌊l k / Real.pi⌋ * Real.pi) ((⌊l k / Real.pi⌋ + 1) * Real.pi) :=
    ⟨((le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)).lt_of_ne fun h => hl k _ h.symm,
      (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)⟩
  have hγ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin d) :
      γ t k ∈ Ioo (⌊a k / Real.pi⌋ * Real.pi) ((⌊a k / Real.pi⌋ + 1) * Real.pi) :=
    (convex_Ioo _ _).add_smul_sub_mem (hI ha k) (by rw [hab k]; exact hI hb k) ht
  have hfl {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin d) :
      ⌊a k / Real.pi⌋ = ⌊γ t k / Real.pi⌋ :=
    (Int.floor_eq_iff.2 ⟨(le_div_iff₀ Real.pi_pos).2 (hγ ht k).1.le,
      (div_lt_iff₀ Real.pi_pos).2 (hγ ht k).2⟩).symm
  have hg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsGeneric (γ t) := fun k n hn => by
    have h1 := (hγ ht k).1
    have h2 := (hγ ht k).2
    rw [hn] at h1 h2
    have h1' : ((⌊a k / Real.pi⌋ : ℤ) : ℝ) < n := lt_of_mul_lt_mul_right h1 Real.pi_pos.le
    have h2' : (n : ℝ) < ((⌊a k / Real.pi⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_right h2 Real.pi_pos.le
    have := Int.cast_lt.1 h1'
    have := Int.cast_lt.1 h2'
    omega
  have hc : ContinuousOn (fun t => endSign s a (γ t)) (Icc 0 1) := fun t₀ ht₀ => by
    obtain ⟨r, hr, h'⟩ := h _ (hg ht₀)
    have hγc : Continuous γ := continuous_pi fun k => by fun_prop
    refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => endSign s a (γ t₀)) ?_ rfl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hγc.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr))] with t ht hd
    have e := endSign_mul_endSign hs ha (hg ht) (hg ht₀) (hfl ht)
      fun k => (hfl ht k).symm.trans (hfl ht₀ k)
    rwa [h' _ (hg ht) hd, mul_one] at e
  have e := isPreconnected_Icc.constant hc (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one)
  rw [show γ 0 = a from funext fun k => by simp [γ],
    show γ 1 = b from funext fun k => by simp [γ]] at e
  rw [e, endSign, show stdPotential a a = fun _ => diagI a from funext fun p => by
    rw [stdPotential]; module]
  exact sign_noBorder_eq_one hs ha

/-! ### One more crossing -/

end RefinedNotions
