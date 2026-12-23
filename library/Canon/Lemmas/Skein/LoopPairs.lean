/-
The exchange loop next to a second loop.
-/
import Canon.Lemmas.Skein.ExchangeTriple
import Canon.Lemmas.Skein.LoopInReturnArc
import Canon.Lemmas.Skein.Stack

/-!
# The exchange loop next to a second loop

The exchange loop of the thickened half-plane (`Skein.exchangeLoop`) is put next to a second loop
which meets neither it nor the exchange arc: either a copy of the exchange loop ten units higher,
which lies outside the box `x₀ ≤ 3`, `|x₁| ≤ 3`, `|h| ≤ 3`, or the small loop on the ribbon of
the standard trivial arc, which lies inside that box.

## Main definitions and statements

* `Skein.highLoop L`: the exchange loop moved up by `10`.
* `Skein.loopWithHighLoop L`, `Skein.loopWithRibbonLoop L`: the two pairs of loops.
* `Skein.isPreconnected_exchangeLoop_inter_box`: the part of the exchange loop inside the box is
  connected.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The vertical band over the curve of the exchange loop at height `10` is a family of one
closed band. -/
theorem isBandFamily_highLoop :
    IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 10) (1 / 4)) :=
  isBandFamily_verticalBand_fin_one (by norm_num) contMDiff_loopCurve contDiff_const
    periodic_loopCurve (fun _ => rfl) mfderiv_loopCurve_ne_zero
    (fun _ _ e => Or.inl (exists_int_of_loopCurve_eq e)) isInteriorPoint_loopCurve

variable {L : Type*}

variable (L) in
/-- The exchange loop moved up by `10`, as a stated tangle without ends. -/
def highLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L isBandFamily_highLoop

/-- The high loop lies at heights of at least `39/4`. -/
theorem le_snd_of_mem_highLoop {q : EuclideanHalfSpace 2 × ℝ} (hq : q ∈ (highLoop L).1.1) :
    39 / 4 ≤ q.2 := by
  change q ∈ bandSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 10) (1 / 4)) at hq
  rw [bandSet_verticalBand_fin_one] at hq
  obtain ⟨t, -, h⟩ := hq
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_le] at h
  linarith [h.1]

/-- The high loop is not empty. -/
theorem highLoop_nonempty : (highLoop L).1.1.Nonempty :=
  ⟨_, 0, 0, 0, by simp, rfl⟩

/-- The exchange arc and the exchange loop lie at heights of at most `5/4`. -/
theorem snd_le_of_mem_exchangeArc_or_loop {μ ν : L} {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ (exchangeArc μ ν).1.1 ∨ q ∈ (exchangeLoop L).1.1) : q.2 ≤ 5 / 4 := by
  have h1 := Real.smoothTransition.le_one (1 - q.1.1 0)
  rcases hq with hq | hq
  · rcases ((mem_exchangeArc_bands μ ν q).1 hq).2 with ⟨-, h⟩ | ⟨-, h⟩ <;>
      linarith [(abs_le.1 h).2]
  · linarith [(abs_le.1 ((mem_exchangeLoop_bands q).1 hq).2).2]

/-- The high loop meets neither the exchange arc nor the exchange loop. -/
theorem disjoint_highLoop (μ ν : L) :
    Disjoint (highLoop L).1.1 ((exchangeArc μ ν).1.1 ∪ (exchangeLoop L).1.1) :=
  disjoint_left.2 fun q hq hq' => by
    linarith [le_snd_of_mem_highLoop hq, snd_le_of_mem_exchangeArc_or_loop hq']

/-- The high loop lies outside the box. -/
theorem highLoop_inter_box :
    (highLoop L).1.1 ∩ ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) = ∅ :=
  eq_empty_of_forall_notMem fun q hq => by linarith [le_snd_of_mem_highLoop hq.1, hq.2.2.2]

/-- The loop on the ribbon of the trivial arc lies strictly inside the region `x₁² < 1`,
`x₀ ≤ 1/4`, at heights in `[-1/4, 5/4]`. -/
theorem loopInReturnArc_bounds {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ (loopInReturnArc L).1.1) :
    q.1.1 1 ^ 2 < 1 ∧ q.1.1 0 ≤ 1 / 4 ∧ -1 / 4 ≤ q.2 ∧ q.2 ≤ 5 / 4 := by
  have h := loopInReturnArc_subset L () () hq
  rw [returnTangle_bands] at h
  obtain ⟨h1, h2⟩ := h
  have hx0 : q.1.1 0 ≠ 0 := by
    obtain ⟨i, s, t, ht, rfl⟩ := hq
    intro h0
    refine ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1
      (isBandFamily_loopInReturnArc.2.2.2.2 i s t ht) ?_
    show _ ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)
    simp only [ModelWithCorners.boundary_prod, Set.mem_union]
    exact Or.inr ⟨(Manifold.mem_boundary_euclideanHalfSpace_iff _).2 h0, trivial⟩
  have hx := q.1.2
  have hp : 0 < q.1.1 0 := lt_of_le_of_ne hx (Ne.symm hx0)
  have hlt : q.1.1 1 ^ 2 < 1 := by linarith
  rw [abs_le] at h2
  refine ⟨hlt, by nlinarith [sq_nonneg (q.1.1 1)], ?_, ?_⟩ <;> nlinarith

/-- The loop on the ribbon of the trivial arc meets neither the exchange arc nor the exchange
loop. -/
theorem disjoint_loopInReturnArc (μ ν : L) :
    Disjoint (loopInReturnArc L).1.1 ((exchangeArc μ ν).1.1 ∪ (exchangeLoop L).1.1) := by
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨h1, h0, -, -⟩ := loopInReturnArc_bounds hq
  rcases hq' with hq' | hq'
  · have h := ((mem_exchangeArc_bands μ ν q).1 hq').1
    rw [capProfile_of_le (by linarith : 1 / 2 ≤ 4 - q.1.1 0)] at h
    linarith
  · obtain ⟨θ, hθ, -, -⟩ := (mem_exchangeLoop_bands_param q).1 hq'
    linarith [Real.cos_le_one θ]

/-- The loop on the ribbon of the trivial arc lies inside the box. -/
theorem loopInReturnArc_subset_box :
    (loopInReturnArc L).1.1 ⊆ {x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3 := by
  intro q hq
  obtain ⟨h1, h0, hl, hu⟩ := loopInReturnArc_bounds hq
  have hx := q.1.2
  refine ⟨fun k => ?_, by linarith, by linarith⟩
  fin_cases k
  · exact abs_le.2 ⟨by simpa using (by linarith : (-3 : ℝ) ≤ q.1.1 0),
      by simpa using (by linarith : q.1.1 0 ≤ 3)⟩
  · exact abs_le_three_of_sq_le_one h1.le

variable (L) in
/-- The exchange loop together with the loop on the ribbon of the trivial arc, as a stated tangle
without ends. -/
def loopWithRibbonLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L (isBandFamily_exchangeLoop.append isBandFamily_loopInReturnArc
    ((disjoint_loopInReturnArc (L := Unit) () ()).mono_right subset_union_right).symm)

/-- The bands of the exchange loop together with the loop on the ribbon. -/
theorem loopWithRibbonLoop_bands :
    (loopWithRibbonLoop L).1.1 = (exchangeLoop L).1.1 ∪ (loopInReturnArc L).1.1 :=
  bandSet_append _ _

variable (L) in
/-- The exchange loop together with the high loop, as a stated tangle without ends. -/
def loopWithHighLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L (isBandFamily_exchangeLoop.append isBandFamily_highLoop (by
    refine disjoint_left.2 fun q hq hq' => ?_
    linarith [le_snd_of_mem_highLoop (L := Unit) hq',
      snd_le_of_mem_exchangeArc_or_loop (L := Unit) (μ := ()) (ν := ()) (Or.inr hq)]))

/-- The bands of the exchange loop together with the high loop. -/
theorem loopWithHighLoop_bands :
    (loopWithHighLoop L).1.1 = (exchangeLoop L).1.1 ∪ (highLoop L).1.1 :=
  bandSet_append _ _

/-- The part of the exchange loop inside the box is connected. -/
theorem isPreconnected_exchangeLoop_inter_box :
    IsPreconnected ((exchangeLoop L).1.1 ∩
      ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3)) := by
  set a := Real.arccos (-1 / 5) with ha
  have hpi := Real.pi_pos
  have ha' : Real.cos a = -1 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have h : (exchangeLoop L).1.1 ∩
      ({x : EuclideanHalfSpace 2 | ∀ k, |x.1 k| ≤ 3} ×ˢ Icc (-3 : ℝ) 3) =
      verticalBand loopCurve (fun _ => 0) (1 / 4) ''
        (Icc (-a / (2 * Real.pi)) (a / (2 * Real.pi)) ×ˢ Icc (-1 : ℝ) 1) := by
    ext q
    constructor
    · rintro ⟨hq, hb⟩
      obtain ⟨θ, h0, h1, h2⟩ := (mem_exchangeLoop_bands_param q).1 hq
      have h3 := (abs_le.1 (hb.1 0)).2
      obtain ⟨φ, hφ, hc, hs⟩ : ∃ φ, |φ| ≤ a ∧ Real.cos φ = Real.cos θ ∧
          Real.sin φ = Real.sin θ := by
        have hge : -1 / 5 ≤ Real.cos (θ : Real.Angle).toReal := by
          rw [← Real.Angle.cos_coe, Real.Angle.coe_toReal, Real.Angle.cos_coe]
          linarith
        refine ⟨(θ : Real.Angle).toReal, ?_, ?_, ?_⟩
        · by_contra hn
          have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
            (Real.Angle.abs_toReal_le_pi _) (not_le.1 hn)
          rw [Real.cos_abs, ha'] at this
          linarith
        · rw [← Real.Angle.cos_coe, Real.Angle.coe_toReal, Real.Angle.cos_coe]
        · rw [← Real.Angle.sin_coe, Real.Angle.coe_toReal, Real.Angle.sin_coe]
      rw [abs_le] at hφ h2
      refine ⟨(φ / (2 * Real.pi), 4 * q.2), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right hφ.1 (by positivity)
      · exact div_le_div_of_nonneg_right hφ.2 (by positivity)
      · linarith
      · linarith
      · have e : 2 * Real.pi * (φ / (2 * Real.pi)) = φ := by field_simp
        refine Prod.ext (halfPlane_ext ?_ ?_) ?_
        · simp only [verticalBand_apply]
          rw [loopCurve_val_zero, e, hc, h0]
        · simp only [verticalBand_apply]
          rw [loopCurve_val_one, e, hs, h1, loopWeight_eq_of_cos_eq hc]
        · simp only [verticalBand_apply]
          ring
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      have hq : verticalBand loopCurve (fun _ => 0) (1 / 4) (t, s) ∈ (exchangeLoop L).1.1 :=
        ⟨0, t, s, abs_le.2 hs, rfl⟩
      refine ⟨hq, fun k => ?_, ?_, ?_⟩
      · have hc : -1 / 5 ≤ Real.cos (2 * Real.pi * t) := by
          rw [← ha', ← Real.cos_abs (2 * Real.pi * t)]
          refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi _) ?_
          rw [abs_le]
          constructor
          · have := mul_le_mul_of_nonneg_left ht.1 (by positivity : 0 ≤ 2 * Real.pi)
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          · have := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 2 * Real.pi)
            rwa [mul_div_cancel₀ _ (by positivity)] at this
        fin_cases k
        · have := Real.cos_le_one (2 * Real.pi * t)
          simp only [verticalBand_apply]
          rw [abs_le]
          constructor <;> simp [loopCurve_val_zero] <;> linarith
        · refine abs_le_three_of_sq_le_one ?_
          obtain ⟨hsq, -⟩ := (mem_exchangeLoop_bands _).1 hq
          refine hsq.le.trans ?_
          have a1 := capProfile_le_one ((loopCurve t).1 0 - 3 / 2)
          have a2 := neg_one_le_capProfile ((loopCurve t).1 0 - 3 / 2)
          have b1 := capProfile_le_one (4 - (loopCurve t).1 0)
          have b2 := neg_one_le_capProfile (4 - (loopCurve t).1 0)
          simp only [verticalBand_apply]
          nlinarith
      · simp only [verticalBand_apply]
        linarith [hs.1]
      · simp only [verticalBand_apply]
        linarith [hs.2]
  rw [h]
  exact ((convex_Icc _ _).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image _
    (isBandFamily_exchangeLoop.1 0).continuous.continuousOn

/-- The exchange loop is a closed set. -/
theorem isClosed_exchangeLoop_bands : IsClosed (exchangeLoop L).1.1 := by
  have e : (exchangeLoop L).1.1 =
      {q : EuclideanHalfSpace 2 × ℝ | q.1.1 1 ^ 2 =
        capProfile (q.1.1 0 - 3 / 2) * capProfile (4 - q.1.1 0)} ∩ {q | |q.2| ≤ 1 / 4} :=
    Set.ext mem_exchangeLoop_bands
  rw [e]
  refine (isClosed_eq (by fun_prop) ?_).inter (isClosed_le (by fun_prop) continuous_const)
  have hc : Continuous capProfile := contDiff_capProfile.continuous
  fun_prop

/-- The high loop is a closed set. -/
theorem isClosed_highLoop_bands : IsClosed (highLoop L).1.1 := by
  have e : (highLoop L).1.1 = (fun q => (q.1, q.2 - 10)) ⁻¹' (exchangeLoop L).1.1 := by
    ext q
    change q ∈ bandSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 10) (1 / 4)) ↔
      (q.1, q.2 - 10) ∈ bandSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
    rw [bandSet_verticalBand_fin_one, bandSet_verticalBand_fin_one]
    simp
  rw [e]
  exact isClosed_exchangeLoop_bands.preimage (by fun_prop)

end Skein
