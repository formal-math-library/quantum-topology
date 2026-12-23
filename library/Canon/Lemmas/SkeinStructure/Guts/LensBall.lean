/-
The region between two graphs over a plane cell is a ball.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.BallCuts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Lenses

Over the cell of a plane Jordan curve let two continuous functions agree on the curve and be
strictly ordered inside.  The points between their graphs form a closed ball, with the two
graphs for its sphere.

## Main results

* `SkeinStructure.Guts.exists_disc_cell`: a cell is a closed disc with the curve for its rim.
* `SkeinStructure.Guts.isBallPair_between`: the lens is a ball.
-/

open Set Metric Topology Jordan

noncomputable section

namespace SkeinStructure.Guts

/-- The cell of a Jordan curve is a closed disc, the curve being its rim. -/
theorem exists_disc_cell {J : Set ℂ} (hJ : IsJordanCurve J) :
    ∃ σ : closedBall (0 : ℂ) 1 → ℂ, Continuous σ ∧ Function.Injective σ ∧
      range σ = cell J ∧ ∀ w, σ w ∈ J ↔ ‖(w : ℂ)‖ = 1 := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := schoenflies (γ := fun ζ : Circle => (ζ : ℂ)) (γ' := γ)
    continuous_subtype_val Circle.coe_injective hγ hinj
  have hcell : cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [range_coe_circle, cell, inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell] at hHc hHinj hHimg
  refine ⟨fun w => H w, hHc.comp_continuous continuous_subtype_val fun w => w.2,
    fun v w h => Subtype.ext (hHinj v.2 w.2 h), ?_, fun w => ⟨?_, fun hw => ?_⟩⟩
  · rw [← hHimg]
    exact range_comp' H Subtype.val |>.trans (by rw [Subtype.range_coe])
  · rintro ⟨ζ, hζ⟩
    rw [← hHγ ζ] at hζ
    rw [← hHinj (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le) w.2 hζ]
    exact Circle.norm_coe ζ
  · exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, (hHγ ⟨w, mem_sphere_zero_iff_norm.2 hw⟩).symm⟩

/-- **Lens.**  Between two graphs over a cell, equal on the curve and apart inside, lies a
closed ball whose sphere is the two graphs. -/
theorem isBallPair_between {J : Set ℂ} (hJ : IsJordanCurve J) {f g : ℂ → ℝ}
    (hf : ContinuousOn f (cell J)) (hg : ContinuousOn g (cell J))
    (heq : ∀ z ∈ J, f z = g z) (hlt : ∀ z ∈ inside J, f z < g z) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
      {p : ℂ × ℝ | p.1 ∈ cell J ∧ p.2 ∈ Icc (f p.1) (g p.1)}
      {p : ℂ × ℝ | p.2 = f p.1 ∨ p.2 = g p.1} := by
  obtain ⟨σ, hσc, hσi, hσr, hσJ⟩ := exists_disc_cell hJ
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  let fl : B → ℂ := fun x => ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩
  let rad : B → ℝ := fun x => Real.sqrt (1 - ‖fl x‖ ^ 2)
  have hsq : ∀ x : B, (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 + ‖fl x‖ ^ 2 =
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_mk]
    simp [Real.norm_eq_abs]
    ring
  have hball : ∀ x : B, ‖fl x‖ ≤ 1 ∧ |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ rad x := fun x => by
    have h₁ : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ 1 :=
      (sq_le_one_iff₀ (norm_nonneg _)).2 (mem_closedBall_zero_iff.1 x.2)
    have h₂ := sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 2)
    exact ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [hsq x]),
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [hsq x])⟩
  have hflc : Continuous fl := by
    have h : ∀ i, Continuous fun x : B => (x : EuclideanSpace ℝ (Fin 3)) i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))
  have hradc : Continuous rad := by fun_prop
  -- the share of the half width
  let c : B → ℝ := fun x => (x : EuclideanSpace ℝ (Fin 3)) 2 / rad x
  have hc : ∀ x, |c x| ≤ 1 := fun x => by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ (hball x).2 (Real.sqrt_nonneg _)
  let z : B → ℂ := fun x => σ ⟨fl x, mem_closedBall_zero_iff.2 (hball x).1⟩
  have hzc : Continuous z := hσc.comp (hflc.subtype_mk _)
  have hzmem : ∀ x, z x ∈ cell J := fun x => hσr ▸ mem_range_self _
  let mid : ℂ → ℝ := fun w => (f w + g w) / 2
  let half : ℂ → ℝ := fun w => (g w - f w) / 2
  have hmid : Continuous fun x => mid (z x) :=
    ((hf.comp_continuous hzc hzmem).add (hg.comp_continuous hzc hzmem)).div_const _
  have hhalf : Continuous fun x => half (z x) :=
    ((hg.comp_continuous hzc hzmem).sub (hf.comp_continuous hzc hzmem)).div_const _
  have hhalf0 : ∀ w ∈ cell J, 0 ≤ half w ∧ (half w = 0 ↔ w ∈ J) := by
    rintro w (hw | hw)
    · have := hlt w hw
      refine ⟨by simp only [half]; linarith, fun h => absurd h (by simp only [half]; linarith),
        fun h => absurd h (disjoint_left.1 (disjoint_inside J) hw)⟩
    · simp [half, heq w hw, hw]
  let Φ : B → ℂ × ℝ := fun x => (z x, mid (z x) + half (z x) * c x)
  have hrad : ∀ x, half (z x) = 0 ↔ rad x = 0 := fun x => by
    have h₀ : 0 ≤ 1 - ‖fl x‖ ^ 2 := by nlinarith [(hball x).1, norm_nonneg (fl x)]
    rw [(hhalf0 _ (hzmem x)).2, hσJ, Real.sqrt_eq_zero h₀]
    constructor <;> intro h <;> nlinarith [norm_nonneg (fl x)]
  have hΦc : Continuous Φ := by
    refine hzc.prodMk (hmid.add (continuous_iff_continuousAt.2 fun x => ?_))
    by_cases hx : rad x = 0
    · have h0 : half (z x) = 0 := (hrad x).2 hx
      rw [ContinuousAt, h0, zero_mul]
      refine squeeze_zero_norm (fun y => ?_) (by simpa [h0] using hhalf.norm.tendsto x)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hc y)
    · exact hhalf.continuousAt.mul (ContinuousAt.div
        ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).continuousAt
        hradc.continuousAt hx)
  have hinj : Function.Injective Φ := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hfl : fl x = fl y := congrArg Subtype.val (hσi h₁)
    simp only [Φ] at h₂
    rw [show z x = z y from h₁, add_right_inj] at h₂
    have h2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = (y : EuclideanSpace ℝ (Fin 3)) 2 := by
      have hr : rad x = rad y := by simp only [rad, hfl]
      by_cases hy : rad y = 0
      · have hx' := (hball x).2
        have hy' := (hball y).2
        rw [hr, hy] at hx'
        rw [hy] at hy'
        rw [abs_nonpos_iff.1 hx', abs_nonpos_iff.1 hy']
      · have := mul_left_cancel₀ (mt (hrad y).1 hy) h₂
        simp only [c, hr] at this
        exact (div_left_inj' hy).1 this
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrArg Complex.re hfl
    · exact congrArg Complex.im hfl
    · exact h2
  have hmem : ∀ x, Φ x ∈ {p : ℂ × ℝ | p.1 ∈ cell J ∧ p.2 ∈ Icc (f p.1) (g p.1)} := fun x => by
    have h := abs_le.1 (hc x)
    have h₀ := (hhalf0 _ (hzmem x)).1
    refine ⟨hzmem x, ?_, ?_⟩ <;> simp only [Φ, mid, half] at * <;> nlinarith
  have hsurj : ∀ p : ℂ × ℝ, p.1 ∈ cell J → p.2 ∈ Icc (f p.1) (g p.1) → ∃ x, Φ x = p := by
    rintro ⟨w, t⟩ hw ⟨ht₁, ht₂⟩
    obtain ⟨v, rfl⟩ : w ∈ range σ := hσr.symm ▸ hw
    have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    let r := Real.sqrt (1 - ‖(v : ℂ)‖ ^ 2)
    have hr0 : 0 ≤ 1 - ‖(v : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (v : ℂ)]
    let s : ℝ := (t - mid (σ v)) / half (σ v)
    have hs : |s| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (hhalf0 _ hw).1]
      refine div_le_one_of_le₀ (abs_le.2 ⟨?_, ?_⟩) (hhalf0 _ hw).1 <;>
        simp only [mid, half] <;> linarith
    let e : EuclideanSpace ℝ (Fin 3) := !₂[(v : ℂ).re, (v : ℂ).im, r * s]
    have he : ‖e‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_le.1 hs]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Fin.sum_univ_three]
      simp [e, r, Real.norm_eq_abs, mul_pow, Real.sq_sqrt hr0]
      rw [Complex.sq_norm, Complex.normSq_apply] at hr0 ⊢
      nlinarith
    refine ⟨⟨e, mem_closedBall_zero_iff.2 he⟩, ?_⟩
    have hfl : fl ⟨e, mem_closedBall_zero_iff.2 he⟩ = (v : ℂ) := by simp [fl, e]
    have hz : z ⟨e, mem_closedBall_zero_iff.2 he⟩ = σ v := congrArg σ (Subtype.ext hfl)
    refine Prod.ext hz ?_
    show mid (z _) + half (z _) * c _ = t
    rw [hz]
    by_cases h0 : half (σ v) = 0
    · rw [h0, zero_mul, add_zero]
      simp only [mid, half] at *
      linarith
    · have hr : r ≠ 0 := by
        intro h
        rw [Real.sqrt_eq_zero hr0] at h
        exact h0 ((hhalf0 _ hw).2.2 ((hσJ v).2 (by nlinarith [norm_nonneg (v : ℂ)])))
      have : c ⟨e, mem_closedBall_zero_iff.2 he⟩ = s := by
        simp only [c, rad, hfl]
        simp [e, r, mul_div_cancel_left₀ s hr]
      rw [this]
      simp only [s, mul_div_cancel₀ _ h0]
      ring
  let Ψ : B → {p : ℂ × ℝ | p.1 ∈ cell J ∧ p.2 ∈ Icc (f p.1) (g p.1)} := fun x => ⟨Φ x, hmem x⟩
  have hbij : Function.Bijective Ψ := ⟨fun x y h => hinj (congrArg Subtype.val h),
    fun p => (hsurj p.1 p.2.1 p.2.2).imp fun x hx => Subtype.ext hx⟩
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨((hΦc.subtype_mk hmem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Ψ hbij)).symm, fun p => ?_⟩
  obtain ⟨x, rfl⟩ := hbij.2 p
  rw [show ((hΦc.subtype_mk hmem).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Ψ hbij)).symm (Ψ x) = x from
      (Equiv.ofBijective Ψ hbij).symm_apply_apply x]
  show (mid (z x) + half (z x) * c x = f (z x) ∨ mid (z x) + half (z x) * c x = g (z x)) ↔ _
  have hone : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 ↔
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = rad x ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith [(hball x).1, norm_nonneg (fl x)])]
    constructor <;> intro h
    · nlinarith [hsq x]
    · exact (sq_eq_one_iff.1 (by linarith [hsq x])).resolve_right
        fun e => by linarith [norm_nonneg (x : EuclideanSpace ℝ (Fin 3))]
  rw [hone]
  by_cases h0 : rad x = 0
  · have h₂ := (hball x).2
    rw [h0] at h₂ ⊢
    simp [mid, (hrad x).2 h0, abs_nonpos_iff.1 h₂,
      show f (z x) = g (z x) from sub_eq_zero.1 (by have := (hrad x).2 h0; simp [half] at this
                                                    linarith)]
  · have hh : half (z x) ≠ 0 := mt (hrad x).1 h0
    have : (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = rad x ^ 2 ↔ c x = -1 ∨ c x = 1 := by
      simp only [c, div_eq_iff h0, one_mul, neg_one_mul, sq_eq_sq_iff_eq_or_eq_neg]
      tauto
    rw [this]
    simp only [mid, half] at hh ⊢
    constructor
    · rintro (h | h)
      · left
        refine mul_left_cancel₀ hh ?_
        linarith
      · right
        refine mul_left_cancel₀ hh ?_
        linarith
    · rintro (h | h) <;> rw [h]
      · left; ring
      · right; ring

end SkeinStructure.Guts

end
