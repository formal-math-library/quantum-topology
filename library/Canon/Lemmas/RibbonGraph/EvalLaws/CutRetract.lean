/-
Retracting the finger of a mark: the diagram in which the two feet of a mark are joined by a cup
is moved to a diagram whose ribbon crosses the square of the mark.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Bridge
import Canon.Lemmas.RibbonGraph.EvalLaws.CupJoin
import Canon.Lemmas.RibbonGraph.EvalLaws.CutFinger
import Canon.Lemmas.RibbonGraph.EvalLaws.CutArc
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark
import Canon.Lemmas.RibbonGraph.Tail.Small
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### The time of the finger as a parameter -/

/-- A smooth function of the line with positive derivative that takes every value has a smooth
inverse, whose derivative is positive. -/
theorem exists_contDiff_inverse_of_deriv_pos {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hd : ∀ x, 0 < deriv T x) (hsurj : Function.Surjective T) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ (∀ x, S (T x) = x) ∧ (∀ y, T (S y) = y) ∧
      ∀ y, 0 < deriv S y := by
  have hmono : StrictMono T := strictMono_of_deriv_pos hd
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective T hsurj
  have hTd : ∀ x, HasDerivAt T (deriv T x) x := fun x =>
    (hT.differentiable (by simp) x).hasDerivAt
  have hS : ContDiff ℝ ∞ (e.toHomeomorph.symm : ℝ → ℝ) :=
    e.toHomeomorph.contDiff_symm_deriv (f' := deriv T) (fun x => (hd x).ne') hTd hT
  have h1 : ∀ x, e.toHomeomorph.symm (T x) = x := fun x => e.toHomeomorph.symm_apply_apply x
  have h2 : ∀ y, T (e.toHomeomorph.symm y) = y := fun y => e.toHomeomorph.apply_symm_apply y
  refine ⟨_, hS, h1, h2, fun y => ?_⟩
  have hSd : HasDerivAt (e.toHomeomorph.symm : ℝ → ℝ)
      (deriv (e.toHomeomorph.symm : ℝ → ℝ) y) y := (hS.differentiable (by simp) y).hasDerivAt
  have hc : HasDerivAt (fun y => T (e.toHomeomorph.symm y))
      (deriv T (e.toHomeomorph.symm y) * deriv (e.toHomeomorph.symm : ℝ → ℝ) y) y :=
    (hTd _).comp y hSd
  have hid : (fun y => T (e.toHomeomorph.symm y)) = id := funext h2
  rw [hid] at hc
  have h3 := hc.unique (hasDerivAt_id y)
  by_contra hneg
  push Not at hneg
  have := mul_nonpos_of_nonneg_of_nonpos (hd (e.toHomeomorph.symm y)).le hneg
  linarith

variable {d x p h d₂ p' b x' σ₁ σ₂ : ℝ}

/-- **The height parameter of the finger as a function of its time.** The time
`σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ` of the finger at the height parameter `σ` has a smooth
inverse `S`: it is the identity up to the time `σ₁` and the translation by `-2 * (h - b)` after
the time `σ₂ + 2 * (h - b)`, and its derivative does not vanish. -/
theorem exists_fingerTime_inverse (hF : IsFinger d x p h d₂ p' b) (h1 : σ₁ < σ₂) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Function.Injective S ∧
      (∀ t, S t + 2 * (h - b) * smoothStep σ₁ σ₂ (S t) = t) ∧
      (∀ t, t ≤ σ₁ → S t = t) ∧ (∀ t, σ₂ + 2 * (h - b) ≤ t → S t = t - 2 * (h - b)) ∧
      (∀ t, σ₁ ≤ t → σ₁ ≤ S t) ∧ (∀ t, t ≤ σ₂ + 2 * (h - b) → S t ≤ σ₂) ∧
      ∀ t, deriv S t ≠ 0 := by
  have hb : 0 < h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ → ℝ, T = fun σ => σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ :=
    ⟨_, rfl⟩
  have hT : ContDiff ℝ ∞ T := by
    rw [hTdef]
    exact contDiff_id.add (contDiff_const.mul (contDiff_smoothStep σ₁ σ₂))
  have hTd : ∀ σ, HasDerivAt T (1 + 2 * (h - b) * deriv (smoothStep σ₁ σ₂) σ) σ := by
    intro σ
    rw [hTdef]
    exact (hasDerivAt_id σ).add
      ((((contDiff_smoothStep σ₁ σ₂).differentiable (by simp)) σ).hasDerivAt.const_mul _)
  have hpos : ∀ σ, 0 < deriv T σ := by
    intro σ
    rw [(hTd σ).deriv]
    have := deriv_smoothStep_nonneg h1 σ
    nlinarith
  have hlo : ∀ σ, σ ≤ σ₁ → T σ = σ := by
    intro σ hσ
    rw [hTdef]
    simp only [smoothStep_of_le h1 hσ, mul_zero, add_zero]
  have hhi : ∀ σ, σ₂ ≤ σ → T σ = σ + 2 * (h - b) := by
    intro σ hσ
    rw [hTdef]
    simp only [smoothStep_of_ge h1 hσ, mul_one]
  have hsurj : Function.Surjective T := by
    intro t
    have hcont : Continuous T := hT.continuous
    have hmem : t ∈ Icc (T (min σ₁ t)) (T (max σ₂ (t - 2 * (h - b)))) := by
      rw [hlo _ (min_le_left _ _), hhi _ (le_max_left _ _)]
      exact ⟨min_le_right _ _, by linarith [le_max_right σ₂ (t - 2 * (h - b))]⟩
    have hle : min σ₁ t ≤ max σ₂ (t - 2 * (h - b)) :=
      (min_le_left _ _).trans (h1.le.trans (le_max_left _ _))
    obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc hle hcont.continuousOn hmem
    exact ⟨σ, hσ⟩
  obtain ⟨S, hS, hST, hTS, hS'⟩ := exists_contDiff_inverse_of_deriv_pos hT hpos hsurj
  have hmono : StrictMono T := strictMono_of_deriv_pos hpos
  have hSlo : ∀ t, t ≤ σ₁ → S t = t := fun t ht => by
    have := hST t
    rwa [hlo t ht] at this
  have hShi : ∀ t, σ₂ + 2 * (h - b) ≤ t → S t = t - 2 * (h - b) := fun t ht => by
    have := hST (t - 2 * (h - b))
    rwa [hhi _ (by linarith), sub_add_cancel] at this
  refine ⟨S, hS, fun t t' htt => ?_, fun t => ?_, hSlo, hShi, fun t ht => ?_, fun t ht => ?_,
    fun t => (hS' t).ne'⟩
  · rw [← hTS t, ← hTS t', htt]
  · have := hTS t
    rwa [hTdef] at this
  · by_contra hlt
    push Not at hlt
    have := hmono hlt
    rw [hTS t, hlo σ₁ le_rfl] at this
    linarith
  · by_contra hlt
    push Not at hlt
    have := hmono hlt
    rw [hTS t, hhi σ₂ le_rfl] at this
    linarith

/-- In the hairpin the finger is the cup between the columns `p` and `p'`, with its lowest point
at the height `b`. -/
theorem fingerCurve_of_abs_le (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {θ : ℝ}
    (hθ : |θ| ≤ d₂) :
    fingerCurve d x p h d₂ p' b x' (θ + (2 * h - b)) =
      ((p + p') / 2 + cupShift d₂ ((p' - p) / 2) θ, b + cupRise d₂ θ) := by
  have hθ' := abs_le.1 hθ
  have hge : h + d ≤ θ + (2 * h - b) := by
    linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  have hη : fingerHeight d h d₂ b (θ + (2 * h - b)) = b + cupRise d₂ θ := by
    rw [fingerHeight_of_ge' (x := x) (p := p) hF hge, add_sub_cancel_right]
    rfl
  have h1 : smoothStep (-d) d (θ + (2 * h - b) - h) = 1 :=
    smoothStep_of_ge (by linarith [hF.d_pos]) (by linarith)
  have hle : fingerHeight d h d₂ b (θ + (2 * h - b)) ≤ 1 / 3 := by
    rw [hη]
    have := cupRise_le_abs hF.d₂_pos θ
    linarith [hF.hairpin_neg]
  refine Prod.ext ?_ hη
  rw [fingerCurve_fst_of_le x p p' x' hle, h1, add_sub_cancel_right]
  simp only [hairpinShift]
  ring

/-! ### Windows of an affine parameter -/

/-- The parameters at which an affine function, strictly monotone or antitone on `[0, 1]`, takes
its values in two nested intervals between its values at the ends are two nested intervals. -/
theorem exists_window_affine {κ₀ κ t₁ t₂ t₃ t₄ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) (h0 : κ₀ < t₁ ∧ t₄ < κ₀ + κ ∨ κ₀ + κ < t₁ ∧ t₄ < κ₀) :
    ∃ a' a b b' : ℝ, 0 < a' ∧ a' < a ∧ b < b' ∧ b' < 1 ∧
      (∀ s, s ∈ Icc a' b' ↔ κ₀ + κ * s ∈ Icc t₁ t₄) ∧
      ∀ s, s ∈ Ioo a b ↔ κ₀ + κ * s ∈ Ioo t₂ t₃ := by
  rcases h0 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hκ : 0 < κ := by linarith
    refine ⟨(t₁ - κ₀) / κ, (t₂ - κ₀) / κ, (t₃ - κ₀) / κ, (t₄ - κ₀) / κ, div_pos (by linarith) hκ,
      div_lt_div_of_pos_right (by linarith) hκ, div_lt_div_of_pos_right (by linarith) hκ,
      (div_lt_one hκ).2 (by linarith), fun s => ?_, fun s => ?_⟩
    · rw [mem_Icc, mem_Icc, div_le_iff₀ hκ, le_div_iff₀ hκ]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    · rw [mem_Ioo, mem_Ioo, div_lt_iff₀ hκ, lt_div_iff₀ hκ]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  · have hκ : 0 < -κ := by linarith
    refine ⟨(κ₀ - t₄) / -κ, (κ₀ - t₃) / -κ, (κ₀ - t₂) / -κ, (κ₀ - t₁) / -κ,
      div_pos (by linarith) hκ, div_lt_div_of_pos_right (by linarith) hκ,
      div_lt_div_of_pos_right (by linarith) hκ, (div_lt_one hκ).2 (by linarith), fun s => ?_,
      fun s => ?_⟩
    · rw [mem_Icc, mem_Icc, div_le_iff₀ hκ, le_div_iff₀ hκ]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    · rw [mem_Ioo, mem_Ioo, div_lt_iff₀ hκ, lt_div_iff₀ hκ]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A A' A'' B : Boundary C} {W : Diagram A B}

/-! ### The legs of a mark -/

/-- A mark has two legs: one at its bottom base and one at its top base. -/
theorem IsMark.leg_eq {c : Fin W.graph.coupons} {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁)
    (i : Fin (W.graph.legs c false).length) (j : Fin (W.graph.legs c true).length)
    {ℓ : W.graph.Leg} (hℓ : ℓ.coupon = c) : ℓ = ⟨c, false, i⟩ ∨ ℓ = ⟨c, true, j⟩ := by
  obtain ⟨b, t, hb, ht, -⟩ := hm.exists_legs
  obtain ⟨c', top, k⟩ := ℓ
  obtain rfl : c' = c := hℓ
  have h1 : (W.graph.legs c' false).length = 1 := by rw [hb]; rfl
  have h2 : (W.graph.legs c' true).length = 1 := by rw [ht]; rfl
  cases top
  · left
    have : k = i := Fin.ext (by have := k.2; have := i.2; omega)
    rw [this]
  · right
    have : k = j := Fin.ext (by have := k.2; have := j.2; omega)
    rw [this]

/-! ### The chart of a tail on the square and the band -/

/-- A point of the rectangle of the band at a nonnegative height lies in the unit square. -/
theorem Tail.mem_unitSquare_of_mem_band {c : Fin W.graph.coupons} (T : W.Tail c) {q : ℝ × ℝ}
    (hq : q ∈ T.band) (h : 0 ≤ q.2) : q ∈ unitSquare := by
  obtain ⟨⟨h1, h2⟩, -, h4⟩ := hq
  exact ⟨⟨by linarith [T.column_pos], by linarith [T.column_lt]⟩, ⟨h, by linarith⟩⟩

namespace TailSystem

variable {τ : W.TailSystem}

/-- The chart of a coupon of a clear system of tails whose band, below the base of the coupon,
does not come back to the square of the coupon is injective on the unit square and the rectangle
of the band. -/
theorem IsClear.injOn_chart_region (hτ : τ.IsClear) (c : Fin W.graph.coupons)
    (hoff : ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ W.plaque c '' unitSquare) :
    InjOn (τ c).chart (τ c).region := by
  have key : ∀ q ∈ unitSquare, ∀ q' ∈ (τ c).band, (τ c).chart q = (τ c).chart q' → q = q' := by
    intro q hq q' hq' h
    rcases lt_or_ge q'.2 0 with h0 | h0
    · exact absurd ⟨q, hq, by rw [← h, (τ c).chart_eq_plaque hq]⟩ (hoff q' hq' h0)
    · have hq'' := (τ c).mem_unitSquare_of_mem_band hq' h0
      rw [(τ c).chart_eq_plaque hq, (τ c).chart_eq_plaque hq''] at h
      exact (W.plaque_injective c c q q' hq hq'' h).2
  intro q hq q' hq' h
  rcases hq with hq | hq <;> rcases hq' with hq' | hq'
  · rw [(τ c).chart_eq_plaque hq, (τ c).chart_eq_plaque hq'] at h
    exact (W.plaque_injective c c q q' hq hq' h).2
  · exact key q hq q' hq' h
  · exact (key q' hq' q hq h.symm).symm
  · exact hτ.injOn c (Or.inr hq) (Or.inr hq') h

/-- No point of a ribbon of the diagram lies over a part of the chart of a coupon of a clear
system of tails that stays below the height `2 / 3` and meets the base of the coupon only in the
band. -/
theorem IsClear.strand_notMem_image (hτ : τ.IsClear) {c : Fin W.graph.coupons}
    {R : Set (ℝ × ℝ)} (hR : R ⊆ (τ c).region) (hR2 : ∀ q ∈ R, q.2 ≤ 2 / 3)
    (hR0 : ∀ q ∈ R, q.2 ≤ 0 → q ∈ (τ c).band) (r : Fin W.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : W.strand r u ∉ (τ c).chart '' R := by
  rintro ⟨q, hq, h⟩
  rcases le_or_gt q.2 0 with h0 | h0
  · exact hτ.strand_notMem c r u hu ⟨q, hR0 q hq h0, h⟩
  · have hsq : q ∈ unitSquare := by
      rcases hR hq with h' | h'
      · exact h'
      · exact absurd h'.2.2 (not_le.2 h0)
    rw [(τ c).chart_eq_plaque hsq] at h
    obtain ⟨e, top, -, -, h2⟩ := W.strand_plaque r c u q hu hsq h.symm
    have h3 := hR2 q hq
    cases top
    · simp only [level, Bool.false_eq_true, if_false] at h2
      linarith
    · simp only [level, if_true] at h2
      linarith

/-- For small splicing widths no point of the arc of a splice lies over a compact part of the
chart of a coupon that no ribbon of the diagram meets. -/
theorem IsClear.eventually_splice_notMem_image (hτ : τ.IsClear) {c : Fin W.graph.coupons}
    {R : Set (ℝ × ℝ)} (hRc : IsCompact R) (hR : R ⊆ (τ c).region)
    (hR2 : ∀ q ∈ R, q.2 ≤ 2 / 3) (hR0 : ∀ q ∈ R, q.2 ≤ 0 → q ∈ (τ c).band) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ℓ : W.graph.Leg, ∀ t ∈ Icc 0 (2 * δ),
      τ.splice δ ℓ t ∉ (τ c).chart '' R := by
  rw [Filter.eventually_all]
  intro ℓ
  have hcl : IsClosed ((τ c).chart '' R) :=
    (hRc.image (τ c).chart_contDiff.continuous).isClosed
  have hP : W.legPath ℓ 0 ∉ (τ c).chart '' R := by
    rw [W.legPath_zero]
    exact hτ.strand_notMem_image hR hR2 hR0 _ (level_mem_Icc _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hP
  filter_upwards [τ.eventually_dist_splice_lt ℓ hε] with δ hδ t ht hmem
  exact hball (Metric.mem_ball.2 (hδ τ t ht)) hmem

/-- The continuation of a leg of another coupon does not pass over the chart of a coupon of a
clear system of tails whose bands, below the bases, do not meet the squares. -/
theorem IsClear.cont_notMem_image (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂, ∀ q ∈ (τ c₁).band, q.2 < 0 → (τ c₁).chart q ∉ W.plaque c₂ '' unitSquare)
    {c : Fin W.graph.coupons} {R : Set (ℝ × ℝ)} (hR : R ⊆ (τ c).region) {ℓ : W.graph.Leg}
    (hℓ : ℓ.coupon ≠ c) {t : ℝ} (ht : t ∈ Icc 0 (τ.lead ℓ)) :
    τ.cont ℓ t ∉ (τ c).chart '' R := by
  rintro ⟨q, hq, h⟩
  have hcore := τ.legCurve_mul_mem_core ℓ ht
  have hc : τ.cont ℓ t = (τ ℓ.coupon).chart (τ.legCurve ℓ (τ.legSpeed ℓ * t)) := rfl
  rcases hR hq with hq' | hq'
  · rw [(τ c).chart_eq_plaque hq', hc] at h
    have key : ∀ q' ∈ unitSquare, (τ ℓ.coupon).chart q' ≠ W.plaque c q := by
      intro q' h' he
      rw [(τ ℓ.coupon).chart_eq_plaque h'] at he
      exact hℓ (W.plaque_injective _ _ _ _ h' hq' he).1
    rcases τ.core_subset_region _ hcore with h' | h'
    · exact key _ h' h.symm
    · rcases lt_or_ge (τ.legCurve ℓ (τ.legSpeed ℓ * t)).2 0 with h0 | h0
      · exact hoff ℓ.coupon c _ h' h0 ⟨q, hq', h⟩
      · exact key _ ((τ ℓ.coupon).mem_unitSquare_of_mem_band h' h0) h.symm
  · exact Set.disjoint_left.1 (hτ.disjoint c ℓ.coupon (Ne.symm hℓ)) ⟨q, hq', rfl⟩
      ⟨_, hcore, by rw [h]; rfl⟩

/-! ### The ribbons of the cut diagram near the feet -/

variable (τ)

/-- The parameter of the cut ribbon of a leg at which the ribbon, run from its foot at the speed
`legSpeed ℓ * cutScale`, has covered the height `z`, in the time after the ribbon has reached
the coupon. -/
theorem cutParam_fromBottom (ℓ : W.graph.Leg) (z : ℝ) :
    τ.cutParam (W.graph.legEnd ℓ).1 (level (W.graph.legEnd ℓ).2 -
        outward (W.graph.legEnd ℓ).2 * (z / (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1))) =
      level (W.graph.legEnd ℓ).2 +
        outward (W.graph.legEnd ℓ).2 * (τ.lead ℓ - z / τ.legSpeed ℓ) := by
  have hsp := τ.legSpeed_pos ℓ
  have hk := τ.cutScale_pos (W.graph.legEnd ℓ).1
  have hL : τ.endLead ((W.graph.legEnd ℓ).1, (W.graph.legEnd ℓ).2) = τ.lead ℓ :=
    τ.endLead_legEnd ℓ
  rw [τ.cutParam_eq _ (W.graph.legEnd ℓ).2, hL]
  field_simp
  ring

/-- A point of a ribbon of the cut diagram is a point of the ribbon of the diagram, or a point
after the time `0` of the spliced curve of a leg of the ribbon; the framings correspond. -/
theorem cutStrand_cases {δ : ℝ} (hδ : 0 < δ) (r : Fin W.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ u ∈ Icc (0 : ℝ) 1, τ.cutStrand δ r s = W.strand r u ∧
        τ.cutFraming δ r s = W.framing r u) ∨
      ∃ ℓ : W.graph.Leg, (W.graph.legEnd ℓ).1 = r ∧ ∃ t ∈ Ioc 0 (τ.lead ℓ),
        τ.cutParam r s = level (W.graph.legEnd ℓ).2 + outward (W.graph.legEnd ℓ).2 * t ∧
        τ.cutStrand δ r s = τ.splice δ ℓ t ∧ τ.cutFraming δ r s = τ.spliceFrame δ ℓ t := by
  rcases τ.cutPath_cases r (τ.cutParam_mem r hs) with hu | ⟨ℓ, hℓ, t, ht, hut⟩
  · exact Or.inl ⟨_, hu, τ.cutPath_eq_strand hδ r (by linarith [hu.1]) (by linarith [hu.2]),
      τ.cutFramePath_eq_framing hδ r (by linarith [hu.1]) (by linarith [hu.2])⟩
  · refine Or.inr ⟨ℓ, hℓ, t, ht, hut, ?_, ?_⟩
    · subst hℓ
      show τ.cutPath δ _ (τ.cutParam _ s) = _
      rw [hut, τ.cutPath_eq_splice hδ ℓ (by linarith [ht.1])]
    · subst hℓ
      show τ.cutFramePath δ _ (τ.cutParam _ s) = _
      rw [hut, τ.cutFramePath_eq_spliceFrame hδ ℓ (by linarith [ht.1])]

/-- **A point of a cut ribbon over the chart of a coupon lies on the continuation of a leg of
that coupon.** Let the tails be clear with their bands off the squares, let `R` be a part of the
chart of the coupon `c` that stays below the height `2 / 3` and meets the base only in the band,
and let no arc of a splice pass over `R`. Then a point of a ribbon of the cut diagram that lies
over `R` is a point of the continuation of a leg of `c`, after the splice. -/
theorem IsClear.exists_leg_of_cutStrand_mem (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂, ∀ q ∈ (τ c₁).band, q.2 < 0 → (τ c₁).chart q ∉ W.plaque c₂ '' unitSquare)
    {c : Fin W.graph.coupons} {R : Set (ℝ × ℝ)} (hR : R ⊆ (τ c).region)
    (hR2 : ∀ q ∈ R, q.2 ≤ 2 / 3) (hR0 : ∀ q ∈ R, q.2 ≤ 0 → q ∈ (τ c).band) {δ : ℝ}
    (hδ : 0 < δ)
    (hsp : ∀ ℓ : W.graph.Leg, ∀ t ∈ Icc 0 (2 * δ), τ.splice δ ℓ t ∉ (τ c).chart '' R)
    (r : Fin W.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hmem : τ.cutStrand δ r s ∈ (τ c).chart '' R) :
    ∃ ℓ : W.graph.Leg, ℓ.coupon = c ∧ (W.graph.legEnd ℓ).1 = r ∧ ∃ t ∈ Ioc (2 * δ) (τ.lead ℓ),
      τ.cutParam r s = level (W.graph.legEnd ℓ).2 + outward (W.graph.legEnd ℓ).2 * t := by
  rcases τ.cutStrand_cases hδ r hs with ⟨u, hu, hE, -⟩ | ⟨ℓ, hℓ, t, ht, hpar, hE, -⟩
  · rw [hE] at hmem
    exact absurd hmem (hτ.strand_notMem_image hR hR2 hR0 r hu)
  · rw [hE] at hmem
    rcases le_or_gt t (2 * δ) with h2 | h2
    · exact absurd hmem (hsp ℓ t ⟨ht.1.le, h2⟩)
    · rw [τ.splice_of_ge hδ ℓ h2.le] at hmem
      by_cases hc : ℓ.coupon = c
      · exact ⟨ℓ, hc, hℓ, t, ⟨h2, ht.2⟩, hpar⟩
      · exact absurd hmem (hτ.cont_notMem_image hoff hR hc ⟨ht.1.le, ht.2⟩)

end TailSystem

/-! ### The joined ribbon in the chart of the mark -/

/-- **The joined ribbon is a finger in a chart.** Let the two ribbons of a site for a cup be,
near their feet, the images under a chart `K` of a turn onto the column `p` and of a shift onto
the column `p'`, read backwards from the bottom face, where the chart is the standard chart of
the foot of a band below the height `margin`. Then the joined ribbon is the image under `K` of
the finger with the hairpin at the height `z₀ - depth`, and its framing is the normal vector of
the chart. -/
theorem IsCupSite.joinCurve_eq_chart_fingerCurve {G : Diagram A' B}
    {ρ₁ ρ₂ : Fin G.graph.ribbons} {e₁ e₂ : Bool} {c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ}
    (hS : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d) {K : ℝ × ℝ → ℝ × ℝ × ℝ}
    {dt x p h p' x' depth shift margin L₀ L₁ : ℝ} (hF : IsFinger dt x p h d p' (z₀ - depth))
    (hy₁ : y₁ = shift + p) (hy₂ : y₂ = shift + p') (hz₁ : z₁ < margin)
    (hfoot : ∀ q : ℝ × ℝ, q.2 < margin - depth → K q = (1 / 2, shift + q.1, q.2 + depth))
    (hfootN : ∀ q : ℝ × ℝ, q.2 < margin - depth → chartNormal K q = (1, 0, 0))
    (hlo : ∀ z ≤ L₀, G.fromBottom ρ₁ e₁ c₁ z = K (turnCurve dt x p h (2 * h + depth - z)) ∧
      G.frameFromBottom ρ₁ e₁ c₁ z = chartNormal K (turnCurve dt x p h (2 * h + depth - z)))
    (hhi : ∀ z ≤ L₁, G.fromBottom ρ₂ e₂ c₂ z = K (shiftCurve x' p' (1 + depth - z)) ∧
      G.frameFromBottom ρ₂ e₂ c₂ z = chartNormal K (shiftCurve x' p' (1 + depth - z)))
    {θ : ℝ} (h1 : z₀ - L₀ ≤ θ) (h2 : θ ≤ L₁ - z₀) :
    G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d θ =
        K (fingerCurve dt x p h d p' (z₀ - depth) x' (θ + (2 * h - (z₀ - depth)))) ∧
      G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d θ =
        chartNormal K (fingerCurve dt x p h d p' (z₀ - depth) x' (θ + (2 * h - (z₀ - depth)))) := by
  have hd := hS.d_pos
  rcases le_or_gt θ (-d) with h3 | h3
  · have e : fingerCurve dt x p h d p' (z₀ - depth) x' (θ + (2 * h - (z₀ - depth))) =
        turnCurve dt x p h (2 * h + depth - (z₀ - θ)) := by
      rw [fingerCurve_of_le hF x' (by linarith)]
      congr 1
      ring
    rw [hS.joinCurve_of_le h3, hS.joinFrame_of_le h3, e]
    exact hlo _ (by linarith)
  rcases le_or_gt d θ with h4 | h4
  · have e : fingerCurve dt x p h d p' (z₀ - depth) x' (θ + (2 * h - (z₀ - depth))) =
        shiftCurve x' p' (1 + depth - (z₀ + θ)) := by
      rw [fingerCurve_of_ge hF x' (by linarith)]
      congr 1
      ring
    rw [hS.joinCurve_of_ge h4, hS.joinFrame_of_ge h4, e]
    exact hhi _ (by linarith)
  · have habs : |θ| ≤ d := abs_le.2 ⟨h3.le, h4.le⟩
    have habs' : |θ| ≤ z₁ - z₀ := habs.trans (by linarith [hS.lt_z₁])
    have hrise := cupRise_le_abs hd θ
    have hq : (((p + p') / 2 + cupShift d ((p' - p) / 2) θ, z₀ - depth + cupRise d θ) :
        ℝ × ℝ).2 < margin - depth := by
      show z₀ - depth + cupRise d θ < margin - depth
      linarith [hS.lt_z₁]
    rw [hS.joinCurve_of_abs_le habs', hS.joinFrame_of_abs_le habs',
      fingerCurve_of_abs_le hF x' habs, hfoot _ hq, hfootN _ hq, cupPoint, hy₁, hy₂]
    refine ⟨Prod.ext rfl (Prod.ext ?_ ?_), rfl⟩
    · show (shift + p + (shift + p')) / 2 + cupShift d ((shift + p' - (shift + p)) / 2) θ =
        shift + ((p + p') / 2 + cupShift d ((p' - p) / 2) θ)
      have e : (shift + p' - (shift + p)) / 2 = (p' - p) / 2 := by ring
      rw [e]
      ring
    · show z₀ + cupRise d θ = z₀ - depth + cupRise d θ + depth
      ring

/-! ### Retracting a finger -/

/-- **Retracting a finger.** Let `E` be a diagram without coupons between centred boundaries
whose ribbon `ρ₀`, on the parameters `s` at which the affine time `κ₀ + κ * s` lies in
`[t₁, t₄]`, is the image of a finger under the chart of a tail, framed by the normal vector of
the chart; the finger lies in the unit square and the rectangle of the band, where the chart is
injective. If no other part of the diagram lies over the region of the chart swept by the
retraction of the finger, there is a diagram with the same graph and colours, whose tangles are
fixed-end isotopic to those of `E`, in which the finger is replaced by the path `chordCol`
across the unit square, run by its height `S (κ₀ + κ * s)`. -/
theorem exists_retract_of_finger (hA'' : A''.IsCentred) (hB : B.IsCentred) (E : Diagram A'' B)
    (h0 : E.graph.coupons = 0) (ρ₀ : Fin E.graph.ribbons) (hρ₀ : E.graph.annular ρ₀ = false)
    {c : Fin W.graph.coupons} (T : W.Tail c) (hKinj : InjOn T.chart T.region)
    {dt x p h d p' b x' w : ℝ} (hF : IsFinger dt x p h d p' b) (hdt : 2 * dt ≤ h)
    (hw : 0 < w) (hwx : w ≤ x) (hwx' : w ≤ x') (hx'1 : x' < 1)
    (hp : T.column - T.halfWidth ≤ p) (hp' : p' + w ≤ T.column + T.halfWidth)
    (hb : -T.depth < b) {κ₀ κ t₁ t₄ : ℝ} (ht₁ : 0 < t₁) (ht₁' : t₁ < dt / 4)
    (ht₄ : 2 / 3 + 2 * (h - b) < t₄) (ht₄' : t₄ < 1 + 2 * (h - b))
    (hκ : κ₀ < t₁ ∧ t₄ < κ₀ + κ ∨ κ₀ + κ < t₁ ∧ t₄ < κ₀)
    (hstrand : ∀ s, κ₀ + κ * s ∈ Icc t₁ t₄ →
      E.strand ρ₀ s = T.chart (fingerCurve dt x p h d p' b x' (κ₀ + κ * s)) ∧
      E.framing ρ₀ s = chartNormal T.chart (fingerCurve dt x p h d p' b x' (κ₀ + κ * s)))
    (hclear : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
        Icc p (p' + w) ×ˢ Icc b (2 / 3),
      E.strand r s = T.chart q → r = ρ₀ ∧ κ₀ + κ * s ∈ Icc t₁ t₄) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ StrictMono S ∧ (∀ t, t ≤ dt / 4 → S t = t) ∧
      (∀ t, dt / 2 + 2 * (h - b) ≤ t → S t = t - 2 * (h - b)) ∧ (∀ t, 0 < deriv S t) ∧
      ∃ (Y : Diagram A'' B) (hY : Y.HasStrands E.graph
          (fun r s => E.strand r s + if r = ρ₀ then
            T.chart (chordCol x x' (S (κ₀ + κ * s)), S (κ₀ + κ * s)) -
              T.chart (fingerCurve dt x p h d p' b x' (κ₀ + κ * s)) else 0)
          (fun r s => E.framing r s + if r = ρ₀ then
            chartNormal T.chart (chordCol x x' (S (κ₀ + κ * s)), S (κ₀ + κ * s)) -
              chartNormal T.chart (fingerCurve dt x p h d p' b x' (κ₀ + κ * s)) else 0)),
        (∀ r, Y.colouring.ribbon (hY.ribbon r) = E.colouring.ribbon r) ∧
        ∀ {n k : ℕ} {T₁ T₂ : FramedTangleB n k}, E.IsTangle T₁ → Y.IsTangle T₂ →
          T₁.FixedEndIsotopic T₂ := by
  have hdt0 := hF.d_pos
  have hbh : 0 < h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  have h12 : dt / 4 < dt / 2 := by linarith
  have h2 : dt / 2 ≤ h - dt := by linarith
  have hσ0 : (0 : ℝ) ≤ dt / 4 := by linarith
  have hh3 := hF.h_lt
  obtain ⟨S, hS, hSinj, hTS, hSlo, hShi, -, -, hSd⟩ := exists_fingerTime_inverse hF h12
  have hSmono : StrictMono S := by
    intro t t' hlt
    by_contra hc
    push Not at hc
    rcases hc.eq_or_lt with he | hl
    · have := hSinj he
      linarith
    · have := fingerTime_lt hF h12 hl
      rw [hTS t', hTS t] at this
      linarith
  have hSpos : ∀ t, 0 < deriv S t := fun t =>
    lt_of_le_of_ne hSmono.monotone.deriv_nonneg (hSd t).symm
  obtain ⟨a', a, b₁, b', ha', haa, hbb, hb', hIcc, hIoo⟩ :=
    exists_window_affine (t₂ := dt / 4) (t₃ := 2 / 3 + 2 * (h - b)) ht₁' (by linarith) ht₄ hκ
  have hκne : κ ≠ 0 := by
    rcases hκ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ne_of_gt (by linarith)
    · exact ne_of_lt (by linarith)
  obtain ⟨ε, hε, hεw⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (h - b) ≤ w :=
    ⟨w / (h - b), div_pos hw hbh, (div_mul_cancel₀ w hbh.ne').le⟩
  obtain ⟨cf, hcf⟩ : ∃ cf : ℝ × ℝ → ℝ × ℝ, cf = fun z =>
      fingerFamily ε dt x p h d p' b x' (dt / 4) (dt / 2) (z.1, S (κ₀ + κ * z.2)) := ⟨_, rfl⟩
  have hcfs : ContDiff ℝ ∞ cf := by
    rw [hcf]
    exact (contDiff_fingerFamily ε dt x p h d p' b x' (dt / 4) (dt / 2)).comp
      (contDiff_fst.prodMk (hS.comp (contDiff_const.add (contDiff_const.mul contDiff_snd))))
  have hc0 : ∀ s, cf (0, s) = fingerCurve dt x p h d p' b x' (κ₀ + κ * s) := by
    intro s
    rw [hcf]
    simp only
    rw [fingerFamily_zero, fingerStart, hTS]
  have hc1 : ∀ s, cf (1, s) = (chordCol x x' (S (κ₀ + κ * s)), S (κ₀ + κ * s)) := by
    intro s
    rw [hcf]
    simp only
    rw [fingerFamily_one]
    rfl
  -- the region swept by the retraction
  have hx1 : x < 1 := by linarith [hF.x_lt, hF.p_lt, T.column_lt]
  have hRreg : Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
      Icc p (p' + w) ×ˢ Icc b (2 / 3) ⊆ T.region := by
    rintro q (⟨⟨h3, h4⟩, h5, h6⟩ | ⟨⟨h3, h4⟩, h5, h6⟩)
    · refine Or.inl ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
      · have := le_min hwx hwx'
        linarith
      · exact h4.trans (max_le (by linarith [T.column_lt]) hx'1.le)
    · rcases le_or_gt 0 q.2 with h7 | h7
      · exact Or.inl ⟨⟨by linarith [T.column_pos], by linarith [T.column_lt]⟩, h7, by linarith⟩
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith, h7.le⟩
  have hmem : ∀ u s, κ₀ + κ * s ∈ Icc (dt / 4) (2 / 3 + 2 * (h - b)) → cf (u, s) ∈
      Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
        Icc p (p' + w) ×ˢ Icc b (2 / 3) := by
    intro u s hs
    have e1 : dt / 4 ≤ S (κ₀ + κ * s) := by
      rw [← hSlo (dt / 4) le_rfl]
      exact hSmono.monotone hs.1
    have e2 : S (κ₀ + κ * s) ≤ 2 / 3 := by
      have := hSmono.monotone hs.2
      rw [hShi (2 / 3 + 2 * (h - b)) (by linarith)] at this
      linarith
    rw [hcf]
    exact fingerFamily_mem hF x' hε.le hεw hσ0 h12 h2 ⟨e1, e2⟩
  have hcfreg : ∀ u s, κ₀ + κ * s ∈ Icc t₁ t₄ → cf (u, s) ∈ T.region := by
    intro u s hs
    rcases le_or_gt (κ₀ + κ * s) (dt / 4) with h3 | h3
    · rw [hcf]
      simp only
      rw [hSlo _ h3, fingerFamily_of_le hF ε x' u h12 h2 h3]
      exact Or.inl ⟨⟨by linarith, hx1.le⟩, by linarith [hs.1], by linarith⟩
    rcases le_or_gt (2 / 3 + 2 * (h - b)) (κ₀ + κ * s) with h4 | h4
    · have e := hShi _ (show dt / 2 + 2 * (h - b) ≤ κ₀ + κ * s by linarith)
      have e' : 2 / 3 ≤ S (κ₀ + κ * s) := by
        rw [e]
        linarith
      rw [hcf]
      simp only
      rw [fingerFamily_of_ge hF ε x' u hσ0 h12 h2 e', e]
      exact Or.inl ⟨⟨by linarith, hx'1.le⟩, by linarith, by linarith [hs.2]⟩
    · exact hRreg (hmem u s ⟨h3.le, h4.le⟩)
  obtain ⟨Y, hY, hcol, hiso⟩ := exists_fixedEndIsotopic_of_chartFamily hA'' hB E h0 ρ₀ hρ₀
    T.chart_contDiff hcfs ha' haa hbb hb'
    (fun s hs => by rw [hc0]; exact (hstrand s ((hIcc s).1 hs)).1)
    (fun s hs => by rw [hc0]; exact (hstrand s ((hIcc s).1 hs)).2)
    (fun u _ s hs => by
      have hτ : κ₀ + κ * s ∉ Ioo (dt / 4) (2 / 3 + 2 * (h - b)) := fun h' => hs ((hIoo s).2 h')
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hτ
      rcases hτ with h3 | h3
      · rw [hcf]
        simp only
        rw [hSlo _ h3, fingerFamily_of_le hF ε x' u h12 h2 h3,
          fingerFamily_of_le hF ε x' 0 h12 h2 h3]
      · have e := hShi _ (show dt / 2 + 2 * (h - b) ≤ κ₀ + κ * s by linarith)
        have e' : 2 / 3 ≤ S (κ₀ + κ * s) := by
          rw [e]
          linarith
        rw [hcf]
        simp only
        rw [fingerFamily_of_ge hF ε x' u hσ0 h12 h2 e', fingerFamily_of_ge hF ε x' 0 hσ0 h12 h2 e'])
    (fun u _ s _ s' _ he => by
      rw [hcf] at he
      have e1 := hSinj (fingerFamily_injective hF x' hε h12 he)
      have e2 : κ * s = κ * s' := by linarith
      exact mul_left_cancel₀ hκne e2)
    (fun u _ s _ => by
      have hg : HasDerivAt (fun σ => fingerFamily ε dt x p h d p' b x' (dt / 4) (dt / 2) (u, σ))
          (deriv (fun σ => fingerFamily ε dt x p h d p' b x' (dt / 4) (dt / 2) (u, σ))
            (S (κ₀ + κ * s))) (S (κ₀ + κ * s)) :=
        (((contDiff_fingerFamily ε dt x p h d p' b x' (dt / 4) (dt / 2)).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _).hasDerivAt
      have hl : HasDerivAt (fun s : ℝ => κ₀ + κ * s) κ s := by
        simpa using ((hasDerivAt_id s).const_mul κ).const_add κ₀
      have hh : HasDerivAt (fun s => S (κ₀ + κ * s)) (deriv S (κ₀ + κ * s) * κ) s :=
        (hS.differentiable (by simp) _).hasDerivAt.comp s hl
      have hcomp := hg.scomp s hh
      have e : (fun s => cf (u, s)) = (fun σ => fingerFamily ε dt x p h d p' b x' (dt / 4)
          (dt / 2) (u, σ)) ∘ fun s => S (κ₀ + κ * s) := by
        rw [hcf]
        rfl
      rw [e, hcomp.deriv]
      exact smul_ne_zero (mul_ne_zero (hSd _) hκne)
        (deriv_fingerFamily_ne_zero hF x' hε h12 u _))
    (fun u _ => hKinj.mono (by
      rintro _ ⟨s, hs, rfl⟩
      exact hcfreg u s ((hIcc s).1 hs)))
    (fun u _ s hs => T.chart_immersion _ (hcfreg u s ((hIcc s).1 hs)))
    (fun u _ s hs => by
      have hτ := (hIoo s).1 hs
      rcases hmem u s ⟨hτ.1.le, hτ.2.le⟩ with ⟨⟨h3, h4⟩, h5, h6⟩ | ⟨⟨h3, h4⟩, h5, h6⟩
      · have hsq : cf (u, s) ∈ unitSquare := by
          refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
          · have := le_min hwx hwx'
            linarith
          · exact h4.trans (max_le (by linarith [T.column_lt]) hx'1.le)
        rw [T.chart_eq_plaque hsq]
        exact W.plaque_mem_openCube c _ hsq
      · rcases le_or_gt 0 (cf (u, s)).2 with h7 | h7
        · have hsq : cf (u, s) ∈ unitSquare :=
            ⟨⟨by linarith [T.column_pos], by linarith [T.column_lt]⟩, h7, by linarith⟩
          rw [T.chart_eq_plaque hsq]
          exact W.plaque_mem_openCube c _ hsq
        · exact T.chart_mem_openCube _ ⟨⟨by linarith, by linarith⟩, by linarith, h7.le⟩
            (by linarith))
    (fun u _ s hs r s' hs' he => by
      have hτ := (hIoo s).1 hs
      obtain ⟨h3, h4⟩ := hclear r s' hs' _ (hmem u s ⟨hτ.1.le, hτ.2.le⟩) he
      exact ⟨h3, (hIcc s').2 h4⟩)
  refine ⟨S, hS, hSmono, hSlo, hShi, hSpos, Y, ⟨hY.1, fun r t => ⟨?_, ?_⟩⟩, hcol, hiso⟩
  · rw [(hY.2 r t).1]
    simp only [hc1, hc0]
  · rw [(hY.2 r t).2]
    simp only [hc1, hc0]

end Diagram

end RibbonGraphB
