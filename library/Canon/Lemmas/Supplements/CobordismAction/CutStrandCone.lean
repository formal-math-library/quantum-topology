import Canon.Lemmas.Supplements.CobordismAction.CutBeadCone
import Canon.Lemmas.Supplements.CobordismAction.CutGraphs
import Canon.Lemmas.Supplements.CobordismAction.FillGraph

/-!
# The strands of the cut region near the beads

Near the beads the strands of the cut region are the products of the beads with the cones on the
singular points of their links.

## Main results

* `Supplements.mem_cutGraphs_two_iff_bead`: the cones.
-/

open scoped ContDiff Topology
open Bundle CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-- Near a bead the vector of the curve is radial. -/
theorem smul_deriv_strandCurve (v : GapStrand len) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) {r x : ℝ}
    (h₀ : -1 < r) (h₁ : r < 1) (hx : x ^ 2 = 1) :
    (Real.exp r / 100 * x) • deriv (strandCurve v) (σ + Real.exp r / 100 * x) =
      (Pi.single 0 1, 0) := by
  have h : HasDerivAt (fun r => strandCurve v (σ + Real.exp r / 100 * x))
      ((Real.exp r / 100 * x) • deriv (strandCurve v) (σ + Real.exp r / 100 * x)) r :=
    (hasDerivAt_strandCurve v _).differentiableAt.hasDerivAt.scomp r
      ((((Real.hasDerivAt_exp r).div_const 100).mul_const x).const_add σ)
  have h' : HasDerivAt (fun r : ℝ => ((![r, 0, 0, 0, 0, 0, x], strandPoint v σ) :
      (Fin 7 → ℝ) × (Fin 3 → ℝ))) (Pi.single 0 1, 0) r := by
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_const r _)
    fin_cases i
    exacts [hasDerivAt_id r, hasDerivAt_const r _, hasDerivAt_const r _, hasDerivAt_const r _,
      hasDerivAt_const r _, hasDerivAt_const r _, hasDerivAt_const r _]
  refine h.unique (h'.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds (show r ∈ Set.Ioo (-1) 1 from ⟨h₀, h₁⟩)] with r' hr'
  exact strandCurve_add v hσ hr'.2 (by rw [lowerRise_eq_zero hr'.1.le, zero_pow two_ne_zero,
    zero_add, hx])

/-- The value of the framing of a strand at the radial vectors near a bead. -/
theorem strandRegionFrame_bead (v : GapStrand len) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) (y : Fin 7 → ℝ)
    (b : ℝ) : strandRegionFrame y (strandPoint v σ) (Pi.single 0 b, 0) = !₂[y 6 * b] := by
  have h := congrFun (gapVector_strandPoint v hσ)
  have h₀ : gapOffset (strandPoint v σ 0) = 0 := h 0
  have h₁ : gapOffset (strandPoint v σ 1) = 0 := h 1
  have h₂ : gapOffset (strandPoint v σ 2) = 0 := h 2
  have hs : strandWeight (strandPoint v σ) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [h₀, h₁]; norm_num)
  have hb : beadWeight (strandPoint v σ) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [h₂]; norm_num)
  ext d
  fin_cases d
  show (1 - strandWeight (strandPoint v σ) * beadWeight (strandPoint v σ)) * 0 +
    strandWeight (strandPoint v σ) * beadWeight (strandPoint v σ) * (0 + b * y 6) = y 6 * b
  rw [hs, hb]
  ring

/-- The framed strands near the beads. -/
theorem mem_cutGraphs_two_iff_of_lt {z : (gapDatum len).toShape.Graph 2 l} (hz : z.1.1.1 0 < 1) :
    z ∈ cutGraphs len l 2 ↔ ∃ (v : GapStrand len) (σ x a b : ℝ),
      (σ = 2 ∧ x = -1 ∨ σ = -2 ∧ x = 1) ∧ 0 ≤ a ∧
      (extendZero 7 ![a, 0, 0, 0, 0, 0, x], strandPoint v σ) = (z.1.1.1, z.1.1.2.1) ∧
      (extendZero 7 (Pi.single 0 b), 0) = z.1.2 ∧
      (⟨WithTopology.toTopology ⊥ v, !₂[x * b]⟩ : TotalSpace _ _) = z.2 := by
  rw [mem_cutGraphs_two_iff]
  constructor
  · rintro ⟨v, t, c, ht, h₀, h₁, h₂, h₃⟩
    have hz' : (strandCurve v t).1 0 < 1 := by
      rw [← congrFun (congrArg Prod.fst h₁) 0] at hz
      exact hz
    obtain ⟨σ, r, x, hσ, hr, hx, rfl⟩ := exists_eq_of_strandCurve_lt v ht hz'
    have hσ' : σ = 2 ∨ σ = -2 := hσ.imp And.left And.left
    have e := strandCurve_add v hσ' hr hx
    rw [e] at h₀ h₁ h₃
    have hr₀ : 0 ≤ r := h₀
    have hx : x ^ 2 = 1 := by
      rwa [lowerRise_eq_zero (by linarith), zero_pow two_ne_zero, zero_add] at hx
    have hk : Real.exp r / 100 * x ≠ 0 := mul_ne_zero (by positivity) fun h => by simp [h] at hx
    have hd : c • deriv (strandCurve v) (σ + Real.exp r / 100 * x) =
        (Pi.single 0 (c / (Real.exp r / 100 * x)), 0) := by
      rw [← div_mul_cancel₀ c hk, mul_smul, smul_deriv_strandCurve v hσ' (by linarith) hr hx,
        div_mul_cancel₀ c hk]
      refine Prod.ext ?_ (smul_zero _)
      rw [Prod.smul_mk, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine ⟨v, σ, x, r, c / (Real.exp r / 100 * x), ?_, hr₀, h₁, ?_, ?_⟩
    · rcases sq_eq_one_iff.1 hx with rfl | rfl
      · exact Or.inr ⟨(hσ.resolve_left fun h => by linarith [h.2]).1, rfl⟩
      · exact Or.inl ⟨(hσ.resolve_right fun h => by linarith [h.2]).1, rfl⟩
    · rw [← h₂, hd]
    · rw [← h₃, hd, strandRegionFrame_bead v hσ']
      rfl
  · rintro ⟨v, σ, x, a, b, hσx, ha, h₁, h₂, h₃⟩
    have hσ : σ = 2 ∧ x < 0 ∨ σ = -2 ∧ 0 < x := by
      rcases hσx with ⟨h, rfl⟩ | ⟨h, rfl⟩
      exacts [Or.inl ⟨h, by norm_num⟩, Or.inr ⟨h, one_pos⟩]
    have hσ' : σ = 2 ∨ σ = -2 := hσ.imp And.left And.left
    have hx : x ^ 2 = 1 := sq_eq_one_iff.2 (hσx.symm.imp And.right And.right)
    have ha₁ : a < 1 := by
      rw [← congrFun (congrArg Prod.fst h₁) 0] at hz
      exact hz
    have hl : lowerRise a ^ 2 + x ^ 2 = 1 := by
      rw [lowerRise_eq_zero (by linarith), zero_pow two_ne_zero, zero_add, hx]
    have e := strandCurve_add v hσ' ha₁ hl
    have hd : (b * (Real.exp a / 100 * x)) • deriv (strandCurve v) (σ + Real.exp a / 100 * x) =
        (Pi.single 0 b, 0) := by
      rw [mul_smul, smul_deriv_strandCurve v hσ' (by linarith) ha₁ hx]
      refine Prod.ext ?_ (smul_zero _)
      rw [Prod.smul_mk, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine ⟨v, σ + Real.exp a / 100 * x, b * (Real.exp a / 100 * x), add_mem_Ioo hσ ha₁ hl, ?_, ?_,
      ?_, ?_⟩
    · rw [e]
      exact ha
    · rw [e]
      exact h₁
    · rw [hd]
      exact h₂
    · rw [hd, e, strandRegionFrame_bead v hσ']
      exact h₃

/-- The radial vector at a bead. -/
theorem single_add_linkEmb_zero (b : ℝ) :
    (Pi.single 0 b + linkEmb 3 2 0 : ℕ → ℝ) = extendZero 7 (Pi.single 0 b) := by
  rw [show (0 : ℕ → ℝ) = extendZero 6 0 from funext fun p => by simp [extendZero],
    single_add_linkEmb_bead, extend_val_eq_extendZero]
  refine congrArg (extendZero 7) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The ends of a strand in the strand region are the beads on it. -/
theorem exists_beadPoint_eq_strandPoint {v : GapStrand len} {σ x : ℝ}
    (hσ : σ = 2 ∧ x = -1 ∨ σ = -2 ∧ x = 1) (hq : strandPoint v σ ∈ labelledRegion len) :
    ∃ e : GapBead len, beadPoint e = strandPoint v σ ∧
      v = if x < 0 then (e.1, e.2.castSucc) else (e.1, e.2.succ) := by
  obtain ⟨e, he⟩ := exists_beadPoint_eq (gapVector_strandPoint v (hσ.imp And.left And.left)) hq
  have h₁ : v.1 = e.1 := Prod.ext (Fin.ext (eq_of_four_mul_eq (congrFun he 0)).symm)
    (Fin.ext (eq_of_four_mul_eq (congrFun he 1)).symm)
  have h₂ : 4 * ((e.2 : ℕ) : ℝ) = 4 * ((v.2 : ℕ) : ℝ) - 2 + σ := congrFun he 2
  refine ⟨e, he, ?_⟩
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos (by norm_num)]
    exact Prod.ext h₁ (Fin.ext (eq_of_four_mul_eq (by
      rw [Fin.val_castSucc]
      linarith)))
  · rw [if_neg (by norm_num)]
    refine Prod.ext h₁ (Fin.ext (eq_of_four_mul_eq ?_))
    rw [Fin.val_succ]
    push_cast
    linarith

/-- **Near the beads the strands are the cones** on the singular points of the links. -/
theorem mem_cutGraphs_two_iff_bead {z : (gapDatum len).toShape.Graph 2 l} (hz : z.1.1.1 0 < 1)
    (hq : z.1.1.2.1 ∈ labelledRegion len) :
    z ∈ cutGraphs len l 2 ↔ z ∈ (gapDatum len).toShape.coneGraph 2 2 (cutGraphs len l 3) := by
  rw [mem_cutGraphs_two_iff_of_lt hz]
  constructor
  · obtain ⟨⟨⟨y, p, s⟩, w⟩, φ⟩ := z
    rintro ⟨v, σ, x, a, b, hσ, ha, h₁, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁
    obtain ⟨e, he, hv⟩ := exists_beadPoint_eq_strandPoint hσ hq
    obtain ⟨τ, hτ₀, hτ₁, hbox⟩ := exists_time_bead
    let zE : StratumGraph 3 2 (GapStrand len) 0 :=
      (((extendZero 6 ![0, 0, 0, 0, 0, x], (τ, ExtSimplex.vertex 0)), (0, ![0, 0, b])),
        ⟨WithTopology.toTopology ⊥ v, !₂[x * b]⟩)
    have hE : zE ∈ (gapDatum len).link 2 e 2 :=
      (mem_strandDatum_poles (fun e : GapBead len => ((e.1, e.2.castSucc) : GapStrand len))
        (fun e => (e.1, e.2.succ)) e zE).2 ⟨hbox, hτ₀, hτ₁, x, b,
          sq_eq_one_iff.2 (hσ.symm.imp And.right And.right), rfl, rfl, by rw [← hv]⟩
    refine ⟨(((0, (beadPoint e, s)), 0), ⟨WithTopology.toTopology ⊥ e, 0⟩),
      mem_cutGraphs_three_iff.2 ⟨e, rfl, rfl, rfl⟩, zE, hE, a, b, ha, Prod.ext ?_ ?_,
      Prod.ext ?_ rfl, ?_, rfl⟩
    · show extendZero 7 ![a, 0, 0, 0, 0, 0, x] =
        Pi.single 0 a + linkEmb 3 2 (extendZero 6 ![0, 0, 0, 0, 0, x]) + 0
      rw [single_add_linkEmb_bead, add_zero, extend_val_eq_extendZero]
      rfl
    · exact Prod.ext he.symm rfl
    · exact (single_add_linkEmb_zero b).symm.trans (add_zero _).symm
    · funext d
      fin_cases d <;> rfl
  · rintro ⟨zS, hS, zE, hE, a, b, ha, e₁, e₂, e₃, e₄⟩
    obtain ⟨e, hS₁, hS₂, hS₃⟩ := mem_cutGraphs_three_iff.1 hS
    rw [← hS₃] at hE
    obtain ⟨-, -, -, x, c, hx, f₁, f₂, f₃⟩ := (mem_strandDatum_poles
      (fun e : GapBead len => ((e.1, e.2.castSucc) : GapStrand len)) (fun e => (e.1, e.2.succ)) e
        zE).1 hE
    rw [f₂] at e₂ e₃
    obtain rfl : c = b := congrFun e₃ 2
    have g₁ : extendZero 7 ![a, 0, 0, 0, 0, 0, x] = z.1.1.1 := by
      rw [e₁]
      show _ = Pi.single 0 a + linkEmb 3 2 zE.1.1.1 + zS.1.1.1
      rw [f₁, single_add_linkEmb_bead, extend_val_eq_extendZero,
        ← show (0 : ℕ → ℝ) = zS.1.1.1 from congrArg Prod.fst hS₁, add_zero]
      rfl
    have g₂ : beadPoint e = z.1.1.2.1 := by
      rw [e₁]
      exact congrArg Prod.snd hS₁
    have g₃ : (extendZero 7 (Pi.single 0 c), 0) = z.1.2 := by
      rw [e₂, ← hS₂]
      exact Prod.ext ((single_add_linkEmb_zero c).symm.trans (add_zero _).symm) rfl
    rw [f₃] at e₄
    rcases sq_eq_one_iff.1 hx with rfl | rfl
    · refine ⟨(e.1, e.2.succ), -2, 1, a, c, Or.inr ⟨rfl, rfl⟩, ha, Prod.ext g₁ ?_, g₃, ?_⟩
      · refine Eq.trans (funext fun i => ?_) g₂
        fin_cases i
        · rfl
        · rfl
        · show 4 * (((e.2 : ℕ) + 1 : ℕ) : ℝ) - 2 + -2 = 4 * ((e.2 : ℕ) : ℝ)
          push_cast
          ring
      · rw [e₄, if_neg (by norm_num)]
        rfl
    · refine ⟨(e.1, e.2.castSucc), 2, -1, a, c, Or.inl ⟨rfl, rfl⟩, ha, Prod.ext g₁ ?_, g₃, ?_⟩
      · refine Eq.trans (funext fun i => ?_) g₂
        fin_cases i
        · rfl
        · rfl
        · show 4 * ((e.2 : ℕ) : ℝ) - 2 + 2 = 4 * ((e.2 : ℕ) : ℝ)
          ring
      · rw [e₄, if_pos (by norm_num)]
        rfl

end Supplements
