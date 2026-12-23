import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.FirstWalls

/-!
# The two fundamental domains

The quadrant domain without the two ellipse quarters and the square domain without the two edges
that become cores are both the half-space without two segments, their walls drawn alike. So they
are homeomorphic, wall onto wall, and the homeomorphism is the identity of the coordinates far
out.

## Main definitions

* `Canon.SeifertHandle.domainHomeomorph`: the homeomorphism.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- The exchange of the two kinds of walls. -/
def exchangeWall : Fin 3 → Fin 3 := ![1, 0, 2]

theorem boxExchange_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : boxExchange p ∈ box :=
  ⟨hp.2.1, hp.1, show 0 ≤ 1 - p.2.2 by linarith [hp.2.2.2],
    show 1 - p.2.2 ≤ 1 by linarith [hp.2.2.1]⟩

theorem boxExchange_boxExchange (p : ℝ × ℝ × ℝ) : boxExchange (boxExchange p) = p := by
  simp [boxExchange]

theorem halfExchange_halfExchange (q : ℝ × ℝ × ℝ) : halfExchange (halfExchange q) = q := by
  simp [halfExchange]

theorem boxExchange_mem_boxWall_iff (p : ℝ × ℝ × ℝ) (i : Fin 3) :
    boxExchange p ∈ boxWall (exchangeWall i) ↔ p ∈ boxWall i := by
  fin_cases i
  · exact Iff.rfl
  · exact Iff.rfl
  · show 1 - p.2.2 = 0 ∨ 1 - p.2.2 = 1 ↔ p.2.2 = 0 ∨ p.2.2 = 1
    constructor <;> rintro (h | h) <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

theorem levels_neg (ρ : ℝ) : lowerLevel (-ρ) = 1 - upperLevel ρ ∧
    middleLevel (-ρ) = 1 - middleLevel ρ ∧ upperLevel (-ρ) = 1 - lowerLevel ρ := by
  have hg : cornerGraph (-ρ) = 1 - cornerGraph ρ := by
    rw [cornerGraph, cornerGraph, ← clampUnit_one_sub]
    congr 1; ring
  have hn : ∀ x, notch (-x) = notch x := fun x => by rw [notch, notch, mul_neg, abs_neg]
  have ha : notch (-ρ - 1 / 3) = notch (ρ + 1 / 3) := by rw [← hn]; congr 1; ring
  have hb : notch (-ρ + 1 / 3) = notch (ρ - 1 / 3) := by rw [← hn]; congr 1; ring
  unfold lowerLevel middleLevel upperLevel
  rw [hg, ha, hb]
  exact ⟨by ring, by ring, by ring⟩

theorem neg_mem_levelParts (ρ : ℝ) : (-ρ ∈ levelUpperPart ↔ ρ ∈ levelLowerPart) ∧
    (-ρ ∈ levelLowerPart ↔ ρ ∈ levelUpperPart) := by
  simp only [levelUpperPart, levelLowerPart, mem_union, mem_Iic, mem_Ici, mem_Icc]
  constructor <;> constructor <;>
    rintro (h | h) <;>
      first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)

theorem halfExchange_mem_graphWall_iff (q : ℝ × ℝ × ℝ) (i : Fin 3) :
    halfExchange q ∈ graphWall (exchangeWall i) ↔ q ∈ graphWall i := by
  obtain ⟨ρ, s, τ⟩ := q
  obtain ⟨eL, eM, eU⟩ := levels_neg ρ
  obtain ⟨hu, hl⟩ := neg_mem_levelParts ρ
  fin_cases i
  · show τ = 0 ∧ 1 - s ∈ Icc (lowerLevel (-ρ)) (middleLevel (-ρ)) ∧ -ρ ∈ levelLowerPart ↔
      τ = 0 ∧ s ∈ Icc (middleLevel ρ) (upperLevel ρ) ∧ ρ ∈ levelUpperPart
    rw [eL, eM, hl, mem_Icc, mem_Icc, sub_le_sub_iff_left, sub_le_sub_iff_left,
      and_comm (a := s ≤ upperLevel ρ)]
  · show τ = 0 ∧ 1 - s ∈ Icc (middleLevel (-ρ)) (upperLevel (-ρ)) ∧ -ρ ∈ levelUpperPart ↔
      τ = 0 ∧ s ∈ Icc (lowerLevel ρ) (middleLevel ρ) ∧ ρ ∈ levelLowerPart
    rw [eM, eU, hu, mem_Icc, mem_Icc, sub_le_sub_iff_left, sub_le_sub_iff_left,
      and_comm (a := s ≤ middleLevel ρ)]
  · show τ = 0 ∧ (1 - s ≤ lowerLevel (-ρ) ∨ upperLevel (-ρ) ≤ 1 - s) ↔
      τ = 0 ∧ (s ≤ lowerLevel ρ ∨ upperLevel ρ ≤ s)
    rw [eL, eU, sub_le_sub_iff_left, sub_le_sub_iff_left, or_comm]

/-- The second ellipse quarter in the quadrant domain. -/
def secondArc : Set (ℝ × ℝ × ℝ) := boxExchange ⁻¹' firstArc

/-- The segment to which the second ellipse quarter is drawn in. -/
def secondSegment : Set (ℝ × ℝ × ℝ) := halfExchange ⁻¹' firstSegment

/-- The quadrant domain without the two ellipse quarters. -/
def sourceDomain : Set (ℝ × ℝ × ℝ) := box \ (firstArc ∪ secondArc)

/-- The half-space without the two segments. -/
def modelDomain : Set (ℝ × ℝ × ℝ) := halfSpace \ (firstSegment ∪ secondSegment)

/-- The map drawing in both ellipses. -/
def sourceMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if 0 ≤ (ellipseChartFun p).1 then firstMap p else halfExchange (firstMap (boxExchange p))

/-- The inverse of `sourceMap`. -/
def sourceInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if 0 ≤ q.1 then firstInv q else boxExchange (firstInv (halfExchange q))

theorem sourceMap_of_nonpos {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (h : (ellipseChartFun p).1 ≤ 0) :
    sourceMap p = halfExchange (firstMap (boxExchange p)) := by
  rcases h.lt_or_eq with h | h
  · rw [sourceMap, if_neg h.not_ge]
  · have h' : (ellipseChartFun (boxExchange p)).1 ≤ 0 := by
      rw [ellipseChartFun_boxExchange]
      show -(ellipseChartFun p).1 ≤ 0
      linarith
    rw [sourceMap, if_pos h.ge, (firstMap_eq_ellipseChartFun hp h.le).2,
      (firstMap_eq_ellipseChartFun (boxExchange_mem hp) h').2, ellipseChartFun_boxExchange,
      halfExchange_halfExchange]

theorem sourceInv_of_nonpos {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (h : q.1 ≤ 0) :
    sourceInv q = boxExchange (firstInv (halfExchange q)) := by
  rcases h.lt_or_eq with h | h
  · rw [sourceInv, if_neg h.not_ge]
  · have h' : (halfExchange q).1 ≤ 0 := show -q.1 ≤ 0 by linarith
    rw [sourceInv, if_pos h.ge, (firstInv_eq_ellipseChartInv hq h.le).2,
      (firstInv_eq_ellipseChartInv (q := halfExchange q) hq h').2]
    have hm : halfExchange q ∈ halfSpace := hq
    conv_lhs =>
      rw [← halfExchange_halfExchange q, ← ellipseChartFun_ellipseChartInv hm,
        ← ellipseChartFun_boxExchange]
    rw [ellipseChartInv_ellipseChartFun (boxExchange_mem (ellipseChartInv_mem hm))]

theorem sourceMap_spec {p : ℝ × ℝ × ℝ} (hp : p ∈ sourceDomain) :
    sourceMap p ∈ modelDomain ∧ sourceInv (sourceMap p) = p := by
  obtain ⟨hb, hn⟩ := hp
  rw [mem_union, not_or] at hn
  have key : ∀ x : ℝ × ℝ × ℝ, x ∈ box → x ∉ firstArc → 0 ≤ (ellipseChartFun x).1 →
      firstMap x ∈ halfSpace ∧ 0 ≤ (firstMap x).1 ∧ firstMap x ∉ firstSegment ∧
        halfExchange (firstMap x) ∉ firstSegment ∧ firstInv (firstMap x) = x := fun x hx hA h => by
    obtain ⟨h1, h2, h3⟩ := firstMap_spec hx hA
    have h0 : 0 ≤ (firstMap x).1 := by
      rcases h.lt_or_eq with h | h
      · exact ((firstMap_pos_iff hx hA).2 h).le
      · rw [(firstMap_eq_ellipseChartFun hx h.ge).2, ← h]
    exact ⟨h1, h0, h2, (firstInv_eq_ellipseChartInv (q := halfExchange _) h1
      (show -(firstMap x).1 ≤ 0 by linarith)).1, h3⟩
  by_cases h : 0 ≤ (ellipseChartFun p).1
  · obtain ⟨h1, h0, h2, h3, h4⟩ := key _ hb hn.1 h
    rw [sourceMap, if_pos h, sourceInv, if_pos h0]
    exact ⟨⟨h1, fun hu => hu.elim h2 h3⟩, h4⟩
  · have h' : 0 ≤ (ellipseChartFun (boxExchange p)).1 := by
      rw [ellipseChartFun_boxExchange]
      show 0 ≤ -(ellipseChartFun p).1
      linarith
    obtain ⟨h1, h0, h2, h3, h4⟩ := key _ (boxExchange_mem hb) hn.2 h'
    rw [sourceMap, if_neg h]
    refine ⟨⟨h1, fun hu => hu.elim h3 fun hh => ?_⟩, ?_⟩
    · rw [secondSegment, mem_preimage, halfExchange_halfExchange] at hh
      exact h2 hh
    · rw [sourceInv_of_nonpos (q := halfExchange _) h1
        (show -(firstMap (boxExchange p)).1 ≤ 0 by linarith), halfExchange_halfExchange, h4,
        boxExchange_boxExchange]

theorem sourceInv_spec {q : ℝ × ℝ × ℝ} (hq : q ∈ modelDomain) :
    sourceInv q ∈ sourceDomain ∧ sourceMap (sourceInv q) = q := by
  obtain ⟨hb, hn⟩ := hq
  rw [mem_union, not_or] at hn
  have key : ∀ x : ℝ × ℝ × ℝ, x ∈ halfSpace → x ∉ firstSegment → 0 ≤ x.1 →
      firstInv x ∈ box ∧ firstInv x ∉ firstArc ∧ boxExchange (firstInv x) ∉ firstArc ∧
        0 ≤ (ellipseChartFun (firstInv x)).1 ∧ firstMap (firstInv x) = x := fun x hx hS h => by
    obtain ⟨h1, h2, h3⟩ := firstInv_spec hx hS
    have h0 : 0 ≤ (ellipseChartFun (firstInv x)).1 := by
      by_contra hc
      have := (firstMap_eq_ellipseChartFun h1 (not_le.1 hc).le).2
      rw [h3] at this
      exact hc (this ▸ h)
    refine ⟨h1, h2, (firstMap_eq_ellipseChartFun (boxExchange_mem h1) ?_).1, h0, h3⟩
    rw [ellipseChartFun_boxExchange]
    show -(ellipseChartFun (firstInv x)).1 ≤ 0
    linarith
  by_cases h : 0 ≤ q.1
  · obtain ⟨h1, h2, h3, h0, h4⟩ := key _ hb hn.1 h
    rw [sourceInv, if_pos h, sourceMap, if_pos h0]
    exact ⟨⟨h1, fun hu => hu.elim h2 h3⟩, h4⟩
  · obtain ⟨h1, h2, h3, h0, h4⟩ :=
      key (halfExchange q) hb hn.2 (show 0 ≤ -q.1 by linarith)
    rw [sourceInv, if_neg h]
    refine ⟨⟨boxExchange_mem h1, fun hu => hu.elim h3 fun hh => ?_⟩, ?_⟩
    · rw [secondArc, mem_preimage, boxExchange_boxExchange] at hh
      exact h2 hh
    · rw [sourceMap_of_nonpos (boxExchange_mem h1), boxExchange_boxExchange, h4,
        halfExchange_halfExchange]
      rw [ellipseChartFun_boxExchange]
      show -(ellipseChartFun (firstInv (halfExchange q))).1 ≤ 0
      linarith

theorem continuous_boxExchange : Continuous boxExchange := by unfold boxExchange; fun_prop

theorem continuous_halfExchange : Continuous halfExchange := by unfold halfExchange; fun_prop

theorem continuousOn_sourceMap : ContinuousOn sourceMap sourceDomain := by
  have hc : Continuous fun p => (ellipseChartFun p).1 :=
    continuous_fst.comp continuous_ellipseChartFun
  refine continuousOn_of_cover (A := {p | 0 ≤ (ellipseChartFun p).1})
    (B := {p | (ellipseChartFun p).1 ≤ 0}) (isClosed_le continuous_const hc)
    (isClosed_le hc continuous_const) (fun p _ => le_total (0 : ℝ) (ellipseChartFun p).1) ?_ ?_
  · exact (continuousOn_firstMap.mono fun p hp =>
      ⟨hp.1.1, fun h => hp.1.2 (Or.inl h)⟩).congr fun p hp => by exact if_pos hp.2
  · refine (continuous_halfExchange.comp_continuousOn
      (continuousOn_firstMap.comp continuous_boxExchange.continuousOn fun p hp =>
        ⟨boxExchange_mem hp.1.1, fun h => hp.1.2 (Or.inr h)⟩)).congr fun p hp => ?_
    exact sourceMap_of_nonpos hp.1.1 hp.2

theorem continuousOn_sourceInv : ContinuousOn sourceInv modelDomain := by
  refine continuousOn_of_cover (A := {q | 0 ≤ q.1}) (B := {q | q.1 ≤ 0})
    (isClosed_le continuous_const continuous_fst) (isClosed_le continuous_fst continuous_const)
    (fun q _ => le_total (0 : ℝ) q.1) ?_ ?_
  · exact (continuousOn_firstInv.mono fun q hq =>
      ⟨hq.1.1, fun h => hq.1.2 (Or.inl h)⟩).congr fun q hq => by exact if_pos hq.2
  · refine (continuous_boxExchange.comp_continuousOn
      (continuousOn_firstInv.comp continuous_halfExchange.continuousOn fun q hq =>
        ⟨hq.1.1, fun h => hq.1.2 (Or.inr h)⟩)).congr fun q hq => ?_
    exact sourceInv_of_nonpos hq.1.1 hq.2

theorem graphWall_iff_of_eq_zero {q : ℝ × ℝ × ℝ} (h : q.1 = 0) (i : Fin 3) :
    q ∈ graphWall i ↔ q ∈ uprightWall i := by
  obtain ⟨ρ, s, τ⟩ := q
  simp only at h
  subst h
  have hn : notch (0 - 1 / 3) = 0 ∧ notch (0 + 1 / 3) = 0 :=
    ⟨notch_eq_zero (by norm_num), notch_eq_zero (by norm_num)⟩
  have hg : cornerGraph 0 = 1 / 2 := by
    rw [cornerGraph, clampUnit_of_mem ⟨by norm_num, by norm_num⟩]; ring
  have eL : lowerLevel 0 = 0 := by rw [lowerLevel, hn.1, mul_zero]
  have eM : middleLevel 0 = 1 / 2 := by rw [middleLevel, hn.1, hn.2, hg]; ring
  have eU : upperLevel 0 = 1 := by rw [upperLevel, hn.2, mul_zero, sub_zero]
  fin_cases i
  · show τ = 0 ∧ s ∈ Icc (middleLevel 0) (upperLevel 0) ∧ (0 : ℝ) ∈ levelUpperPart ↔
      τ = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ≤ 4 * s / 3 - 2 / 3
    rw [eM, eU]
    exact and_congr_right fun _ => ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨by linarith, b⟩, by linarith⟩,
      fun ⟨⟨_, b⟩, c⟩ => ⟨⟨by linarith, b⟩, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · show τ = 0 ∧ s ∈ Icc (lowerLevel 0) (middleLevel 0) ∧ (0 : ℝ) ∈ levelLowerPart ↔
      τ = 0 ∧ s ∈ Icc (0 : ℝ) 1 ∧ 4 * s / 3 - 2 / 3 ≤ (0 : ℝ)
    rw [eL, eM]
    exact and_congr_right fun _ => ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨⟨a, by linarith⟩, by linarith⟩,
      fun ⟨⟨a, _⟩, c⟩ => ⟨⟨a, by linarith⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩⟩
  · show τ = 0 ∧ (s ≤ lowerLevel 0 ∨ upperLevel 0 ≤ s) ↔ τ = 0 ∧ (s ≤ 0 ∨ 1 ≤ s)
    rw [eL, eU]

theorem sourceMap_mem_graphWall_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ sourceDomain) (i : Fin 3) :
    sourceMap p ∈ graphWall i ↔ p ∈ boxWall i := by
  obtain ⟨hb, hn⟩ := hp
  rw [mem_union, not_or] at hn
  rcases lt_trichotomy (ellipseChartFun p).1 0 with h | h | h
  · have h' : 0 < (ellipseChartFun (boxExchange p)).1 := by
      rw [ellipseChartFun_boxExchange]
      show 0 < -(ellipseChartFun p).1
      linarith
    rw [sourceMap, if_neg h.not_ge, ← boxExchange_mem_boxWall_iff p i,
      ← firstMap_mem_graphWall_iff (boxExchange_mem hb) hn.2 h' (exchangeWall i),
      ← halfExchange_mem_graphWall_iff _ i, halfExchange_halfExchange]
  · rw [sourceMap, if_pos h.ge, (firstMap_eq_ellipseChartFun hb h.le).2,
      graphWall_iff_of_eq_zero h, ellipseChartFun_mem_uprightWall_iff hb]
  · rw [sourceMap, if_pos h.le, firstMap_mem_graphWall_iff hb hn.1 h]

/-- The quadrant domain without the ellipse quarters is the half-space without the segments. -/
def sourceHomeomorph : sourceDomain ≃ₜ modelDomain where
  toFun p := ⟨sourceMap p, (sourceMap_spec p.2).1⟩
  invFun q := ⟨sourceInv q, (sourceInv_spec q.2).1⟩
  left_inv p := Subtype.ext (sourceMap_spec p.2).2
  right_inv q := Subtype.ext (sourceInv_spec q.2).2
  continuous_toFun := continuousOn_sourceMap.domRestrict.subtype_mk _
  continuous_invFun := continuousOn_sourceInv.domRestrict.subtype_mk _

/-- The two edges of the square domain that become cores. -/
def coreEdges : Set (ℝ × ℝ × ℝ) := {p | (p.1 = 1 ∧ p.2.2 = 0) ∨ (p.2.1 = 1 ∧ p.2.2 = 1)}

/-- The square domain without the two edges. -/
def targetDomain : Set (ℝ × ℝ × ℝ) := squareBox \ coreEdges

/-- The map of the square domain into the drawn-in coordinates. -/
def targetMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := interpolation (toHalfFun (toQuadrantFun p))

/-- The inverse of `targetMap`. -/
def targetInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := toSquareFun (fromHalfFun (interpolation.symm q))

theorem interpolation_symm_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    interpolation.symm q ∈ halfSpace := by
  have h := interpolation_depth (interpolation.symm q)
  rw [Homeomorph.apply_symm_apply] at h
  show 0 ≤ (interpolation.symm q).2.2
  rw [← h]
  exact hq

theorem targetMap_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox) : targetMap p ∈ halfSpace :=
  toHalfFun_mem (toQuadrantFun_mem hp)

theorem targetInv_targetMap {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox) :
    targetInv (targetMap p) = p := by
  rw [targetInv, targetMap, Homeomorph.symm_apply_apply,
    fromHalfFun_toHalfFun (toQuadrantFun_mem hp), toSquareFun_toQuadrantFun hp]

theorem targetInv_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) : targetInv q ∈ squareBox :=
  toSquareFun_mem (fromHalfFun_mem (interpolation_symm_mem hq))

theorem targetMap_targetInv {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) :
    targetMap (targetInv q) = q := by
  rw [targetInv, targetMap,
    toQuadrantFun_toSquareFun (fromHalfFun_mem (interpolation_symm_mem hq)),
    toHalfFun_fromHalfFun (interpolation_symm_mem hq), Homeomorph.apply_symm_apply]

theorem targetMap_firstEdge {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    targetMap (1, b, 0) =
      (43 / 120 - b / 20, lowerLevel (43 / 120 - b / 20), 0) := by
  obtain ⟨hb0, hb1⟩ := hb
  have e : toHalfFun (toQuadrantFun (1, b, 0)) = (1 - b, 0, 0) := by
    simp [toHalfFun, toQuadrantFun, max_eq_left hb1, sub_nonneg.2 hb1]
  rw [targetMap, e]
  have hz : zigzag (1 - b) = 2 * (1 - b) - 1 := by
    rw [zigzag, abs_of_nonneg (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
  have e₁ : squareShear (1 - b, 0, 0) = (3 / 4 - b / 2, 0, 0) := by
    rw [squareShear_apply]
    simp only [clampUnit_of_nonpos le_rfl, taper_of_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), hz]
    refine Prod.ext ?_ rfl
    ring
  have eθ : lineReparam (3 / 4 - b / 2) = 43 / 120 - b / 20 := by
    rw [lineReparam, if_pos (by linarith)]
    unfold reparamHalf
    split_ifs <;> linarith
  obtain ⟨v0, -, -⟩ := columnMap_values (3 / 4 - b / 2)
  rw [eθ] at v0
  obtain ⟨l0, lm, mu, u1⟩ := levels_order (43 / 120 - b / 20)
  rw [interpolation, Homeomorph.trans_apply, Homeomorph.trans_apply, e₁, acrossShear_apply,
    alongShear_apply]
  simp [columnShear, lineShear, taper_of_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), v0,
    taper_of_mem (show lowerLevel (43 / 120 - b / 20) ∈ Icc (0 : ℝ) 1 from
      ⟨l0, by linarith⟩), eθ]

theorem targetMap_secondEdge {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    targetMap (a, 1, 1) =
      (a / 20 - 43 / 120, upperLevel (a / 20 - 43 / 120), 0) := by
  obtain ⟨ha0, ha1⟩ := ha
  have e : toHalfFun (toQuadrantFun (a, 1, 1)) = (a - 1, 1, 0) := by
    simp [toHalfFun, toQuadrantFun, max_eq_right ha1, sub_nonneg.2 ha1]
    norm_num
  rw [targetMap, e]
  have hz : zigzag (a - 1) = 2 * (1 - a) - 1 := by
    rw [zigzag, abs_of_nonpos (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
    ring
  have e₁ : squareShear (a - 1, 1, 0) = (a / 2 - 3 / 4, 1, 0) := by
    rw [squareShear_apply]
    simp only [clampUnit_of_one_le le_rfl, taper_of_mem (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), hz]
    refine Prod.ext ?_ rfl
    ring
  have eθ : lineReparam (a / 2 - 3 / 4) = a / 20 - 43 / 120 := by
    rw [lineReparam, if_neg (by linarith)]
    unfold reparamHalf
    split_ifs <;> linarith
  obtain ⟨-, -, v1⟩ := columnMap_values (a / 2 - 3 / 4)
  rw [eθ] at v1
  obtain ⟨l0, lm, mu, u1⟩ := levels_order (a / 20 - 43 / 120)
  rw [interpolation, Homeomorph.trans_apply, Homeomorph.trans_apply, e₁, acrossShear_apply,
    alongShear_apply]
  simp [columnShear, lineShear, taper_of_mem (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp), v1,
    taper_of_mem (show upperLevel (a / 20 - 43 / 120) ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith, u1⟩), eθ]

theorem lowerLevel_eq_half {ρ : ℝ} (h : |bandAcross ρ| ≤ 1 / 2) :
    lowerLevel ρ = bandHeight ρ / 2 := by
  have h' : |bandAcross ρ| ≤ 1 := by linarith
  rw [lowerLevel, cornerGraph_of_abs_le h', notch_sub_of_abs_le h', min_eq_right (by linarith)]
  ring

theorem targetMap_mem_segments_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox) :
    targetMap p ∈ firstSegment ∪ secondSegment ↔ p ∈ coreEdges := by
  constructor
  · have hinj : ∀ x ∈ squareBox, targetMap x = targetMap p → x = p := fun x hx hxy => by
      rw [← targetInv_targetMap hx, hxy, targetInv_targetMap hp]
    rintro (⟨h0, hX, hT⟩ | ⟨h0, hX, hT⟩)
    · rw [bandAcross] at hX
      obtain ⟨a, b⟩ := abs_le.1 hX
      set β := 20 * (43 / 120 - (targetMap p).1) with hβ
      have hβm : β ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx : (1, β, (0 : ℝ)) ∈ squareBox :=
        ⟨⟨zero_le_one, le_rfl⟩, hβm, lt_max_of_lt_left one_pos, ⟨le_rfl, zero_le_one⟩⟩
      refine Or.inl ?_
      rw [← hinj _ hx ?_]
      · exact ⟨rfl, rfl⟩
      have e : 43 / 120 - β / 20 = (targetMap p).1 := by rw [hβ]; ring
      rw [targetMap_firstEdge hβm, e, lowerLevel_eq_half (by rw [bandAcross]; exact hX)]
      refine Prod.ext rfl (Prod.ext ?_ h0.symm)
      rw [div_eq_iff (bandHeight_pos _).ne'] at hT
      rw [hT]; ring
    · simp only [halfExchange] at h0 hX hT
      rw [bandAcross] at hX
      obtain ⟨a, b⟩ := abs_le.1 hX
      set α := 20 * ((targetMap p).1 + 43 / 120) with hα
      have hαm : α ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hx : (α, 1, (1 : ℝ)) ∈ squareBox :=
        ⟨hαm, ⟨zero_le_one, le_rfl⟩, lt_max_of_lt_right one_pos, ⟨zero_le_one, le_rfl⟩⟩
      refine Or.inr ?_
      rw [← hinj _ hx ?_]
      · exact ⟨rfl, rfl⟩
      have e : α / 20 - 43 / 120 = (targetMap p).1 := by rw [hα]; ring
      rw [targetMap_secondEdge hαm, e]
      refine Prod.ext rfl (Prod.ext ?_ h0.symm)
      have := (levels_neg (targetMap p).1).1
      rw [lowerLevel_eq_half (by rw [bandAcross]; exact hX)] at this
      rw [div_eq_iff (bandHeight_pos _).ne'] at hT
      simp only
      linarith
  · obtain ⟨u, v, φ⟩ := p
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only at h1 h2 <;> subst h1 <;> subst h2
    · obtain ⟨hb0, hb1⟩ := hp.2.1
      refine Or.inl ?_
      rw [targetMap_firstEdge hp.2.1]
      have hX : |bandAcross (43 / 120 - v / 20)| ≤ 1 / 2 := by
        rw [bandAcross, abs_le]; constructor <;> linarith
      refine ⟨rfl, hX, ?_⟩
      show lowerLevel _ / bandHeight _ = 1 / 2
      rw [lowerLevel_eq_half hX, div_div, mul_comm, ← div_div, div_self (bandHeight_pos _).ne']
    · obtain ⟨ha0, ha1⟩ := hp.1
      refine Or.inr ?_
      rw [targetMap_secondEdge hp.1]
      have hX : |bandAcross (-(u / 20 - 43 / 120))| ≤ 1 / 2 := by
        rw [bandAcross, abs_le]; constructor <;> linarith
      refine ⟨rfl, hX, ?_⟩
      show (1 - upperLevel _) / bandHeight _ = 1 / 2
      simp only [halfExchange]
      rw [← (levels_neg _).1, lowerLevel_eq_half hX, div_div, mul_comm, ← div_div,
        div_self (bandHeight_pos _).ne']

theorem targetMap_mem_graphWall_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ squareBox) (i : Fin 3) :
    targetMap p ∈ graphWall i ↔ p ∈ squareWall i :=
  (interpolation_mem_graphWall_iff _ i).trans
    (toHalfFun_toQuadrantFun_mem_halfSquareWall_iff hp i)

theorem continuousOn_targetMap : ContinuousOn targetMap squareBox :=
  (interpolation.continuous.comp continuous_toHalfFun).comp_continuousOn continuousOn_toQuadrantFun

theorem continuousOn_targetInv : ContinuousOn targetInv halfSpace :=
  continuousOn_toSquareFun.comp (continuousOn_fromHalfFun.comp
    interpolation.symm.continuous.continuousOn fun _ hq => interpolation_symm_mem hq)
    fun _ hq => fromHalfFun_mem (interpolation_symm_mem hq)

/-- The square domain without the edges is the half-space without the segments. -/
def targetHomeomorph : targetDomain ≃ₜ modelDomain where
  toFun p :=
    ⟨targetMap p, targetMap_mem p.2.1, fun h => p.2.2 ((targetMap_mem_segments_iff p.2.1).1 h)⟩
  invFun q := ⟨targetInv q, targetInv_mem q.2.1, fun h => q.2.2 (by
    have := (targetMap_mem_segments_iff (targetInv_mem q.2.1)).2 h
    rwa [targetMap_targetInv q.2.1] at this)⟩
  left_inv p := Subtype.ext (targetInv_targetMap p.2.1)
  right_inv q := Subtype.ext (targetMap_targetInv q.2.1)
  continuous_toFun := (continuousOn_targetMap.mono sdiff_subset).domRestrict.subtype_mk _
  continuous_invFun := (continuousOn_targetInv.mono sdiff_subset).domRestrict.subtype_mk _

/-- The homeomorphism of the two fundamental domains. -/
def domainHomeomorph : sourceDomain ≃ₜ targetDomain :=
  sourceHomeomorph.trans targetHomeomorph.symm

theorem coe_domainHomeomorph (p : sourceDomain) :
    (domainHomeomorph p : ℝ × ℝ × ℝ) = targetInv (sourceMap p) := rfl

theorem domainHomeomorph_mem_wall_iff (p : sourceDomain) (i : Fin 3) :
    (domainHomeomorph p : ℝ × ℝ × ℝ) ∈ squareWall i ↔ (p : ℝ × ℝ × ℝ) ∈ boxWall i := by
  rw [coe_domainHomeomorph, ← sourceMap_mem_graphWall_iff p.2 i]
  have h := (sourceMap_spec p.2).1.1
  rw [← targetMap_mem_graphWall_iff (targetInv_mem h) i, targetMap_targetInv h]

end Canon.SeifertHandle

end
