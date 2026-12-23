/-
The pictures of an exchange of states in a flattened column at the edge.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EndExchange
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Converse.FlatBands
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Pictures
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Thickening

/-!
# The pictures in a flattened column

Flattened bands in a column at the edge are the standard pictures of an exchange of states, in a
smaller chart at the edge and at heights in a short interval.

## Main result

* `Links5.exists_isStateExchange_of_agreesInColumn`: tangles of framed curves with two strands, two
  strands and a cap in a column at the edge give an exchange of states.
-/

open Set Filter Function Skein
open Canon.Skein (FramedPoint IsPositiveHalfPlaneChart AgreesInColumn IsColumn IsHeightGap
  SameBoundaryEdge TangleClass column columnPiece halfBox halfPlanePoint strandsModel strandHighEnd
  strandLowEnd)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

/-! ### The pictures in the column -/

/-- The model of a cap: the strands, joined short of the edge along the middle line of the standard
cap. -/
def capTurnModel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (4 * p 1) ^ 2 + 2 * Real.smoothTransition (2 - 6 * p 0) = 1 ∧ p 2 = -(p 1)}

/-- The point of the standard half ball over the point `p` of a model, at the place `s` of the
transversal. -/
def picturePoint (p : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (halfPlanePt (6 * p 0) (4 * p 1),
    s / 4 + Real.smoothTransition (1 - 6 * p 0) * (1 / 2 - 2 * p 1))

theorem exists_eq_picturePoint_iff {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 ≤ p 0)
    {q : EuclideanHalfSpace 2 × ℝ} : (∃ s ∈ Icc (-1 : ℝ) 1, q = picturePoint p s) ↔
      q.1.1 0 = 6 * p 0 ∧ q.1.1 1 = 4 * p 1 ∧
        |q.2 - Real.smoothTransition (1 - 6 * p 0) * (1 / 2 - 2 * p 1)| ≤ 1 / 4 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨max_eq_left (by linarith), rfl, ?_⟩
    rw [picturePoint, add_sub_cancel_right, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_le.2 hs]
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨4 * (q.2 - Real.smoothTransition (1 - 6 * p 0) * (1 / 2 - 2 * p 1)),
      ⟨by linarith, by linarith⟩, Prod.ext (halfPlane_ext (h0.trans (max_eq_left ?_).symm) h1) ?_⟩
    · linarith
    · rw [picturePoint]
      ring

/-- In the standard half ball the set `Q` consists of upright ribbons along the model `S`. -/
def IsPictureOf (S : Set (EuclideanSpace ℝ (Fin 3))) (Q : Set (EuclideanHalfSpace 2 × ℝ)) : Prop :=
  ∀ q ∈ standardHalfBall, q ∈ Q ↔ ∃ p ∈ S ∩ halfBox, ∃ s ∈ Icc (-1 : ℝ) 1, q = picturePoint p s

theorem eq_of_mem_strandsModel {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ strandsModel) :
    p 1 = -(1 / 4) ∨ p 1 = 1 / 4 := by
  have : (p 1 + 1 / 4) * (p 1 - 1 / 4) = 0 := by linarith [hp.1]
  rcases mul_eq_zero.1 this with h | h
  exacts [.inl (by linarith), .inr (by linarith)]

theorem isFlatModel_strandsModel : IsFlatModel strandsModel where
  abs_le p hp := by
    rcases eq_of_mem_strandsModel hp with h | h <;> rw [h] <;> norm_num
  plane p hp := hp.2
  edge p hp _ := eq_of_mem_strandsModel hp

/-- The cap does not reach the edge. -/
theorem lt_of_mem_capTurnModel {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ capTurnModel) :
    1 / 6 < p 0 := by
  by_contra h
  have h1 := hp.1
  rw [Real.smoothTransition.one_of_one_le (by linarith)] at h1
  linarith [sq_nonneg (4 * p 1)]

theorem isFlatModel_capTurnModel : IsFlatModel capTurnModel where
  abs_le p hp := by
    have := Real.smoothTransition.nonneg (2 - 6 * p 0)
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
    nlinarith [hp.1]
  plane p hp := hp.2
  edge p hp h := by linarith [lt_of_mem_capTurnModel hp]

/-- Far from the edge the cap coincides with the strands. -/
theorem mem_capTurnModel_iff {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 / 2 ≤ p 0) :
    p ∈ capTurnModel ↔ p ∈ strandsModel := by
  refine and_congr_left' ?_
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  constructor <;> intro h <;> linarith

/-- The point of the column at a point of the standard half disc. -/
theorem mem_halfBox_of_mem_standardHalfBall {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ standardHalfBall) :
    !₂[q.1.1 0 / 6, q.1.1 1 / 4, -(q.1.1 1 / 4)] ∈ halfBox := by
  have h0 : |q.1.1 0 / 6| < 1 := by
    rw [abs_div, div_lt_one (by norm_num)]
    exact (hq.1 0).trans_lt (by norm_num)
  have h1 : |q.1.1 1 / 4| < 1 := by
    rw [abs_div, div_lt_one (by norm_num)]
    exact (hq.1 1).trans_lt (by norm_num)
  refine ⟨div_nonneg q.1.2 (by norm_num), fun i => ?_⟩
  fin_cases i
  exacts [h0, h1, (abs_neg _).trans_lt h1]

theorem isPictureOf_strandsModel : IsPictureOf strandsModel endStrands := by
  refine fun q hq => ⟨fun h => ⟨_, ⟨⟨?_, rfl⟩, mem_halfBox_of_mem_standardHalfBall hq⟩,
    (exists_eq_picturePoint_iff (div_nonneg q.1.2 (by norm_num))).2 ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · show (q.1.1 1 / 4) ^ 2 = 1 / 16
    rcases h with h | h <;> rw [h.1] <;> norm_num
  · exact (mul_div_cancel₀ _ (by norm_num)).symm
  · exact (mul_div_cancel₀ _ (by norm_num)).symm
  · show |q.2 - Real.smoothTransition (1 - 6 * (q.1.1 0 / 6)) * (1 / 2 - 2 * (q.1.1 1 / 4))| ≤ 1 / 4
    rw [mul_div_cancel₀ _ (by norm_num)]
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> convert h' using 2 <;> ring
  · rintro ⟨p, ⟨hp, hp'⟩, h⟩
    obtain ⟨h0, h1, h2⟩ := (exists_eq_picturePoint_iff hp'.1).1 h
    rcases eq_of_mem_strandsModel hp with h | h <;> rw [h] at h1 h2
    · refine .inl ⟨by rw [h1]; norm_num, ?_⟩
      rw [h0]
      convert h2 using 2
      ring
    · refine .inr ⟨by rw [h1]; norm_num, ?_⟩
      convert h2 using 2
      ring

theorem isPictureOf_capTurnModel : IsPictureOf capTurnModel endCap := by
  refine fun q hq => ⟨fun h => ⟨_, ⟨⟨?_, rfl⟩, mem_halfBox_of_mem_standardHalfBall hq⟩,
    (exists_eq_picturePoint_iff (div_nonneg q.1.2 (by norm_num))).2 ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · show (4 * (q.1.1 1 / 4)) ^ 2 + 2 * Real.smoothTransition (2 - 6 * (q.1.1 0 / 6)) = 1
    rw [mul_div_cancel₀ _ (by norm_num), mul_div_cancel₀ _ (by norm_num), sq]
    exact h.1
  · exact (mul_div_cancel₀ _ (by norm_num)).symm
  · exact (mul_div_cancel₀ _ (by norm_num)).symm
  · show |q.2 - Real.smoothTransition (1 - 6 * (q.1.1 0 / 6)) * (1 / 2 - 2 * (q.1.1 1 / 4))| ≤ 1 / 4
    have h1 : 1 < q.1.1 0 := by
      by_contra hn
      have h1 := h.1
      rw [Real.smoothTransition.one_of_one_le (by linarith)] at h1
      linarith [mul_self_nonneg (q.1.1 1)]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]
    exact h.2
  · rintro ⟨p, ⟨hp, hp'⟩, h⟩
    obtain ⟨h0, h1, h2⟩ := (exists_eq_picturePoint_iff hp'.1).1 h
    have h3 := lt_of_mem_capTurnModel hp
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero] at h2
    refine ⟨?_, h2⟩
    rw [h0, h1, ← sq]
    exact hp.1

theorem strandHighEnd_mem : strandHighEnd ∈ strandsModel ∩ halfBox := by
  refine ⟨⟨?_, ?_⟩, le_rfl, fun i => ?_⟩
  · show (-1 / 4 : ℝ) ^ 2 = 1 / 16
    norm_num
  · show (1 / 4 : ℝ) = -(-1 / 4)
    norm_num
  · fin_cases i <;> norm_num [strandHighEnd, abs_lt]

theorem strandLowEnd_mem : strandLowEnd ∈ strandsModel ∩ halfBox := by
  refine ⟨⟨?_, ?_⟩, le_rfl, fun i => ?_⟩
  · show (1 / 4 : ℝ) ^ 2 = 1 / 16
    norm_num
  · show (-1 / 4 : ℝ) = -(1 / 4)
    norm_num
  · fin_cases i <;> norm_num [strandLowEnd, abs_lt]

/-- The higher end of the pictures. -/
theorem mem_upperEnd_iff {q : EuclideanHalfSpace 2 × ℝ} :
    q ∈ upperEnd ↔ ∃ s ∈ Icc (-1 : ℝ) 1, q = picturePoint strandHighEnd s := by
  rw [exists_eq_picturePoint_iff (p := strandHighEnd) le_rfl]
  show _ ↔ q.1.1 0 = 6 * 0 ∧ q.1.1 1 = 4 * (-1 / 4) ∧
    |q.2 - Real.smoothTransition (1 - 6 * 0) * (1 / 2 - 2 * (-1 / 4))| ≤ 1 / 4
  rw [Real.smoothTransition.one_of_one_le (by norm_num)]
  norm_num

/-- The lower end of the pictures. -/
theorem mem_lowerEnd_iff {q : EuclideanHalfSpace 2 × ℝ} :
    q ∈ lowerEnd ↔ ∃ s ∈ Icc (-1 : ℝ) 1, q = picturePoint strandLowEnd s := by
  rw [exists_eq_picturePoint_iff (p := strandLowEnd) le_rfl]
  show _ ↔ q.1.1 0 = 6 * 0 ∧ q.1.1 1 = 4 * (1 / 4) ∧
    |q.2 - Real.smoothTransition (1 - 6 * 0) * (1 / 2 - 2 * (1 / 4))| ≤ 1 / 4
  norm_num

/-! ### The pictures in the surface -/

/-- The heights of the pictures. -/
def flatHeight (c r w z : ℝ) : ℝ := c + r * (4 * w * z - 5 / 16)

variable {c r w : ℝ}

theorem isHeightChange_flatHeight (hr : 0 < r) (hw : 0 < w) :
    IsHeightChange (flatHeight c r w) := by
  have h : ∀ t, HasDerivAt (flatHeight c r w) (r * (4 * w * 1)) t := fun t =>
    ((((hasDerivAt_id t).const_mul (4 * w)).sub_const (5 / 16)).const_mul r).const_add c
  refine ⟨by unfold flatHeight; fun_prop, fun t => ?_⟩
  rw [(h t).deriv]
  positivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ φ : EuclideanHalfSpace 2 → F}
  {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {γ : Canon.Skein.StatedTangle F}
  {R : FramedPoint F → ℝ → F × ℝ} {f : ℝ → F × ℝ → ℝ}

/-- In the standard half ball the points over a model lie near the edge. -/
theorem picturePoint_mem_standardHalfBall (hS : IsFlatModel S) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S ∩ halfBox) (h : p 0 ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    picturePoint p s ∈ standardHalfBall := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hS.abs_le p hp.1)
  have t0 := Real.smoothTransition.nonneg (1 - 6 * p 0)
  have t1 := Real.smoothTransition.le_one (1 - 6 * p 0)
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · show |max (6 * p 0) 0| ≤ 3
      rw [max_eq_left (by linarith [hp.2.1]), abs_of_nonneg (by linarith [hp.2.1])]
      linarith
    · show |4 * p 1| ≤ 3
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · show s / 4 + Real.smoothTransition (1 - 6 * p 0) * (1 / 2 - 2 * p 1) ∈ Icc (-3 : ℝ) 3
    constructor <;> nlinarith [hs.1, hs.2]

section Bands

variable (hf : IsFlattening ψ c r w f) (hS : IsFlatModel S)
  (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (1 / 6 * x) (0 + 1 / 4 * y)))
include hf hS hφ

/-- Near the edge the flattened bands lie in the pictures. -/
theorem IsThin.flatLine_eq (ht : IsThin R r w γ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ S ∩ halfBox) (h : p 0 ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    flatLine R f w (colFrame ψ c r p) s = Prod.map φ (flatHeight c r w) (picturePoint p s) := by
  refine Prod.ext ?_ ?_
  · show (R (colFrame ψ c r p) (w * s)).1 = φ (halfPlanePt (6 * p 0) (4 * p 1))
    rw [ht.apply_colFrame hS hp.1, hφ _ _ (by linarith [hp.2.1])]
    refine congrArg ψ (halfPlane_ext ?_ ?_)
    · show max (p 0) 0 = max (1 / 6 * (6 * p 0)) 0
      congr 1
      ring
    · show p 1 = 0 + 1 / 4 * (4 * p 1)
      ring
  · show f 1 (R (colFrame ψ c r p) (w * s)) = flatHeight c r w
      (s / 4 + Real.smoothTransition (1 - 6 * p 0) * (1 / 2 - 2 * p 1))
    rw [ht.flattened_colFrame hf hS hp 1 hs, flatDrop,
      Real.smoothTransition.one_of_one_le (x := 3 - 4 * p 0) (by linarith), flatHeight]
    ring

/-- **The picture in the half ball.** -/
theorem IsThin.inter_halfBall (ht : IsThin R r w γ) (hψ : Injective ψ)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ)
    (hoff : ∀ x ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatLine R f w x s ∉ Prod.map φ (flatHeight c r w) '' standardHalfBall)
    {Q : Set (EuclideanHalfSpace 2 × ℝ)} (hQ : IsPictureOf S Q) :
    {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y} ∩
        Prod.map φ (flatHeight c r w) '' standardHalfBall =
      Prod.map φ (flatHeight c r w) '' (Q ∩ standardHalfBall) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, s, hs, rfl⟩, hy⟩
    rcases mem_support_cases h hx with hK | ⟨p, hp, rfl⟩
    · exact absurd hy (hoff x hK s hs)
    have hp2 : p 0 ≤ 1 / 2 := by
      obtain ⟨q, hq, e⟩ := hy
      have e1 : φ q.1 = ψ (halfPlanePoint p) :=
        (congrArg Prod.fst e).trans (congrArg Prod.fst (ht.apply_colFrame hS hp.1 s))
      rw [← Export.halfPlanePt_coords q.1, hφ _ _ q.1.2] at e1
      have e2 : max (1 / 6 * q.1.1 0) 0 = max (p 0) 0 :=
        congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) (hψ e1)
      rw [max_eq_left hp.2.1, max_eq_left (mul_nonneg (by norm_num) q.1.2)] at e2
      linarith [(abs_le.1 (hq.1 0)).2]
    have hm := picturePoint_mem_standardHalfBall hS hp hp2 hs
    exact ⟨_, ⟨(hQ _ hm).2 ⟨p, hp, s, hs, rfl⟩, hm⟩, (ht.flatLine_eq hf hS hφ hp hp2 hs).symm⟩
  · rintro ⟨q, ⟨hqQ, hq⟩, rfl⟩
    refine ⟨?_, mem_image_of_mem _ hq⟩
    obtain ⟨p, hp, s, hs, rfl⟩ := (hQ q hq).1 hqQ
    have hp2 : p 0 ≤ 1 / 2 := by
      have h0 : |max (6 * p 0) 0| ≤ 3 := hq.1 0
      linarith [le_max_left (6 * p 0) 0, (abs_le.1 h0).2]
    exact ⟨_, colFrame_mem_support h hp, s, hs, ht.flatLine_eq hf hS hφ hp hp2 hs⟩

/-- Outside the half ball the flattened bands do not depend on the model. -/
theorem IsThin.diff_halfBall_subset (ht : IsThin R r w γ)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ)
    {S' : Set (EuclideanSpace ℝ (Fin 3))} {e' : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    {γ' : Canon.Skein.StatedTangle F}
    (h' : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S' e' γ')
    (hSS' : ∀ p ∈ S, 1 / 2 ≤ p 0 → p ∈ S') :
    {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y} \
        Prod.map φ (flatHeight c r w) '' standardHalfBall ⊆
      {y | ∃ x ∈ γ'.support, ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y} \
        Prod.map φ (flatHeight c r w) '' standardHalfBall := by
  rintro _ ⟨⟨x, hx, s, hs, rfl⟩, hy⟩
  refine ⟨⟨x, ?_, s, hs, rfl⟩, hy⟩
  rcases mem_support_cases h hx with hK | ⟨p, hp, rfl⟩
  · exact h'.1.superset (.inl hK)
  · refine colFrame_mem_support h' ⟨hSS' p hp.1 (le_of_not_ge fun hp2 => hy ?_), hp.2⟩
    exact ⟨_, picturePoint_mem_standardHalfBall hS hp hp2 hs,
      (ht.flatLine_eq hf hS hφ hp hp2 hs).symm⟩

end Bands

/-! ### The exchange -/

/-- If the model in the column keeps away from the edge, the ends of the tangle belong to the fixed
part. -/
theorem mem_of_mem_statedEnds (hψ : IsPositiveHalfPlaneChart o.toOther ψ) (hS : ∀ p ∈ S, 0 < p 0)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E S e γ) {x : FramedPoint F}
    (hx : x ∈ γ.support) {ε : ℤˣ} (he : (x.proj, ε) ∈ γ.statedEnds) : x ∈ K := by
  obtain ⟨⟨i, b⟩, e⟩ := he
  have hb : (𝓡∂ 2).IsBoundaryPoint x.proj.1 :=
    congrArg (fun y => y.1.1) e ▸ γ.isTangleBand.end_boundary i b
  rcases mem_support_cases h hx with hK | ⟨p, hp, rfl⟩
  · exact hK
  · have h0 : max (p 0) 0 = 0 := hψ.zero_of_isBoundaryPoint hb
    rw [max_eq_left hp.2.1] at h0
    exact absurd h0 (hS p hp.1).ne'

/-- The states of the first tangle of an exchange. -/
theorem states_eq (hψ : IsPositiveHalfPlaneChart o.toOther ψ) (hf : IsFlattening ψ c r w f)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (1 / 6 * x) (0 + 1 / 4 * y)))
    {α β : Canon.Skein.StatedTangle F} {μ ν : ℤˣ} (ht : IsThin R r w α)
    (hα : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
      {(strandHighEnd, μ), (strandLowEnd, ν)} α)
    (hβ : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E capTurnModel ∅ β)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) F}
    (hT : ∀ ε, T.1.2 ε = {y | ∃ x ∈ α.support, (x.proj, ε) ∈ α.statedEnds ∧
      ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y})
    (hT' : ∀ ε, T'.1.2 ε = {y | ∃ x ∈ β.support, (x.proj, ε) ∈ β.statedEnds ∧
      ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y}) :
    T.1.2 = addEnds T'.1.2 (Prod.map φ (flatHeight c r w) '' upperEnd)
      (Prod.map φ (flatHeight c r w) '' lowerEnd) μ ν := by
  have hcap : ∀ p ∈ capTurnModel, 0 < p 0 := fun p hp => by linarith [lt_of_mem_capTurnModel hp]
  have key : ∀ p ∈ strandsModel ∩ halfBox, p 0 = 0 → ∀ s ∈ Icc (-1 : ℝ) 1,
      flatLine R f w (colFrame ψ c r p) s = Prod.map φ (flatHeight c r w) (picturePoint p s) :=
    fun p hp h0 s hs => ht.flatLine_eq hf isFlatModel_strandsModel hφ hp (by linarith) hs
  funext ε
  rw [hT ε]
  ext y
  constructor
  · rintro ⟨x, hx, he, s, hs, rfl⟩
    rcases hα.2.subset he with hE | ⟨⟨q, σ⟩, hq, e⟩
    · obtain ⟨a, ea⟩ := hβ.2.superset (.inl hE)
      have hK := mem_of_mem_statedEnds hψ hcap hβ (β.endPoint_mem_support a) ⟨a, rfl⟩
      obtain rfl := α.eq_of_mem_support (hα.1.superset (.inl hK)) hx (congrArg Prod.fst ea)
      exact .inl (.inl ((hT' ε).superset ⟨_, hβ.1.superset (.inl hK), ⟨a, ea⟩, s, hs, rfl⟩))
    · have hx' : ∀ p ∈ strandsModel ∩ halfBox, column (ψ ∘ halfPlanePoint) c r p = x.proj →
          x = colFrame ψ c r p := fun p hp h =>
        α.eq_of_mem_support hx (colFrame_mem_support hα hp) h.symm
      obtain rfl : σ = ε := congrArg Prod.snd e
      have e1 : column (ψ ∘ halfPlanePoint) c r q = x.proj := congrArg Prod.fst e
      rcases hq with hq | hq <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      · rw [hx' _ strandHighEnd_mem e1, key _ strandHighEnd_mem rfl s hs]
        exact .inl (.inr ⟨mem_image_of_mem _ (mem_upperEnd_iff.2 ⟨s, hs, rfl⟩), rfl⟩)
      · rw [hx' _ strandLowEnd_mem e1, key _ strandLowEnd_mem rfl s hs]
        exact .inr ⟨mem_image_of_mem _ (mem_lowerEnd_iff.2 ⟨s, hs, rfl⟩), rfl⟩
  · rintro ((h | ⟨⟨q, hq, rfl⟩, rfl⟩) | ⟨⟨q, hq, rfl⟩, rfl⟩)
    · obtain ⟨x, hx, he, s, hs, rfl⟩ := (hT' ε).subset h
      refine ⟨x, hα.1.superset (.inl (mem_of_mem_statedEnds hψ hcap hβ hx he)),
        hα.2.superset (.inl ?_), s, hs, rfl⟩
      rcases hβ.2.subset he with h | ⟨_, h, -⟩
      exacts [h, h.elim]
    · obtain ⟨s, hs, rfl⟩ := mem_upperEnd_iff.1 hq
      exact ⟨_, colFrame_mem_support hα strandHighEnd_mem,
        hα.2.superset (.inr ⟨(strandHighEnd, μ), .inl rfl, rfl⟩), s, hs,
        key _ strandHighEnd_mem rfl s hs⟩
    · obtain ⟨s, hs, rfl⟩ := mem_lowerEnd_iff.1 hq
      exact ⟨_, colFrame_mem_support hα strandLowEnd_mem,
        hα.2.superset (.inr ⟨(strandLowEnd, ν), .inr rfl, rfl⟩), s, hs,
        key _ strandLowEnd_mem rfl s hs⟩

/-- No other end lies between the two ends of the pictures. -/
theorem noEndBetween (hψ : IsPositiveHalfPlaneChart o.toOther ψ) (hf : IsFlattening ψ c r w f)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (1 / 6 * x) (0 + 1 / 4 * y)))
    (hr : 0 < r) (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K) (ht : IsThin R r w γ)
    (h : AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E capTurnModel e γ) :
    NoEndBetween (𝓡∂ 2) {y | ∃ x ∈ γ.support, ∃ s ∈ Icc (-1 : ℝ) 1, flatLine R f w x s = y} (φ 0)
      (Prod.map φ (flatHeight c r w) '' lowerEnd) (Prod.map φ (flatHeight c r w) '' upperEnd) := by
  rintro _ ⟨x, hx, s, hs, rfl⟩ hb hcc _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ ⟨h1, h2⟩
  have hband : R x (w * s) ∈ bandSystemSet (pointBands R w γ.loop) (pointBands R w γ.arc) :=
    (bandSystemSet_pointBands γ).superset ⟨x, hx, s, hs, rfl⟩
  rcases ht.boundary_cases hψ hr hg h hband hb with ⟨p, hp, h0, -⟩ | hfar
  · linarith [lt_of_mem_capTurnModel hp.1]
  have e0 : φ 0 = ψ (halfPlanePoint 0) := by
    rw [show (0 : EuclideanHalfSpace 2) = halfPlanePt 0 0 from
      halfPlane_ext (max_self 0).symm rfl, hφ _ _ le_rfl]
    exact congrArg ψ (halfPlane_ext (by simp [halfPlanePt, halfPlanePoint])
      (by simp [halfPlanePt, halfPlanePoint]))
  have hedge : SameBoundaryEdge (ψ (halfPlanePoint 0)) (R x (w * s)).1 := by
    rw [SameBoundaryEdge, ← e0, ← hcc]
    exact mem_connectedComponentIn hb
  have e1 : f 1 (R x (w * s)) = (R x (w * s)).2 :=
    hf.eq_of_boundary (q := R x (w * s)) hψ hr hb hfar 1
  have h3 := hfar hedge
  rw [← e1, abs_div, abs_of_pos hr, le_div_iff₀ hr] at h3
  change c + r * (4 * w * q.2 - 5 / 16) ≤ f 1 (R x (w * s)) at h1
  change f 1 (R x (w * s)) ≤ c + r * (4 * w * q'.2 - 5 / 16) at h2
  have h4 : -(11 / 32) ≤ 4 * w * q.2 - 5 / 16 := by
    nlinarith [ht.pos, ht.le, (abs_le.1 hq.2.2).1]
  have h5 : 4 * w * q'.2 - 5 / 16 ≤ 0 := by
    nlinarith [ht.pos, ht.le, (abs_le.1 hq'.2.2).2]
  exact h3.not_gt (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)

/-! ### Thin bands outside the column -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Points which flattening moves into the half ball lie in the middle of the column. -/
theorem IsFlattening.mem_of_mem_halfBall (hf : IsFlattening ψ c r w f) (hr : 0 < r) (hw : 0 < w)
    (hw' : w ≤ 1 / 32)
    (hφ : ∀ x y, 0 ≤ x → φ (halfPlanePt x y) = ψ (halfPlanePt (1 / 6 * x) (0 + 1 / 4 * y)))
    {q : F × ℝ} (hq : (q.1, f 1 q) ∈ Prod.map φ (flatHeight c r w) '' standardHalfBall) :
    q ∈ (ψ '' {p | p.1 0 ≤ 1 / 2 ∧ |p.1 1| ≤ 3 / 4}) ×ˢ
      Icc (c + r * (-(31 / 32))) (c + r * (31 / 32)) := by
  obtain ⟨p, hp, e⟩ := hq
  have e1 : φ p.1 = q.1 := congrArg Prod.fst e
  have e2 : c + r * (4 * w * p.2 - 5 / 16) = f 1 q := congrArg Prod.snd e
  have hm : StrictMono fun s => f 1 (q.1, s) :=
    strictMono_of_deriv_pos (hf.deriv_pos 1 (right_mem_Icc.2 zero_le_one) q.1)
  have h1 := hf.far 1 q.1 (-(31 / 32)) (by norm_num [abs_of_pos])
  have h2 := hf.far 1 q.1 (31 / 32) (by norm_num [abs_of_pos])
  have h3 : -(11 / 16) ≤ 4 * w * p.2 - 5 / 16 := by nlinarith [hp.2.1]
  have h4 : 4 * w * p.2 - 5 / 16 ≤ 1 / 16 := by nlinarith [hp.2.2]
  refine ⟨⟨halfPlanePt (1 / 6 * p.1.1 0) (0 + 1 / 4 * p.1.1 1), ⟨?_, ?_⟩, ?_⟩,
    hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
  · exact max_le (by linarith [(abs_le.1 (hp.1 0)).2]) (by norm_num)
  · show |0 + 1 / 4 * p.1.1 1| ≤ 3 / 4
    rw [zero_add, abs_mul, abs_of_pos (by norm_num)]
    linarith [hp.1 1]
  · rw [← hφ _ _ p.1.2, Export.halfPlanePt_coords, e1]
  · show f 1 (q.1, c + r * (-(31 / 32))) ≤ f 1 (q.1, q.2)
    rw [h1]
    show _ ≤ f 1 q
    rw [← e2]
    nlinarith
  · show f 1 (q.1, q.2) ≤ f 1 (q.1, c + r * (31 / 32))
    rw [h2]
    show f 1 q ≤ _
    rw [← e2]
    nlinarith

/-- Thin bands along the fixed part avoid the middle of the column. -/
theorem eventually_notMem [T2Space F] (hψ : IsPositiveHalfPlaneChart o.toOther ψ)
    (hK : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K) (hKγ : K ⊆ γ.support) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (pointBands R w₀ γ.loop)
      (pointBands R w₀ γ.arc)) (h0 : ∀ x ∈ γ.support, R x 0 = x.proj) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ s, |s| ≤ w → R x s ∉
      (ψ '' {p | p.1 0 ≤ 1 / 2 ∧ |p.1 1| ≤ 3 / 4}) ×ˢ
        Icc (c + r * (-(31 / 32))) (c + r * (31 / 32)) := by
  have hr := hK.1
  have hA : IsOpen ((ψ '' {p | p.1 0 < 1 ∧ |p.1 1| < 1}) ×ˢ Ioo (c - r) (c + r)) := by
    have hc : ∀ i, Continuous fun p : EuclideanHalfSpace 2 => p.1 i := fun i => by fun_prop
    exact (hψ.1.isOpenMap _ ((isOpen_lt (hc 0) continuous_const).inter
      (isOpen_lt (hc 1).abs continuous_const))).prod isOpen_Ioo
  have hB : IsCompact ((ψ '' {p | p.1 0 ≤ 1 / 2 ∧ |p.1 1| ≤ 3 / 4}) ×ˢ
      Icc (c + r * (-(31 / 32))) (c + r * (31 / 32))) := by
    have hc : ∀ i, Continuous fun p : EuclideanHalfSpace 2 => p.1 i := fun i => by fun_prop
    refine ((TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset
      ((isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 1).abs continuous_const))
      fun p hp i => ?_).image hψ.1.continuous).prod isCompact_Icc
    fin_cases i
    exacts [(abs_of_nonneg p.2).trans_le (hp.1.trans (by norm_num)), hp.2.trans (by norm_num)]
  filter_upwards [eventually_forall_pointBands_notMem hw₀ hp h0 hA hB (prod_mono
    (image_mono fun p hp => ⟨hp.1.trans_lt (by norm_num), hp.2.trans_lt (by norm_num)⟩)
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with w hw x hx
  refine hw x (hKγ hx) fun hxA => Set.disjoint_left.1 hK.2.2.2 (mem_image_of_mem _ hx) ?_
  obtain ⟨⟨p, hp, e⟩, hh⟩ := hxA
  refine ⟨!₂[p.1 0, p.1 1, (x.proj.2 - c) / r], ⟨p.2, fun i => ?_⟩, Prod.ext ?_ ?_⟩
  · fin_cases i
    · exact (abs_of_nonneg p.2).trans_lt hp.1
    · exact hp.2
    · show |(x.proj.2 - c) / r| < 1
      rw [abs_div, abs_of_pos hr, div_lt_one hr]
      exact abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · exact (congrArg ψ (halfPlane_ext (max_eq_left p.2) rfl :
      halfPlanePoint !₂[p.1 0, p.1 1, (x.proj.2 - c) / r] = p)).trans e
  · show c + r * ((x.proj.2 - c) / r) = x.proj.2
    rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel]

/-- The models of an exchange of states. -/
def exchangeModel : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
  ![strandsModel, strandsModel, capTurnModel]

/-- The ends of the models of an exchange of states. -/
def exchangeEnds (μ ν : ℤˣ) : Fin 3 → Set (EuclideanSpace ℝ (Fin 3) × ℤˣ) :=
  ![{(strandHighEnd, μ), (strandLowEnd, ν)}, {(strandHighEnd, ν), (strandLowEnd, μ)}, ∅]

/-- **An exchange of states of bands from curves.**  Two tangles with strands in a column at the
edge, with exchanged states, and one with a cap there have thickenings which are related by an
exchange of states. -/
theorem exists_isStateExchange_of_agreesInColumn [T2Space F]
    (hψ : IsPositiveHalfPlaneChart o.toOther ψ) (hK : IsColumn (ψ ∘ halfPlanePoint) halfBox c r K)
    (hg : IsHeightGap (ψ (halfPlanePoint 0)) c r K) {μ ν : ℤˣ}
    {γ : Fin 3 → Canon.Skein.StatedTangle F}
    (hγ : ∀ j, AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E (exchangeModel j)
      (exchangeEnds μ ν j) (γ j)) :
    ∃ T : Fin 3 → StatedSurfaceTangle (𝓡∂ 2) F,
      StatedTangle.IsStateExchange o μ ν (T 0) (T 1) (T 2) ∧
      ∀ j, tangleClassEquiv o (Quot.mk _ (T j)) = TangleClass.mk (γ j) := by
  obtain ⟨R, hR, hT⟩ := exists_thickening γ
  choose w₀ hw₀ hT using hT
  have h0 : ∀ j, ∀ x ∈ (γ j).support, R x 0 = x.proj := by
    intro j x hx
    have hal := (hT j _ (hw₀ j) le_rfl).2
    rcases hx with hx | hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      simpa using hal.loop_core i t
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      simpa using hal.arc_core i t ht
  have hS : ∀ j, IsFlatModel (exchangeModel j) := fun j => by
    fin_cases j
    exacts [isFlatModel_strandsModel, isFlatModel_strandsModel, isFlatModel_capTurnModel]
  have hr := hK.1
  -- the half width
  obtain ⟨w, ⟨hwle, hw', hend, hoff⟩, hw⟩ := ((eventually_all.2 fun j =>
    (eventually_le_nhds (hw₀ j)).filter_mono nhdsWithin_le_nhds).and
      (((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 32)).filter_mono nhdsWithin_le_nhds).and
        ((eventually_all.2 fun j => eventually_all.2 fun a : (γ j).End =>
          ((tendsto_id.mul_const ((γ j).endPoint a).vector.2).eventually_le_const
            (by rw [zero_mul]; positivity : 0 * ((γ j).endPoint a).vector.2 < r / 32)).filter_mono
              nhdsWithin_le_nhds).and
        (eventually_notMem hψ hK (γ := γ 2) (subset_union_left.trans (hγ 2).1.superset) (hw₀ 2)
          (hT 2 _ (hw₀ 2) le_rfl).1 (h0 2)))) |>.and self_mem_nhdsWithin).exists
  have hw : 0 < w := hw
  have ht : ∀ j, IsThin R r w (γ j) := fun j =>
    ⟨hR, hw, hw', hend j, (hT j w hw (hwle j)).1, (hT j w hw (hwle j)).2⟩
  obtain ⟨f, hf⟩ := exists_isFlattening hψ c hr hw.le hw'
  choose T hclass hbands hstates using fun j => (ht j).exists_flattened hψ hr hg (hγ j) (hS j) hf
  refine ⟨T, ?_, hclass⟩
  obtain ⟨φ, hφ, hφψ⟩ := Export.exists_affineChart hψ 0 (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hoff' : ∀ x ∈ K, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatLine R f w x s ∉ Prod.map φ (flatHeight c r w) '' standardHalfBall := fun x hx s hs h =>
    hoff x hx (w * s) (by
      rw [abs_mul, abs_of_pos hw]
      nlinarith [abs_le.2 hs]) (hf.mem_of_mem_halfBall hr hw hw' hφψ h)
  refine isStateExchange_iff.2 ⟨φ, flatHeight c r w,
    Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hφ, isHeightChange_flatHeight hr hw,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hbands]
    exact (ht 0).inter_halfBall hf (hS 0) hφψ hψ.1.injective (hγ 0) hoff' isPictureOf_strandsModel
  · rw [hbands]
    exact (ht 2).inter_halfBall hf (hS 2) hφψ hψ.1.injective (hγ 2) hoff' isPictureOf_capTurnModel
  · rw [hbands, hbands]
    exact Subset.antisymm
      ((ht 0).diff_halfBall_subset hf (hS 0) hφψ (hγ 0) (hγ 2)
        fun p hp h => (mem_capTurnModel_iff h).2 hp)
      ((ht 2).diff_halfBall_subset hf (hS 2) hφψ (hγ 2) (hγ 0)
        fun p hp h => (mem_capTurnModel_iff h).1 hp)
  · rw [hbands, hbands, (hγ 1).1, (hγ 0).1]
    rfl
  · rw [hbands]
    exact noEndBetween hψ hf hφψ hr hg (ht 2) (hγ 2)
  · exact states_eq hψ hf hφψ (ht 0) (hγ 0) (hγ 2) (hstates 0) (hstates 2)
  · exact states_eq hψ hf hφψ (ht 1) (hγ 1) (hγ 2) (hstates 1) (hstates 2)

end Links5
