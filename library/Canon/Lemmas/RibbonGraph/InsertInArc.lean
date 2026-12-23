/-
A diagram inserted on an arc of a ribbon.
-/
import Canon.Lemmas.RibbonGraph.StraightLegs
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCoupon
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.RibbonDiagram.Figure

/-!
# A diagram inserted on an arc of a ribbon

Near an inner point of a ribbon of a diagram let the ribbon be vertical with its framing in the
class of the first coordinate direction.  Then in every small enough box round the point a
diagram with one point below and one above takes the place of the arc.

## Main results

* `RibbonGraphB.Diagram.exists_insert`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The vertical square over the middle of the box. -/
def boxSquare (o : ℝ × ℝ × ℝ) (ε : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  boxMap o ε (1 / 2, q.1, q.2)

theorem fderiv_boxSquare (o : ℝ × ℝ × ℝ) (ε : ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ (boxSquare o ε) q w = ε • ((0 : ℝ), w.1, w.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), q))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (hasFDerivAt_id q)
  show fderiv ℝ (fun q : ℝ × ℝ => boxMap o ε ((1 / 2 : ℝ), q)) q w = _
  rw [fderiv_boxMap_comp h.differentiableAt, h.fderiv]
  rfl

theorem boxSquare_mem_closedCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((1 / 2 : ℝ), q.1, q.2) ∈ closedCube :=
  ⟨⟨⟨by norm_num, by norm_num⟩, hq.1⟩, hq.2⟩

/-- The corner of the box of size `ε` centred at `q`. -/
def boxCorner (q : ℝ × ℝ × ℝ) (ε : ℝ) : ℝ × ℝ × ℝ :=
  q - ε • ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ)

theorem boxMap_boxCorner (q : ℝ × ℝ × ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    boxMap (boxCorner q ε) ε p = q + ε • (p - (1 / 2, 1 / 2, 1 / 2)) := by
  rw [boxMap, boxCorner, smul_sub]
  abel

theorem dist_boxMap_le {q : ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ × ℝ} (hp : p ∈ closedCube) :
    dist (boxMap (boxCorner q ε) ε p) q ≤ ε / 2 := by
  rw [boxMap_boxCorner, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
  have : ‖p - ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ)‖ ≤ 1 / 2 := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  calc ε * ‖p - ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ)‖ ≤ ε * (1 / 2) :=
        mul_le_mul_of_nonneg_left this hε
    _ = ε / 2 := by ring

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- About an inner point of a ribbon the ribbon is vertical, with the sign `up`, and framed in
the class of the first coordinate direction. -/
def IsUprightAt (D : Diagram A B) (r : Fin D.graph.ribbons) (s₀ : ℝ) (up : Bool) : Prop :=
  ∀ᶠ s in 𝓝 s₀, (D.strand r s).1 = (D.strand r s₀).1 ∧
    (D.strand r s).2.1 = (D.strand r s₀).2.1 ∧ 0 < outward up * (deriv (D.strand r) s).2.2 ∧
    ∃ β > (0 : ℝ), ∃ κ : ℝ,
      D.framing r s = β • ((1, 0, 0) : ℝ × ℝ × ℝ) + κ • deriv (D.strand r) s

/-- A window round a vertical inner point of a ribbon, in which small boxes meet only an arc. -/
theorem exists_window {D : Diagram A B} {r : Fin D.graph.ribbons} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {up : Bool} (hv : D.IsUprightAt r s₀ up) :
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), Icc (s₀ - η) (s₀ + η) ⊆ Ioo 0 1 ∧
      (∀ s ∈ Icc (s₀ - η) (s₀ + η), (D.strand r s).1 = (D.strand r s₀).1 ∧
        (D.strand r s).2.1 = (D.strand r s₀).2.1 ∧ 0 < outward up * (deriv (D.strand r) s).2.2 ∧
        (deriv (D.strand r) s).1 = 0 ∧ (deriv (D.strand r) s).2.1 = 0 ∧
        ∃ β > (0 : ℝ), ∃ κ : ℝ,
          D.framing r s = β • ((1, 0, 0) : ℝ × ℝ × ℝ) + κ • deriv (D.strand r) s) ∧
      Metric.ball (D.strand r s₀) ρ ⊆ openCube ∧
      (∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s ∈ Metric.ball (D.strand r s₀) ρ →
        r' = r ∧ s ∈ Ioo (s₀ - η) (s₀ + η)) ∧
      ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∉ Metric.ball (D.strand r s₀) ρ := by
  have hev : ∀ᶠ s in 𝓝 s₀, ((D.strand r s).1 = (D.strand r s₀).1 ∧
        (D.strand r s).2.1 = (D.strand r s₀).2.1 ∧ 0 < outward up * (deriv (D.strand r) s).2.2 ∧
        (deriv (D.strand r) s).1 = 0 ∧ (deriv (D.strand r) s).2.1 = 0 ∧
        ∃ β > (0 : ℝ), ∃ κ : ℝ,
          D.framing r s = β • ((1, 0, 0) : ℝ × ℝ × ℝ) + κ • deriv (D.strand r) s) ∧
      s ∈ Ioo (0 : ℝ) 1 := by
    have hd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
    filter_upwards [hv, hv.eventually_nhds, isOpen_Ioo.mem_nhds hs₀] with s hs hs' hmem
    refine ⟨⟨hs.1, hs.2.1, hs.2.2.1, ?_, ?_, hs.2.2.2⟩, hmem⟩
    · have h1 : HasDerivAt (fun t => (D.strand r t).1) (deriv (D.strand r) s).1 s :=
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hd s).hasDerivAt)
      rw [← h1.deriv]
      exact (Filter.EventuallyEq.deriv_eq (f := fun _ => (D.strand r s₀).1)
        (hs'.mono fun t ht => ht.1)).trans (deriv_const _ _)
    · have h1 : HasDerivAt (fun t => (D.strand r t).2.1) (deriv (D.strand r) s).2.1 s :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
          |>.comp_hasDerivAt s (hd s).hasDerivAt)
      rw [← h1.deriv]
      exact (Filter.EventuallyEq.deriv_eq (f := fun _ => (D.strand r s₀).2.1)
        (hs'.mono fun t ht => ht.2.1)).trans (deriv_const _ _)
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set η := η₁ / 2 with hη
  have hw : ∀ s ∈ Icc (s₀ - η) (s₀ + η), dist s s₀ < η₁ := fun s hs => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  set q := D.strand r s₀ with hq
  have hη0 : 0 < η := by positivity
  set K : Set (ℝ × ℝ × ℝ) :=
    (⋃ r', D.strand r' '' (Icc (0 : ℝ) 1 \ (if r' = r then Ioo (s₀ - η) (s₀ + η) else ∅))) ∪
      ⋃ c, D.plaque c '' unitSquare with hK
  have hKc : IsCompact K := by
    refine IsCompact.union (isCompact_iUnion fun r' => ?_) (isCompact_iUnion fun c =>
      ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous))
    refine IsCompact.image (isCompact_Icc.diff ?_) (D.strand_contDiff r').continuous
    split_ifs
    · exact isOpen_Ioo
    · exact isOpen_empty
  have hqK : q ∉ K := by
    rintro (hmem | hmem)
    · obtain ⟨r', s, ⟨hs, hnot⟩, he⟩ := mem_iUnion.1 hmem
      obtain ⟨rfl, h | ⟨-, h⟩⟩ := D.strand_injective r' r s s₀ hs (Ioo_subset_Icc_self hs₀) he
      · rw [if_pos rfl, h] at hnot
        exact hnot ⟨by linarith, by linarith⟩
      · rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h <;>
          linarith [hs.1, hs.2, hs₀.1, hs₀.2]
    · obtain ⟨c, x, hx, he⟩ := mem_iUnion.1 hmem
      obtain ⟨e, top, -, h, -⟩ :=
        D.strand_plaque r c s₀ x (Ioo_subset_Icc_self hs₀) hx he.symm
      cases e <;> simp [level] at h <;> linarith [hs₀.1, hs₀.2]
  have hqcube : q ∈ openCube := D.strand_mem_openCube r s₀ (Ioo_subset_Icc_self hs₀) fun e _ h => by
    cases e <;> simp [level] at h <;> linarith [hs₀.1, hs₀.2]
  obtain ⟨ρ, hρ, hρsub⟩ :=
    Metric.isOpen_iff.1 ((((isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk continuous_snd.fst)).inter
        (isOpen_Ioo.preimage continuous_snd.snd)).inter hKc.isClosed.isOpen_compl) q ⟨hqcube, hqK⟩
  refine ⟨η, hη0, ρ, hρ, fun s hs => (hball (hw s hs)).2, fun s hs => (hball (hw s hs)).1,
    fun x hx => (hρsub hx).1, fun r' s hs hmem => ?_,
    fun c x hx hmem => (hρsub hmem).2 (Or.inr (mem_iUnion.2 ⟨c, x, hx, rfl⟩))⟩
  by_contra hno
  refine (hρsub hmem).2 (Or.inl (mem_iUnion.2 ⟨r', s, ⟨hs, fun h => hno ?_⟩, rfl⟩))
  by_cases hr : r' = r
  · rw [if_pos hr] at h
    exact ⟨hr, h⟩
  · rw [if_neg hr] at h
    exact absurd h (notMem_empty s)

/-- **A diagram inserted on an arc.** -/
theorem exists_insert (D : Diagram A B) {r : Fin D.graph.ribbons} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {up : Bool} (hv : D.IsUprightAt r s₀ up) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ F : Diagram (RibbonDiagramB.point (D.colouring.ribbon r, D.graph.dir r == up))
        (RibbonDiagramB.point (D.colouring.ribbon r, D.graph.dir r == up)),
      ∃ D' : Diagram A B,
        D'.figure.1 = {z ∈ D.figure.1 | z.1 ∉ boxMap (boxCorner (D.strand r s₀) ε) ε '' openCube} ∪
            (F.figure.map (boxMap (boxCorner (D.strand r s₀) ε) ε)).1 ∧
        D'.figure.2 = D.figure.2 ∪ (F.figure.map (boxMap (boxCorner (D.strand r s₀) ε) ε)).2 := by
  obtain ⟨η, hη, ρ, hρ, hI, hwin, hρcube, hρstrand, hρplaque⟩ := exists_window hs₀ hv
  set q := D.strand r s₀ with hq
  have hd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  -- the height along the arc
  set w : ℝ → ℝ := fun s => outward up * ((D.strand r s).2.2 - q.2.2) with hw
  have hwd : ∀ s, HasDerivAt w (outward up * (deriv (D.strand r) s).2.2) s := fun s =>
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt s (hd s).hasDerivAt).sub_const _).const_mul _
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun s => (hwd s).continuousAt
  have hwmono : StrictMonoOn w (Icc (s₀ - η) (s₀ + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hwc.continuousOn fun s hs => by
      rw [(hwd s).deriv]
      exact (hwin s (interior_subset hs)).2.2.1
  have hw0 : w s₀ = 0 := by simp [hw, hq]
  have hlo' : w (s₀ - η) < 0 := hw0 ▸ hwmono (left_mem_Icc.2 (by linarith))
    (⟨by linarith, by linarith⟩) (by linarith)
  have hhi' : 0 < w (s₀ + η) := hw0 ▸ hwmono ⟨by linarith, by linarith⟩
    (right_mem_Icc.2 (by linarith)) (by linarith)
  refine ⟨min ρ (2 * min (-w (s₀ - η)) (w (s₀ + η))),
    lt_min hρ (by have := lt_min (neg_pos.2 hlo') hhi'; linarith), fun ε hε F => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hερ : ε / 2 < ρ := by
    have := hε.2.trans_le (min_le_left _ _)
    linarith
  have hε2 : ε / 2 < -w (s₀ - η) ∧ ε / 2 < w (s₀ + η) := by
    have h := hε.2.trans_le (min_le_right _ _)
    constructor
    · linarith [min_le_left (-w (s₀ - η)) (w (s₀ + η))]
    · linarith [min_le_right (-w (s₀ - η)) (w (s₀ + η))]
  obtain ⟨lo, hlo, hwlo⟩ := intermediate_value_Icc (by linarith : s₀ - η ≤ s₀) hwc.continuousOn
    (show -(ε / 2) ∈ Icc (w (s₀ - η)) (w s₀) by rw [hw0]; constructor <;> linarith [hε2.1])
  obtain ⟨hi, hhi, hwhi⟩ := intermediate_value_Icc (by linarith : s₀ ≤ s₀ + η) hwc.continuousOn
    (show ε / 2 ∈ Icc (w s₀) (w (s₀ + η)) by rw [hw0]; constructor <;> linarith [hε2.2])
  have hloI : lo ∈ Icc (s₀ - η) (s₀ + η) := ⟨hlo.1, by linarith [hlo.2]⟩
  have hhiI : hi ∈ Icc (s₀ - η) (s₀ + η) := ⟨by linarith [hhi.1], hhi.2⟩
  have hlohi : lo < hi := (hwmono.lt_iff_lt hloI hhiI).1 (by rw [hwlo, hwhi]; linarith)
  set o := boxCorner q ε with ho
  have hsub : Icc lo hi ⊆ Icc (s₀ - η) (s₀ + η) := Icc_subset_Icc hloI.1 hhiI.2
  have hball : ∀ p ∈ closedCube, boxMap o ε p ∈ Metric.ball q ρ := fun p hp =>
    (dist_boxMap_le hε0.le hp).trans_lt hερ
  -- a point of the ribbon in the window
  have hpt : ∀ s ∈ Icc (s₀ - η) (s₀ + η),
      D.strand r s = boxMap o ε (1 / 2, 1 / 2, 1 / 2 + outward up * w s / ε) := fun s hs => by
    obtain ⟨h1, h2, -⟩ := hwin s hs
    rw [boxMap_boxCorner]
    simp only [hw, ← mul_assoc, outward_mul_self, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [h1, hq]
    · simp [h2, hq]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring
  have hlevel : D.strand r lo = boxMap o ε (1 / 2, 1 / 2, level (!up)) ∧
      D.strand r hi = boxMap o ε (1 / 2, 1 / 2, level up) := by
    rw [hpt lo hloI, hpt hi hhiI, hwlo, hwhi]
    have h : ∀ x : ℝ, x = ε / 2 ∨ x = -(ε / 2) → outward up * x / ε = outward up * (x / ε) :=
      fun x _ => mul_div_assoc _ _ _
    constructor <;> congr 3 <;> cases up <;> simp [level, outward] <;> field_simp <;> ring
  have hcube : ∀ s ∈ Icc lo hi,
      ((1 / 2 : ℝ), (1 / 2 : ℝ), 1 / 2 + outward up * w s / ε) ∈ closedCube := fun s hs => by
    have h1 := hwmono.monotoneOn hloI (hsub hs) hs.1
    have h2 := hwmono.monotoneOn (hsub hs) hhiI hs.2
    rw [hwlo] at h1
    rw [hwhi] at h2
    have h3 : -(ε / 2) ≤ outward up * w s ∧ outward up * w s ≤ ε / 2 := by
      cases up <;> simp [outward] <;> constructor <;> linarith
    refine ⟨by norm_num [unitSquare], ?_, ?_⟩
    · have := div_le_div_of_nonneg_right h3.1 hε0.le
      rw [show -(ε / 2) / ε = -(1 / 2) by field_simp] at this
      simp only
      linarith
    · have := div_le_div_of_nonneg_right h3.2 hε0.le
      rw [show ε / 2 / ε = 1 / 2 by field_simp] at this
      simp only
      linarith
  -- the points of the diagram in the box
  have hmeet : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → ∀ p ∈ closedCube, D.strand r' s = boxMap o ε p →
      r' = r ∧ s ∈ Icc lo hi ∧ (s = lo ∨ s = hi ∨ p ∈ openCube) := by
    intro r' s hs p hp he
    obtain ⟨rfl, hsw⟩ := hρstrand r' s hs (he ▸ hball p hp)
    have hsw' := Ioo_subset_Icc_self hsw
    have hpe := boxMap_injective hε0.ne' ((hpt s hsw').symm.trans he)
    have hp3 := hp.2
    rw [← hpe] at hp3
    have hb : w s ∈ Icc (-(ε / 2)) (ε / 2) := by
      have h1 : outward up * w s / ε ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        simp only [mem_Icc] at hp3 ⊢
        constructor <;> linarith [hp3.1, hp3.2]
      rw [mem_Icc, le_div_iff₀ hε0, div_le_iff₀ hε0] at h1
      cases up <;> simp [outward] at h1 <;> constructor <;> linarith [h1.1, h1.2]
    have hsl : lo ≤ s := (hwmono.le_iff_le hloI hsw').1 (by rw [hwlo]; exact hb.1)
    have hsh : s ≤ hi := (hwmono.le_iff_le hsw' hhiI).1 (by rw [hwhi]; exact hb.2)
    refine ⟨rfl, ⟨hsl, hsh⟩, ?_⟩
    rcases hsl.lt_or_eq with h | h
    · rcases hsh.lt_or_eq with h' | h'
      · refine Or.inr (Or.inr ?_)
        have h1 := hwmono hloI hsw' h
        have h2 := hwmono hsw' hhiI h'
        rw [hwlo] at h1
        rw [hwhi] at h2
        have h3 : -(1 / 2 : ℝ) < outward up * w s / ε ∧ outward up * w s / ε < 1 / 2 := by
          rw [lt_div_iff₀ hε0, div_lt_iff₀ hε0]
          cases up <;> simp [outward] <;> constructor <;> linarith
        rw [← hpe]
        refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp only <;> linarith [h3.1, h3.2]
      · exact Or.inr (Or.inl h')
    · exact Or.inl h.symm
  -- the cut
  have hupward : ∀ x, fderiv ℝ (boxSquare o ε) x (1, 0) = ε • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ∧
      fderiv ℝ (boxSquare o ε) x (0, 1) = ε • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := fun x =>
    ⟨fderiv_boxSquare o ε x _, fderiv_boxSquare o ε x _⟩
  have htangent : ∀ t ∈ Icc (s₀ - η) (s₀ + η), ∀ x, ∃ a : ℝ, ∃ b > 0, deriv (D.strand r) t =
      a • fderiv ℝ (boxSquare o ε) x (1, 0) +
        (b * outward up) • fderiv ℝ (boxSquare o ε) x (0, 1) := by
    intro t ht x
    obtain ⟨-, -, h3, h4, h5, -⟩ := hwin t ht
    refine ⟨0, outward up * (deriv (D.strand r) t).2.2 / ε, div_pos h3 hε0, ?_⟩
    rw [(hupward x).2, zero_smul, zero_add, smul_smul]
    have e : outward up * (deriv (D.strand r) t).2.2 / ε * outward up * ε =
        (deriv (D.strand r) t).2.2 := by
      field_simp
      linear_combination (deriv (D.strand r) t).2.2 * outward_mul_self up
    rw [e]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [h4, h5]
  have hfront : ∀ t ∈ Icc (s₀ - η) (s₀ + η), ∀ x,
      0 < det3 (fderiv ℝ (boxSquare o ε) x (1, 0)) (fderiv ℝ (boxSquare o ε) x (0, 1))
        (D.framing r t) := by
    intro t ht x
    obtain ⟨-, -, -, h4, -, β, hβ, κ, hf⟩ := hwin t ht
    rw [(hupward x).1, (hupward x).2, hf]
    simp [det3, h4]
    positivity
  obtain ⟨D₁, T, hfig1, hfig2⟩ : ∃ (D₁ : Diagram A B) (T : Arrow C),
      D₁.figure.1 = {z ∈ D.figure.1 | z.1 ∉ D.strand r '' Ioo lo hi} ∧
      D₁.figure.2 = insert (unitSquare.domRestrict (boxSquare o ε), T) D.figure.2 := by
    let X : D.Cut :=
      { r := r
        lo := lo
        hi := hi
        up := up
        square := boxSquare o ε
        xin := 1 / 2
        xout := 1 / 2
        lo_pos := (hI hloI).1
        lo_lt_hi := hlohi
        hi_lt_one := (hI hhiI).2
        square_contDiff := contDiff_boxMap.comp (contDiff_const.prodMk contDiff_id)
        square_upward := fun x _ => by
          rw [(hupward x).2]
          simpa using hε0
        square_immersion := fun x _ a b hab => by
          rw [fderiv_boxSquare, fderiv_boxSquare] at hab
          simpa using smul_right_injective _ hε0.ne' hab
        square_injOn := fun a _ b _ hab => by
          simpa [boxSquare] using boxMap_injective hε0.ne' hab
        square_mem_openCube := fun x hx => hρcube (hball _ (boxSquare_mem_closedCube hx))
        square_ne_plaque := fun x hx c y hy he =>
          hρplaque c y hy (he ▸ hball _ (boxSquare_mem_closedCube hx))
        xin_mem := by norm_num
        xout_mem := by norm_num
        square_entry := hlevel.1.symm
        square_exit := hlevel.2.symm
        arc_subset := fun t ht => by
          refine ⟨(1 / 2, 1 / 2 + outward up * w t / ε), ?_, (hpt t (hsub ht)).symm⟩
          exact ⟨by norm_num, (hcube t ht).2⟩
        meets := fun x hx r' s hs he =>
          let h := hmeet r' s hs _ (boxSquare_mem_closedCube hx) he
          ⟨h.1, h.2.1⟩
        tangent_lo := htangent lo hloI _
        tangent_hi := htangent hi hhiI _
        front_lo := hfront lo hloI _
        front_hi := hfront hi hhiI _ }
    exact ⟨X.diagram, _, X.figure_diagram_fst, X.figure_diagram_snd⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, (unitSquare.domRestrict (D₁.plaque c₀),
      Arrow.mk (D₁.colouring.coupon c₀)) =
        ((unitSquare.domRestrict (boxSquare o ε), T) :
          (unitSquare → ℝ × ℝ × ℝ) × Arrow C) := by
    have h : ((unitSquare.domRestrict (boxSquare o ε), T) :
        (unitSquare → ℝ × ℝ × ℝ) × Arrow C) ∈ D₁.figure.2 := hfig2 ▸ mem_insert _ _
    exact h
  have hc₀sq : ∀ x ∈ unitSquare, D₁.plaque c₀ x = boxSquare o ε x := fun x hx =>
    congrFun (congrArg Prod.fst hc₀) ⟨x, hx⟩
  have hsq0 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by norm_num [unitSquare]
  have hold : ∀ c, c ≠ c₀ → (unitSquare.domRestrict (D₁.plaque c),
      Arrow.mk (D₁.colouring.coupon c)) ∈ D.figure.2 := by
    intro c hc
    have h : _ ∈ D₁.figure.2 := ⟨c, rfl⟩
    rw [hfig2] at h
    refine h.resolve_left fun h' => hc ?_
    exact (D₁.plaque_injective c c₀ _ _ hsq0 hsq0
      ((congrFun (congrArg Prod.fst h') ⟨_, hsq0⟩).trans (hc₀sq _ hsq0).symm)).1
  -- the ribbons of the cut diagram in the box
  have hpoint : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → ∀ p ∈ closedCube,
      D₁.strand r' s = boxMap o ε p → ∃ side, p = (1 / 2, 1 / 2, level side) := by
    intro r' s hs p hp he
    have hz : (D₁.strand r' s, (1 * outward (D₁.graph.dir r')) • deriv (D₁.strand r') s,
        (1 : ℝ) • D₁.framing r' s + (0 : ℝ) • deriv (D₁.strand r') s,
        D₁.colouring.ribbon r') ∈ D₁.figure.1 :=
      ⟨r', s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hfig1] at hz
    obtain ⟨⟨r₁, s₁, hs₁, a, -, b, -, c, heq⟩, hnot⟩ := hz
    have h1 : D.strand r₁ s₁ = boxMap o ε p := (congrArg Prod.fst heq).symm.trans he
    obtain ⟨rfl, hmem, hcase⟩ := hmeet r₁ s₁ hs₁ p hp h1
    have hne : s₁ ∉ Ioo lo hi := fun h => hnot ⟨s₁, h, (h1.trans he.symm)⟩
    rcases hmem.1.lt_or_eq with h | h
    · obtain rfl : s₁ = hi := hmem.2.antisymm (not_lt.1 fun h' => hne ⟨h, h'⟩)
      exact ⟨up, boxMap_injective hε0.ne' (h1.symm.trans hlevel.2)⟩
    · subst h
      exact ⟨!up, boxMap_injective hε0.ne' (h1.symm.trans hlevel.1)⟩
  have hlegx : ∀ b side, b ∈ D₁.graph.legs c₀ side →
      IsLegAt (D₁.strand b.1) (D₁.framing b.1) (D₁.plaque c₀) b.2 side (1 / 2) := by
    intro b side hb
    obtain ⟨xs, -, hxs, hall⟩ := D₁.legs_attached c₀ side
    rw [List.forall₂_iff_get] at hall
    obtain ⟨i, rfl⟩ := List.get_of_mem hb
    have hi' : i.1 < xs.length := hall.1 ▸ i.2
    have h := hall.2 i.1 i.2 hi'
    set x := xs.get ⟨i.1, hi'⟩ with hx
    have hxI := hxs x (List.get_mem _ _)
    have hsqx : (x, level side) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self hxI, level_mem_Icc side⟩
    have he := h.1.trans (hc₀sq _ hsqx)
    obtain ⟨side', hs'⟩ :=
      hpoint _ _ (level_mem_Icc _) _ (boxSquare_mem_closedCube hsqx) he
    simp only [Prod.mk.injEq] at hs'
    rw [hs'.2.1] at h
    exact h
  set S : Set (Fin D₁.graph.ribbons × Bool) := {b | ∃ side, b ∈ D₁.graph.legs c₀ side} with hS
  classical
  set side : Fin D₁.graph.ribbons × Bool → Bool := fun b =>
    if b ∈ D₁.graph.legs c₀ true then true else false with hside
  have hside_mem : ∀ b ∈ S, b ∈ D₁.graph.legs c₀ (side b) := by
    rintro b ⟨sd, hb⟩
    by_cases h : b ∈ D₁.graph.legs c₀ true
    · simp [hside, h]
    · cases sd
      · simpa [hside, h] using hb
      · exact absurd hb h
  have hside_eq : ∀ b sd, b ∈ D₁.graph.legs c₀ sd → side b = sd := fun b sd hb => by
    by_contra h
    exact D₁.graph.legs_disjoint c₀ (side b) c₀ sd (by simp [h]) (hside_mem b ⟨sd, hb⟩) hb
  have hlegS : ∀ b ∈ S, D₁.graph.annular b.1 = false ∧ ¬D₁.graph.IsFree b := by
    rintro b ⟨sd, hb⟩
    refine ⟨?_, fun h => h.2 c₀ sd hb⟩
    by_contra h
    exact D₁.graph.annular_not_leg b.1 b.2 c₀ sd (by simpa using h) hb
  have hlev : ∀ b ∈ S,
      D₁.strand b.1 (level b.2) = boxMap o ε (1 / 2, 1 / 2, level (side b)) := by
    intro b hb
    exact (hlegx b _ (hside_mem b hb)).1.trans
      (hc₀sq _ ⟨by norm_num, level_mem_Icc _⟩)
  -- near the bases of the square
  have hnear : ∀ b ∈ S, ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, ∃ s₁ ∈ Icc (s₀ - η) (s₀ + η),
      s₁ ∉ Ioo lo hi ∧ ∃ a > (0 : ℝ), ∃ β > (0 : ℝ), ∃ κ : ℝ,
        D₁.strand b.1 (fromEnd b.2 t) = D.strand r s₁ ∧
        (outward (D₁.graph.dir b.1)) • deriv (D₁.strand b.1) (fromEnd b.2 t) =
          (a * outward (D.graph.dir r)) • deriv (D.strand r) s₁ ∧
        D₁.framing b.1 (fromEnd b.2 t) = β • D.framing r s₁ + κ • deriv (D.strand r) s₁ ∧
        D₁.colouring.ribbon b.1 = D.colouring.ribbon r := by
    intro b hb
    have hc : Tendsto (fun t => D₁.strand b.1 (fromEnd b.2 t)) (𝓝 0)
        (𝓝 (boxMap o ε (1 / 2, 1 / 2, level (side b)))) := by
      have h := ((D₁.strand_contDiff b.1).continuous.comp
        (continuous_fromEnd b.2)).continuousAt (x := 0)
      have h' : Tendsto (fun t => D₁.strand b.1 (fromEnd b.2 t)) (𝓝 0)
          (𝓝 (D₁.strand b.1 (fromEnd b.2 0))) := h
      rwa [fromEnd_zero, hlev b hb] at h'
    have hball' : Metric.ball q ρ ∈ 𝓝 (boxMap o ε (1 / 2, 1 / 2, level (side b))) :=
      Metric.isOpen_ball.mem_nhds (hball _ ⟨hsq0, level_mem_Icc _⟩)
    filter_upwards [nhdsWithin_le_nhds (hc hball'), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))] with t ht ht0 ht1
    have ht01 : fromEnd b.2 t ∈ Icc (0 : ℝ) 1 := fromEnd_mem ⟨le_of_lt ht1, ht0⟩
    have hz : (D₁.strand b.1 (fromEnd b.2 t),
        (1 * outward (D₁.graph.dir b.1)) • deriv (D₁.strand b.1) (fromEnd b.2 t),
        (1 : ℝ) • D₁.framing b.1 (fromEnd b.2 t) + (0 : ℝ) • deriv (D₁.strand b.1) (fromEnd b.2 t),
        D₁.colouring.ribbon b.1) ∈ D₁.figure.1 :=
      ⟨b.1, _, ht01, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hfig1] at hz
    obtain ⟨⟨r₁, s₁, hs₁, a, ha, β, hβ, κ, heq⟩, hnot⟩ := hz
    simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero] at heq
    obtain ⟨h1, h2, h3, h4⟩ := heq
    obtain ⟨rfl, hsw⟩ := hρstrand r₁ s₁ hs₁ (h1 ▸ ht)
    exact ⟨s₁, Ioo_subset_Icc_self hsw, fun h => hnot ⟨s₁, h, h1.symm⟩, a, ha, β, hβ, κ, h1, h2,
      h3, h4⟩
  have hcol : ∀ b ∈ S, D₁.colouring.ribbon b.1 = D.colouring.ribbon r := fun b hb => by
    obtain ⟨t, ⟨s₁, -, -, a, -, β, -, κ, -, -, -, h⟩⟩ := (hnear b hb).exists
    exact h
  have hupw : ∀ b ∈ S, (D.graph.dir r == up) = D₁.graph.upward b (!side b) := by
    intro b hb
    obtain ⟨s₁, hs₁, -, a, ha, β, -, κ, h1, h2, -⟩ := (hnear b hb).self_of_nhdsWithin self_mem_Iic
    rw [fromEnd_zero] at h1 h2
    obtain ⟨-, ⟨x, y, hy, hleg⟩, -⟩ := hlegx b _ (hside_mem b hb)
    have hpl : ∀ v, fderiv ℝ (D₁.plaque c₀) ((1 / 2 : ℝ), level (side b)) v =
        fderiv ℝ (boxSquare o ε) ((1 / 2 : ℝ), level (side b)) v := fun v => by
      have hmem : ((1 / 2 : ℝ), level (side b)) ∈ unitSquare := ⟨by norm_num, level_mem_Icc _⟩
      have hU : UniqueDiffWithinAt ℝ unitSquare ((1 / 2 : ℝ), level (side b)) :=
        (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hmem
      have h := fderivWithin_congr (fun z hz => hc₀sq z hz) (hc₀sq _ hmem) (𝕜 := ℝ)
      have hdsq : Differentiable ℝ (boxSquare o ε) := 
        (contDiff_boxMap.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      rw [((D₁.plaque_contDiff c₀).differentiable (by simp) _).fderivWithin hU,
        (hdsq _).fderivWithin hU] at h
      rw [h]
    rw [hpl, hpl, (hupward _).1, (hupward _).2] at hleg
    have hz := congrArg (fun v => v.2.2) hleg
    have hz2 := congrArg (fun v => v.2.2) h2
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, mul_one, zero_add] at hz hz2
    obtain ⟨-, -, h3, -⟩ := hwin s₁ hs₁
    have hσ : ∀ a b : Bool, (a == b) = true ↔ 0 < outward a * outward b := by
      intro a b
      cases a <;> cases b <;> simp [outward]
    have key : 0 < outward (D.graph.dir r) * outward up *
        (outward (D₁.graph.dir b.1) * -outward b.2 * outward (side b)) := by
      have e1 : outward (D₁.graph.dir b.1) * -outward b.2 * outward (side b) * (y * ε) =
          a * (outward (D.graph.dir r) * (deriv (D.strand r) s₁).2.2) := by
        linear_combination (-(outward (D₁.graph.dir b.1) * -outward b.2)) * hz +
          (outward b.2 * outward b.2) * hz2 +
          (a * outward (D.graph.dir r) * (deriv (D.strand r) s₁).2.2) * outward_mul_self b.2
      have hpos : 0 < outward (D.graph.dir r) * outward up *
          (outward (D₁.graph.dir b.1) * -outward b.2 * outward (side b)) * (y * ε) := by
        rw [mul_assoc _ _ (y * ε), e1]
        have : outward (D.graph.dir r) * outward up *
            (a * (outward (D.graph.dir r) * (deriv (D.strand r) s₁).2.2)) =
              a * (outward up * (deriv (D.strand r) s₁).2.2) := by
          linear_combination
            (a * outward up * (deriv (D.strand r) s₁).2.2) * outward_mul_self (D.graph.dir r)
        rw [this]
        exact mul_pos ha h3
      exact (pos_iff_pos_of_mul_pos hpos).2 (mul_pos hy hε0)
    show _ = ((b.2 == D₁.graph.dir b.1) == !side b)
    clear_value side
    revert key
    cases D.graph.dir r <;> cases up <;> cases D₁.graph.dir b.1 <;> cases b.2 <;>
      cases side b <;> simp [outward]
  have hend : ∀ b ∈ S, D₁.EndsOutside o ε b (side b) (1 / 2, 1 / 2) := by
    intro b hb
    refine ⟨hlev b hb, ?_⟩
    have hz0 : ∀ᶠ t in 𝓝 (0 : ℝ), |(boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.2 -
        level (side b)| < 1 / 2 := by
      have hc : Continuous fun t => |(boxInv o ε (D₁.strand b.1 (fromEnd b.2 t))).2.2 -
          level (side b)| :=
        ((continuous_snd.comp (continuous_snd.comp (((D₁.strand_contDiff b.1).continuous.comp
          (continuous_fromEnd b.2)).sub continuous_const |>.const_smul ε⁻¹))).sub
            continuous_const).abs
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      simp only [fromEnd_zero, hlev b hb, boxInv_boxMap hε0.ne']
      norm_num
    filter_upwards [hnear b hb, self_mem_nhdsWithin, nhdsWithin_le_nhds hz0,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))] with t ht ht0 htz ht1
    obtain ⟨s₁, hs₁, hnot, a, ha, β, hβ, κ, h1, h2, h3, -⟩ := ht
    have e : boxInv o ε (D₁.strand b.1 (fromEnd b.2 t)) =
        (1 / 2, 1 / 2, 1 / 2 + outward up * w s₁ / ε) := by
      rw [h1, hpt s₁ hs₁, boxInv_boxMap hε0.ne']
    rw [e] at htz ⊢
    refine ⟨rfl, rfl, fun htneg => ?_, ?_⟩
    · -- outside, and only the end is on the face
      have hne : 1 / 2 + outward up * w s₁ / ε ≠ level (side b) := fun h => by
        have h' : D₁.strand b.1 (fromEnd b.2 t) = D₁.strand b.1 (level b.2) := by
          rw [hlev b hb, h1, hpt s₁ hs₁, h]
        obtain ⟨-, h4 | ⟨h4, -⟩⟩ := D₁.strand_injective _ _ _ _
          (fromEnd_mem ⟨le_of_lt ht1, ht0⟩) (level_mem_Icc _) h'
        · have := congrArg (toEnd b.2) h4
          rw [toEnd_fromEnd, toEnd_level] at this
          exact htneg.ne this
        · rw [(hlegS b hb).1] at h4
          exact Bool.false_ne_true h4
      have hout : 1 / 2 ≤ |outward up * w s₁ / ε| := by
        rw [abs_div, abs_mul, abs_of_pos hε0,
          show |outward up| = 1 by cases up <;> simp [outward], one_mul, le_div_iff₀ hε0]
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hnot ⟨(hwmono.lt_iff_lt hloI hs₁).1 (by rw [hwlo]; linarith [hlt.1]),
          (hwmono.lt_iff_lt hs₁ hhiI).1 (by rw [hwhi]; linarith [hlt.2])⟩
      rw [abs_lt] at htz
      generalize outward up * w s₁ / ε = xx at hne hout htz ⊢
      rcases lt_or_gt_of_ne hne with h | h <;>
        rcases le_abs.1 hout with h' | h' <;>
        cases hsd : side b <;> simp [hsd, level, outward] at h htz ⊢ <;> linarith
    · obtain ⟨-, -, h5, h6, h7, β', hβ', κ', hf⟩ := hwin s₁ hs₁
      refine ⟨β * β' / ε, div_pos (mul_pos hβ hβ') hε0,
        (β * κ' + κ) * outward (D₁.graph.dir b.1) / (a * outward (D.graph.dir r)), ?_⟩
      have hane : a * outward (D.graph.dir r) ≠ 0 := mul_ne_zero ha.ne' (outward_ne_zero _)
      have hder : deriv (D.strand r) s₁ = (outward (D₁.graph.dir b.1) /
          (a * outward (D.graph.dir r))) • deriv (D₁.strand b.1) (fromEnd b.2 t) := by
        rw [div_eq_inv_mul, mul_smul, h2, smul_smul, inv_mul_cancel₀ hane, one_smul]
      rw [h3, hf, hder]
      simp only [smul_add, smul_smul]
      rw [add_assoc, ← add_smul]
      congr 2 <;> field_simp
  obtain ⟨R, Q₁, Q, hQfig, hQ⟩ := exists_enters hε0 S side (fun _ => (1 / 2, 1 / 2)) hlegS hend
  obtain ⟨F', hF', hFs⟩ := F.exists_isStraight
  have hQpl : ∀ c x, Q.diagram.plaque c x = D₁.plaque c x := fun _ _ => rfl
  have hQstrand : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → ∃ s' ∈ Icc (0 : ℝ) 1,
      Q.diagram.strand r' s = D₁.strand r' s' ∧ ∀ e, s' = level e → s = level e := by
    intro r' s hs
    refine ⟨Q₁.φ r' (Q.φ r' s), (Q₁.bijOn r').mapsTo ((Q.bijOn r').mapsTo hs), ?_, fun e he => ?_⟩
    · show Q.strand r' s = _
      rw [Q.strand_eq r' s hs]
      exact Q₁.strand_eq r' _ ((Q.bijOn r').mapsTo hs)
    · exact Q.eq_level_of_φ_eq hs (Q₁.eq_level_of_φ_eq ((Q.bijOn r').mapsTo hs) he)
  have hptmem : ∀ top : Bool, ((((1 / 2 : ℝ), (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)),
      D.colouring.ribbon r, D.graph.dir r == up) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) ∈
      (if top then (RibbonDiagramB.point (D.colouring.ribbon r, D.graph.dir r == up)) else
        (RibbonDiagramB.point (D.colouring.ribbon r, D.graph.dir r == up))).pts := fun top => by
    cases top <;> simp [RibbonDiagramB.point]
  have henters : ∀ b ∈ S, Q.diagram.EntersBox o ε b (side b)
      ((1 / 2, 1 / 2), (1, 0), D.colouring.ribbon r, D.graph.dir r == up) := fun b hb =>
    hQ b hb _ rfl rfl (hcol b hb).symm (hupw b hb)
  let Y : Replace.Data Q.diagram F' :=
    { o := o
      ε := ε
      R₀ := ∅
      K₀ := {c₀}
      ε_pos := hε0
      straight := hFs
      mem_openCube := fun p hp => hρcube (hball p hp)
      legs_kept := fun _ _ _ _ _ => notMem_empty _
      not_free := fun _ h => absurd h (notMem_empty _)
      enters := fun b _ hb => by
        obtain ⟨c, rfl, sd, hb⟩ := hb
        exact ⟨side b, _, hptmem _, henters b ⟨sd, hb⟩⟩
      covered := fun top a ha => by
        have haeq : a = ((1 / 2, 1 / 2), (1, 0), D.colouring.ribbon r, D.graph.dir r == up) := by
          cases top <;> simpa [RibbonDiagramB.point] using ha
        obtain ⟨t, ht, hts⟩ : ∃ t, (t = lo ∨ t = hi) ∧
            D.strand r t = boxMap o ε (1 / 2, 1 / 2, level top) := by
          by_cases h : top = up
          · exact ⟨hi, Or.inr rfl, by rw [h]; exact hlevel.2⟩
          · refine ⟨lo, Or.inl rfl, ?_⟩
            rw [show top = !up by cases top <;> cases up <;> first | rfl | exact absurd rfl h]
            exact hlevel.1
        have htI : t ∈ Icc lo hi := by
          rcases ht with rfl | rfl
          · exact ⟨le_rfl, hlohi.le⟩
          · exact ⟨hlohi.le, le_rfl⟩
        have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hI (hsub htI))
        have hz : (D.strand r t, (1 * outward (D.graph.dir r)) • deriv (D.strand r) t,
            (1 : ℝ) • D.framing r t + (0 : ℝ) • deriv (D.strand r) t,
            D.colouring.ribbon r) ∈ D₁.figure.1 := by
          rw [hfig1]
          refine ⟨⟨r, t, htIcc, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
          rintro ⟨t', ht', he⟩
          obtain ⟨-, h | ⟨-, h⟩⟩ := D.strand_injective r r t' t
            (Ioo_subset_Icc_self (hI (hsub (Ioo_subset_Icc_self ht')))) htIcc he
          · subst h
            rcases ht with rfl | rfl
            · exact lt_irrefl _ ht'.1
            · exact lt_irrefl _ ht'.2
          · have h1 := hI (hsub (Ioo_subset_Icc_self ht'))
            have h2 := hI (hsub htI)
            rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h <;>
              linarith [h1.1, h1.2, h2.1, h2.2]
        obtain ⟨r', s, hs, a', -, b', -, c', heq⟩ := hz
        have hsqt : ((1 / 2 : ℝ), level top) ∈ unitSquare := ⟨by norm_num, level_mem_Icc top⟩
        obtain ⟨e, sd, hleg, rfl, hsd⟩ := D₁.strand_plaque r' c₀ s (1 / 2, level top) hs hsqt
          (((congrArg Prod.fst heq).symm.trans hts).trans (hc₀sq _ hsqt).symm)
        obtain rfl : top = sd := level_injective hsd
        refine ⟨(r', e), notMem_empty _, ⟨c₀, rfl, top, hleg⟩, ?_⟩
        rw [haeq, ← hside_eq _ _ hleg]
        exact henters _ ⟨top, hleg⟩
      strand_meets := fun r' _ s hs p hp he => by
        obtain ⟨s', hs', he', hlv⟩ := hQstrand r' s hs
        rw [he'] at he
        obtain ⟨sd, rfl⟩ := hpoint r' s' hs' p hp he
        have hsqt : ((1 / 2 : ℝ), level sd) ∈ unitSquare := ⟨by norm_num, level_mem_Icc sd⟩
        obtain ⟨e, sd', hleg, hse, -⟩ := D₁.strand_plaque r' c₀ s' (1 / 2, level sd) hs' hsqt
          (he.trans (hc₀sq _ hsqt).symm)
        exact ⟨e, hlv e hse, c₀, rfl, sd', hleg⟩
      plaque_misses := fun c hc x hx p hp he => by
        obtain ⟨c', hc'⟩ := hold c hc
        refine hρplaque c' x hx ?_
        have : D.plaque c' x = D₁.plaque c x := congrFun (congrArg Prod.fst hc') ⟨x, hx⟩
        rw [this, ← hQpl c x, he]
        exact hball p hp }
  obtain ⟨D', hD'⟩ := exists_replace Y
  refine ⟨D', ?_, ?_⟩
  · rw [hD']
    show (Q.diagram.partFigure (∅ : Set _)ᶜ {c₀}ᶜ).1 ∪ (F'.figure.map (boxMap o ε)).1 = _
    rw [hF']
    congr 1
    have hpart : (Q.diagram.partFigure (∅ : Set _)ᶜ {c₀}ᶜ).1 = Q.diagram.figure.1 := by
      ext z
      exact ⟨fun ⟨r', _, h⟩ => ⟨r', h⟩, fun ⟨r', h⟩ => ⟨r', notMem_empty r', h⟩⟩
    rw [hpart, hQfig, hfig1]
    ext z
    simp only [mem_ofPred_eq, and_congr_right_iff]
    rintro ⟨r₁, s₁, hs₁, a, -, b, -, c, rfl⟩
    rw [not_iff_not]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨-, -, hcase⟩ := hmeet r t (Ioo_subset_Icc_self (hI (hsub (Ioo_subset_Icc_self ht))))
        _ (hcube t (Ioo_subset_Icc_self ht)) (hpt t (hsub (Ioo_subset_Icc_self ht)))
      refine ⟨_, ?_, (hpt t (hsub (Ioo_subset_Icc_self ht))).symm.trans he⟩
      exact (hcase.resolve_left ht.1.ne').resolve_left ht.2.ne
    · rintro ⟨p, hp, he⟩
      obtain ⟨rfl, hmem, -⟩ :=
        hmeet r₁ s₁ hs₁ p (Replace.openCube_subset_closedCube hp) he.symm
      refine ⟨s₁, ⟨lt_of_le_of_ne hmem.1 fun h => ?_, lt_of_le_of_ne hmem.2 fun h => ?_⟩, rfl⟩
      · have h1 := boxMap_injective hε0.ne' ((he.trans (by rw [← h])).trans hlevel.1)
        have h2 := hp.2
        rw [h1] at h2
        cases up <;> simp [level] at h2
      · have h1 := boxMap_injective hε0.ne' ((he.trans (by rw [h])).trans hlevel.2)
        have h2 := hp.2
        rw [h1] at h2
        cases up <;> simp [level] at h2
  · rw [hD']
    show (Q.diagram.partFigure (∅ : Set _)ᶜ {c₀}ᶜ).2 ∪ (F'.figure.map (boxMap o ε)).2 = _
    rw [hF']
    congr 1
    ext w'
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hold c hc
    · intro hw'
      obtain ⟨c, rfl⟩ : w' ∈ D₁.figure.2 := hfig2 ▸ mem_insert_of_mem _ hw'
      refine ⟨c, fun hc => ?_, rfl⟩
      obtain ⟨c', hc'⟩ := hw'
      obtain rfl : c = c₀ := hc
      refine hρplaque c' _ hsq0 ?_
      rw [show D.plaque c' (1 / 2, 1 / 2) = D₁.plaque c (1 / 2, 1 / 2) from
        congrFun (congrArg Prod.fst hc') ⟨_, hsq0⟩, hc₀sq _ hsq0]
      exact hball _ (boxSquare_mem_closedCube hsq0)

end Diagram

end RibbonGraphB

end
