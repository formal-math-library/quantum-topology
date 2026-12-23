/-
Completions of an open space by circles at height zero of half-open collars.
-/
import Canon.Lemmas.HomologyCylinder.PinchedCylinder
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Completions by circles

A compact surface with boundary is its interior completed by finitely many circles, each at height
zero of a half-open collar.  A homeomorphism of the interiors need not extend to two such
completions, but it does after a change in low collars, which does not change its homotopy class.
In the plane of a collar, with its circle shrunk to the origin, the homeomorphism is an embedding
of a disc; the region inside its boundary curve, with the origin replaced by a circle of
directions, is a closed annulus.

## Main definitions and results

* `Surface.IsCircleCompletion`: a space completed by circles.
* `Surface.IsCircleCompletion.exists_homotopic_id`: the collars deform it into the open piece.
* `Surface.IsCircleCompletion.homotopic_of_comp`: maps homotopic on the open piece are homotopic.
* `Surface.IsCircleCompletion.exists_homeomorph`: homeomorphisms of the open pieces extend up to
  homotopy.
-/

noncomputable section

open Set Metric Topology Jordan
open scoped NNReal

namespace Surface

/-- The point of the plane at a direction and a height. -/
def rimPoint (q : Circle × ℝ≥0) : ℂ := ((q.2 : ℝ) : ℂ) * q.1

/-- The point depends continuously on direction and height. -/
theorem continuous_rimPoint : Continuous rimPoint := by
  unfold rimPoint
  fun_prop

/-- The height is the norm. -/
theorem norm_rimPoint (q : Circle × ℝ≥0) : ‖rimPoint q‖ = q.2 :=
  norm_ofReal_mul_circle q.2.2 q.1

/-- The direction of the point. -/
theorem dir_rimPoint {q : Circle × ℝ≥0} (h : q.2 ≠ 0) : dir (rimPoint q) = q.1 :=
  dir_ofReal_mul (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) q.1

/-- Every point but the origin has a direction and a height. -/
theorem rimPoint_dir {z : ℂ} (hz : z ≠ 0) : rimPoint (dir z, ‖z‖₊) = z :=
  norm_mul_dir hz

/-- Off the origin they are determined by the point. -/
theorem eq_of_rimPoint_eq {p q : Circle × ℝ≥0} (h : rimPoint p = rimPoint q) (hp : p.2 ≠ 0) :
    p = q := by
  have h2 : p.2 = q.2 := NNReal.coe_injective (by rw [← norm_rimPoint, h, norm_rimPoint])
  refine Prod.ext ?_ h2
  rw [← dir_rimPoint hp, h, dir_rimPoint (h2 ▸ hp)]

/-- The cell of a Jordan curve about the origin, with the origin replaced by a circle of
directions, is a closed annulus. -/
theorem exists_annulus_of_disc {A : ℂ → ℂ} (hc : ContinuousOn A (closedBall 0 1))
    (hi : InjOn A (closedBall 0 1)) (h0 : A 0 = 0) :
    ∃ T : Circle × ℝ≥0 → Circle × ℝ≥0, ContinuousOn T (rimPoint ⁻¹' (A '' closedBall 0 1)) ∧
      InjOn T (rimPoint ⁻¹' (A '' closedBall 0 1)) ∧
      T '' (rimPoint ⁻¹' (A '' closedBall 0 1)) = {p | p.2 ≤ 1} ∧
      (∀ (u : Circle) q, rimPoint q = A u → T q = (u, 1)) ∧
      ∀ q ∈ rimPoint ⁻¹' (A '' closedBall 0 1), (T q).2 = 0 ↔ q.2 = 0 := by
  have hsph : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  let γ : Circle → ℂ := fun u => A u
  have hγ : Continuous γ := hc.comp_continuous continuous_subtype_val hsph
  have hγi : Function.Injective γ := fun u v h => Circle.coe_injective (hi (hsph u) (hsph v) h)
  have hr : range γ = A '' sphere 0 1 := by
    rw [← range_coe_circle, ← range_comp]
    rfl
  have hin : inside (range γ) = A '' ball 0 1 := by rw [hr, inside_image_sphere hc hi]
  have hcell : inside (range γ) ∪ range γ = A '' closedBall 0 1 := by
    rw [hin, hr, ← image_union, ball_union_sphere]
  obtain ⟨a, ha, hball⟩ := nhds_basis_closedBall.mem_iff.1 ((isOpen_inside
    (isCompact_range hγ).isClosed).mem_nhds (hin.symm ▸ ⟨0, mem_ball_self one_pos, h0⟩ :
      (0 : ℂ) ∈ inside (range γ)))
  obtain ⟨G, hGc, hGi, hGim, hG0, hG1⟩ := exists_annulus_map_inner hγ hγi ha hball
  rw [hcell] at hGc hGi hGim
  have hγD : ∀ u, γ u ∈ A '' closedBall 0 1 \ ball 0 a := fun u => by
    refine ⟨⟨u, hsph u, rfl⟩, fun h => ?_⟩
    exact (hball (ball_subset_closedBall h)).1 (mem_range_self u)
  have hγ2 : ∀ u, (G (γ u)).2 = 1 := fun u =>
    (hG1.subset (mem_image_of_mem G (mem_range_self u))).2
  let g : Circle → Circle := fun u => (G (γ u)).1
  have hgc : Continuous g := continuous_fst.comp (hGc.comp_continuous hγ hγD)
  have hgb : Function.Bijective g := by
    refine ⟨fun u v h => hγi (hGi (hγD u) (hγD v) (Prod.ext h ((hγ2 u).trans (hγ2 v).symm))),
      fun v => ?_⟩
    obtain ⟨_, ⟨u, rfl⟩, h⟩ := hG1.symm.subset (mk_mem_prod (mem_univ v) (mem_singleton (1 : ℝ)))
    exact ⟨u, congrArg Prod.fst h⟩
  let e : Circle ≃ₜ Circle := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)
  have he : ∀ u, e.symm (G (γ u)).1 = u := fun u => e.symm_apply_apply u
  set D : Set (Circle × ℝ≥0) := rimPoint ⁻¹' (A '' closedBall 0 1) with hD
  have hDc : IsClosed D :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hc).isClosed.preimage continuous_rimPoint
  let b : ℝ≥0 := ⟨a, ha.le⟩
  have hb : 0 < b := ha
  have hbne : 2 * b ≠ 0 := (mul_pos two_pos hb).ne'
  have hlow : ∀ q : Circle × ℝ≥0, q.2 ≤ b → q ∈ D := fun q hq => by
    have h1 : rimPoint q ∈ closedBall (0 : ℂ) a := by
      rw [mem_closedBall_zero_iff, norm_rimPoint]
      exact NNReal.coe_le_coe.2 hq
    exact image_mono ball_subset_closedBall (hin.subset (hball h1))
  have hhigh : ∀ q ∈ D, b ≤ q.2 → rimPoint q ∈ A '' closedBall 0 1 \ ball 0 a := fun q hq h => by
    refine ⟨hq, fun h' => ?_⟩
    rw [mem_ball_zero_iff, norm_rimPoint] at h'
    exact absurd (NNReal.coe_le_coe.2 h) (not_le.2 h')
  have hGs : ∀ q ∈ D, b ≤ q.2 → 0 ≤ (G (rimPoint q)).2 ∧ (G (rimPoint q)).2 ≤ 1 :=
    fun q hq h => (hGim.subset (mem_image_of_mem G (hhigh q hq h))).2
  have hGb : ∀ u : Circle, G (rimPoint (u, b)) = (u, 0) := hG0
  let T : Circle × ℝ≥0 → Circle × ℝ≥0 := fun q => if q.2 ≤ b then (e.symm q.1, q.2 / (2 * b))
    else (e.symm (G (rimPoint q)).1, Real.toNNReal ((1 + (G (rimPoint q)).2) / 2))
  have hTlow : ∀ q, q.2 ≤ b → T q = (e.symm q.1, q.2 / (2 * b)) := fun q hq => if_pos hq
  have hThigh : ∀ q, b ≤ q.2 →
      T q = (e.symm (G (rimPoint q)).1, Real.toNNReal ((1 + (G (rimPoint q)).2) / 2)) := by
    intro q hq
    rcases hq.eq_or_lt with h | h
    · obtain ⟨u, y⟩ := q
      obtain rfl : b = y := h
      rw [hTlow _ le_rfl, hGb]
      refine Prod.ext rfl (NNReal.coe_injective ?_)
      rw [Real.coe_toNNReal _ (by norm_num)]
      push_cast
      have : (b : ℝ) ≠ 0 := ha.ne'
      field_simp
      ring
    · exact if_neg (not_le.2 h)
  have hTl2 : ∀ q, q.2 ≤ b → ((T q).2 : ℝ) = q.2 / (2 * a) := fun q hq => by
    rw [hTlow q hq]
    push_cast
    rfl
  have hTh2 : ∀ q ∈ D, b ≤ q.2 → ((T q).2 : ℝ) = (1 + (G (rimPoint q)).2) / 2 := fun q hqD hq => by
    rw [hThigh q hq]
    exact Real.coe_toNNReal _ (by linarith [(hGs q hqD hq).1])
  have hcross : ∀ p ∈ D, ∀ q ∈ D, p.2 ≤ b → b < q.2 → T p ≠ T q := by
    intro p _ q hq hpb hqb h
    have h1 : ((T p).2 : ℝ) ≤ 1 / 2 := by
      rw [hTl2 p hpb, div_le_iff₀ (by positivity)]
      linarith [NNReal.coe_le_coe.2 hpb, show (b : ℝ) = a from rfl]
    rw [h, hTh2 q hq hqb.le] at h1
    have h2 : (G (rimPoint q)).2 = 0 := le_antisymm (by linarith) (hGs q hq hqb.le).1
    have h3 : G (rimPoint ((G (rimPoint q)).1, b)) = G (rimPoint q) := by
      rw [hGb]
      exact Prod.ext rfl h2.symm
    have h4 := hGi (hhigh (_, b) (hlow _ le_rfl) le_rfl) (hhigh q hq hqb.le) h3
    exact hqb.ne (congrArg Prod.snd (eq_of_rimPoint_eq h4 hb.ne'))
  refine ⟨T, ?_, ?_, ?_, fun u q hq => ?_, fun q hq => ?_⟩
  · have hu : D = (D ∩ {q | q.2 ≤ b}) ∪ (D ∩ {q | b ≤ q.2}) := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun q _ => le_total q.2 b).symm
    rw [hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hDc.inter (isClosed_le continuous_snd continuous_const))
      (hDc.inter (isClosed_le continuous_const continuous_snd))
    · exact (((e.symm.continuous.comp continuous_fst).prodMk
        (continuous_snd.div_const _)).continuousOn).congr fun q hq => hTlow q hq.2
    · have h1 : ContinuousOn (fun q => G (rimPoint q)) (D ∩ {q | b ≤ q.2}) :=
        hGc.comp continuous_rimPoint.continuousOn fun q hq => hhigh q hq.1 hq.2
      have h2 : Continuous fun p : Circle × ℝ => (e.symm p.1, Real.toNNReal ((1 + p.2) / 2)) :=
        (e.symm.continuous.comp continuous_fst).prodMk
          (continuous_real_toNNReal.comp (by fun_prop))
      exact (h2.comp_continuousOn h1).congr fun q hq => hThigh q hq.2
  · intro p hp q hq h
    rcases le_or_gt p.2 b with hpb | hpb <;> rcases le_or_gt q.2 b with hqb | hqb
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      rw [hTlow p hpb, hTlow q hqb] at h1 h2
      exact Prod.ext (e.symm.injective h1) (mul_right_cancel₀ (inv_ne_zero hbne)
        (by simpa only [div_eq_mul_inv] using h2))
    · exact absurd h (hcross p hp q hq hpb hqb)
    · exact absurd h.symm (hcross q hq p hp hqb hpb)
    · have h1 := congrArg Prod.fst h
      rw [hThigh p hpb.le, hThigh q hqb.le] at h1
      have h2 : ((T p).2 : ℝ) = (T q).2 := by rw [h]
      rw [hTh2 p hp hpb.le, hTh2 q hq hqb.le] at h2
      exact eq_of_rimPoint_eq (hGi (hhigh p hp hpb.le) (hhigh q hq hqb.le)
        (Prod.ext (e.symm.injective h1) (by linarith))) (hb.trans hpb).ne'
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, hq, rfl⟩
      refine NNReal.coe_le_coe.1 ?_
      rcases le_total q.2 b with h | h
      · rw [hTl2 q h, NNReal.coe_one, div_le_one (by positivity)]
        linarith [NNReal.coe_le_coe.2 h, show (b : ℝ) = a from rfl]
      · rw [hTh2 q hq h, NNReal.coe_one]
        linarith [(hGs q hq h).2]
    · have hp1 : (p.2 : ℝ) ≤ 1 := hp
      rcases le_or_gt (p.2 : ℝ) (1 / 2) with h | h
      · have hq : p.2 * (2 * b) ≤ b := by
          rw [← NNReal.coe_le_coe]
          push_cast
          nlinarith [show (b : ℝ) = a from rfl]
        refine ⟨(e p.1, p.2 * (2 * b)), hlow _ hq, ?_⟩
        rw [hTlow _ hq]
        exact Prod.ext (e.symm_apply_apply _) (mul_div_cancel_right₀ _ hbne)
      · obtain ⟨z, hz, hGz⟩ := hGim.symm.subset
          (mk_mem_prod (mem_univ (e p.1)) (⟨by linarith, by linarith⟩ :
            2 * (p.2 : ℝ) - 1 ∈ Icc 0 1))
        have hz' : b ≤ ‖z‖₊ := not_lt.1 fun h' => hz.2 (mem_ball_zero_iff.2 h')
        have hz0 : z ≠ 0 := nnnorm_pos.1 (hb.trans_le hz')
        have hq : rimPoint (dir z, ‖z‖₊) = z := rimPoint_dir hz0
        have hqD : ((dir z, ‖z‖₊) : Circle × ℝ≥0) ∈ D := by
          rw [hD, mem_preimage, hq]
          exact hz.1
        refine ⟨(dir z, ‖z‖₊), hqD, Prod.ext ?_ (NNReal.coe_injective ?_)⟩
        · rw [hThigh _ hz', hq, hGz]
          exact e.symm_apply_apply _
        · rw [hTh2 _ hqD hz', hq, hGz]
          ring
  · have h1 : b < q.2 := by
      rw [← NNReal.coe_lt_coe, ← norm_rimPoint, hq]
      by_contra h
      exact (hball (mem_closedBall_zero_iff.2 (not_lt.1 h))).1 (mem_range_self u)
    rw [hThigh q h1.le, hq]
    refine Prod.ext (he u) (NNReal.coe_injective ?_)
    rw [show G (A u) = G (γ u) from rfl, hγ2, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  · rw [← NNReal.coe_eq_zero, ← NNReal.coe_eq_zero]
    rcases le_total q.2 b with h | h
    · rw [hTl2 q h, div_eq_zero_iff]
      exact or_iff_left (by positivity)
    · rw [hTh2 q hq h]
      have h1 := (hGs q hq h).1
      have h2 : (b : ℝ) ≤ q.2 := h
      have h3 : (0 : ℝ) < b := hb
      constructor <;> intro h' <;> linarith

/-- The space `F` is the open piece `S`, embedded by `j`, completed by the circles at height zero
of half-open collars, given by `c`. -/
structure IsCircleCompletion {S F κ : Type*} [TopologicalSpace S] [TopologicalSpace F]
    [TopologicalSpace κ] (j : S → F) (c : κ × Circle × ℝ≥0 → F) : Prop where
  /-- The open piece. -/
  interior : IsOpenEmbedding j
  /-- The collars. -/
  collar : IsOpenEmbedding c
  /-- What is missing in the open piece. -/
  mem_range_iff : ∀ x, x ∈ range j ↔ ∀ k u, c (k, u, 0) ≠ x

namespace IsCircleCompletion

variable {S F κ : Type*} [TopologicalSpace S] [TopologicalSpace F] [TopologicalSpace κ]
  {j : S → F} {c : κ × Circle × ℝ≥0 → F}

/-- The points of the collars at positive height are those of the open piece. -/
theorem apply_mem_range_iff (hF : IsCircleCompletion j c) {p : κ × Circle × ℝ≥0} :
    c p ∈ range j ↔ p.2.2 ≠ 0 := by
  rw [hF.mem_range_iff]
  refine ⟨fun h h0 => h p.1 p.2.1 (by rw [← h0]), fun h k u hp => h ?_⟩
  rw [← hF.collar.injective hp]

/-- The points off the collars below a positive height belong to the open piece. -/
theorem compl_image_subset (hF : IsCircleCompletion j c) {r : ℝ≥0} (hr : 0 < r) :
    (c '' {p | p.2.2 < r})ᶜ ⊆ range j := fun x hx =>
  (hF.mem_range_iff x).2 fun k u h => hx ⟨(k, u, 0), hr, h⟩

/-- The collars with another unit of height. -/
theorem rescale (hF : IsCircleCompletion j c) {r : ℝ≥0} (hr : 0 < r) :
    IsCircleCompletion j fun p : κ × Circle × ℝ≥0 => c (p.1, p.2.1, r * p.2.2) := by
  refine ⟨hF.interior, ?_, fun x => ?_⟩
  · have h : IsOpenEmbedding (Prod.map id (Prod.map id fun y : ℝ≥0 => r * y) :
        κ × Circle × ℝ≥0 → κ × Circle × ℝ≥0) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap
        (Homeomorph.mulLeft₀ r hr.ne').isOpenEmbedding)
    exact hF.collar.comp h
  · simp only [mul_zero]
    exact hF.mem_range_iff x

/-- The collars up to a height are closed. -/
theorem isClosed_image_le [Finite κ] [T2Space F] (hF : IsCircleCompletion j c) (r : ℝ≥0) :
    IsClosed (c '' {p | p.2.2 ≤ r}) := by
  have h : IsCompact {p : κ × Circle × ℝ≥0 | p.2.2 ≤ r} := by
    have h := (isCompact_univ (X := κ)).prod ((isCompact_univ (X := Circle)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)))
    convert h using 1
    ext p
    simp
  exact (h.image hF.collar.continuous).isClosed

/-- The collars below a height are open. -/
theorem isOpen_image_lt (hF : IsCircleCompletion j c) (r : ℝ≥0) : IsOpen (c '' {p | p.2.2 < r}) :=
  hF.collar.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

/-- The collars deform the completion into the open piece, off a part of the collars. -/
theorem exists_push [Finite κ] [T2Space F] (hF : IsCircleCompletion j c) :
    ∃ Φ : C(unitInterval × F, F), (∀ x, Φ (0, x) = x) ∧ (∀ x ∈ range j, ∀ t, Φ (t, x) ∈ range j) ∧
      ∀ x, Φ (1, x) ∉ c '' {p | p.2.2 < 1} := by
  let f : unitInterval → F → F := fun t =>
    Function.extend c (fun p => c (p.1, p.2.1, max p.2.2 (unitInterval.toNNReal t))) id
  have hf : ∀ t p, f t (c p) = c (p.1, p.2.1, max p.2.2 (unitInterval.toNNReal t)) :=
    fun t p => hF.collar.injective.extend_apply _ _ p
  have hf' : ∀ t, ∀ x ∉ c '' {p | p.2.2 ≤ 1}, f t x = x := fun t x hx => by
    by_cases h : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := h
      have hp : 1 < p.2.2 := not_le.1 fun h => hx ⟨p, h, rfl⟩
      rw [hf, max_eq_left]
      exact le_trans t.2.2 hp.le
    · exact Function.extend_apply' _ _ _ h
  refine ⟨⟨fun q => f q.1 q.2, continuous_iff_continuousAt.2 ?_⟩, fun x => ?_, fun x hx t => ?_,
    fun x => ?_⟩
  · rintro ⟨t, x⟩
    by_cases hx : x ∈ c '' {p | p.2.2 ≤ 1}
    · obtain ⟨p, -, rfl⟩ := hx
      refine ((IsOpenEmbedding.id.prodMap hF.collar).continuousAt_iff (x := (t, p))).1 ?_
      have h : Continuous fun q : unitInterval × κ × Circle × ℝ≥0 =>
          c (q.2.1, q.2.2.1, max q.2.2.2 (unitInterval.toNNReal q.1)) :=
        hF.collar.continuous.comp (by fun_prop)
      exact h.continuousAt.congr (.of_forall fun q => (hf q.1 q.2).symm)
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [((hF.isClosed_image_le 1).isOpen_compl.preimage continuous_snd).mem_nhds hx]
        with q hq using (hf' q.1 q.2 hq).symm
  · show f 0 x = x
    by_cases h : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hf]
      simp
    · exact Function.extend_apply' _ _ _ h
  · show f t x ∈ range j
    by_cases h : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := h
      rw [hf, hF.apply_mem_range_iff]
      exact ((pos_iff_ne_zero.2 (hF.apply_mem_range_iff.1 hx)).trans_le (le_max_left _ _)).ne'
    · rwa [show f t x = x from Function.extend_apply' _ _ _ h]
  · show f 1 x ∉ _
    rintro ⟨q, hq, h⟩
    by_cases h' : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := h'
      rw [hf] at h
      have := hF.collar.injective h
      subst this
      have hq' : max p.2.2 (unitInterval.toNNReal 1) < 1 := hq
      simp at hq'
    · rw [show f 1 x = x from Function.extend_apply' _ _ _ h'] at h
      exact h' ⟨q, h⟩

variable {S' F' κ' : Type*} [TopologicalSpace S'] [TopologicalSpace F'] [TopologicalSpace κ']
  {j' : S' → F'} {c' : κ' × Circle × ℝ≥0 → F'}

/-- A homeomorphism of the open pieces maps low parts of the collars out of a closed set. -/
theorem exists_pos_forall_notMem [CompactSpace F] [T2Space F'] [Finite κ']
    (hF : IsCircleCompletion j c) (hF' : IsCircleCompletion j' c') (α : S ≃ₜ S') {L : Set F}
    (hL : IsClosed L) (hLj : L ⊆ range j) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ s p, j' (α s) = c' p → p.2.2 ≤ η → j s ∉ L := by
  have h1 : IsCompact (j' '' (α '' (j ⁻¹' L))) :=
    ((hF.interior.isInducing.isCompact_preimage' hL.isCompact hLj).image α.continuous).image
      hF'.interior.continuous
  have h2 : IsCompact ({p : κ' × Circle × ℝ≥0 | p.2.2 ≤ 1} ∩ c' ⁻¹' (j' '' (α '' (j ⁻¹' L)))) := by
    have h := (isCompact_univ (X := κ')).prod ((isCompact_univ (X := Circle)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)))
    convert h.inter_right (h1.isClosed.preimage hF'.collar.continuous) using 1
    ext p
    simp
  have h3 := (h2.image (f := fun p : κ' × Circle × ℝ≥0 => p.2.2)
    (by fun_prop)).isClosed.isOpen_compl
  have h4 : (0 : ℝ≥0) ∈ ((fun p : κ' × Circle × ℝ≥0 => p.2.2) ''
      ({p | p.2.2 ≤ 1} ∩ c' ⁻¹' (j' '' (α '' (j ⁻¹' L)))))ᶜ := by
    rintro ⟨p, ⟨-, s, -, hs⟩, h0⟩
    exact hF'.apply_mem_range_iff.1 ⟨s, hs⟩ h0
  obtain ⟨η, hη, h⟩ := exists_Ico_subset_of_mem_nhds (h3.mem_nhds h4) ⟨1, zero_lt_one⟩
  refine ⟨min (η / 2) 1, lt_min (half_pos hη) one_pos, fun s p hs hp hsL => ?_⟩
  refine h ⟨zero_le, (hp.trans (min_le_left _ _)).trans_lt (NNReal.half_lt_self hη.ne')⟩ ?_
  exact ⟨p, ⟨hp.trans (min_le_right _ _), ⟨α s, ⟨s, hsL, rfl⟩, hs⟩⟩, rfl⟩

/-- Collars which a homeomorphism of the open pieces maps into collars give a homeomorphism of
the completions. -/
theorem exists_homeomorph_of_forall_mem [CompactSpace F] [T2Space F] [CompactSpace F'] [T2Space F']
    [Finite κ] [Nonempty κ] [DiscreteTopology κ] [Finite κ'] [DiscreteTopology κ']
    (hF : IsCircleCompletion j c) (hF' : IsCircleCompletion j' c') (α : S ≃ₜ S')
    (H : ∀ s p, j' (α s) = c' p → p.2.2 ≤ 1 → j s ∈ range c) :
    ∃ β : F ≃ₜ F', (∀ x, x ∈ range j ↔ β x ∈ range j') ∧
      ∀ s, j' (α s) ∉ c' '' {p | p.2.2 < 1} → β (j s) = j' (α s) := by
  classical
  have hαi : Function.Injective fun s => j' (α s) := hF'.interior.injective.comp α.injective
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have : Nonempty S := by
    obtain ⟨s, -⟩ := (hF.apply_mem_range_iff (p := (k₀, 1, 1))).2 one_ne_zero
    exact ⟨s⟩
  have hex : ∀ p : κ' × Circle × ℝ≥0, p.2.2 ≠ 0 → ∃ s, j' (α s) = c' p := fun p hp => by
    obtain ⟨s', hs'⟩ := hF'.apply_mem_range_iff.2 hp
    exact ⟨α.symm s', by rw [α.apply_symm_apply, hs']⟩
  choose! v hv using hex
  have : Nonempty (κ × Circle × ℝ≥0) := ⟨(k₀, 1, 1)⟩
  have hex2 : ∀ p : κ' × Circle × ℝ≥0, p.2.2 ≠ 0 ∧ p.2.2 ≤ 1 → ∃ q, c q = j (v p) := fun p hp =>
    H (v p) p (hv p hp.1) hp.2
  choose! w hw using hex2
  -- continuity of the maps read in the collars
  have hvc : ContinuousOn v {p | p.2.2 ≠ 0 ∧ p.2.2 ≤ 1} := by
    refine (hF'.interior.isInducing.comp α.isInducing).continuousOn_iff.2 ?_
    exact hF'.collar.continuous.continuousOn.congr fun p hp => hv p hp.1
  have hwc : ContinuousOn w {p | p.2.2 ≠ 0 ∧ p.2.2 ≤ 1} :=
    hF.collar.isInducing.continuousOn_iff.2
      ((hF.interior.continuous.comp_continuousOn hvc).congr fun p hp => hw p hp)
  have hw0 : ∀ p : κ' × Circle × ℝ≥0, p.2.2 ≠ 0 ∧ p.2.2 ≤ 1 → (w p).2.2 ≠ 0 := fun p hp =>
    hF.apply_mem_range_iff.1 (hw p hp ▸ mem_range_self _)
  have hwi : InjOn w {p | p.2.2 ≠ 0 ∧ p.2.2 ≤ 1} := fun p hp q hq h => by
    have h1 : v p = v q := hF.interior.injective (by rw [← hw p hp, ← hw q hq, h])
    exact hF'.collar.injective (by rw [← hv p hp.1, ← hv q hq.1, h1])
  -- each collar goes into one collar
  let σ : κ' → κ := fun k => (w (k, 1, 1)).1
  have hσ : ∀ k (p : Circle × ℝ≥0), p.2 ≠ 0 → p.2 ≤ 1 → (w (k, p)).1 = σ k := fun k p hp hp' => by
    have hpre : IsPreconnected ({k} ×ˢ univ ×ˢ Ioc 0 1 : Set (κ' × Circle × ℝ≥0)) :=
      isPreconnected_singleton.prod (isPreconnected_univ.prod isPreconnected_Ioc)
    refine hpre.constant (f := fun p => (w p).1)
      (continuous_fst.comp_continuousOn (hwc.mono fun q hq => ?_)) ?_ ?_
    · exact ⟨hq.2.2.1.ne', hq.2.2.2⟩
    · exact ⟨rfl, trivial, pos_iff_ne_zero.2 hp, hp'⟩
    · exact ⟨rfl, trivial, one_pos, le_rfl⟩
  -- the maps of the discs
  let A : κ' → ℂ → ℂ := fun k z => if z = 0 then 0 else rimPoint (w (k, dir z, ‖z‖₊)).2
  have hA0 : ∀ k, A k 0 = 0 := fun k => if_pos rfl
  have hA : ∀ k {z : ℂ}, z ≠ 0 → A k z = rimPoint (w (k, dir z, ‖z‖₊)).2 := fun k z hz => if_neg hz
  have hz1 : ∀ {k : κ'} {z : ℂ}, z ≠ 0 → z ∈ closedBall (0 : ℂ) 1 →
      (k, dir z, ‖z‖₊) ∈ {p : κ' × Circle × ℝ≥0 | p.2.2 ≠ 0 ∧ p.2.2 ≤ 1} := fun hz hz' =>
    ⟨nnnorm_ne_zero_iff.2 hz, mem_closedBall_zero_iff.1 hz'⟩
  have hAne : ∀ k {z : ℂ}, z ≠ 0 → z ∈ closedBall (0 : ℂ) 1 → A k z ≠ 0 := fun k z hz hz' h => by
    rw [hA k hz, ← norm_eq_zero, norm_rimPoint, NNReal.coe_eq_zero] at h
    exact hw0 _ (hz1 hz hz') h
  -- equal points of the discs come from equal points of the collars
  have hAw : ∀ {k k'} {z z' : ℂ}, σ k = σ k' → z ≠ 0 → z ∈ closedBall (0 : ℂ) 1 → z' ≠ 0 →
      z' ∈ closedBall (0 : ℂ) 1 → A k z = A k' z' → k = k' ∧ z = z' := by
    intro k k' z z' hk hz hz' hy hy' h
    rw [hA k hz, hA k' hy] at h
    have h1 : (w (k, dir z, ‖z‖₊)).2 = (w (k', dir z', ‖z'‖₊)).2 :=
      eq_of_rimPoint_eq h (hw0 _ (hz1 hz hz'))
    have h2 : w (k, dir z, ‖z‖₊) = w (k', dir z', ‖z'‖₊) := Prod.ext (by
      rw [hσ k (dir z, ‖z‖₊) (hz1 (k := k) hz hz').1 (hz1 (k := k) hz hz').2,
        hσ k' (dir z', ‖z'‖₊) (hz1 (k := k') hy hy').1 (hz1 (k := k') hy hy').2, hk]) h1
    have h3 := hwi (hz1 hz hz') (hz1 hy hy') h2
    refine ⟨congrArg Prod.fst h3, ?_⟩
    rw [← rimPoint_dir hz, ← rimPoint_dir hy]
    exact congrArg rimPoint (congrArg Prod.snd h3)
  have hAi : ∀ k, InjOn (A k) (closedBall 0 1) := fun k z hz z' hz' h => by
    rcases eq_or_ne z 0 with rfl | h0 <;> rcases eq_or_ne z' 0 with rfl | h0'
    · rfl
    · exact absurd (h.symm.trans (hA0 k)) (hAne k h0' hz')
    · exact absurd (h.trans (hA0 k)) (hAne k h0 hz)
    · exact (hAw rfl h0 hz h0' hz' h).2
  have hAc : ∀ k, ContinuousOn (A k) (closedBall 0 1) := by
    intro k z hz
    rcases eq_or_ne z 0 with rfl | h0
    · rw [ContinuousWithinAt, hA0, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨η, hη, h⟩ := hF.exists_pos_forall_notMem hF' α
        (hF.isOpen_image_lt (Real.toNNReal ε)).isClosed_compl
        (hF.compl_image_subset (Real.toNNReal_pos.2 hε))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hη),
        self_mem_nhdsWithin] with y hy hy'
      rcases eq_or_ne y 0 with rfl | hy0
      · rwa [hA0, dist_self]
      · have h1 := hz1 (k := k) hy0 hy'
        have h2 := h _ _ (hv _ h1.1) (mem_closedBall_zero_iff.1 hy)
        rw [← hw _ h1, notMem_compl_iff, hF.collar.injective.mem_set_image] at h2
        rw [dist_zero_right, hA k hy0, norm_rimPoint]
        exact Real.lt_toNNReal_iff_coe_lt.1 h2
    · have h1 : ContinuousOn (fun z => rimPoint (w (k, dir z, ‖z‖₊)).2) (closedBall 0 1 \ {0}) := by
        refine continuous_rimPoint.comp_continuousOn (continuous_snd.comp_continuousOn
          (hwc.comp (continuousOn_const.prodMk ((continuousOn_dir.mono fun y hy => hy.2).prodMk
            continuous_nnnorm.continuousOn)) fun y hy => hz1 hy.2 hy.1))
      have h2 := (h1.congr fun y hy => hA k hy.2) z ⟨hz, h0⟩
      refine h2.mono_of_mem_nhdsWithin ?_
      rw [sdiff_eq]
      exact Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h0))
  choose T hTc hTi hTim hT1 hT0 using fun k => exists_annulus_of_disc (hAc k) (hAi k) (hA0 k)
  have hσi : Function.Injective σ := fun k k' hk => by
    have hn : ∀ k, A k '' ball 0 1 ∈ 𝓝 (0 : ℂ) := fun k => by
      rw [← inside_image_sphere (hAc k) (hAi k)]
      refine (isOpen_inside ((isCompact_sphere 0 1).image_of_continuousOn
        ((hAc k).mono sphere_subset_closedBall)).isClosed).mem_nhds ?_
      rw [inside_image_sphere (hAc k) (hAi k)]
      exact ⟨0, mem_ball_self one_pos, hA0 k⟩
    obtain ⟨y, ⟨⟨z, hz, rfl⟩, z', hz', h⟩, h0⟩ := (mem_closure_iff_nhds.1
      (show (0 : ℂ) ∈ closure {0}ᶜ by simp) _ (Filter.inter_mem (hn k) (hn k')))
    have hz0 : z ≠ 0 := fun h' => h0 (by rw [h', hA0]; rfl)
    have hz0' : z' ≠ 0 := fun h' => h0 (by rw [← h, h', hA0]; rfl)
    exact (hAw hk hz0 (ball_subset_closedBall hz) hz0' (ball_subset_closedBall hz') h.symm).1
  have hσs : Function.Surjective σ := fun i => by
    obtain ⟨η, hη, h⟩ := hF'.exists_pos_forall_notMem hF α.symm
      (hF'.isOpen_image_lt 1).isClosed_compl (hF'.compl_image_subset one_pos)
    obtain ⟨s, hs⟩ := (hF.apply_mem_range_iff (p := (i, 1, η))).2 hη.ne'
    have h1 := h (α s) (i, 1, η) (by rw [α.symm_apply_apply, hs]) le_rfl
    rw [notMem_compl_iff] at h1
    obtain ⟨p, hp, hps⟩ := h1
    have hp0 : p.2.2 ≠ 0 := hF'.apply_mem_range_iff.1 (hps ▸ mem_range_self _)
    have h2 : v p = s := hαi ((hv p hp0).trans hps)
    have h3 : w p = (i, 1, η) := hF.collar.injective (by rw [hw p ⟨hp0, le_of_lt hp⟩, h2, hs])
    exact ⟨p.1, by rw [← hσ p.1 p.2 hp0 (le_of_lt hp), h3]⟩
  -- the points of the regions read in the collars
  have hreg : ∀ k, ∀ q ∈ rimPoint ⁻¹' (A k '' closedBall 0 1), q.2 ≠ 0 → ∃ p : Circle × ℝ≥0,
      p.2 ≠ 0 ∧ p.2 ≤ 1 ∧ rimPoint q = A k (rimPoint p) ∧ w (k, p) = (σ k, q) := by
    rintro k q ⟨z, hz, hzq⟩ hq
    have h0 : z ≠ 0 := fun h => hq (by
      rw [h, hA0, eq_comm, ← norm_eq_zero, norm_rimPoint, NNReal.coe_eq_zero] at hzq
      exact hzq)
    have h1 := hz1 (k := k) h0 hz
    refine ⟨(dir z, ‖z‖₊), h1.1, h1.2, by rw [rimPoint_dir h0, hzq], Prod.ext (hσ k _ h1.1 h1.2) ?_⟩
    rw [hA k h0] at hzq
    exact eq_of_rimPoint_eq hzq (hw0 _ h1)
  have hreg' : ∀ k (p : Circle × ℝ≥0), p.2 ≠ 0 → p.2 ≤ 1 →
      rimPoint (w (k, p)).2 = A k (rimPoint p) := fun k p hp hp' => by
    have h0 : rimPoint p ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_rimPoint]
      exact NNReal.coe_ne_zero.2 hp
    rw [hA k h0, dir_rimPoint hp, show ‖rimPoint p‖₊ = p.2 from NNReal.coe_injective
      (norm_rimPoint p)]
  -- the two spaces are glued from the same pieces
  let Z := {s : S // j' (α s) ∉ c' '' {p | p.2.2 < 1}} ⊕
    Σ k : κ', {q : Circle × ℝ≥0 // q ∈ rimPoint ⁻¹' (A k '' closedBall 0 1)}
  let u : Z → F := Sum.elim (fun s => j s.1) fun x => c (σ x.1, x.2.1)
  let u' : Z → F' := Sum.elim (fun s => j' (α s.1)) fun x => c' (x.1, T x.1 x.2.1)
  have hZ1 : CompactSpace {s : S // j' (α s) ∉ c' '' {p | p.2.2 < 1}} :=
    isCompact_iff_compactSpace.1 ((hF'.interior.isInducing.comp α.isInducing).isCompact_preimage'
      (hF'.isOpen_image_lt 1).isClosed_compl.isCompact (by
        rw [α.surjective.range_comp]
        exact hF'.compl_image_subset one_pos))
  have hZ2 : ∀ k, CompactSpace {q : Circle × ℝ≥0 // q ∈ rimPoint ⁻¹' (A k '' closedBall 0 1)} := by
    intro k
    have h1 := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hAc k)
    obtain ⟨r, hr⟩ := h1.isBounded.subset_closedBall 0
    refine isCompact_iff_compactSpace.1 (((isCompact_univ (X := Circle)).prod
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := r.toNNReal))).of_isClosed_subset
      (h1.isClosed.preimage continuous_rimPoint) fun q hq => ⟨trivial, zero_le, ?_⟩)
    have h2 := hr hq
    rw [mem_closedBall_zero_iff, norm_rimPoint] at h2
    exact NNReal.le_toNNReal_of_coe_le h2
  have hu : Continuous u := by
    refine Continuous.sumElim (hF.interior.continuous.comp continuous_subtype_val)
      (continuous_sigma fun k => ?_)
    exact hF.collar.continuous.comp
      ((continuous_const (y := σ k)).prodMk (continuous_subtype_val (p := (· ∈ _))))
  have hu' : Continuous u' := by
    refine Continuous.sumElim (hF'.interior.continuous.comp (α.continuous.comp
      continuous_subtype_val)) (continuous_sigma fun k => hF'.collar.continuous.comp ?_)
    exact continuous_const.prodMk (continuousOn_iff_continuous_domRestrict.1 (hTc k))
  have h0D : ∀ k (y : Circle), (y, (0 : ℝ≥0)) ∈ rimPoint ⁻¹' (A k '' closedBall 0 1) := fun k y =>
    ⟨0, mem_closedBall_self zero_le_one, by simp [hA0, rimPoint]⟩
  have hwD : ∀ p : κ' × Circle × ℝ≥0, p.2.2 ≠ 0 → p.2.2 ≤ 1 →
      (w p).2 ∈ rimPoint ⁻¹' (A p.1 '' closedBall 0 1) := fun p hp hp' =>
    ⟨rimPoint p.2, by rwa [mem_closedBall_zero_iff, norm_rimPoint], (hreg' _ _ hp hp').symm⟩
  have hus : Function.Surjective u := fun x => by
    by_cases hx : x ∈ range j
    · obtain ⟨s, rfl⟩ := hx
      by_cases hs : j' (α s) ∈ c' '' {p | p.2.2 < 1}
      · obtain ⟨p, hp, hps⟩ := hs
        have hp0 : p.2.2 ≠ 0 := hF'.apply_mem_range_iff.1 (hps ▸ mem_range_self _)
        refine ⟨.inr ⟨p.1, (w p).2, hwD p hp0 (le_of_lt hp)⟩, ?_⟩
        show c (σ p.1, (w p).2) = j s
        rw [← hσ p.1 p.2 hp0 (le_of_lt hp), ← hαi ((hv p hp0).trans hps), ← hw p ⟨hp0, le_of_lt hp⟩]
      · exact ⟨.inl ⟨s, hs⟩, rfl⟩
    · rw [hF.mem_range_iff] at hx
      push Not at hx
      obtain ⟨i, y, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := hσs i
      exact ⟨.inr ⟨k, (y, 0), h0D k y⟩, rfl⟩
  have hus' : Function.Surjective u' := fun x => by
    by_cases hx : x ∈ c' '' {p | p.2.2 ≤ 1}
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, h⟩ := (hTim p.1).symm.subset (show p.2 ∈ {p | p.2 ≤ 1} from hp)
      exact ⟨.inr ⟨p.1, q, hq⟩, congrArg c' (Prod.ext rfl h)⟩
    · have hx' : x ∉ c' '' {p | p.2.2 < 1} := fun ⟨p, hp, h⟩ =>
        hx ⟨p, show p.2.2 ≤ 1 from le_of_lt hp, h⟩
      obtain ⟨s', rfl⟩ := hF'.compl_image_subset one_pos hx'
      refine ⟨.inl ⟨α.symm s', ?_⟩, ?_⟩
      · rwa [α.apply_symm_apply]
      · exact congrArg j' (α.apply_symm_apply s')
  have hmix : ∀ (s : {s : S // j' (α s) ∉ c' '' {p | p.2.2 < 1}}) (x : Σ k : κ',
      {q : Circle × ℝ≥0 // q ∈ rimPoint ⁻¹' (A k '' closedBall 0 1)}),
      u (.inl s) = u (.inr x) ↔ u' (.inl s) = u' (.inr x) := by
    rintro ⟨s, hs⟩ ⟨k, q, hq⟩
    show j s = c (σ k, q) ↔ j' (α s) = c' (k, T k q)
    constructor
    · intro h
      obtain ⟨p, hp, hp', hqp, hwp⟩ := hreg k q hq (hF.apply_mem_range_iff.1 ⟨s, h⟩)
      have h1 : j' (α s) = c' (k, p) := by
        rw [← hv (k, p) hp, hF.interior.injective (h.trans (hwp ▸ hw (k, p) ⟨hp, hp'⟩))]
      have h2 : p.2 = 1 := le_antisymm hp' (not_lt.1 fun h' => hs ⟨(k, p), h', h1.symm⟩)
      rw [h1, hT1 k p.1 q (by rw [hqp, rimPoint, h2]; simp), ← h2]
    · intro h
      have h1 : (T k q).2 ≤ 1 := (hTim k).subset (mem_image_of_mem _ hq)
      have h2 : (T k q).2 = 1 := le_antisymm h1 (not_lt.1 fun h' => hs ⟨_, h', h.symm⟩)
      have h3 : (T k q).2 ≠ 0 := h2 ▸ one_ne_zero
      have h4 : (w (k, T k q)).2 = q := hTi k (hwD (k, T k q) h3 h1) hq (by
        rw [hT1 k (T k q).1 _ (by rw [hreg' k _ h3 h1, rimPoint, h2]; simp), ← h2])
      have h5 : w (k, T k q) = (σ k, q) := Prod.ext (hσ k _ h3 h1) h4
      rw [← h5, hw _ ⟨h3, h1⟩]
      exact congrArg j (hαi (h.trans (hv (k, T k q) h3).symm))
  obtain ⟨β, hβ⟩ := exists_homeomorph_of_eq_iff hu hu' hus hus' (by
    rintro (s | ⟨k, q, hq⟩) (t | ⟨k', q', hq'⟩)
    · exact (hF.interior.injective.eq_iff.trans Subtype.ext_iff.symm).trans
        (Subtype.ext_iff.trans hαi.eq_iff.symm)
    · exact hmix _ _
    · exact eq_comm.trans ((hmix _ _).trans eq_comm)
    · constructor
      · intro h
        have h1 : (σ k, q) = (σ k', q') := hF.collar.injective h
        obtain rfl := hσi (Prod.ext_iff.1 h1).1
        obtain rfl : q = q' := congrArg Prod.snd h1
        rfl
      · intro h
        have h1 : (k, T k q) = (k', T k' q') := hF'.collar.injective h
        obtain rfl : k = k' := congrArg Prod.fst h1
        obtain rfl : q = q' := hTi k hq hq' (congrArg Prod.snd h1)
        rfl)
  refine ⟨β, fun x => ?_, fun s hs => hβ (.inl ⟨s, hs⟩)⟩
  obtain ⟨a, rfl⟩ := hus x
  rw [hβ]
  rcases a with s | ⟨k, q, hq⟩
  · exact iff_of_true (mem_range_self _) (mem_range_self _)
  · exact hF.apply_mem_range_iff.trans ((not_congr (hT0 k q hq).symm).trans
      (hF'.apply_mem_range_iff (p := (k, T k q))).symm)

/-- The collars deform the open piece into the part of it off the collars. -/
theorem exists_homotopic_id [Finite κ] [T2Space F] (hF : IsCircleCompletion j c) :
    ∃ ρ : C(F, S), ((⟨j, hF.interior.continuous⟩ : C(S, F)).comp ρ).Homotopic (.id F) ∧
      (ρ.comp ⟨j, hF.interior.continuous⟩).Homotopic (.id S) ∧
      ∀ x, j (ρ x) ∉ c '' {p | p.2.2 < 1} := by
  obtain ⟨Φ, h0, hj, h1⟩ := hF.exists_push
  let e := hF.interior.toIsEmbedding.toHomeomorph
  have he : ∀ y, j (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  have h1j : ∀ x, Φ (1, x) ∈ range j := fun x => hF.compl_image_subset one_pos (h1 x)
  let ρ : C(F, S) := ⟨fun x => e.symm ⟨Φ (1, x), h1j x⟩, by fun_prop⟩
  have hρ : ∀ x, j (ρ x) = Φ (1, x) := fun x => he _
  refine ⟨ρ, ⟨⟨⟨fun q => Φ (unitInterval.symm q.1, q.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩,
    ⟨⟨⟨fun q => e.symm ⟨Φ (unitInterval.symm q.1, j q.2), hj _ (mem_range_self _) _⟩, ?_⟩,
      fun x => ?_, fun x => ?_⟩⟩, fun x => ?_⟩
  · simp [hρ]
  · simp [h0]
  · have := hF.interior.continuous
    fun_prop
  · refine hF.interior.injective ((he _).trans ?_)
    simp [hρ]
  · refine hF.interior.injective ((he _).trans ?_)
    simp [h0]
  · rw [hρ]
    exact h1 x

/-- Maps from the completion are homotopic when they are on the open piece. -/
theorem homotopic_of_comp [Finite κ] [T2Space F] (hF : IsCircleCompletion j c) {Y : Type*}
    [TopologicalSpace Y] {f g : C(F, Y)}
    (h : (f.comp ⟨j, hF.interior.continuous⟩).Homotopic (g.comp ⟨j, hF.interior.continuous⟩)) :
    f.Homotopic g := by
  obtain ⟨ρ, hρ, -, -⟩ := hF.exists_homotopic_id
  exact ((ContinuousMap.Homotopic.refl f).comp hρ).symm.trans
    ((h.comp (.refl ρ)).trans ((ContinuousMap.Homotopic.refl g).comp hρ))

/-- **Two completions of one open space by circles.** A homeomorphism of the open pieces extends
to the completions after a change in low collars, which does not change its homotopy class. -/
theorem exists_homeomorph [CompactSpace F] [T2Space F] [CompactSpace F'] [T2Space F']
    [Finite κ] [Nonempty κ] [DiscreteTopology κ] [Finite κ'] [DiscreteTopology κ']
    (hF : IsCircleCompletion j c) (hF' : IsCircleCompletion j' c') (α : S ≃ₜ S') {r : ℝ≥0}
    (hr : 0 < r) :
    ∃ (β : F ≃ₜ F') (β₀ : S ≃ₜ S'), (∀ s, β (j s) = j' (β₀ s)) ∧
      (∀ s, j' (α s) ∉ c' '' {p | p.2.2 < r} → β₀ s = α s) ∧
      (β₀ : C(S, S')).Homotopic (α : C(S, S')) := by
  obtain ⟨η, hη, h⟩ := hF.exists_pos_forall_notMem hF' α hF.collar.isOpen_range.isClosed_compl
    fun x hx => (hF.mem_range_iff x).2 fun k u h => hx ⟨_, h⟩
  have ht : 0 < min η r := lt_min hη hr
  have hF'' := hF'.rescale ht
  obtain ⟨β, hβ, hβα⟩ := hF.exists_homeomorph_of_forall_mem hF'' α fun s p hs hp =>
    not_not.1 (h s _ hs ((mul_le_of_le_one_right' hp).trans (min_le_left _ _)))
  let e := hF.interior.toIsEmbedding.toHomeomorph
  let e' := hF'.interior.toIsEmbedding.toHomeomorph
  let β₀ : S ≃ₜ S' := e.trans ((β.subtype hβ).trans e'.symm)
  have hβ₀ : ∀ s, β (j s) = j' (β₀ s) := fun s =>
    (congrArg Subtype.val (e'.apply_symm_apply (β.subtype hβ (e s)))).symm
  have hα : ∀ s, j' (α s) ∉ (fun p : κ' × Circle × ℝ≥0 => c' (p.1, p.2.1, min η r * p.2.2)) ''
      {p | p.2.2 < 1} → β₀ s = α s := fun s hs =>
    hF'.interior.injective ((hβ₀ s).symm.trans (hβα s hs))
  refine ⟨β, β₀, hβ₀, fun s hs => hα s ?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    refine hs ⟨_, ?_, h⟩
    have hp' : p.2.2 < 1 := hp
    exact (mul_lt_of_lt_one_right ht hp').trans_le (min_le_right _ _)
  · obtain ⟨ρ, -, h1, h2⟩ := hF''.exists_homotopic_id
    let ρ₀ : C(S', S') := ρ.comp ⟨j', hF''.interior.continuous⟩
    let κ₀ : C(S, S) := (α.symm : C(S', S)).comp (ρ₀.comp (α : C(S, S')))
    have h3 : κ₀.Homotopic (.id S) := by
      have := (ContinuousMap.Homotopic.refl (α.symm : C(S', S))).comp
        (h1.comp (.refl (α : C(S, S'))))
      rwa [show (α.symm : C(S', S)).comp ((ContinuousMap.id S').comp (α : C(S, S'))) = .id S from
        ContinuousMap.ext α.symm_apply_apply] at this
    have h4 : (β₀ : C(S, S')).comp κ₀ = (α : C(S, S')).comp κ₀ := ContinuousMap.ext fun s =>
      hα _ (by
        show j' (α (α.symm (ρ₀ (α s)))) ∉ _
        rw [α.apply_symm_apply]
        exact h2 _)
    have h5 := (ContinuousMap.Homotopic.refl (β₀ : C(S, S'))).comp h3
    have h6 := (ContinuousMap.Homotopic.refl (α : C(S, S'))).comp h3
    rw [h4] at h5
    exact h5.symm.trans h6

end IsCircleCompletion

end Surface

end
