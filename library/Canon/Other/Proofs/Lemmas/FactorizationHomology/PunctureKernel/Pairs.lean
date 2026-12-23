import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturePush
import Canon.Other.Proofs.Lemmas.Topology.FibreDescent
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.CompactOpen

/-!
# Families of discs with a nearby point off them

For a disc `d` with centre `x`, a family of discs `e` of the surface is paired with a point near
`x`, given by its coordinates `y`, and a shrinking factor `ρ`, so that the discs shrunk by `ρ` do
not contain the point. The point is asked to be nearer to `x` than all centres but one, so that the
points paired with a family range over a disc with at most one point removed.

## Main definitions

* `Canon.DiscEmbeddings.nearness`: the distance from the centre of `d` in its coordinates, cut off
  at `1/2`.
* `Canon.PunctureKernel.pairs`: the space of pairs.

## Main results

* `Canon.PunctureKernel.isOpen_pairs`, `Canon.PunctureKernel.exists_mem_pairs`,
  `Canon.PunctureKernel.fibresConnected_pairs`: the hypotheses of descent along the projection.
-/

open Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon

universe u

namespace DiscEmbeddings

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)

open scoped Classical in
/-- The distance from the centre in the coordinates of the disc, cut off at `1/2`. -/
def nearness (s : S) : ℝ :=
  if s ∈ d.coord.source then min ‖d.coord s‖ (1 / 2) else 1 / 2

theorem nearness_coord_symm {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) : d.nearness (d.coord.symm y) = ‖y‖ := by
  have h : y ∈ d.coord.target := by
    rw [coord_target, mem_ball_zero_iff]
    linarith
  rw [nearness, if_pos (d.coord.map_target h), d.coord.right_inv h, min_eq_left hy]

theorem nearness_nonneg (s : S) : 0 ≤ d.nearness s := by
  rw [nearness]
  split_ifs
  exacts [le_min (norm_nonneg _) (by norm_num), by norm_num]

theorem nearness_eq_zero {s : S} (h : d.nearness s = 0) : s = d.centrePoint := by
  rw [nearness] at h
  split_ifs at h with hs
  · refine d.coord.injOn hs d.centrePoint_mem ?_
    rw [coord_centrePoint]
    rcases min_choice ‖d.coord s‖ (1 / 2) with e | e <;> rw [e] at h
    · exact norm_eq_zero.1 h
    · norm_num at h
  · norm_num at h

theorem continuous_nearness [T2Space S] : Continuous d.nearness := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  by_cases hs : s ∈ d.coord.source
  · refine ContinuousAt.congr (f := fun s' => min ‖d.coord s'‖ (1 / 2))
      ((d.coord.continuousAt hs).norm.min continuousAt_const) ?_
    filter_upwards [d.coord.open_source.mem_nhds hs] with s' hs'
    exact (if_pos hs').symm
  · have hK : s ∉ d.coord.symm '' closedBall (0 : ℂ) (3 / 4) := by
      rintro ⟨z, hz, rfl⟩
      exact hs (d.coord.map_target
        (d.coord_target.symm ▸ closedBall_subset_ball (by norm_num) hz))
    refine ContinuousAt.congr (f := fun _ => (1 / 2 : ℝ)) continuousAt_const ?_
    filter_upwards [d.isClosed_image_closedBall.isOpen_compl.mem_nhds hK] with s' hs'
    rw [nearness]
    split_ifs with h
    · refine (min_eq_right (le_of_not_gt fun hlt => hs' ⟨d.coord s', ?_, d.coord.left_inv h⟩)).symm
      rw [mem_closedBall_zero_iff]
      linarith
    · rfl

end DiscEmbeddings

namespace PunctureKernel

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)
  {r : ℕ}

/-- The disc `i` of a family, as a map of the plane. -/
def slot (e : DiscEmbeddings o r) (i : Fin r) (z : ℂ) : S :=
  discToPlane (fun w => e.1 (i, w)) z

theorem slot_of_mem (e : DiscEmbeddings o r) (i : Fin r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    slot e i z = e.1 (i, ⟨z, hz⟩) :=
  dif_pos hz

theorem eq_of_slot_eq (e : DiscEmbeddings o r) {i j : Fin r} {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) (h : slot e i z = slot e j w) : i = j ∧ z = w := by
  rw [slot_of_mem e i hz, slot_of_mem e j hw] at h
  exact ⟨congrArg Prod.fst (e.2.1.injective h),
    congrArg (fun p : Fin r × PlaneDisc => (p.2 : ℂ)) (e.2.1.injective h)⟩

theorem continuousOn_slot (i : Fin r) :
    ContinuousOn (fun p : DiscEmbeddings o r × ℂ => slot p.1 i p.2) (univ ×ˢ ball (0 : ℂ) 1) := by
  have : LocallyCompactSpace PlaneDisc := isOpen_ball.locallyCompactSpace
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  refine (continuous_eval.comp (((continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_const.prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2))) :
        Continuous fun p : (univ ×ˢ ball (0 : ℂ) 1 : Set (DiscEmbeddings o r × ℂ)) =>
          ((p.1.1.1 : C(Fin r × PlaneDisc, S)), ((i, ⟨p.1.2, p.2.2⟩) : Fin r × PlaneDisc)))).congr
    fun p => ?_
  exact (slot_of_mem p.1.1 i p.2.2).symm

/-- The space of families paired with a point near the centre of `d` and a shrinking factor. -/
def pairs (r : ℕ) : Set (DiscEmbeddings o r × (ℂ × ℝ)) :=
  {z | ‖z.2.1‖ < 1 / 16 ∧ z.2.2 ∈ Ioo (0 : ℝ) 1 ∧
    (∀ i j, i ≠ j → ‖z.2.1‖ < max (d.nearness (slot z.1 i 0)) (d.nearness (slot z.1 j 0))) ∧
    ∀ i, ∀ u ∈ closedBall (0 : ℂ) 1, slot z.1 i (z.2.2 * u) ≠ d.coord.symm z.2.1}

variable {d}

theorem real_mul_mem_ball {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1) {u : ℂ}
    (hu : u ∈ closedBall (0 : ℂ) 1) : (ρ : ℂ) * u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
  exact (mul_le_of_le_one_right hρ.1 (mem_closedBall_zero_iff.1 hu)).trans_lt hρ.2

theorem continuousAt_shrunk {e : DiscEmbeddings o r} {y : ℂ} (hy : ‖y‖ < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (i : Fin r) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    ContinuousAt (fun p : (DiscEmbeddings o r × (ℂ × ℝ)) × ℂ =>
      (slot p.1.1 i (p.1.2.2 * p.2), d.coord.symm p.1.2.1)) ((e, (y, ρ)), u) := by
  have h1 := (continuousOn_slot (o := o) i).continuousAt (x := (e, (ρ : ℂ) * u))
    ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, real_mul_mem_ball hρ hu⟩)
  refine (h1.comp_of_eq (f := fun p : (DiscEmbeddings o r × (ℂ × ℝ)) × ℂ =>
      (p.1.1, (p.1.2.2 : ℂ) * p.2)) (by fun_prop) rfl).prodMk ?_
  exact (d.coord.continuousAt_symm (by rw [d.coord_target, mem_ball_zero_iff]; exact hy)).comp_of_eq
    (f := fun p : (DiscEmbeddings o r × (ℂ × ℝ)) × ℂ => p.1.2.1) (by fun_prop) rfl

theorem eventually_shrunk_ne [T2Space S] {e : DiscEmbeddings o r} {y : ℂ} (hy : ‖y‖ < 1) {ρ : ℝ}
    (hρ : ρ ∈ Ico (0 : ℝ) 1) (i : Fin r)
    (h : ∀ u ∈ closedBall (0 : ℂ) 1, slot e i (ρ * u) ≠ d.coord.symm y) :
    ∀ᶠ z : DiscEmbeddings o r × (ℂ × ℝ) in 𝓝 (e, (y, ρ)),
      ∀ u ∈ closedBall (0 : ℂ) 1, slot z.1 i (z.2.2 * u) ≠ d.coord.symm z.2.1 :=
  (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun u hu =>
    (continuousAt_shrunk hy hρ i hu).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds (h u hu))

theorem isOpen_pairs [T2Space S] : IsOpen (pairs d r) := by
  refine isOpen_iff_mem_nhds.2 fun ⟨e, y, ρ⟩ ⟨hy, hρ, hpair, hoff⟩ => ?_
  have hs : ∀ i : Fin r, Continuous fun z : DiscEmbeddings o r × (ℂ × ℝ) =>
      d.nearness (slot z.1 i 0) := fun i =>
    d.continuous_nearness.comp ((continuousOn_slot i).comp_continuous
      (f := fun z : DiscEmbeddings o r × (ℂ × ℝ) => (z.1, (0 : ℂ))) (by fun_prop)
      fun z => ⟨mem_univ _, mem_ball_self one_pos⟩)
  filter_upwards [((show Continuous fun z : DiscEmbeddings o r × (ℂ × ℝ) => ‖z.2.1‖ by
      fun_prop).tendsto (e, y, ρ)).eventually (Iio_mem_nhds hy),
    ((show Continuous fun z : DiscEmbeddings o r × (ℂ × ℝ) => z.2.2 by fun_prop).tendsto
      (e, y, ρ)).eventually (Ioo_mem_nhds hρ.1 hρ.2),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      ((show Continuous fun z : DiscEmbeddings o r × (ℂ × ℝ) => ‖z.2.1‖ by fun_prop).tendsto
        (e, y, ρ)).eventually_lt (((hs i).max (hs j)).tendsto _) (hpair i j hij),
    eventually_all.2 fun i => eventually_shrunk_ne (hy.trans (by norm_num))
      ⟨hρ.1.le, hρ.2⟩ i (hoff i)] with z h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

variable (d)

/-- The points that a family allows, nearer to the centre than all but one of the centres. -/
def allowed (e : DiscEmbeddings o r) : Set ℂ :=
  {y | ‖y‖ < 1 / 16 ∧
    ∀ i j, i ≠ j → ‖y‖ < max (d.nearness (slot e i 0)) (d.nearness (slot e j 0))}

/-- The allowed points that are centres of the family. -/
def hits (e : DiscEmbeddings o r) : Set ℂ :=
  {y ∈ allowed d e | ∃ i, slot e i 0 = d.coord.symm y}

variable {d}

theorem subsingleton_hits (e : DiscEmbeddings o r) : (hits d e).Subsingleton := by
  rintro y ⟨⟨hy, hy'⟩, i, hi⟩ z ⟨⟨hz, hz'⟩, j, hj⟩
  rcases eq_or_ne i j with rfl | hij
  · exact d.coord.symm.injOn (by simpa [d.coord_target] using hy.trans (by norm_num))
      (by simpa [d.coord_target] using hz.trans (by norm_num)) (hi.symm.trans hj)
  · have h := hy' i j hij
    have h' := hz' i j hij
    rw [hi, hj, d.nearness_coord_symm (by linarith), d.nearness_coord_symm (by linarith)] at h h'
    exact absurd (max_lt h h') (lt_irrefl _)

theorem convex_allowed (e : DiscEmbeddings o r) : Convex ℝ (allowed d e) := by
  have h : allowed d e = ball 0 (1 / 16) ∩ ⋂ (i : Fin r) (j : Fin r) (_ : i ≠ j),
      ball 0 (max (d.nearness (slot e i 0)) (d.nearness (slot e j 0))) := by
    ext y
    simp [allowed]
  rw [h]
  exact (convex_ball _ _).inter
    (convex_iInter fun i => convex_iInter fun j => convex_iInter fun _ => convex_ball _ _)

theorem isOpen_allowed (e : DiscEmbeddings o r) : IsOpen (allowed d e) := by
  have h : allowed d e = ball 0 (1 / 16) ∩ ⋂ (i : Fin r) (j : Fin r) (_ : i ≠ j),
      ball 0 (max (d.nearness (slot e i 0)) (d.nearness (slot e j 0))) := by
    ext y
    simp [allowed]
  rw [h]
  exact isOpen_ball.inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ball)

theorem zero_mem_allowed (e : DiscEmbeddings o r) : (0 : ℂ) ∈ allowed d e := by
  refine ⟨by norm_num, fun i j hij => ?_⟩
  rw [norm_zero]
  by_contra h
  push Not at h
  have hi := le_antisymm ((le_max_left _ _).trans h) (d.nearness_nonneg (slot e i 0))
  have hj := le_antisymm ((le_max_right _ _).trans h) (d.nearness_nonneg (slot e j 0))
  exact hij (eq_of_slot_eq e (mem_ball_self one_pos) (mem_ball_self one_pos)
    ((d.nearness_eq_zero hi).trans (d.nearness_eq_zero hj).symm)).1

/-- An allowed point other than the centres stays off all discs shrunk enough. -/
theorem eventually_off [T2Space S] (e : DiscEmbeddings o r) {K : Set ℂ} (hK : IsCompact K)
    (hK' : ∀ y ∈ K, ‖y‖ < 1 ∧ ∀ i, slot e i 0 ≠ d.coord.symm y) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ y ∈ K, 0 ≤ ρ →
      ∀ i, ∀ u ∈ closedBall (0 : ℂ) 1, slot e i (ρ * u) ≠ d.coord.symm y := by
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have h := eventually_all.2 fun i : Fin r => eventually_shrunk_ne (d := d) (e := e) (hK' y hy).1
    (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Ico (0 : ℝ) 1) i fun u _ => by
      simpa using (hK' y hy).2 i
  have hc : Tendsto (fun p : ℝ × ℂ => ((e, (p.2, p.1)) : DiscEmbeddings o r × (ℂ × ℝ)))
      (𝓝 (0, y)) (𝓝 (e, (y, (0 : ℝ)))) :=
    (show Continuous fun p : ℝ × ℂ => ((e, (p.2, p.1)) : DiscEmbeddings o r × (ℂ × ℝ)) by
      fun_prop).tendsto (0, y)
  filter_upwards [hc.eventually h] with p hp _ using hp

theorem mem_pairs_of_le {e : DiscEmbeddings o r} {y : ℂ} {ρ ρ' : ℝ} (h : (e, (y, ρ)) ∈ pairs d r)
    (h0 : 0 < ρ') (h1 : ρ' ≤ ρ) : (e, (y, ρ')) ∈ pairs d r := by
  obtain ⟨hy, hρ, hpair, hoff⟩ := h
  refine ⟨hy, ⟨h0, h1.trans_lt hρ.2⟩, hpair, fun i u hu => ?_⟩
  have h' := hoff i ((ρ' / ρ : ℝ) * u) (mem_closedBall_zero_iff.2 (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos h0 hρ.1)]
    exact mul_le_one₀ ((div_le_one hρ.1).2 h1) (norm_nonneg _) (mem_closedBall_zero_iff.1 hu)))
  rwa [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hρ.1.ne'] at h'

theorem mem_allowed_diff {e : DiscEmbeddings o r} {y : ℂ} {ρ : ℝ} (h : (e, (y, ρ)) ∈ pairs d r) :
    y ∈ allowed d e \ hits d e :=
  ⟨⟨h.1, h.2.2.1⟩, fun ⟨_, i, hi⟩ =>
    h.2.2.2 i 0 (mem_closedBall_self zero_le_one) (by simpa using hi)⟩

theorem off_centres {e : DiscEmbeddings o r} {y : ℂ} (hy : y ∈ allowed d e \ hits d e) :
    ‖y‖ < 1 ∧ ∀ i, slot e i 0 ≠ d.coord.symm y :=
  ⟨hy.1.1.trans (by norm_num), fun i hi => hy.2 ⟨hy.1, i, hi⟩⟩

/-- Small factors make a compact set of allowed points, without centres, into pairs. -/
theorem exists_factor [T2Space S] (e : DiscEmbeddings o r) {K : Set ℂ} (hK : IsCompact K)
    (hK' : K ⊆ allowed d e \ hits d e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∀ y ∈ K, (e, (y, ρ)) ∈ pairs d r := by
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    (eventually_off e hK fun y hy => off_centres (hK' hy))
  refine ⟨min (η / 2) (1 / 2), lt_min (by linarith) (by norm_num), fun ρ hρ y hy => ?_⟩
  have h1 := hρ.2.trans (min_le_left _ _)
  have h2 := hρ.2.trans (min_le_right _ _)
  refine ⟨(hK' hy).1.1, ⟨hρ.1, by linarith⟩, (hK' hy).1.2, h (y := ρ) ?_ y hy hρ.1.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ.1]
  linarith

theorem nonempty_allowed_diff (e : DiscEmbeddings o r) : (allowed d e \ hits d e).Nonempty := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (isOpen_allowed (d := d) e) 0 (zero_mem_allowed e)
  by_cases h0 : (0 : ℂ) ∈ hits d e
  · refine ⟨((η / 2 : ℝ) : ℂ), hball ?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · have h' := Complex.ofReal_eq_zero.1 (subsingleton_hits e h h0)
      linarith
  · exact ⟨0, zero_mem_allowed e, h0⟩

theorem exists_mem_pairs [T2Space S] (e : DiscEmbeddings o r) : ∃ p, (e, p) ∈ pairs d r := by
  obtain ⟨y, hy⟩ := nonempty_allowed_diff (d := d) e
  obtain ⟨ε, hε, h⟩ := exists_factor e isCompact_singleton (singleton_subset_iff.2 hy)
  exact ⟨(y, ε), h ε ⟨hε, le_rfl⟩ y rfl⟩

end PunctureKernel

end Canon

end
