import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelFlow
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.PairDisc
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.SampleDiscs
import Canon.Other.Proofs.Manifold.KirbyDiagram
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The corner map of the model

The ball less the pushed flat discs of the standard unlink is carried onto the unit ball less the
bowls of the model by a bijection of `ℝ⁴` that fixes the collar and is a positive local
diffeomorphism off the edges of the discs.

## Main definitions

* `Canon.DottedModel.corner k`: the map.

## Main results

* `Canon.DottedModel.image_corner_dottedBall`: the dotted ball goes onto the ball less the bowls;
* `Canon.DottedModel.corner_smooth`: positively diffeomorphically;
* `Canon.DottedModel.corner_collar`: fixing the collar.
-/

noncomputable section

open Set Filter Real Metric
open scoped ContDiff Topology Manifold

namespace Canon.DottedModel

open DottedBirth (Space shiftWidth)

variable {k : ℕ}

/-- The points of a pair that the map moves. -/
def discSupport : Set Space :=
  {p | lowLimit ≤ p.1 ∧ p.1 ≤ 51 / 20 ∧ p.2.1 ^ 2 ≤ (shiftWidth + 3) ^ 2 ∧
    ‖p.2.2‖ ≤ rim + shiftWidth + 8}

theorem discSupport_subset_column : discSupport ⊆ column := fun _ hp => hp.2.2

theorem isCompact_discSupport : IsCompact discSupport := by
  refine ((isCompact_Icc (a := lowLimit) (b := 51 / 20)).prod
    ((isCompact_Icc (a := -(shiftWidth + 3)) (b := shiftWidth + 3)).prod
      (isCompact_closedBall (0 : ℂ) (rim + shiftWidth + 8)))).of_isClosed_subset ?_ fun p hp => ?_
  · exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst
      continuous_const).inter ((isClosed_le (f := fun p : Space => p.2.1 ^ 2) (by fun_prop)
        continuous_const).inter
          (isClosed_le (f := fun p : Space => ‖p.2.2‖) (by fun_prop) continuous_const)))
  · have := abs_le.1 (abs_le_of_sq_le_sq hp.2.2.1 (by linarith [shiftWidth_pos]))
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨this.1, this.2⟩, by simpa using hp.2.2.2⟩

theorem discMap_eq_self_of_notMem {p : Space} (h : p ∉ discSupport) : discMap p = p := by
  refine discMap_eq_self ?_
  simp only [discSupport, mem_ofPred_eq, not_and_or, not_le] at h
  rcases h with h | h | h | h
  · exact .inr (.inr (.inl h.le))
  · exact .inr (.inr (.inr h.le))
  · exact .inl h.le
  · exact .inr (.inl h.le)

theorem discMap_mem_column_iff (p : Space) : discMap p ∈ column ↔ p ∈ column := by
  constructor
  · intro h
    by_contra hp
    exact hp ((discMap_eq_self_of_notMem fun h' => hp (discSupport_subset_column h')) ▸ h)
  · intro h
    by_contra hp
    have := discMap_eq_self_of_notMem fun h' => hp (discSupport_subset_column h')
    exact hp ((bijective_discMap.1 this).symm ▸ h)

/-- What the map adds near one pair. -/
def cornerBump (j : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := by
  classical
  exact if x ∈ place j '' discSupport then place j (discMap (unplace j x)) - x else 0

/-- The corner map of the model. -/
def corner (k : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x + ∑ j : Fin k, cornerBump j x

/-- In the coordinates of a pair, near the pair, the map is the pair's. -/
theorem corner_eq_of_forall {j : Fin k} {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ chartSet)
    (h : ∀ i : Fin k, i ≠ j → x ∉ place i '' discSupport) :
    corner k x = place j (discMap (unplace j x)) := by
  rw [corner, Finset.sum_eq_single j (fun i _ hi => by simp [cornerBump, h i hi]) (by simp)]
  by_cases hs : x ∈ place j '' discSupport
  · simp [cornerBump, hs]
  · simp only [cornerBump, if_neg hs, add_zero]
    rw [discMap_eq_self_of_notMem fun h' => hs ⟨_, h', place_unplace j hx⟩, place_unplace j hx]

theorem notMem_support_of_ne {i j : Fin k} {p : Space} (hp : p ∈ column) (hne : i ≠ j) :
    place j p ∉ place i '' discSupport := fun ⟨_, hq, he⟩ =>
  hne (Fin.ext (eq_of_place_mem_column (discSupport_subset_column hq) hp he))

theorem corner_place (j : Fin k) {p : Space} (hp : p ∈ column) :
    corner k (place j p) = place j (discMap p) := by
  rw [corner_eq_of_forall (place_mem_chartSet j p) fun i hi => notMem_support_of_ne hp hi,
    unplace_place]

theorem corner_eq_self {x : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ j : Fin k, x ∉ place j '' discSupport) : corner k x = x := by
  simp [corner, cornerBump, h]

theorem place_injective (j : ℕ) : Function.Injective (place j) :=
  Function.LeftInverse.injective (unplace_place j)

theorem corner_cases (k : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    (∃ j : Fin k, ∃ p ∈ column, x = place j p ∧ corner k x = place j (discMap p)) ∨
      (∀ j : Fin k, x ∉ place j '' column) ∧ corner k x = x := by
  by_cases h : ∃ j : Fin k, x ∈ place j '' column
  · obtain ⟨j, p, hp, rfl⟩ := h
    exact .inl ⟨j, p, hp, rfl, corner_place j hp⟩
  · push Not at h
    exact .inr ⟨h, corner_eq_self fun j hj => h j (image_mono discSupport_subset_column hj)⟩

theorem bijective_corner (k : ℕ) : Function.Bijective (corner k) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · rcases corner_cases k x with ⟨i, p, hp, hx, hxc⟩ | ⟨hx, hxc⟩ <;>
      rcases corner_cases k y with ⟨j, q, hq, hy, hyc⟩ | ⟨hy, hyc⟩
    · rw [hxc, hyc] at h
      obtain rfl : i = j := Fin.ext (eq_of_place_mem_column ((discMap_mem_column_iff p).2 hp)
        ((discMap_mem_column_iff q).2 hq) h)
      rw [hx, hy, bijective_discMap.1 (place_injective _ h)]
    · rw [hxc, hyc] at h
      exact absurd ⟨_, (discMap_mem_column_iff p).2 hp, h⟩ (hy i)
    · rw [hxc, hyc] at h
      exact absurd ⟨_, (discMap_mem_column_iff q).2 hq, h.symm⟩ (hx j)
    · rwa [hxc, hyc] at h
  · by_cases h : ∃ j : Fin k, y ∈ place j '' column
    · obtain ⟨j, q, hq, rfl⟩ := h
      obtain ⟨p, rfl⟩ := bijective_discMap.2 q
      exact ⟨place j p, corner_place j ((discMap_mem_column_iff p).1 hq)⟩
    · push Not at h
      exact ⟨y, corner_eq_self fun j hj => h j (image_mono discSupport_subset_column hj)⟩

/-- The map keeps the unit ball. -/
theorem norm_corner_lt_one_iff (x : EuclideanSpace ℝ (Fin 4)) :
    ‖corner k x‖ < 1 ↔ ‖x‖ < 1 := by
  rcases corner_cases k x with ⟨j, p, -, rfl, hc⟩ | ⟨-, hc⟩
  · rw [hc, norm_place, norm_place, exp_lt_one_iff, exp_lt_one_iff]
    rcases le_or_gt (51 / 20) p.1 with hp | hp
    · rw [discMap_eq_self (.inr (.inr (.inr hp)))]
    · refine iff_of_true ?_ (by linarith)
      by_contra! hge
      have hfix : discMap (discMap p) = discMap p :=
        discMap_eq_self (.inr (.inr (.inr (by linarith))))
      rw [bijective_discMap.1 hfix] at hge
      linarith
  · rw [hc]

/-- The disc of a pair, continued upwards without bound. -/
def discColumn : Set Space :=
  {p | p.2.1 = 0 ∧ (p.1 = discHeight ∧ ‖p.2.2‖ ≤ rim ∨ ‖p.2.2‖ = rim ∧ discHeight ≤ p.1)}

theorem discColumn_subset_column : discColumn ⊆ column := fun p hp => by
  have := shiftWidth_pos
  refine ⟨by rw [hp.1]; nlinarith, ?_⟩
  rcases hp.2 with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith

theorem pairBowl_subset_column {p : Space} (h : p ∈ DottedBirth.bowl pairRadius) : p ∈ column :=
  mem_column_of_cylinder (pairBowl_subset_cylinder pairRadius_pos h).1
    (pairBowl_subset_cylinder pairRadius_pos h).2

theorem corner_mem_pairBowl_iff (j : Fin k) (x : EuclideanSpace ℝ (Fin 4)) :
    corner k x ∈ pairBowl j ↔ x ∈ place j '' discColumn := by
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨p, rfl⟩ := bijective_discMap.2 q
    have hp := (discMap_mem_column_iff p).1 (pairBowl_subset_column hq)
    refine ⟨p, (discMap_mem_bowl_iff p).1 hq, (bijective_corner k).1 ?_⟩
    rw [corner_place j hp, he]
  · rintro ⟨p, hp, rfl⟩
    rw [corner_place j (discColumn_subset_column hp)]
    exact ⟨_, (discMap_mem_bowl_iff p).2 hp, rfl⟩

theorem shiftedDisc_eq_plane (j : ℕ) (w : ℂ) :
    SampleDiscs.shiftedDisc (j : ℝ) w = plane j 0 (rim * w) := by
  have := rim_pos.ne'
  ext i
  fin_cases i <;> simp [SampleDiscs.shiftedDisc, plane] <;> field_simp

theorem smul_spherePart (j : ℕ) {c : ℝ} (hc : 0 < c) (w : ℂ) :
    c • (toSphereThree (SampleDiscs.shiftedDisc (j : ℝ) w)).1 =
      place j (3 + log c, 0, rim * w) := by
  rw [place, shiftedDisc_eq_plane, show (3 : ℝ) + log c - 3 = log c by ring, exp_log hc]
  rfl

/-- The pushed discs are the disc columns up to the sphere. -/
theorem mem_pushedDiscs_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    x ∈ (Link.unlink k).pushedDiscs Finset.univ
        (fun i => SampleDiscs.shiftedDisc ((i : ℕ) : ℝ)) ↔
      ∃ j : Fin k, x ∈ place j '' discColumn := by
  have hd : exp (discHeight - 3) = 1 / 2 := by
    rw [discHeight, show 3 - log 2 - 3 = -log 2 by ring, exp_neg, exp_log two_pos, one_div]
  have hnorm : ∀ w : ℂ, ‖(rim : ℂ) * w‖ = rim * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, norm_of_nonneg rim_pos.le]
  have hw : ∀ v : ℂ, (rim : ℂ) * (v / rim) = v := fun v =>
    mul_div_cancel₀ v (by exact_mod_cast rim_pos.ne')
  have hl : 3 + log (1 / 2) = discHeight := by
    rw [discHeight, one_div, log_inv, sub_eq_add_neg]
  constructor
  · rintro (⟨i, -, t, s, hs, rfl⟩ | ⟨i, -, w, hw, rfl⟩)
    · obtain ⟨w, hw, he⟩ : (Link.unlink k).curve i t ∈
          SampleDiscs.shiftedDisc ((i : ℕ) : ℝ) '' sphere 0 1 :=
        SampleDiscs.image_shiftedDisc_sphere i ▸ mem_range_self t
      rw [← he, smul_spherePart _ (by linarith [hs.1])]
      refine ⟨i, _, ⟨rfl, .inr ⟨?_, ?_⟩⟩, rfl⟩
      · rw [hnorm, mem_sphere_zero_iff_norm.1 hw, mul_one]
      · rw [← hl]
        exact add_le_add_right (log_le_log (by norm_num) hs.1) _
    · rw [smul_spherePart _ (by norm_num), hl]
      refine ⟨i, _, ⟨rfl, .inl ⟨rfl, ?_⟩⟩, rfl⟩
      rw [hnorm]
      exact mul_le_of_le_one_right rim_pos.le (mem_closedBall_zero_iff.1 hw)
  · rintro ⟨j, p, ⟨hz, hp⟩, rfl⟩
    have hcast : ‖p.2.2 / (rim : ℂ)‖ = ‖p.2.2‖ / rim := by
      rw [norm_div, Complex.norm_real, norm_of_nonneg rim_pos.le]
    rcases hp with ⟨hy, hv⟩ | ⟨hv, hy⟩
    · refine .inr ⟨j, Finset.mem_univ _, p.2.2 / rim,
        mem_closedBall_zero_iff.2 (hcast ▸ (div_le_one rim_pos).2 hv), ?_⟩
      rw [smul_spherePart _ (by norm_num), hl, hw]
      exact congrArg _ (Prod.ext hy (Prod.ext hz rfl))
    · have hmem : p.2.2 / (rim : ℂ) ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (by rw [hcast, hv, div_self rim_pos.ne'])
      obtain ⟨t, ht⟩ : SampleDiscs.shiftedDisc ((j : ℕ) : ℝ) (p.2.2 / rim) ∈
          range ((Link.unlink k).curve j) :=
        SampleDiscs.image_shiftedDisc_sphere (n := k) j ▸ mem_image_of_mem _ hmem
      rw [norm_place] at hx
      refine .inl ⟨j, Finset.mem_univ _, t, exp (p.1 - 3),
        ⟨hd.symm.le.trans (exp_le_exp.2 (by linarith)), hx⟩, ?_⟩
      rw [ht, smul_spherePart _ (exp_pos _), log_exp, hw, add_sub_cancel]
      exact congrArg _ (Prod.ext rfl (Prod.ext hz rfl))

/-- The dotted ball of the standard unlink with its flat discs. -/
def modelBall (k : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  (Link.unlink k).dottedBall Finset.univ fun i => SampleDiscs.shiftedDisc ((i : ℕ) : ℝ)

theorem mem_modelBall_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ modelBall k ↔ ‖x‖ < 1 ∧ ∀ j : Fin k, x ∉ place j '' discColumn := by
  simp only [modelBall, Link.dottedBall, Set.mem_sdiff, mem_ball_zero_iff]
  refine and_congr_right fun hx => ?_
  rw [mem_pushedDiscs_iff hx.le, not_exists]

theorem isClosed_discColumn_image (j : ℕ) :
    IsClosed ({y : EuclideanSpace ℝ (Fin 4) | y ∈ chartSet}ᶜ ∪ place j '' discColumn) := by
  have h : IsClosed discColumn := by
    refine (isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.union ?_ ?_)
    · exact (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun p : Space => ‖p.2.2‖) (by fun_prop) continuous_const)
    · exact (isClosed_eq (f := fun p : Space => ‖p.2.2‖) (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (g := fun p : Space => p.1) (by fun_prop))
  rw [← isOpen_compl_iff]
  convert (show ContinuousOn (unplace j) chartSet from fun x hx =>
    (contDiffAt_unplace j hx).continuousAt.continuousWithinAt).isOpen_inter_preimage
      isOpen_chartSet h.isOpen_compl using 1
  ext y
  simp only [ofPred_mem_eq, mem_compl_iff, mem_union, not_or, not_not, mem_inter_iff, mem_preimage]
  refine and_congr_right fun hy => not_congr ⟨?_, fun h => ⟨_, h, place_unplace j hy⟩⟩
  rintro ⟨p, hp, rfl⟩
  rwa [unplace_place]

theorem isOpen_modelBall (k : ℕ) : IsOpen (modelBall k) := by
  rw [show modelBall k = ball 0 1 ∩ ⋂ j : Fin k, (place j '' discColumn)ᶜ from ext fun x => by
    simp [mem_modelBall_iff]]
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hj⟩ => inter_mem (isOpen_ball.mem_nhds hx)
    (iInter_mem.2 fun j => ?_)
  have hj' : x ∉ place j '' discColumn := mem_iInter.1 hj j
  by_cases hc : x ∈ chartSet
  · exact mem_of_superset ((isClosed_discColumn_image j).isOpen_compl.mem_nhds
      (by simp [hc, hj'])) fun y hy h => hy (.inr h)
  · have hlim : ∀ᶠ y in 𝓝 x, y ∉ place j '' discColumn := by
      have hcl : IsClosed (place j '' (discColumn ∩ {p | p.1 ≤ 3})) := by
        refine ((isCompact_Icc (a := discHeight) (b := 3)).prod
          (isCompact_singleton (x := (0 : ℝ)).prod (isCompact_closedBall (0 : ℂ) rim))
            |>.of_isClosed_subset ?_ ?_).image (contDiff_place j).continuous |>.isClosed
        · refine (((isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.union ?_ ?_))).inter
            (isClosed_le continuous_fst continuous_const)
          · exact (isClosed_eq (by fun_prop) continuous_const).inter
              (isClosed_le (f := fun p : Space => ‖p.2.2‖) (by fun_prop) continuous_const)
          · exact (isClosed_eq (f := fun p : Space => ‖p.2.2‖) (by fun_prop) continuous_const).inter
              (isClosed_le continuous_const (g := fun p : Space => p.1) (by fun_prop))
        · rintro p ⟨⟨hz, hp⟩, h3⟩
          rcases hp with ⟨hy, hv⟩ | ⟨hv, hy⟩
          · exact ⟨⟨hy.ge, h3⟩, hz, by simpa using hv⟩
          · exact ⟨⟨hy, h3⟩, hz, by simpa using hv.le⟩
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨p, hp, he⟩ => hj' ⟨p, hp.1, he⟩,
        isOpen_ball.mem_nhds hx] with y hy hy1
      rintro ⟨p, hp, rfl⟩
      rw [mem_ball_zero_iff, norm_place, exp_lt_one_iff] at hy1
      exact hy ⟨p, ⟨hp, show p.1 ≤ 3 by linarith⟩, rfl⟩
    exact hlim

theorem injOn_corner (k : ℕ) (s : Set (EuclideanSpace ℝ (Fin 4))) : InjOn (corner k) s :=
  (bijective_corner k).1.injOn

/-- The dotted ball goes onto the ball less the bowls. -/
theorem image_corner_dottedBall (k : ℕ) :
    corner k '' modelBall k = {y | ‖y‖ < 1 ∧ ∀ j : Fin k, y ∉ pairBowl j} := by
  ext y
  obtain ⟨x, rfl⟩ := (bijective_corner k).2 y
  rw [(bijective_corner k).1.mem_set_image, mem_modelBall_iff, mem_ofPred_eq,
    norm_corner_lt_one_iff]
  simp only [corner_mem_pairBowl_iff]

/-- The collar is fixed. -/
theorem corner_collar {x : EuclideanSpace ℝ (Fin 4)} (h : (√2)⁻¹ < ‖x‖) (h' : ‖x‖ < 1) :
    corner k x = x ∧ (x ∈ modelBall k ↔ ∀ j : Fin k, x ∉ pairBowl j) := by
  have e : corner k x = x := corner_eq_self fun j ⟨p, hp, he⟩ => by
    rw [← he, norm_place] at h
    have h2 : exp (p.1 - 3) ≤ (√2)⁻¹ := by
      rw [show (√2)⁻¹ = exp (-(log 2 / 2)) by
        rw [exp_neg, ← log_sqrt zero_le_two, exp_log (sqrt_pos.2 two_pos)]]
      exact exp_le_exp.2 (by linarith [hp.2.1, log_two_lt_d9])
    linarith
  refine ⟨e, ?_⟩
  rw [mem_modelBall_iff, ← and_iff_right (a := ‖x‖ < 1) (b := ∀ j : Fin k, x ∉ pairBowl j) h']
  simp only [← corner_mem_pairBowl_iff, e]

/-- Off the edges of the discs the corner map is a pair's map near each point. -/
theorem contDiffAt_corner {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ j : Fin k, x ∉ place j '' discEdge) :
    ContDiffAt ℝ ∞ (corner k) x ∧ Function.Injective (fderiv ℝ (corner k) x) := by
  have hclosed : ∀ i : Fin k, IsClosed (place i '' discSupport) := fun i =>
    (isCompact_discSupport.image (contDiff_place i).continuous).isClosed
  by_cases h : ∃ j : Fin k, x ∈ place j '' discSupport
  · obtain ⟨j, p, hp, rfl⟩ := h
    have hnear : corner k =ᶠ[𝓝 (place j p)] place j ∘ discMap ∘ unplace j := by
      filter_upwards [isOpen_chartSet.mem_nhds (place_mem_chartSet j p),
          eventually_all.2 fun i : Fin k =>
        (show ∀ᶠ y in 𝓝 (place j p), i ≠ j → y ∉ place i '' discSupport from by
          by_cases hi : i = j
          · exact Eventually.of_forall fun y h => absurd hi h
          · exact ((hclosed i).isOpen_compl.eventually_mem
              (notMem_support_of_ne (discSupport_subset_column hp) hi)).mono fun y hy _ => hy)]
        with y hy hy' using corner_eq_of_forall hy hy'
    have hpE : p ∉ discEdge := fun h => hx j ⟨p, h, rfl⟩
    have hu := (contDiffAt_unplace j (place_mem_chartSet j p)).differentiableAt (by simp)
    have hd : HasFDerivAt discMap (fderiv ℝ discMap p) (unplace j (place j p)) := by
      rw [unplace_place]
      exact ((contDiffAt_discMap hpE).differentiableAt (by simp)).hasFDerivAt
    have hP : ∀ q, HasFDerivAt (place j) (fderiv ℝ (place j) q) q := fun q =>
      ((contDiff_place j).differentiable (by simp) q).hasFDerivAt
    refine ⟨ContDiffAt.congr_of_eventuallyEq ((contDiff_place j).contDiffAt.comp _
      (ContDiffAt.comp _ (by rw [unplace_place]; exact contDiffAt_discMap hpE)
        (contDiffAt_unplace j (place_mem_chartSet j p)))) hnear, ?_⟩
    rw [hnear.fderiv_eq, ((hP (discMap (unplace j (place j p)))).comp (place j p)
      (hd.comp (place j p) hu.hasFDerivAt)).fderiv]
    refine Function.Injective.comp (g := fderiv ℝ (place j) (discMap (unplace j (place j p)))) ?_
      (Function.Injective.comp (g := fderiv ℝ discMap p) (injective_fderiv_discMap hpE) ?_)
    · intro v w hvw
      set q := discMap (unplace j (place j p))
      have hid : HasFDerivAt (unplace j ∘ place j) (ContinuousLinearMap.id ℝ Space) q := by
        rw [show unplace j ∘ place j = id from funext (unplace_place j)]
        exact hasFDerivAt_id q
      have e := ((((contDiffAt_unplace j (place_mem_chartSet j q)).differentiableAt
        (by simp)).hasFDerivAt.comp q (hP q)).unique hid)
      have h1 := DFunLike.congr_fun e v
      have h2 := DFunLike.congr_fun e w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hvw]
    · intro v w hvw
      have hid : HasFDerivAt (place j ∘ unplace j) (ContinuousLinearMap.id ℝ _) (place j p) :=
        (hasFDerivAt_id _).congr_of_eventuallyEq
          ((isOpen_chartSet.eventually_mem (place_mem_chartSet j p)).mono fun y hy =>
            place_unplace j hy)
      have e := ((hP _).comp _ hu.hasFDerivAt).unique hid
      have h1 := DFunLike.congr_fun e v
      have h2 := DFunLike.congr_fun e w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      exact h1.symm.trans ((congrArg _ hvw).trans h2)
  · push Not at h
    have hnear : corner k =ᶠ[𝓝 x] id := by
      filter_upwards [eventually_all.2 fun i : Fin k => (hclosed i).isOpen_compl.eventually_mem
          (h i)]
        with y hy using corner_eq_self hy
    exact ⟨contDiffAt_id.congr_of_eventuallyEq hnear,
      by rw [hnear.fderiv_eq, fderiv_id]; exact Function.injective_id⟩

/-- A column reaches the heights above or below the supports, off the edge of its disc. -/
theorem exists_path_off_edge {p : Space} (hE : p ∉ discEdge) :
    ∃ y, (∀ t ∈ uIcc p.1 y, ((t, p.2) : Space) ∉ discEdge) ∧ (y < lowLimit ∨ 51 / 20 < y) := by
  rcases le_or_gt p.1 discHeight with h | h
  · refine ⟨min p.1 lowLimit - 1, fun t ht hte => ?_,
        .inl (by linarith [min_le_right p.1 lowLimit])⟩
    obtain ⟨h1, h2, h3⟩ := hte
    rw [uIcc_of_ge (by linarith [min_le_left p.1 lowLimit])] at ht
    have h1' : t = discHeight := h1
    exact hE ⟨le_antisymm h (by linarith [ht.2]), h2, h3⟩
  · refine ⟨max p.1 3 + 1, fun t ht hte => ?_, .inr (by linarith [le_max_right p.1 3])⟩
    rw [uIcc_of_le (by linarith [le_max_left p.1 3])] at ht
    have h1' : t = discHeight := hte.1
    linarith [ht.1]

/-- Off the edges of the discs the determinant is positive. -/
theorem det_fderiv_corner_pos {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ∀ j : Fin k, x ∉ place j '' discEdge) :
    0 < LinearMap.det (fderiv ℝ (corner k) x).toLinearMap := by
  have hid : ∀ z, (∀ i : Fin k, z ∉ place i '' discSupport) →
      LinearMap.det (fderiv ℝ (corner k) z).toLinearMap = 1 := fun z hz => by
    have hnear : corner k =ᶠ[𝓝 z] id := by
      filter_upwards [eventually_all.2 fun i : Fin k =>
        ((isCompact_discSupport.image
            (contDiff_place i).continuous).isClosed).isOpen_compl.eventually_mem
          (hz i)] with y hy using corner_eq_self hy
    rw [hnear.fderiv_eq, fderiv_id]
    simp
  by_cases h : ∃ j : Fin k, x ∈ place j '' discSupport
  swap
  · push Not at h
    rw [hid x h]
    exact one_pos
  obtain ⟨j, p, hp, rfl⟩ := h
  have hpc := discSupport_subset_column hp
  obtain ⟨y, hy, hy'⟩ := exists_path_off_edge (p := p) fun h => hx j ⟨p, h, rfl⟩
  set f : ℝ → ℝ := fun t =>
    LinearMap.det (fderiv ℝ (corner k) (place j (t, p.2))).toLinearMap with hf
  have hoff : ∀ t ∈ uIcc p.1 y, ∀ i : Fin k, place j (t, p.2) ∉ place i '' discEdge := by
    rintro t ht i ⟨q, hq, he⟩
    have hq' : q ∈ column := discColumn_subset_column ⟨hq.2.1, .inl ⟨hq.1, hq.2.2.le⟩⟩
    obtain rfl : i = j := Fin.ext (eq_of_place_mem_column hq' (show ((t, p.2) : Space) ∈ column from
      hpc) he)
    rw [place_injective _ he] at hq
    exact hy t ht hq
  have hne : ∀ t ∈ uIcc p.1 y, f t ≠ 0 := fun t ht h0 => by
    have := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [LinearMap.ker_eq_bot.2 (contDiffAt_corner (hoff t ht)).2] at this
    exact lt_irrefl _ this
  have hcont : ContinuousOn f (uIcc p.1 y) := fun t ht => by
    have h1 : ContinuousAt (fun z => fderiv ℝ (corner k) z) (place j (t, p.2)) :=
      ((contDiffAt_corner (hoff t ht)).1.fderiv_right (m := 0) (by simp)).continuousAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (ContinuousAt.comp (f := fun t : ℝ => place j (t, p.2)) h1
        ((contDiff_place j).continuous.comp (by fun_prop)).continuousAt)).continuousWithinAt
  have hend : f y = 1 := hid _ fun i ⟨q, hq, he⟩ => by
    obtain rfl : i = j := Fin.ext (eq_of_place_mem_column (discSupport_subset_column hq)
      (show ((y, p.2) : Space) ∈ column from hpc) he)
    rw [place_injective _ he] at hq
    rcases hy' with h | h
    · exact absurd hq.1 (not_le.2 h)
    · exact absurd hq.2.1 (not_le.2 h)
  change 0 < f p.1
  rcases (hne p.1 left_mem_uIcc).lt_or_gt with h | h
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc (f p.1) (f y) from by
        rw [hend]; exact mem_uIcc.2 (.inl ⟨h.le, zero_le_one⟩))
    exact absurd ht0 (hne t ht)
  · exact h

/-- On the dotted ball the corner map is an orientation-preserving local diffeomorphism. -/
theorem corner_smooth {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ modelBall k) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (corner k) x ∧
      PreservesOrientationAt (standardOrientation 4) (standardOrientation 4) (corner k) x := by
  have hsub : ∀ y ∈ modelBall k, ∀ j : Fin k, y ∉ place j '' discEdge :=
    fun y hy j ⟨q, hq, he⟩ =>
      ((mem_modelBall_iff y).1 hy).2 j ⟨q, ⟨hq.2.1, .inl ⟨hq.1, hq.2.2.le⟩⟩, he⟩
  refine ⟨isLocalDiffeomorphAt_of_injOn (isOpen_modelBall k)
    (fun y hy => (contDiffAt_corner (hsub y hy)).1.contMDiffAt.contMDiffWithinAt)
    (injOn_corner k _) (fun y hy => ?_) hx, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact ⟨(contDiffAt_corner (hsub y hy)).2, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (corner k) y).toLinearMap)).1 (contDiffAt_corner (hsub y hy)).2⟩
  · refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv]
    exact det_fderiv_corner_pos (hsub x hx)

end Canon.DottedModel

end
