/-
Weights that separate the divisions into blocks.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.Blocks
import Canon.Lemmas.Manifold3.KKT.Stokes.TreeBound

/-!
# Weights of the divisions into blocks

For every division into blocks a weight is large where the pairs inside blocks are at most a
multiple of the scale apart and the others stay apart.  Away from the intermediate distances
exactly one weight is one and the others are zero.

## Main definitions

* `Manifold3.KKT.BlockMap.weight`: the weight at a scale.
* `Manifold3.KKT.BlockMap.limitWeight`: its limit in the coordinates of the scale.

## Main results

* `Manifold3.KKT.BlockMap.sum_weight_eq_one`
* `Manifold3.KKT.BlockMap.abs_sum_weight_sub_one_le`

This file contains lemmas and auxiliary definitions only.
-/

open Jacobi.PointClusters Filter
open scoped Topology

noncomputable section

namespace Manifold3.KKT

/-- The nearest number between zero and one. -/
def clampUnit (r : ℝ) : ℝ := max 0 (min 1 r)

theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampUnit_nonneg (r : ℝ) : 0 ≤ clampUnit r := le_max_left _ _

theorem clampUnit_le_one (r : ℝ) : clampUnit r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clampUnit_of_nonpos {r : ℝ} (h : r ≤ 0) : clampUnit r = 0 := by
  simp [clampUnit, h]

theorem clampUnit_of_one_le {r : ℝ} (h : 1 ≤ r) : clampUnit r = 1 := by
  simp [clampUnit, h]

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)

/-- The weight of a division into blocks at scale `ε`. -/
def weight (δ ε : ℝ) (x : Fin m → E3) : ℝ :=
  (∏ c ∈ f.blockPairs, clampUnit (2 - δ * (‖pairVector c x‖ / ε))) *
    ∏ c ∈ f.crossPairs, clampUnit (‖pairVector c x‖ / δ - 1)

/-- The weight in the coordinates of the scale, in the limit. -/
def limitWeight (δ : ℝ) (q : Fin m → E3) : ℝ :=
  (∏ c ∈ f.blockPairs, clampUnit (2 - δ * ‖f.offsetVector c q‖)) *
    ∏ c ∈ f.crossPairs, clampUnit (‖pairVector c (f.scaleMap 0 q)‖ / δ - 1)

theorem weight_nonneg (δ ε : ℝ) (x : Fin m → E3) : 0 ≤ f.weight δ ε x :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => clampUnit_nonneg _)
    (Finset.prod_nonneg fun _ _ => clampUnit_nonneg _)

theorem weight_le_one (δ ε : ℝ) (x : Fin m → E3) : f.weight δ ε x ≤ 1 :=
  mul_le_one₀ (Finset.prod_le_one (fun _ _ => clampUnit_nonneg _) fun _ _ => clampUnit_le_one _)
    (Finset.prod_nonneg fun _ _ => clampUnit_nonneg _)
    (Finset.prod_le_one (fun _ _ => clampUnit_nonneg _) fun _ _ => clampUnit_le_one _)

theorem limitWeight_nonneg (δ : ℝ) (q : Fin m → E3) : 0 ≤ f.limitWeight δ q :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => clampUnit_nonneg _)
    (Finset.prod_nonneg fun _ _ => clampUnit_nonneg _)

theorem limitWeight_le_one (δ : ℝ) (q : Fin m → E3) : f.limitWeight δ q ≤ 1 :=
  mul_le_one₀ (Finset.prod_le_one (fun _ _ => clampUnit_nonneg _) fun _ _ => clampUnit_le_one _)
    (Finset.prod_nonneg fun _ _ => clampUnit_nonneg _)
    (Finset.prod_le_one (fun _ _ => clampUnit_nonneg _) fun _ _ => clampUnit_le_one _)

theorem continuous_weight (δ ε : ℝ) : Continuous (f.weight δ ε) :=
  (continuous_finsetProd _ fun c _ => continuous_clampUnit.comp (continuous_const.sub
      (continuous_const.mul ((pairVector c).continuous.norm.div_const ε)))).mul
    (continuous_finsetProd _ fun c _ => continuous_clampUnit.comp
      (((pairVector c).continuous.norm.div_const δ).sub continuous_const))

theorem continuous_limitWeight (δ : ℝ) : Continuous (f.limitWeight δ) :=
  (continuous_finsetProd _ fun c _ => continuous_clampUnit.comp (continuous_const.sub
      (continuous_const.mul (f.offsetVector c).continuous.norm))).mul
    (continuous_finsetProd _ fun c _ => continuous_clampUnit.comp
      ((((pairVector c).continuous.comp (f.scaleMap 0).continuous).norm.div_const δ).sub
        continuous_const))

/-- The weight in the coordinates of a scale tends to the limit weight. -/
theorem tendsto_weight_scaleMap (δ : ℝ) (q : Fin m → E3) :
    Tendsto (fun ε => f.weight δ ε (f.scaleMap ε q)) (𝓝[>] 0) (𝓝 (f.limitWeight δ q)) := by
  have heq : (fun ε => f.weight δ ε (f.scaleMap ε q)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε =>
      (∏ c ∈ f.blockPairs, clampUnit (2 - δ * ‖f.offsetVector c q‖)) * ∏ c ∈ f.crossPairs,
        clampUnit (‖pairVector c (f.scaleMap 0 q) + ε • f.offsetVector c q‖ / δ - 1) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c hc => ?_)
      (Finset.prod_congr rfl fun c _ => by rw [← pairVector_scaleMap])
    rw [pairVector_scaleMap_of_eq f ε (Finset.mem_filter.1 hc).2, norm_smul,
      Real.norm_of_nonneg (le_of_lt hε), mul_div_cancel_left₀ _ (ne_of_gt hε)]
  refine Tendsto.congr' heq.symm (Tendsto.const_mul _ (tendsto_finsetProd _ fun c _ => ?_))
  refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  exact continuous_clampUnit.comp (((continuous_const.add (continuous_id.smul
    continuous_const)).norm.div_const δ).sub continuous_const)

/-- Where the limit weight is defined it tends to one. -/
theorem tendsto_limitWeight {q : Fin m → E3}
    (hq : ∀ c ∈ f.crossPairs, pairVector c (f.scaleMap 0 q) ≠ 0) :
    Tendsto (fun δ => f.limitWeight δ q) (𝓝[>] 0) (𝓝 1) := by
  have h1 : ∀ c ∈ f.blockPairs, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      clampUnit (2 - δ * ‖f.offsetVector c q‖) = 1 := fun c _ => by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (((continuous_mul_const ‖f.offsetVector c q‖).tendsto' 0 0 (zero_mul _)).eventually_le_const
        zero_lt_one)] with δ hδ
    exact clampUnit_of_one_le (by linarith)
  have h2 : ∀ c ∈ f.crossPairs, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      clampUnit (‖pairVector c (f.scaleMap 0 q)‖ / δ - 1) = 1 := fun c hc => by
    have hpos := norm_pos_iff.2 (hq c hc)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (half_pos hpos))] with δ hδ0 hδ
    refine clampUnit_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ (Set.mem_Ioi.1 hδ0)]
    linarith
  refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
  filter_upwards [f.blockPairs.eventually_all.2 h1, f.crossPairs.eventually_all.2 h2] with δ hb hc
  rw [limitWeight, Finset.prod_eq_one hb, Finset.prod_eq_one hc, one_mul]

open scoped Classical in
/-- The sum of the weights of the divisions with a block of more than one member. -/
def weightSum [Fintype (BlockMap cl)] (δ ε : ℝ) (x : Fin m → E3) : ℝ :=
  ∑ g ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := cl)), g.weight δ ε x

theorem abs_sum_weight_sub_one_le [Fintype (BlockMap cl)] (δ ε : ℝ) (x : Fin m → E3) :
    |weightSum (cl := cl) δ ε x - 1| ≤ Fintype.card (BlockMap cl) + 1 := by
  classical
  refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq abs_one))
  rw [weightSum, abs_of_nonneg (Finset.sum_nonneg fun g _ => g.weight_nonneg δ ε x)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun g _ => g.weight_le_one δ ε x).trans ?_
  rw [nsmul_one]
  exact Nat.cast_le.2 (Finset.card_le_univ _)

/-- **Away from the intermediate distances the weights add up to one** where the cutoff varies. -/
theorem sum_weight_eq_one [Fintype (BlockMap cl)] {δ ε : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hεδ : ε < δ ^ 2) {x : Fin m → E3}
    (hx : x ∉ intermediateSet cl (2 * δ) ε) (hd : fderiv ℝ (cutoff cl ε) x ≠ 0) :
    weightSum (cl := cl) δ ε x = 1 := by
  classical
  have hdec : ∀ c ∈ clusterPairs cl,
      ‖pairVector c x‖ ≤ ε / (2 * δ) ∨ 2 * δ ≤ ‖pairVector c x‖ := by
    intro c hc
    by_contra h
    push Not at h
    refine hx ⟨c, hc, ?_, h.2⟩
    rw [mul_comm (2 * δ)]
    exact (div_lt_iff₀ (by positivity)).1 h.1
  have hgap : ε / δ < 2 * δ := by
    rw [div_lt_iff₀ hδ]
    nlinarith
  have hclose : ε / (2 * δ) < 2 * δ := by
    refine lt_of_le_of_lt ?_ hgap
    gcongr
    linarith
  let r : Setoid (Option (Fin m)) :=
    { r := fun a b => cl a = cl b ∧ ‖pairVector (a, b) x‖ ≤ ε / (2 * δ)
      iseqv := ⟨fun a => ⟨rfl, by simp [pairVector_apply]; positivity⟩,
        fun {a b} h => ⟨h.1.symm, by rw [pairVector_apply, norm_sub_rev, ← pairVector_apply]; exact h.2⟩,
        fun {a b c} h h' => ⟨h.1.trans h'.1, by
          rcases eq_or_ne a c with rfl | hac
          · simp [pairVector_apply]; positivity
          refine (hdec (a, c) ((mem_clusterPairs cl).2 ⟨hac, h.1.trans h'.1⟩)).resolve_right ?_
          intro hfar
          have htri : ‖pairVector (a, c) x‖ ≤ ‖pairVector (a, b) x‖ + ‖pairVector (b, c) x‖ := by
            simp only [pairVector_apply]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
          have e : ε / (2 * δ) + ε / (2 * δ) = ε / δ := by field_simp; ring
          linarith [h.2, h'.2]⟩⟩ }
  obtain ⟨g, hg, huniq⟩ := exists_of_setoid (cl := cl) r fun a b h => h.1
  have hone : g.weight δ ε x = 1 := by
    rw [weight, Finset.prod_eq_one fun c hc => ?_, Finset.prod_eq_one fun c hc => ?_, one_mul]
    · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      refine clampUnit_of_one_le ?_
      have hfar := (hdec c hc1).resolve_left fun h =>
        hc2 ((hg c.1 c.2).2 ⟨((mem_clusterPairs cl).1 hc1).2, h⟩)
      rw [le_sub_iff_add_le, le_div_iff₀ hδ]
      linarith
    · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      refine clampUnit_of_one_le ?_
      have hnear := ((hg c.1 c.2).1 hc2).2
      rw [le_div_iff₀ (by positivity)] at hnear
      have : δ * (‖pairVector c x‖ / ε) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hε]
        nlinarith [norm_nonneg (pairVector c x)]
      linarith
  have hnontriv : g.Nontrivial := by
    by_contra htriv
    simp only [Nontrivial, not_exists, not_not] at htriv
    refine hd (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨C, -, hC⟩ := abs_fderiv_cutoff_le (cl := cl)
    have h := hC hε x v
    rw [Finset.sum_eq_zero fun c hc => ?_, abs_nonpos_iff] at h
    · simpa using h
    · refine if_neg fun hwin => ?_
      have hfar := (hdec c hc).resolve_left fun h => ((mem_clusterPairs cl).1 hc).1 (by
        have := (hg c.1 c.2).2 ⟨((mem_clusterPairs cl).1 hc).2, h⟩
        rwa [htriv, htriv] at this)
      nlinarith [hwin.2]
  rw [weightSum, Finset.sum_eq_single g (fun b _ hb => ?_)
    (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ g, hnontriv⟩) h), hone]
  obtain ⟨u, w, huw⟩ : ∃ u w, ¬(b.first u = b.first w ↔ r.r u w) := by
    by_contra! h
    exact hb (huniq b h)
  have huwne : u ≠ w := fun e => huw (by subst e; simp)
  by_cases hbuw : b.first u = b.first w
  · have hcl : cl u = cl w := b.cluster_eq hbuw
    have hfar := (hdec (u, w) ((mem_clusterPairs cl).2 ⟨huwne, hcl⟩)).resolve_left fun h =>
      huw (iff_of_true hbuw ⟨hcl, h⟩)
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := (u, w))
      (Finset.mem_filter.2 ⟨(mem_clusterPairs cl).2 ⟨huwne, hcl⟩, hbuw⟩) (clampUnit_of_nonpos ?_)) _
    have : 2 ≤ δ * (‖pairVector (u, w) x‖ / ε) := by
      rw [← mul_div_assoc, le_div_iff₀ hε]
      nlinarith
    linarith
  · have hr : r.r u w := by_contra fun h => huw (iff_of_false hbuw h)
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := (u, w))
      (Finset.mem_filter.2 ⟨(mem_clusterPairs cl).2 ⟨huwne, hr.1⟩, hbuw⟩) (clampUnit_of_nonpos ?_))
    rw [sub_nonpos, div_le_one hδ]
    exact hr.2.trans (by
      rw [div_le_iff₀ (by positivity)]
      nlinarith)

end BlockMap

end Manifold3.KKT

end
