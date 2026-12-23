/-
Functions to the circle with a given fibre.
-/
import Canon.Manifold.Period
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Functions to the circle with a given fibre

A closed smooth hypersurface whose complement is coloured near it, differently on its two sides, is
a regular fibre of a function to the circle that increases from one colour to the other.  This
function is unique up to a change of its angle that rests on the hypersurface.

## Main definitions

* `Links5.SuturedClosure.IsTwoSided`: the hypersurface and the two colours.
* `Links5.SuturedClosure.IsDualMap`: the function to the circle.

## Main results

* `Links5.SuturedClosure.exists_isDualMap`: the function exists.
* `Links5.SuturedClosure.IsDualMap.exists_angle`: two of them differ by an angle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Links5.SuturedClosure

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a point with non-zero derivative a function rises along a direction, uniformly near the
point. -/
theorem exists_rise {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasStrictFDerivAt f f' x)
    (h0 : f' ≠ 0) : ∃ w : E, ∃ r > 0, ∀ y ∈ Metric.ball x r, ∀ t ∈ Icc 0 r,
      f y + t ≤ f (y + t • w) := by
  obtain ⟨u, hu⟩ : ∃ u, f' u ≠ 0 := by
    by_contra! h
    exact h0 (ContinuousLinearMap.ext h)
  set w := (2 / f' u) • u
  have hw : f' w = 2 := by simp [w, hu]
  have hw1 : 0 < 1 + ‖w‖ := by positivity
  have h1 := (hasStrictFDerivAt_iff_isLittleO.1 hf).def (c := 1 / (1 + ‖w‖)) (by positivity)
  rw [nhds_prod_eq, Metric.nhds_basis_ball.prod_self.eventually_iff] at h1
  obtain ⟨ρ, hρ, h2⟩ := h1
  refine ⟨w, ρ / (4 * (1 + ‖w‖)), by positivity, fun y hy t ht => ?_⟩
  have h3 : t * (4 * (1 + ‖w‖)) ≤ ρ := (le_div_iff₀ (by positivity)).1 ht.2
  have h4 : ρ / (4 * (1 + ‖w‖)) ≤ ρ / 4 := by
    gcongr
    linarith [norm_nonneg w]
  rw [mem_ball_iff_norm] at hy
  have htw : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
  have h5 := h2 (x := (y + t • w, y)) ⟨mem_ball_iff_norm.2 <| by
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    linarith [ht.1], mem_ball_iff_norm.2 (by linarith)⟩
  simp only [add_sub_cancel_left, map_smul, hw, smul_eq_mul, htw, Real.norm_eq_abs] at h5
  have h6 : 1 / (1 + ‖w‖) * (t * ‖w‖) ≤ t := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hw1]
    linarith [ht.1]
  linarith [(abs_le.1 (h5.trans h6)).1]

end Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]

section Push

variable {I} [IsManifold I ∞ Y] [BoundarylessManifold I Y] {f : Y → ℝ} {y : Y}

/-- Near a point where a function is not critical, points can be pushed along curves on which it
rises. -/
theorem exists_push (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) (h0 : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0)
    {G : Set Y} (hG : G ∈ 𝓝 y) : ∃ γ : ℝ → Y → Y, ∃ r > 0, ContinuousAt (γ r) y ∧
      ∀ᶠ z in 𝓝 y, γ 0 z = z ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => γ t z) 0 ∧
        ContinuousOn (fun t => γ t z) (Icc 0 r) ∧
        ∀ t ∈ Icc 0 r, γ t z ∈ G ∧ f z + t ≤ f (γ t z) := by
  set e := extChartAt I y
  have hrange : range I ∈ 𝓝 (e y) :=
    mem_interior_iff_mem_nhds.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := y))
  have htarget : e.target ∈ 𝓝 (e y) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) y
    rwa [nhdsWithin_eq_nhds.2 hrange] at this
  have hc : ContDiffAt ℝ ∞ (f ∘ e.symm) (e y) := ((contMDiffAt_iff.1 hf).2).contDiffAt hrange
  have hd : fderiv ℝ (f ∘ e.symm) (e y) ≠ 0 := fun h => h0 <| by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, fderivWithin_of_mem_nhds hrange]
    exact h
  obtain ⟨w, r₀, hr₀, hrise⟩ := exists_rise (hc.hasStrictFDerivAt (by simp)) hd
  have hGe : e.symm ⁻¹' G ∈ 𝓝 (e y) :=
    (continuousAt_extChartAt_symm (I := I) y).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (interior_mem_nhds.2 htarget) hGe)
  have hw1 : 0 < 1 + ‖w‖ := by positivity
  set r := min r₀ (ρ / (2 * (1 + ‖w‖)))
  have hr : 0 < r := by positivity
  have hmem : ∀ a ∈ Metric.ball (e y) (min r₀ (ρ / 2)), ∀ t ∈ Icc 0 r,
      a + t • w ∈ Metric.ball (e y) ρ := fun a ha t ht => by
    have h1 : t * (2 * (1 + ‖w‖)) ≤ ρ :=
      (le_div_iff₀ (by positivity)).1 (ht.2.trans (min_le_right _ _))
    rw [mem_ball_iff_norm] at ha ⊢
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    linarith [ha.trans_le (min_le_right _ _), ht.1]
  have hsymm : ∀ a ∈ Metric.ball (e y) ρ, ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm a := fun a ha =>
    (contMDiffOn_extChartAt_symm y).contMDiffAt (mem_interior_iff_mem_nhds.1 (hball ha).1)
  refine ⟨fun t z => e.symm (e z + t • w), r, hr, ?_, ?_⟩
  · refine ContinuousAt.comp (f := fun z => e z + r • w) (g := e.symm)
      (hsymm _ (hmem _ (Metric.mem_ball_self (by positivity)) r ⟨hr.le, le_rfl⟩)).continuousAt
      ((continuousAt_extChartAt (I := I) y).add continuousAt_const)
  · filter_upwards [(continuousAt_extChartAt (I := I) y).eventually
      (Metric.ball_mem_nhds (e y) (show 0 < min r₀ (ρ / 2) by positivity)),
      extChartAt_source_mem_nhds (I := I) y] with z hz hzs
    refine ⟨by simp [e.left_inv hzs], ?_, fun t ht => ?_,
      fun t ht => ⟨(hball (hmem _ hz t ht)).2, ?_⟩⟩
    · have h1 := hmem _ hz 0 ⟨le_rfl, hr.le⟩
      refine MDifferentiableAt.comp (I' := 𝓘(ℝ, E)) (0 : ℝ) (g := e.symm)
        (f := fun t : ℝ => e z + t • w) ((hsymm _ h1).mdifferentiableAt (by simp)) ?_
      exact DifferentiableAt.mdifferentiableAt (by fun_prop)
    · refine (ContinuousAt.comp (f := fun t : ℝ => e z + t • w) (g := e.symm)
        (hsymm _ (hmem _ hz t ht)).continuousAt (by fun_prop)).continuousWithinAt
    · have h1 := hrise (e z) (Metric.ball_subset_ball (min_le_left _ _) hz) t
        ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
      rwa [comp_apply, e.left_inv hzs] at h1

/-- Near such a zero, where the function is positive, the manifold has one colour. -/
theorem eventually_mem_or_eventually_mem {V W : Set Y} (hV : IsOpen V) (hW : IsOpen W)
    (hVW : Disjoint V W) (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) (h0 : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0)
    (hy : f y = 0) (hcol : ∀ᶠ z in 𝓝 y, 0 < f z → z ∈ V ∪ W) :
    (∀ᶠ z in 𝓝 y, 0 < f z → z ∈ V) ∨ ∀ᶠ z in 𝓝 y, 0 < f z → z ∈ W := by
  obtain ⟨γ, r, hr, hγr, hγ⟩ := exists_push hf h0 hcol
  have key : ∀ {A B : Set Y}, IsOpen A → IsOpen B → Disjoint A B → V ∪ W ⊆ A ∪ B → γ r y ∈ A →
      ∀ᶠ z in 𝓝 y, 0 < f z → z ∈ A := fun {A B} hA hB hAB hsub hmem => by
    filter_upwards [hγ, hγr.eventually (hA.mem_nhds hmem)] with z hz hzA hfz
    have hS : (fun t => γ t z) '' Icc 0 r ⊆ A := (isPreconnected_Icc.image _ hz.2.2.1)
      |>.subset_left_of_subset_union hA hB hAB (by
        rintro _ ⟨t, ht, rfl⟩
        exact hsub ((hz.2.2.2 t ht).1 (by linarith [(hz.2.2.2 t ht).2, ht.1])))
      ⟨_, ⟨r, right_mem_Icc.2 hr.le, rfl⟩, hzA⟩
    exact hz.1 ▸ hS ⟨0, left_mem_Icc.2 hr.le, rfl⟩
  have h1 := hγ.self_of_nhds.2.2.2 r (right_mem_Icc.2 hr.le)
  rcases h1.1 (by linarith [h1.2]) with h2 | h2
  · exact .inl (key hV hW hVW subset_rfl h2)
  · exact .inr (key hW hV hVW.symm (union_comm V W).subset h2)

end Push

/-- The closed set `R` is near each of its points the zero set of a smooth function with non-zero
differential, and near `R` the rest of the manifold is the union of the disjoint open sets `V` and
`W`, to both of which `R` is adherent. -/
structure IsTwoSided (R V W : Set Y) : Prop where
  isClosed : IsClosed R
  exists_function : ∀ y ∈ R, ∃ f : Y → ℝ, (∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f z) ∧
    mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, f z = 0 ↔ z ∈ R
  isOpen_left : IsOpen V
  isOpen_right : IsOpen W
  disjoint : Disjoint V W
  eventually_mem : ∀ y ∈ R, ∀ᶠ z in 𝓝 y, z ∈ R ∨ z ∈ V ∨ z ∈ W
  subset_closure : R ⊆ closure V ∩ closure W

namespace IsTwoSided

variable {I} {R V W : Set Y} {y : Y}

theorem notMem_left (h : IsTwoSided I R V W) (hy : y ∈ R) : y ∉ V := fun hV =>
  (h.disjoint.closure_right h.isOpen_left).le_bot ⟨hV, (h.subset_closure hy).2⟩

theorem notMem_right (h : IsTwoSided I R V W) (hy : y ∈ R) : y ∉ W := fun hW =>
  (h.disjoint.closure_left h.isOpen_right).le_bot ⟨(h.subset_closure hy).1, hW⟩

end IsTwoSided

/-- The function `f` is smooth at `z`, is negative on `V`, zero on `R` and positive on `W` there,
and rises along some curve from `z` if this is a point of `R`. -/
structure IsSigned (R V W : Set Y) (f : Y → ℝ) (z : Y) : Prop where
  contMDiffAt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f z
  mem : z ∈ R ∨ z ∈ V ∨ z ∈ W
  eq_zero : z ∈ R → f z = 0
  neg : z ∈ V → f z < 0
  pos : z ∈ W → 0 < f z
  rises : z ∈ R → ∃ c : ℝ → Y, MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 ∧ c 0 = z ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ f (c t)

namespace IsTwoSided

variable {I} [IsManifold I ∞ Y] [BoundarylessManifold I Y] {R V W : Set Y} {y : Y}

/-- A local function that has the right signs. -/
theorem exists_isSigned (h : IsTwoSided I R V W) (hy : y ∈ R) :
    ∃ f, ∀ᶠ z in 𝓝 y, IsSigned I R V W f z := by
  have key : ∀ f : Y → ℝ, (∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f z) →
      mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0 → (∀ᶠ z in 𝓝 y, f z = 0 ↔ z ∈ R) →
      (∀ᶠ z in 𝓝 y, 0 < f z → z ∈ W) → (∀ᶠ z in 𝓝 y, 0 < -f z → z ∈ V) →
      ∀ᶠ z in 𝓝 y, IsSigned I R V W f z := fun f hf h0 hR hpos hneg => by
    obtain ⟨γ, r, hr, -, hγ⟩ := exists_push hf.self_of_nhds h0 univ_mem
    filter_upwards [hf, hR, hpos, hneg, h.eventually_mem y hy, hγ] with z h1 h2 h3 h4 h5 h6
    refine ⟨h1, h5, h2.2, fun hz => ?_, fun hz => ?_, fun hz => ⟨_, h6.2.1, h6.1, ?_⟩⟩
    · refine (lt_trichotomy (f z) 0).resolve_right fun h7 => ?_
      rcases h7 with h7 | h7
      · exact h.notMem_left (h2.1 h7) hz
      · exact h.disjoint.le_bot ⟨hz, h3 h7⟩
    · refine ((lt_trichotomy (f z) 0).resolve_left fun h7 => ?_).resolve_left fun h7 => ?_
      · exact h.disjoint.le_bot ⟨h4 (neg_pos.2 h7), hz⟩
      · exact h.notMem_right (h2.1 h7) hz
    · filter_upwards [Ioc_mem_nhdsGT hr] with t ht
      simpa [h2.2 hz] using (h6.2.2.2 t (Ioc_subset_Icc_self ht)).2
  obtain ⟨f, hf, h0, hR⟩ := h.exists_function y hy
  have hcol : ∀ᶠ z in 𝓝 y, f z ≠ 0 → z ∈ V ∪ W := by
    filter_upwards [hR, h.eventually_mem y hy] with z h1 h2 h3
    exact h2.resolve_left fun h4 => h3 (h1.2 h4)
  have hfy := hR.self_of_nhds.2 hy
  have h0' : mfderiv I 𝓘(ℝ, ℝ) (fun z => -f z) y ≠ 0 := fun h1 => h0 <|
    neg_eq_zero.1 ((hf.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv.symm.trans
      h1)
  have hR' : ∀ᶠ z in 𝓝 y, -f z = 0 ↔ z ∈ R := hR.mono fun z hz => neg_eq_zero.trans hz
  have hclosure : ∀ A B : Set Y, Disjoint A B → y ∈ closure B → (∀ z ∈ R, z ∉ B) →
      (∀ᶠ z in 𝓝 y, 0 < f z → z ∈ A) → ¬ ∀ᶠ z in 𝓝 y, 0 < -f z → z ∈ A :=
    fun A B hAB hyB hRB h1 h2 => by
      obtain ⟨z, hzB, h3, h4, h5⟩ :=
        ((mem_closure_iff_frequently.1 hyB).and_eventually (h1.and (h2.and hR))).exists
      rcases lt_trichotomy (f z) 0 with h6 | h6 | h6
      · exact hAB.le_bot ⟨h4 (neg_pos.2 h6), hzB⟩
      · exact hRB z (h5.1 h6) hzB
      · exact hAB.le_bot ⟨h3 h6, hzB⟩
  rcases eventually_mem_or_eventually_mem h.isOpen_left h.isOpen_right h.disjoint hf.self_of_nhds h0
    hfy (hcol.mono fun z hz h1 => hz h1.ne') with h1 | h1 <;>
  rcases eventually_mem_or_eventually_mem (f := fun z => -f z) h.isOpen_left h.isOpen_right
    h.disjoint hf.self_of_nhds.neg h0' (neg_eq_zero.2 hfy)
    (hcol.mono fun z hz h1 => hz (neg_pos.1 h1).ne) with h2 | h2
  · exact absurd h2
      (hclosure V W h.disjoint (h.subset_closure hy).2 (fun z => h.notMem_right) h1)
  · exact ⟨_, key _ (hf.mono fun z hz => hz.neg) h0' hR' h2
      (h1.mono fun z hz h3 => hz (by simpa using h3))⟩
  · exact ⟨_, key f hf h0 hR h1 h2⟩
  · exact absurd h2
      (hclosure W V h.disjoint.symm (h.subset_closure hy).1 (fun z => h.notMem_left) h1)

variable [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]

/-- A global function that has the right signs where a weight is positive, and this weight. -/
theorem exists_weight (h : IsTwoSided I R V W) : ∃ p F : Y → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ p ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ (∀ z, 0 ≤ p z) ∧ (∀ z ∈ R, 0 < p z ∧ F z = 0) ∧
    (∀ z, 0 < p z → z ∉ R → z ∈ V ∧ F z < 0 ∨ z ∈ W ∧ 0 < F z) ∧
    ∀ z ∈ R, ∃ c : ℝ → Y, MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 ∧ c 0 = z ∧
      ∃ a > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), a * t ≤ F (c t) := by
  choose f hf using fun y : R => h.exists_isSigned y.2
  choose b _ hb using fun y : R =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (y : Y)).mem_iff.1 (hf y)
  have hsig : ∀ i z, b i z ≠ 0 → IsSigned I R V W (f i) z := fun i z hz =>
    hb i (subset_tsupport _ hz)
  obtain ⟨t, ht⟩ := h.isClosed.isCompact.elim_nhds_subcover' (fun y hy => {z | 0 < b ⟨y, hy⟩ z})
    fun y hy => (b ⟨y, hy⟩).continuous.continuousAt.eventually (lt_mem_nhds (by
      rw [(b ⟨y, hy⟩).eq_one]
      exact one_pos))
  have hcov : ∀ z ∈ R, ∃ i ∈ t, 0 < b i z := fun z hz => by simpa using ht hz
  have hprod : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun z => b i z * f i z := fun i =>
    contMDiff_of_tsupport fun z hz =>
      (b i).contMDiffAt.mul (hb i (tsupport_mul_subset_left hz)).contMDiffAt
  have hleft : ∀ z ∈ V, ∀ i, b i z * f i z ≤ 0 := fun z hz i => by
    rcases eq_or_ne (b i z) 0 with h0 | h0
    · rw [h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (b i).nonneg ((hsig i z h0).neg hz).le
  have hright : ∀ z ∈ W, ∀ i, 0 ≤ b i z * f i z := fun z hz i => by
    rcases eq_or_ne (b i z) 0 with h0 | h0
    · rw [h0, zero_mul]
    · exact mul_nonneg (b i).nonneg ((hsig i z h0).pos hz).le
  refine ⟨fun z => ∑ i ∈ t, b i z, fun z => ∑ i ∈ t, b i z * f i z,
    contMDiff_finsetSum fun i _ => (b i).contMDiff, contMDiff_finsetSum fun i _ => hprod i,
    fun z => Finset.sum_nonneg fun i _ => (b i).nonneg, fun z hz => ⟨?_, ?_⟩, fun z hp hz => ?_,
    fun z hz => ?_⟩
  · obtain ⟨i, hi, h1⟩ := hcov z hz
    exact Finset.sum_pos' (fun i _ => (b i).nonneg) ⟨i, hi, h1⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne (b i z) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [(hsig i z h0).eq_zero hz, mul_zero]
  · obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    have h2 : 0 < b i z := (b i).nonneg.lt_of_ne' h1
    rcases (hsig i z h1).mem.resolve_left hz with h3 | h3
    · refine .inl ⟨h3, Finset.sum_neg' (fun j _ => hleft z h3 j) ⟨i, hi, ?_⟩⟩
      exact mul_neg_of_pos_of_neg h2 ((hsig i z h1).neg h3)
    · refine .inr ⟨h3, Finset.sum_pos' (fun j _ => hright z h3 j) ⟨i, hi, ?_⟩⟩
      exact mul_pos h2 ((hsig i z h1).pos h3)
  · obtain ⟨i, hi, h1⟩ := hcov z hz
    obtain ⟨c, hc, hc0, hrise⟩ := (hsig i z h1.ne').rises hz
    refine ⟨c, hc, hc0, b i z / 2, half_pos h1, ?_⟩
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), b i z / 2 < b i (c s) :=
      ((b i).continuous.continuousAt.comp hc.continuousAt).eventually (lt_mem_nhds (by
        rw [comp_apply, hc0]
        exact half_lt_self h1))
    filter_upwards [hrise, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with s h3 h4 (hs : 0 < s)
    have h5 : 0 < b i (c s) := (half_pos h1).trans h4
    have h6 := hsig i (c s) h5.ne'
    have h7 : c s ∈ W := (h6.mem.resolve_left fun h7 => (hs.trans_le h3).ne' (h6.eq_zero h7))
      |>.resolve_left fun h7 => (hs.trans_le h3).not_gt (h6.neg h7)
    calc b i z / 2 * s ≤ b i (c s) * f i (c s) := mul_le_mul h4.le h3 hs.le h5.le
      _ ≤ _ := Finset.single_le_sum (f := fun i => b i (c s) * f i (c s))
        (fun j _ => hright _ h7 j) hi

end IsTwoSided

/-- The function `θ` to the circle has `R` as regular fibre over one and increases from `V` to `W`
there. -/
structure IsDualMap (R V W : Set Y) (θ : Y → ℂ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ
  norm_eq_one : ∀ y, ‖θ y‖ = 1
  eq_one_iff : ∀ y, θ y = 1 ↔ y ∈ R
  regular : ∀ y, θ y = 1 → Manifold.angularForm I θ y ≠ 0
  im_neg : ∀ y ∈ R, ∀ᶠ z in 𝓝 y, z ∈ V → (θ z).im < 0
  im_pos : ∀ y ∈ R, ∀ᶠ z in 𝓝 y, z ∈ W → 0 < (θ z).im

variable {I}

/-- **The dual functions differ by an angle** that vanishes on the hypersurface. -/
theorem IsDualMap.exists_angle {R V W : Set Y} (h : IsTwoSided I R V W) {θ θ' : Y → ℂ}
    (hθ : IsDualMap I R V W θ) (hθ' : IsDualMap I R V W θ') :
    ∃ f : Y → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y ∈ R, f y = 0) ∧
      ∀ y, θ' y = θ y * Complex.exp (f y * Complex.I) := by
  have harg : ∀ z ∈ Complex.slitPlane, ContDiffAt ℝ ∞ Complex.arg z := fun z hz =>
    (Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ))
      |>.congr_of_eventuallyEq (.of_forall fun w => (Complex.log_im w).symm)
  have hexp : ∀ {θ : Y → ℂ}, IsDualMap I R V W θ → ∀ y,
      Complex.exp ((-θ y).arg * Complex.I) = -θ y := fun {θ} hθ y => by
    simpa [hθ.norm_eq_one] using Complex.norm_mul_exp_arg_mul_I (-θ y)
  refine ⟨fun y => (-θ' y).arg - (-θ y).arg, fun y => ?_, fun y hy => ?_, fun y => ?_⟩
  · by_cases hy : y ∈ R
    · have h1 : ∀ {θ : Y → ℂ}, IsDualMap I R V W θ →
          ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => (θ z).arg) y := fun hθ =>
        (harg _ ((hθ.eq_one_iff y).2 hy ▸ Complex.one_mem_slitPlane)).contMDiffAt.comp y
          (hθ.contMDiff y)
      refine ((h1 hθ').sub (h1 hθ)).congr_of_eventuallyEq ?_
      filter_upwards [h.eventually_mem y hy, hθ.im_neg y hy, hθ'.im_neg y hy, hθ.im_pos y hy,
        hθ'.im_pos y hy] with z h2 h3 h4 h5 h6
      rcases h2 with h2 | h2 | h2
      · rw [(hθ.eq_one_iff z).2 h2, (hθ'.eq_one_iff z).2 h2, sub_self]
        exact (sub_self _).symm
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (h3 h2),
          Complex.arg_neg_eq_arg_add_pi_of_im_neg (h4 h2), add_sub_add_right_eq_sub]
      · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (h5 h2),
          Complex.arg_neg_eq_arg_sub_pi_of_im_pos (h6 h2), sub_sub_sub_cancel_right]
    · have h1 : ∀ {θ : Y → ℂ}, IsDualMap I R V W θ →
          ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => (-θ z).arg) y := fun {θ} hθ => by
        refine (harg _ (Complex.mem_slitPlane_iff.2 ?_)).contMDiffAt.comp y (hθ.contMDiff y).neg
        by_contra! h2
        rw [Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at h2
        have h3 := Complex.abs_re_eq_norm.2 h2.2
        rw [abs_of_nonneg h2.1, hθ.norm_eq_one] at h3
        exact hy ((hθ.eq_one_iff y).1 (Complex.ext h3 h2.2))
      exact (h1 hθ').sub (h1 hθ)
  · simp only [(hθ.eq_one_iff y).2 hy, (hθ'.eq_one_iff y).2 hy, sub_self]
  · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp hθ', hexp hθ, neg_div_neg_eq,
      mul_div_cancel₀]
    exact norm_ne_zero_iff.1 (by rw [hθ.norm_eq_one]; exact one_ne_zero)

/-- The angle is regular where the imaginary part rises along a curve. -/
theorem angularForm_ne_zero {θ : Y → ℂ} {c : ℝ → Y} (hθ : MDifferentiableAt I 𝓘(ℝ, ℂ) θ (c 0))
    (h1 : θ (c 0) = 1) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0) {a : ℝ} (ha : 0 < a)
    (hrise : ∀ᶠ t in 𝓝[>] (0 : ℝ), a * t ≤ (θ (c t)).im) : Manifold.angularForm I θ (c 0) ≠ 0 := by
  intro h0
  set v : E := mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ)
  have h2 : HasFDerivAt (θ ∘ c) (show ℝ →L[ℝ] ℂ from
      (mfderiv I 𝓘(ℝ, ℂ) θ (c 0)).comp (mfderiv 𝓘(ℝ, ℝ) I c 0)) 0 :=
    (hθ.hasMFDerivAt.comp (0 : ℝ) hc.hasMFDerivAt).hasFDerivAt
  have h3 : HasDerivAt (fun t => (θ (c t)).im) (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (c 0) v).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2.hasDerivAt
  have h4 : (2 * Real.pi)⁻¹ * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (c 0) v).im = 0 := by
    have h5 : (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (c 0)) *
        (show ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (c 0) v)).im = 0 := DFunLike.congr_fun h0 fun _ => v
    rwa [h1, map_one, one_mul] at h5
  rw [(mul_eq_zero.1 h4).resolve_left (by positivity)] at h3
  refine ha.not_ge (ge_of_tendsto h3.tendsto_slope_zero_right ?_)
  filter_upwards [hrise, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [zero_add, h1, Complex.one_im, sub_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht0]
  exact ht

variable [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
  [BoundarylessManifold I Y]

/-- **A two-sided hypersurface is a regular fibre** of a function to the circle. -/
theorem exists_isDualMap {R V W : Set Y} (h : IsTwoSided I R V W) : ∃ θ, IsDualMap I R V W θ := by
  obtain ⟨p, F, hp, hF, hp0, hR, hside, hrise⟩ := h.exists_weight
  obtain ⟨k, hk, hkp⟩ := h.isClosed.isCompact.exists_forall_le' hp.continuous.continuousOn
    fun z hz => (hR z hz).1
  set q : Y → ℂ := fun z => ((p z - k / 2 : ℝ) : ℂ) + (F z : ℝ) * Complex.I
  have hre : ∀ z, (q z).re = p z - k / 2 := fun z => by simp [q]
  have him : ∀ z, (q z).im = F z := fun z => by simp [q]
  have hFR : ∀ z, 0 < p z → F z = 0 → z ∈ R := fun z h1 h2 => by
    by_contra h3
    rcases hside z h1 h3 with h4 | h4
    · exact h4.2.ne h2
    · exact h4.2.ne' h2
  have hq0 : ∀ z, q z ≠ 0 := fun z h0 => by
    have h1 : p z - k / 2 = 0 := by rw [← hre, h0, Complex.zero_re]
    have h2 : F z = 0 := by rw [← him, h0, Complex.zero_im]
    linarith [hkp z (hFR z (by linarith) h2)]
  have hn : ∀ z, 0 < ‖q z‖⁻¹ := fun z => inv_pos.2 (norm_pos_iff.2 (hq0 z))
  have hqs : ContMDiff I 𝓘(ℝ, ℂ) ∞ q := by
    have h1 : ContDiff ℝ ∞ fun w : ℝ × ℝ => ((w.1 - k / 2 : ℝ) : ℂ) + (w.2 : ℝ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    exact h1.contMDiff.comp (hp.prodMk_space hF)
  set θ : Y → ℂ := fun z => ‖q z‖⁻¹ • q z
  have hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ := fun z => by
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) (q z) :=
      ((contDiffAt_norm ℝ (hq0 z)).inv (norm_ne_zero_iff.2 (hq0 z))).smul contDiffAt_id
    exact h1.contMDiffAt.comp z (hqs z)
  have hθre : ∀ z, (θ z).re = ‖q z‖⁻¹ * (p z - k / 2) := fun z => by simp [θ, hre]
  have hθim : ∀ z, (θ z).im = ‖q z‖⁻¹ * F z := fun z => by simp [θ, him]
  have hone : ∀ z, θ z = 1 ↔ z ∈ R := fun z => by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 := hθre z
      have h3 := hθim z
      rw [h1, Complex.one_re] at h2
      rw [h1, Complex.one_im] at h3
      refine hFR z ?_ ((mul_eq_zero.1 h3.symm).resolve_left (hn z).ne')
      have := pos_of_mul_pos_right (h2 ▸ one_pos) (hn z).le
      linarith
    · have h2 : q z = ((p z - k / 2 : ℝ) : ℂ) := by simp [q, (hR z h1).2]
      have h3 : 0 < p z - k / 2 := by linarith [hkp z h1]
      show ‖q z‖⁻¹ • q z = 1
      rw [h2, Complex.norm_real, Real.norm_of_nonneg h3.le, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h3.ne', Complex.ofReal_one]
  refine ⟨θ, hθ, fun z => ?_, hone, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hq0 z))]
  · obtain ⟨c, hc, rfl, a, ha, hac⟩ := hrise y ((hone y).1 hy)
    refine angularForm_ne_zero (hθ.mdifferentiableAt (by simp)) hy hc
      (mul_pos (half_pos (hn (c 0))) ha) ?_
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖q (c 0)‖⁻¹ / 2 < ‖q (c t)‖⁻¹ := by
      have h2 : ContinuousAt (fun t => ‖q (c t)‖⁻¹) 0 :=
        ((hqs.continuous.continuousAt.comp hc.continuousAt).norm).inv₀ (norm_ne_zero_iff.2 (hq0 _))
      exact h2.eventually (lt_mem_nhds (half_lt_self (hn _)))
    filter_upwards [hac, nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t h2 h3 (ht : 0 < t)
    rw [hθim, mul_assoc]
    exact mul_le_mul h3.le h2 (by positivity) (hn _).le
  · filter_upwards [hp.continuous.continuousAt.eventually (lt_mem_nhds (hR y hy).1)] with z h1 hz
    rw [hθim]
    rcases hside z h1 fun h2 => h.notMem_left h2 hz with h3 | h3
    · exact mul_neg_of_pos_of_neg (hn z) h3.2
    · exact absurd ⟨hz, h3.1⟩ (h.disjoint.le_bot ·)
  · filter_upwards [hp.continuous.continuousAt.eventually (lt_mem_nhds (hR y hy).1)] with z h1 hz
    rw [hθim]
    rcases hside z h1 fun h2 => h.notMem_right h2 hz with h3 | h3
    · exact absurd ⟨h3.1, hz⟩ (h.disjoint.le_bot ·)
    · exact mul_pos (hn z) h3.2

end Links5.SuturedClosure

end
