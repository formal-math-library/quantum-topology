/-
The lift of two edges joined at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.EdgeModel
import Canon.Lemmas.Skein.RogerYang.Poisson.Turn
import Canon.Lemmas.Skein.RogerYang.Poisson.Join

/-!
# Lifts of joined edges

At a puncture the edges of an edge model are equally spaced radii.  The `i`-th of them, turned to
the radius opposite to the `0`-th one and joined with that one on the side `e`, is an arc of the
surface.  Its lift runs from the far end of the `i`-th edge of a fan at the cusp to the far end
of the `0`-th edge, or of the edge one period on, as the puncture is passed on one side or the
other.

## Main statements

* `Skein.RogerYang.Poisson.exists_lift_joinCurve`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FareySet FareySet.IdealTriangulation Surface Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

/-- A continuous choice of the angle along the turned germ and the window of a join: it starts at
`ang`, turns to `π`, and passes the centre on the side `e`. -/
theorem exists_joinAngle (ang : ℝ) {δ c e : ℝ} (hc : 0 < c) (hcδ : 6 * c ≤ δ)
    (he : e = 1 ∨ e = -1) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (-δ) = ang ∧ θ δ = Real.pi - e * Real.pi ∧
      (∀ u ≤ -c, θ u = ang + turnAngle δ (Real.pi - ang) (-u)) ∧
      ∀ u, -c ≤ u →
        (‖joinZ 4 c e u‖ : ℂ) * Complex.exp ((θ u : ℂ) * Complex.I) = joinZ 4 c e u := by
  have hδ : 0 < δ := by linarith
  have hce : |e| = 1 := by rcases he with rfl | rfl <;> simp
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  set z : ℝ → ℂ := fun u => ⟨c * hill (u / c), -(e * u)⟩ with hzdef
  have hh : ∀ u, 0 ≤ c * hill (u / c) := fun u =>
    mul_nonneg hc.le (Real.smoothTransition.nonneg _)
  have hz : Continuous z :=
    Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.mul
      (contDiff_hill.continuous.comp (continuous_id.div_const c))).prodMk
        (continuous_const.mul continuous_id).neg)
  -- the point of the join is the turned point `z`
  have hjoin : ∀ u, joinZ 4 c e u = 4 * ((e : ℂ) * Complex.I * z u) := fun u => by
    rw [joinZ]
    congr 1
    apply Complex.ext <;> simp [hzdef, ← mul_assoc, hee]
  have hslit : ∀ u, z u ∈ Complex.slitPlane := fun u => by
    rw [Complex.mem_slitPlane_iff]
    by_contra hno
    obtain ⟨h1, h2⟩ := not_or.1 hno
    have h3 : (z u).re = 0 := le_antisymm (not_lt.1 h1) (hh u)
    exact joinZ_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hce hc u
      (by rw [hjoin u, show z u = 0 from Complex.ext h3 (not_not.1 h2)]; simp)
  -- the two sides of the axis
  have hside : ∀ u, c ≤ |u| → z u = ⟨0, -(e * u)⟩ := fun u hu => by
    simp only [hzdef, hill_div_eq_zero hc hu, mul_zero]
  have hneg : (z (-c)).arg = e * (Real.pi / 2) := by
    rw [hside _ (by simp [abs_of_pos hc])]
    rcases he with rfl | rfl
    · simp only [one_mul, neg_neg]
      exact Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, hc⟩
    · simp only [neg_one_mul, neg_neg]
      exact Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, neg_lt_zero.2 hc⟩
  have hpos : (z δ).arg = -(e * (Real.pi / 2)) := by
    rw [hside _ (by rw [abs_of_pos hδ]; linarith)]
    rcases he with rfl | rfl
    · simp only [one_mul]
      exact Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, neg_lt_zero.2 hδ⟩
    · simp only [neg_one_mul, neg_neg]
      exact Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, hδ⟩
  set θ : ℝ → ℝ := fun u => if u ≤ -c then ang + turnAngle δ (Real.pi - ang) (-u)
    else Real.pi - e * (Real.pi / 2) + (z u).arg with hθdef
  have hturn : turnAngle δ (Real.pi - ang) c = Real.pi - ang :=
    turnAngle_of_le_half hδ (by linarith)
  have hright : ∀ u, -c ≤ u → θ u = Real.pi - e * (Real.pi / 2) + (z u).arg := fun u hu => by
    rcases hu.eq_or_lt with rfl | h
    · simp only [hθdef, if_pos le_rfl, neg_neg, hturn, hneg]
      ring
    · simp only [hθdef, if_neg (not_le.2 h)]
  refine ⟨θ, ?_, ?_, ?_, fun u hu => if_pos hu, fun u hu => ?_⟩
  · refine Continuous.if_le (continuous_const.add
      ((contDiff_turnAngle δ (Real.pi - ang)).continuous.comp continuous_neg))
      (continuous_const.add (continuous_iff_continuousAt.2 fun u =>
        (Complex.continuousAt_arg (hslit u)).comp hz.continuousAt)) continuous_id continuous_const
      fun u hu => ?_
    obtain rfl : u = -c := hu
    rw [neg_neg, hturn, hneg]
    ring
  · simp only [hθdef, if_pos (show -δ ≤ -c by linarith), neg_neg, turnAngle_of_ge hδ le_rfl,
      add_zero]
  · rw [hright δ (by linarith), hpos]
    ring
  · rw [hright u hu, hjoin u, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, hce, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hrot : Complex.exp (((Real.pi - e * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) =
        (e : ℂ) * Complex.I := by
      rcases he with rfl | rfl
      · rw [show Real.pi - 1 * (Real.pi / 2) = Real.pi / 2 by ring, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.ofReal_one, one_mul]
      · rw [show Real.pi - -1 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Complex.ofReal_add,
          add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.ofReal_neg,
          Complex.ofReal_one]
    rw [hrot]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z u)]
    simp only [one_mul, Complex.norm_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]
variable {U : TopologicalSpace.Opens Sbar} {E X G C : Type*} {n : ℕ} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X] [T2Space Sbar]
  {pr : X → U} {cusp : C → Filter X} {T : FareySet.IdealTriangulation G pr cusp E}
  {T₁ : Surface.IdealTriangulation U (Fin n) E} {π : C × C × C → Fin n × Fin 3}
  {o : Manifold.Orientation (𝓡 2) Sbar} {χ : Fin n × Fin 3 → OpenPartialHomeomorph Sbar ℂ}
  {ξ : Fin n × Fin 3 → ℝ × ℝ → Surface.idealTriangle}

/-- **The lift of two joined edges.**  The `i`-th edge at a puncture, its germ turned to face the
`0`-th edge, joined with that edge on the side `e`, lifts to an arc from the `i`-th far end of
the fan to the `0`-th one for `e = 1`, and to the one a period on for `e = -1`. -/
theorem exists_lift_joinCurve (h : IsEdgeModel o T₁ χ ξ) (hL : HasFaceLifts pr cusp T.label T₁ π)
    (hπ : IsCornerMap G T.label T₁.side π) (hinn : ∀ i, T.IsInnerEdge i) {v x y : C}
    (hc : IsCorner T.label v x y)
    (hper : 0 < Function.minimalPeriod (Teichmuller.cornerSucc T₁) (π (v, x, y))) :
    ∃ w : ℕ → C, w 0 = x ∧ (∀ i, IsCorner T.label v (w i) (w (i + 1))) ∧
      (∀ i, π (v, w i, w (i + 1)) = (Teichmuller.cornerSucc T₁)^[i] (π (v, x, y))) ∧
      ∀ i ≤ Function.minimalPeriod (Teichmuller.cornerSucc T₁) (π (v, x, y)),
      ∀ δ c e : ℝ, 0 < δ → δ ≤ 1 / 8 → 0 < c → 6 * c ≤ δ → (e = 1 ∨ e = -1) →
        let q := π (v, x, y)
        let ang : ℝ := 2 * Real.pi * i / Function.minimalPeriod (Teichmuller.cornerSucc T₁) q
        let k : Fin 2 → ℝ → Sbar :=
          ![turnGerm (χ q) (4 * Complex.exp ((ang : ℂ) * Complex.I)) δ (Real.pi - ang)
              (edgeCurve T₁ χ ((Teichmuller.cornerSucc T₁)^[i] q)),
            edgeCurve T₁ χ q]
        ∃ l : Ioo (0 : ℝ) 1 → X, Continuous l ∧
          (∀ t, (pr (l t) : Sbar) = joinCurve (χ q) 4 c e k t) ∧
          Tendsto l (comap Subtype.val (𝓝 0)) (cusp (w i)) ∧
          Tendsto l (comap Subtype.val (𝓝 1)) (cusp (w
            (if e = 1 then 0 else Function.minimalPeriod (Teichmuller.cornerSucc T₁) q))) := by
  obtain ⟨w, Λ, ℓ, hw0, hw, hwπ, hℓ, hΛc, hΛp, -, hline⟩ :=
    h.discs.exists_fan_lift hL hπ hinn hc hper
  refine ⟨w, hw0, hw, hwπ, fun i _ δ c e hδ hδ' hc0 hcδ he => ?_⟩
  dsimp only
  set q := π (v, x, y)
  set m := Function.minimalPeriod (Teichmuller.cornerSucc T₁) q
  set ang : ℝ := 2 * Real.pi * i / m with hang
  clear_value ang
  set j := if e = 1 then 0 else m with hjdef
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 hper
  have hej : Real.pi - e * Real.pi = 2 * Real.pi * j / m := by
    rcases he with rfl | rfl
    · simp [hjdef]
    · rw [hjdef, if_neg (by norm_num), mul_div_assoc, div_self hm.ne']
      ring
  have hqj : (Teichmuller.cornerSucc T₁)^[j] q = q := by
    rw [hjdef]
    split_ifs
    · rfl
    · exact Function.iterate_minimalPeriod
  obtain ⟨θ, hθc, hθ0, hθ1, hθleft, hθright⟩ := exists_joinAngle ang hc0 hcδ he
  have hee : |e| = 1 := by rcases he with rfl | rfl <;> simp
  -- the three pieces
  set u : Ioo (0 : ℝ) 1 → ℝ := fun t => 2 * (t : ℝ) - 1 with hudef
  have huc : Continuous u := by fun_prop
  have hu : ∀ t, u t ∈ Ioo (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hmem : ∀ s : ℝ, -1 < s → s < 1 → max s δ ∈ Ioo (0 : ℝ) 1 := fun s _ h2 =>
    ⟨hδ.trans_le (le_max_right _ _), max_lt h2 (by linarith)⟩
  set A : Ioo (0 : ℝ) 1 → X := fun t =>
    ℓ i ⟨max (-u t) δ, hmem _ (by linarith [(hu t).2]) (by linarith [(hu t).1])⟩ with hAdef
  set B : Ioo (0 : ℝ) 1 → X := fun t =>
    Λ (logPoint ‖joinZ 4 c e (max (-δ) (min δ (u t)))‖ (θ (max (-δ) (min δ (u t))))) with hBdef
  set Z : Ioo (0 : ℝ) 1 → X := fun t =>
    ℓ j ⟨max (u t) δ, hmem _ (hu t).1 (hu t).2⟩ with hZdef
  have hnorm : ∀ s : ℝ, |s| ≤ δ → ‖joinZ 4 c e s‖ ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨norm_pos_iff.2 (joinZ_ne_zero (by norm_num) hee hc0 s),
      (norm_joinZ_le hee hc0.le s).trans_lt (by rw [Complex.norm_ofNat]; linarith)⟩
  have hlog : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a, (logPoint r a).re < 0 := fun r hr a => by
    rw [logPoint_re]
    exact Real.log_neg hr.1 hr.2
  have hclamp : ∀ t, |max (-δ) (min δ (u t))| ≤ δ := fun t => abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hAc : Continuous A := (hℓ i).1.comp (by fun_prop)
  have hZc : Continuous Z := (hℓ j).1.comp (by fun_prop)
  have hBc : Continuous B := by
    have hs : Continuous fun t => max (-δ) (min δ (u t)) := by fun_prop
    refine hΛc.comp_continuous (.add (Complex.continuous_ofReal.comp (Continuous.log
      ((contDiff_joinZ 4 c e).continuous.comp hs).norm fun t => (hnorm _ (hclamp t)).1.ne'))
      ((Complex.continuous_ofReal.comp (hθc.comp hs)).mul continuous_const)) fun t =>
      hlog _ (hnorm _ (hclamp t)) _
  set l : Ioo (0 : ℝ) 1 → X :=
    fun t => if u t ≤ -δ then A t else if u t ≤ δ then B t else Z t with hldef
  have hcδ' : c ≤ δ := by linarith
  have hnormδ : ∀ s : ℝ, |s| = δ → ‖joinZ 4 c e s‖ = 4 * δ := fun s hs => by
    rw [joinZ_of_le_abs hc0 (hs.symm ▸ hcδ'), norm_mul, Complex.norm_real, Real.norm_eq_abs, hs,
      Complex.norm_ofNat, mul_comm]
  have hδ4 : 4 * δ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨l, ?_, fun t => ?_, ?_, ?_⟩
  · refine hAc.if_le (hBc.if_le hZc huc continuous_const fun t ht => ?_) huc continuous_const
      fun t ht => ?_
    · simp only [hBdef, hZdef, ht, min_self, max_eq_right (show -δ ≤ δ by linarith), max_self,
        hnormδ δ (abs_of_pos hδ), hθ1, hej]
      rw [hline j (4 * δ) hδ4]
      exact congrArg (ℓ j) (Subtype.ext (by simp))
    · rw [if_pos (by linarith)]
      simp only [hAdef, hBdef, ht, neg_neg, max_self, min_eq_right (show -δ ≤ δ by linarith),
        hnormδ (-δ) (by rw [abs_neg, abs_of_pos hδ]), hθ0]
      rw [hang, hline i (4 * δ) hδ4]
      exact congrArg (ℓ i) (Subtype.ext (by simp))
  · -- the projection
    unfold joinCurve
    rw [show 2 * (t : ℝ) - 1 = u t from rfl]
    simp only [hldef, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_or_gt (u t) (-δ) with h1 | h1
    · -- the edge before the turn
      rw [if_pos h1, if_pos (by linarith)]
      simp only [hAdef, max_eq_left (show δ ≤ -u t by linarith)]
      rw [turnGerm_of_ge (by linarith), (hℓ i).2.1, edgeCurve_of_mem]
    rcases lt_or_ge δ (u t) with h2 | h2
    · -- the edge after the window
      rw [if_neg h1.not_ge, if_neg h2.not_ge, if_neg (by linarith), if_neg (by linarith)]
      simp only [hZdef, max_eq_left h2.le]
      rw [(hℓ j).2.1, hqj, edgeCurve_of_mem]
    rw [if_neg h1.not_ge, if_pos h2]
    simp only [hBdef, min_eq_right h2, max_eq_right h1.le]
    have hs : |u t| ≤ δ := abs_le.2 ⟨h1.le, h2⟩
    rw [hΛp _ (hlog _ (hnorm _ hs) _), exp_logPoint (hnorm _ hs).1]
    rcases le_or_gt (u t) (-(2 * c)) with h3 | h3
    · -- the turned germ
      rw [if_pos h3, turnGerm, if_pos (by linarith), hθleft _ (by linarith),
        joinZ_of_le_abs hc0 (le_abs.2 (Or.inr (by linarith))), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith : u t < 0), Complex.norm_ofNat]
      push_cast
      rw [add_mul, Complex.exp_add]
      congr 1
      ring
    rw [if_neg h3.not_ge]
    rcases lt_or_ge (u t) (2 * c) with h4 | h4
    · -- the window
      rw [if_pos h4]
      congr 1
      rcases le_or_gt (u t) (-c) with h5 | h5
      · rw [hθleft _ h5, turnAngle_of_le_half hδ (by linarith),
          joinZ_of_le_abs hc0 (le_abs.2 (Or.inr (by linarith))), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith : u t < 0), Complex.norm_ofNat,
          add_sub_cancel, Complex.exp_pi_mul_I]
        push_cast
        ring
      · exact hθright _ h5.le
    · -- the radius after the window
      rw [if_neg h4.not_gt, hθright _ (by linarith),
        h.edgeCurve_start _ ⟨by linarith, by linarith⟩,
        joinZ_of_le_abs hc0 (le_abs.2 (Or.inl (by linarith)))]
      push_cast
      ring_nf
  · -- the start
    have ev : A =ᶠ[comap Subtype.val (𝓝 0)] l := by
      filter_upwards [preimage_mem_comap (Iio_mem_nhds (show (0 : ℝ) < (1 - δ) / 2 by linarith))]
        with t (ht : (t : ℝ) < _)
      rw [hldef]
      exact (if_pos (show 2 * (t : ℝ) - 1 ≤ -δ by linarith)).symm
    refine ((hℓ i).2.2.2.comp (tendsto_comap_iff.2 ?_)).congr' ev
    have e1 : Tendsto (fun s : ℝ => max (-(2 * s - 1)) δ) (𝓝 0) (𝓝 1) := by
      have := ((by fun_prop : Continuous fun s : ℝ => max (-(2 * s - 1)) δ)).tendsto 0
      rwa [show max (-(2 * 0 - 1)) δ = (1 : ℝ) by
        rw [max_eq_left (by linarith)]; norm_num] at this
    exact e1.comp tendsto_comap
  · -- the end
    have ev : Z =ᶠ[comap Subtype.val (𝓝 1)] l := by
      filter_upwards [preimage_mem_comap (Ioi_mem_nhds (show (1 + δ) / 2 < (1 : ℝ) by linarith))]
        with t (ht : _ < (t : ℝ))
      rw [hldef]
      simp only [hudef]
      rw [if_neg (by linarith), if_neg (by linarith)]
    refine ((hℓ j).2.2.2.comp (tendsto_comap_iff.2 ?_)).congr' ev
    have e1 : Tendsto (fun s : ℝ => max (2 * s - 1) δ) (𝓝 1) (𝓝 1) := by
      have := ((by fun_prop : Continuous fun s : ℝ => max (2 * s - 1) δ)).tendsto 1
      rwa [show max (2 * 1 - 1) δ = (1 : ℝ) by
        rw [max_eq_left (by linarith)]; norm_num] at this
    exact e1.comp tendsto_comap

end Skein.RogerYang.Poisson
