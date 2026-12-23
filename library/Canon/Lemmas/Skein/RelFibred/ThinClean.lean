/-
Clean zones of the thin germs of a family of collared relative links.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.RelFibred.Collared
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.RelFibred.Thin
import Canon.Lemmas.Skein.Relative.WingEnd

/-!
# Clean zones of thin germs

Let `p : W → F` be a smooth map with a smooth section `s` from a three-manifold to a surface with
boundary, and let the framed points be in standard position in half-plane charts `χ i` of the
surface (`Skein.RelFibred.IsStandardEnds`).  A parametrised relative link whose rectangles are
collared is fed to the theorems on closed band germs through its thin germ
(`Skein.RelFibred.thinGerm`), in which every rectangle is replaced by a closed loop inside it.
This file shows that, for a smooth family of such links, everything over a neighbourhood of the
zones of the charts is the collars, at all times, once the sizes are small: the centre lines
and the thin rectangles pass over the zones only in the collars, where they lie in the section
and do not depend on the time.  So the links are clean, and the thin germs, and all their
hybrids in which the time depends on the parameter of the centre line, are regular over an open
set containing the zones.

## Main results

* `Skein.RelFibred.exists_chart_forall_endGerm_eq`: in a family of collared links every end of
  every rectangle is the collar band of the same chart at all times.
* `Skein.RelFibred.exists_forall_middle_ne`: the shadows of the closed centre lines and of thin
  strips around the middle parts of the centre lines of the rectangles miss the collars of a
  small depth, at all times.
* `Skein.RelFibred.isRegularGermOver_of_flat`: a system of germs which over a subset of the
  surface lies in the section, with immersed and embedded shadows, is regular over it.
* `Skein.RelFibred.exists_thin_clean`: clean zones of the thin germs of a family of collared
  links.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-! ### Points of the half-plane -/

/-- The point `halfPoint x y` is the point `pt x y`. -/
theorem halfPoint_eq_pt (x y : ℝ) : halfPoint x y = HalfPlaneBand.pt x y :=
  Subtype.ext (HalfPlaneBand.pt_val x y).symm

/-- The first coordinate of `halfPoint x y`. -/
theorem halfPoint_val_zero (x y : ℝ) : (halfPoint x y).1 0 = max x 0 := rfl

/-- The second coordinate of `halfPoint x y`. -/
theorem halfPoint_val_one (x y : ℝ) : (halfPoint x y).1 1 = y := rfl

/-- A point of the closed half-plane is the point `halfPoint` of its coordinates. -/
theorem halfPoint_eta (z : EuclideanHalfSpace 2) : halfPoint (z.1 0) (z.1 1) = z := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact max_eq_left z.2
  · rfl

/-- Two points `halfPoint` with nonnegative first coordinates are equal only if their
coordinates are equal. -/
theorem halfPoint_injOn {x y x' y' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (h : halfPoint x y = halfPoint x' y') : x = x' ∧ y = y' := by
  have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
  have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
  simp only [halfPoint_val_zero, halfPoint_val_one, max_eq_left hx, max_eq_left hx'] at h0 h1
  exact ⟨h0, h1⟩

/-- The points `halfPoint x y` with `x ≤ 1` and `|y| ≤ 3/2` have norm less than `2`. -/
theorem norm_halfPoint_lt {x y : ℝ} (hx : x ≤ 1) (hy : |y| ≤ 3 / 2) :
    ‖(halfPoint x y).1‖ < 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by norm_num)]
  simp only [halfPoint_val_zero, halfPoint_val_one, Real.norm_eq_abs, sq_abs]
  have h1 : (max x 0) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ max x 0 := le_max_right _ _
    have h2 : max x 0 ≤ 1 := max_le hx zero_le_one
    nlinarith
  have h2 : y ^ 2 ≤ (3 / 2) ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  nlinarith

/-- The point `halfPoint x y` depends continuously on its coordinates. -/
theorem continuous_halfPoint : Continuous fun q : ℝ × ℝ => halfPoint q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (continuous_fst.max continuous_const)
  · exact continuous_snd

/-! ### Charts of standard ends -/

variable {s : F → W} {p : W → F} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W] in
/-- The points with coordinates `(max x 0, y)`, `x ≤ 1`, `|y| ≤ 3/2`, lie in the image of every
chart of standard ends: `Skein.RelFibred.IsStandardEnds.halfPoint_mem_target` for a wider range
of the second coordinate. -/
theorem IsStandardEnds.halfPoint_mem_target_of_le (hst : IsStandardEnds s ξ χ) (i : Fin k) {x y : ℝ}
    (hx : x ≤ 1) (hy : |y| ≤ 3 / 2) : halfPoint x y ∈ (χ i).target :=
  hst.ball_subset i (norm_halfPoint_lt hx hy)

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W] in
/-- The inverse of a chart of standard ends is continuous on the rectangle of the points with
coordinates `(x, y)`, `0 ≤ x ≤ 1`, `|y| ≤ 3/2`. -/
theorem IsStandardEnds.continuousOn_symm_halfPoint (hst : IsStandardEnds s ξ χ) (i : Fin k) :
    ContinuousOn (fun q : ℝ × ℝ => (χ i).symm (halfPoint q.1 q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) :=
  (χ i).continuousOn_symm.comp continuous_halfPoint.continuousOn
    fun _ hq => hst.halfPoint_mem_target_of_le i hq.1.2 (abs_le.2 hq.2)

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W] in
/-- Two points of the surface given by coordinates in charts of standard ends are equal only if
the charts and the coordinates are the same. -/
theorem IsStandardEnds.eq_of_symm_halfPoint_eq (hst : IsStandardEnds s ξ χ) {i i' : Fin k}
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ 3 / 2) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy' : |y'| ≤ 3 / 2) (h : (χ i).symm (halfPoint x y) = (χ i').symm (halfPoint x' y')) :
    i = i' ∧ x = x' ∧ y = y' := by
  have h1 : (χ i).symm (halfPoint x y) ∈ (χ i).source :=
    (χ i).map_target (hst.halfPoint_mem_target_of_le i hx.2 hy)
  have h2 : (χ i').symm (halfPoint x' y') ∈ (χ i').source :=
    (χ i').map_target (hst.halfPoint_mem_target_of_le i' hx'.2 hy')
  have hii : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (hst.disjoint hne) h1 (h ▸ h2)
  subst hii
  exact ⟨rfl, halfPoint_injOn hx.1 hx'.1 ((χ i).symm.injOn
    (hst.halfPoint_mem_target_of_le i hx.2 hy) (hst.halfPoint_mem_target_of_le i hx'.2 hy') h)⟩

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W] in
/-- The points with first coordinate `0` in a chart of standard ends are boundary points of the
surface. -/
theorem IsStandardEnds.not_isInteriorPoint_symm_halfPoint (hst : IsStandardEnds s ξ χ)
    (i : Fin k) {y : ℝ} (hy : |y| ≤ 3 / 2) :
    ¬ (𝓡∂ 2).IsInteriorPoint ((χ i).symm (halfPoint 0 y)) := by
  have ht : halfPoint 0 y ∈ (χ i).target :=
    hst.halfPoint_mem_target_of_le i zero_le_one hy
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (χ i) ((χ i).symm (halfPoint 0 y)) :=
    ⟨{ toPartialEquiv := (χ i).toPartialEquiv
       open_source := (χ i).open_source
       open_target := (χ i).open_target
       contMDiffOn_toFun := (hst.isSmoothChart i).1
       contMDiffOn_invFun := (hst.isSmoothChart i).2 }, (χ i).map_target ht, fun _ _ => rfl⟩
  rw [hloc.isInteriorPoint_iff (by simp), (χ i).right_inv ht,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not, halfPoint_eq_pt]
  exact HalfPlaneBand.pt_mem_boundary_iff.2 le_rfl

/-! ### The collars of a family -/

/-- **The collars of a family do not move.**  In a family of parametrised relative links all of
whose rectangles are collared of size `δ₀` at standard ends, every end of every rectangle lies
in the same chart at all times, different ends in different charts: read from the end, the
rectangle is the collar band of the chart to the depth `δ₀`, at all times. -/
theorem exists_chart_forall_endGerm_eq [T2Space W] (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a) {δ₀ : ℝ}
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) :
    ∃ c : Fin m → Bool → Fin k, (∀ j e j' e', c j e = c j' e' → j = j' ∧ e = e') ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j e, ∀ q ∈ Icc (0 : ℝ) δ₀ ×ˢ Icc (-1 : ℝ) 1,
        endGerm (a u j) e q = collarBand s (χ (c j e)) q := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ₀ : 0 < δ₀ := (hcol 0 h0m).1
  have hcorner : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) δ₀ ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, hδ₀.le⟩, by norm_num, zero_le_one⟩
  have hrect : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨h0m, by norm_num, zero_le_one⟩
  -- at every time every end lies in a chart
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j e, ∃ i, ∀ q ∈ Icc (0 : ℝ) δ₀ ×ˢ Icc (-1 : ℝ) 1,
      endGerm (a u j) e q = collarBand s (χ i) q := by
    intro u hu j e
    obtain ⟨i, i', h⟩ := (hcol u hu).2.2 j
    cases e
    · refine ⟨i, fun q hq => ?_⟩
      have h1 := (h q.1 hq.1 (-q.2) ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩).1
      rw [neg_neg] at h1
      exact h1
    · exact ⟨i', fun q hq => (h q.1 hq.1 q.2 hq.2).2⟩
  choose c hc using hex 0 h0m
  -- the corners of the rectangles do not move
  have hfin : (range fun i => collarBand s (χ i) ((0 : ℝ), (0 : ℝ))).Finite := finite_range _
  have hinj : ∀ i i', collarBand s (χ i) ((0 : ℝ), (0 : ℝ)) = collarBand s (χ i') (0, 0) →
      i = i' := by
    intro i i' h
    have h1 := congrArg p h
    simp only [collarBand, hps.proj_section] at h1
    exact (hst.eq_of_symm_halfPoint_eq h0m (by norm_num) h0m (by norm_num) h1).1
  have hconst : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j e,
      endGerm (a u j) e (0, 0) = endGerm (a 0 j) e (0, 0) := by
    intro u hu j e
    have hcont : ContinuousOn (fun v : ℝ => endGerm (a v j) e (0, 0)) (Icc 0 1) := by
      have hfun : (fun v : ℝ => endGerm (a v j) e (0, 0)) = fun v => a v j (endFlip e (0, 0)) := by
        funext v
        rw [endGerm_eq_comp_endFlip]
        rfl
      rw [hfun]
      exact (hba.2.1 j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun v _ => ⟨mem_univ _, endFlip_mem hrect⟩
    exact isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete hcont (fun v hv => by
      obtain ⟨i, hi⟩ := hex v hv j e
      exact ⟨i, (hi _ hcorner).symm⟩) hu h0m
  refine ⟨c, fun j e j' e' h => ?_, fun u hu j e q hq => ?_⟩
  · have h1 : endGerm (a 0 j) e (0, 0) = endGerm (a 0 j') e' (0, 0) := by
      rw [hc j e _ hcorner, hc j' e' _ hcorner, h]
    rw [endGerm_eq_comp_endFlip, endGerm_eq_comp_endFlip] at h1
    obtain ⟨hj, hp⟩ := (hba.2.2 0 h0m).2.2.2.2.1 j j' _ (endFlip_mem (e := e) hrect) _
      (endFlip_mem (e := e') hrect) h1
    refine ⟨hj, ?_⟩
    cases e <;> cases e' <;> simp [endFlip] at hp ⊢
  · obtain ⟨i, hi⟩ := hex u hu j e
    have hie : i = c j e :=
      hinj _ _ (by rw [← hi _ hcorner, ← hc j e _ hcorner, hconst u hu j e])
    rw [← hie]
    exact hi q hq

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W] in
/-- A point given by coordinates in a chart of standard ends lies in the union of the images
of a set `S` of points of the half-plane under the inverses of the charts exactly when the
point of the half-plane with these coordinates lies in `S`. -/
theorem IsStandardEnds.symm_halfPoint_mem_iUnion_iff (hst : IsStandardEnds s ξ χ)
    {S : Set (EuclideanHalfSpace 2)} (hS : ∀ z ∈ S, z.1 0 ≤ 1 ∧ |z.1 1| ≤ 3 / 2) {i : Fin k}
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ 3 / 2) :
    (χ i).symm (halfPoint x y) ∈ ⋃ i', (χ i').symm '' S ↔ halfPoint x y ∈ S := by
  constructor
  · intro h
    obtain ⟨i', z, hz, he⟩ := mem_iUnion.1 h
    have hz' := hS z hz
    rw [← halfPoint_eta z] at he
    obtain ⟨-, h1, h2⟩ := hst.eq_of_symm_halfPoint_eq ⟨z.2, hz'.1⟩ hz'.2 hx hy he
    rw [← h1, ← h2, halfPoint_eta]
    exact hz
  · exact fun h => mem_iUnion.2 ⟨i, _, h, rfl⟩

/-- The stadium read from an end of the rectangle lies in the same box as the stadium. -/
theorem endFlip_stadium_mem {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w)
    (hw' : w ≤ δ / 4) (e : Bool) (r : ℝ × ℝ) :
    endFlip e (Real.stadium δ w r) ∈ Icc (δ / 4) (1 - δ / 4) ×ˢ Icc (-(2 * w)) (2 * w) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Real.stadium_mem hδ hδ' hw hw' r
  cases e
  · exact ⟨⟨h1, h2⟩, by change -(2 * w) ≤ -(Real.stadium δ w r).2; linarith,
      by change -(Real.stadium δ w r).2 ≤ 2 * w; linarith⟩
  · exact ⟨⟨by change δ / 4 ≤ 1 - (Real.stadium δ w r).1; linarith,
      by change 1 - (Real.stadium δ w r).1 ≤ 1 - δ / 4; linarith⟩, h3, h4⟩

omit [IsManifold I ∞ W] in
/-- **The shadow of a collared rectangle over the collars.**  Let the rectangle `a` be the
collar bands of the charts `c e` at its two ends, to the depth `δ₀`, and let the shadow of its
middle part `δ₀ ≤ σ ≤ 1 - δ₀`, of width `2 * w₁`, miss the parts of depth at most `δ₂` of all
charts.  Then a point of the rectangle of width at most `2 * w₁` lies over the union of the
images of a set `S` of points of depth at most `δ₂` exactly when it is a point of a collar
whose coordinates, read from the end, are those of a point of `S`. -/
theorem proj_mem_iUnion_iff (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {a : ℝ × ℝ → W} {c : Bool → Fin k} {δ₀ δ₂ w₁ : ℝ} (hδ₂ : δ₂ ≤ 1)
    (hc : ∀ e, ∀ q ∈ Icc (0 : ℝ) δ₀ ×ˢ Icc (-1 : ℝ) 1, endGerm a e q = collarBand s (χ (c e)) q)
    (hmid : ∀ σ ∈ Icc δ₀ (1 - δ₀), ∀ t ∈ Icc (-(2 * w₁)) (2 * w₁), ∀ i, ∀ x ∈ Icc 0 δ₂,
      ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p (a (σ, t)) ≠ (χ i).symm (halfPoint x y))
    {S : Set (EuclideanHalfSpace 2)} (hS : ∀ z ∈ S, z.1 0 ≤ δ₂ ∧ |z.1 1| ≤ 3 / 2) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hqw : |q.2| ≤ 2 * w₁) :
    p (a q) ∈ ⋃ i, (χ i).symm '' S ↔
      ∃ e, (endFlip e q).1 < δ₀ ∧ halfPoint (endFlip e q).1 (endFlip e q).2 ∈ S := by
  have hS' : ∀ z ∈ S, z.1 0 ≤ 1 ∧ |z.1 1| ≤ 3 / 2 := fun z hz =>
    ⟨(hS z hz).1.trans hδ₂, (hS z hz).2⟩
  have hcase : ∀ e, (endFlip e q).1 < δ₀ → (p (a q) ∈ ⋃ i, (χ i).symm '' S ↔
      halfPoint (endFlip e q).1 (endFlip e q).2 ∈ S) := by
    intro e he
    have hm := endFlip_mem (e := e) hq
    have h1 : a q = collarBand s (χ (c e)) (endFlip e q) := by
      rw [← hc e _ ⟨⟨hm.1.1, he.le⟩, hm.2⟩, endGerm_eq_comp_endFlip, Function.comp_apply,
        endFlip_endFlip]
    rw [h1, collarBand, hps.proj_section]
    exact hst.symm_halfPoint_mem_iUnion_iff hS' hm.1
      (abs_le.2 ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩)
  constructor
  · intro h
    rcases lt_or_ge q.1 δ₀ with h1 | h1
    · exact ⟨false, h1, (hcase false h1).1 h⟩
    · rcases lt_or_ge (1 - δ₀) q.1 with h2 | h2
      · have h2' : (endFlip true q).1 < δ₀ := by
          change 1 - q.1 < δ₀
          linarith
        exact ⟨true, h2', (hcase true h2').1 h⟩
      · exfalso
        obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 h
        exact hmid q.1 ⟨h1, h2⟩ q.2 (abs_le.1 hqw) i (z.1 0) ⟨z.2, (hS z hz).1⟩ (z.1 1)
          (abs_le.1 (hS z hz).2) (by rw [halfPoint_eta]; exact he.symm)
  · rintro ⟨e, he, h⟩
    exact (hcase e he).2 h

/-! ### The middle parts of the rectangles -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **A tube around a compact set of parameters.**  Let `f` be continuous on a compact set `C`
and let `g` be continuous on the product of a compact set `K` with the interval `[-1, 1]`.  If
no point `f x`, `x ∈ C`, is a point `g (q, 0)`, `q ∈ K`, then no such point is a point
`g (q, t)` with `q ∈ K` and `|t| ≤ ε`, for some `ε > 0`. -/
theorem exists_pos_forall_ne_of_isCompact_prod [T2Space F] {P Q : Type*} [TopologicalSpace P]
    [T2Space P] [TopologicalSpace Q] [T2Space Q] {C : Set P} (hC : IsCompact C) {K : Set Q}
    (hK : IsCompact K) {f : P → F} (hf : ContinuousOn f C) {g : Q × ℝ → F}
    (hg : ContinuousOn g (K ×ˢ Icc (-1 : ℝ) 1)) (h0 : ∀ x ∈ C, ∀ q ∈ K, f x ≠ g (q, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ C, ∀ q ∈ K, ∀ t ∈ Icc (-ε) ε, f x ≠ g (q, t) := by
  have hbox : IsCompact (C ×ˢ (K ×ˢ Icc (-1 : ℝ) 1)) := hC.prod (hK.prod isCompact_Icc)
  have hcl : IsClosed {z : P × Q × ℝ | z ∈ C ×ˢ (K ×ˢ Icc (-1 : ℝ) 1) ∧ f z.1 = g z.2} :=
    hbox.isClosed.isClosed_eq (hf.comp continuousOn_fst fun z hz => hz.1)
      (hg.comp continuousOn_snd fun z hz => hz.2)
  have hZ : IsCompact {z : P × Q × ℝ | z ∈ C ×ˢ (K ×ˢ Icc (-1 : ℝ) 1) ∧ f z.1 = g z.2} :=
    hbox.of_isClosed_subset hcl fun z hz => hz.1
  obtain ⟨ε, hε, hle⟩ := hZ.exists_forall_le' (f := fun z : P × Q × ℝ => |z.2.2|)
    (continuous_abs.comp (continuous_snd.comp continuous_snd)).continuousOn (a := 0) (by
      rintro ⟨x, q, t⟩ ⟨⟨hx, hq, ht⟩, he⟩
      refine abs_pos.2 fun h => ?_
      subst h
      exact h0 x hx q hq he)
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
    fun x hx q hq t ht he => ?_⟩
  have ht1 : |t| ≤ min (ε / 2) 1 := abs_le.2 ht
  have h1 := hle (x, q, t) ⟨⟨hx, hq, abs_le.1 (ht1.trans (min_le_right _ _))⟩, he⟩
  have h2 : |t| ≤ ε / 2 := ht1.trans (min_le_left _ _)
  change ε ≤ |t| at h1
  linarith

/-- **The middle parts stay off the collars.**  In a family of parametrised relative links
over a surface with standard ends, the shadows of the closed centre lines and of thin strips
around the middle parts `δ₀ ≤ σ ≤ 1 - δ₀` of the centre lines of the rectangles miss, at all
times, the parts of depth at most `δ₂` of the charts of the ends, for some `δ₂ > 0` and some
width `w₁ > 0` of the strips: these centre lines consist of interior points, and interior
points lie over interior points of the surface. -/
theorem exists_forall_middle_ne [T2Space W] [T2Space F] (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ < 1 / 2) :
    ∃ δ₂ w₁ : ℝ, 0 < δ₂ ∧ δ₂ < δ₀ ∧ 0 < w₁ ∧ w₁ ≤ 1 / 2 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i' σ, ∀ i, ∀ x ∈ Icc 0 δ₂, ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
        p (b u i' (σ, 0)) ≠ (χ i).symm (halfPoint x y)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc δ₀ (1 - δ₀), ∀ t ∈ Icc (-(2 * w₁)) (2 * w₁),
        ∀ i, ∀ x ∈ Icc 0 δ₂, ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
          p (a u j (σ, t)) ≠ (χ i).symm (halfPoint x y) := by
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hK : IsCompact (Icc (-(3 / 2) : ℝ) (3 / 2)) := isCompact_Icc
  have hCa : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc δ₀ (1 - δ₀)) := isCompact_Icc.prod isCompact_Icc
  have hCb : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- the charts, as functions of the second coordinate and the depth
  have hG : ∀ i, ContinuousOn (fun z : ℝ × ℝ => (χ i).symm (halfPoint z.2 z.1))
      (Icc (-(3 / 2) : ℝ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1) := fun i =>
    (χ i).continuousOn_symm.comp (continuous_halfPoint.comp continuous_swap).continuousOn
      fun z hz => hst.halfPoint_mem_target_of_le i hz.2.2 (abs_le.2 hz.1)
  -- the centre lines
  have hmem : ∀ q : ℝ × ℝ, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc δ₀ (1 - δ₀) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ((q.1, q.2, t) : ℝ × ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun q hq t ht => ⟨mem_univ _, ⟨hδ₀.le.trans hq.2.1, hq.2.2.trans (by linarith)⟩, ht⟩
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hfa : ∀ j, ContinuousOn (fun q : ℝ × ℝ => p (a q.1 j (q.2, 0)))
      (Icc (0 : ℝ) 1 ×ˢ Icc δ₀ (1 - δ₀)) := fun j =>
    hpc.comp_continuousOn ((hba.2.1 j).continuousOn.comp
      (f := fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun q hq => hmem q hq 0 h0m)
  have hfb : ∀ i', ContinuousOn (fun q : ℝ × ℝ => p (b q.1 i' (q.2, 0)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun i' =>
    (hpc.comp ((hba.1 i').continuous.comp
      (f := fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ)) (by fun_prop))).continuousOn
  -- interior points
  have hinta : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc δ₀ (1 - δ₀),
      (𝓡∂ 2).IsInteriorPoint (p (a u j (σ, 0))) := by
    intro u hu j σ hσ
    apply hps.isInteriorPoint_proj
    have h7 := (hba.2.2 u hu).2.2.2.2.2.2.1 j (σ, 0)
      ⟨⟨hδ₀.le.trans hσ.1, hσ.2.trans (by linarith)⟩, h0m⟩
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hb' : a u j (σ, 0) ∈ regionBoundary I (univ : Set W) := by
      rw [regionBoundary_univ_eq_boundary]
      exact hb
    rcases h7.2.1 hb' with h | h
    · have h' : σ = 0 := h
      linarith [hσ.1]
    · have h' : σ = 1 := h
      linarith [hσ.2]
  have hintb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i' σ, (𝓡∂ 2).IsInteriorPoint (p (b u i' (σ, 0))) :=
    fun u hu i' σ => hps.isInteriorPoint_proj ((hba.2.2 u hu).1.2.2.2.2 i' σ 0 (by simp))
  have hbd : ∀ i, ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
      ¬ (𝓡∂ 2).IsInteriorPoint ((χ i).symm (halfPoint 0 y)) :=
    fun i y hy => hst.not_isInteriorPoint_symm_halfPoint i (abs_le.2 hy)
  -- the depth
  have h1 : ∀ ij : Fin k × Fin m, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc δ₀ (1 - δ₀), ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
        ∀ t ∈ Icc (-ε) ε, p (a q.1 ij.2 (q.2, 0)) ≠ (χ ij.1).symm (halfPoint t y) := fun ij =>
    exists_pos_forall_ne_of_isCompact_prod hCa hK (hfa ij.2) (hG ij.1) fun q hq y hy h =>
      hbd ij.1 y hy (h ▸ hinta q.1 hq.1 ij.2 q.2 hq.2)
  have h2 : ∀ ii : Fin k × Fin n, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2),
        ∀ t ∈ Icc (-ε) ε, p (b q.1 ii.2 (q.2, 0)) ≠ (χ ii.1).symm (halfPoint t y) := fun ii =>
    exists_pos_forall_ne_of_isCompact_prod hCb hK (hfb ii.2) (hG ii.1) fun q hq y hy h =>
      hbd ii.1 y hy (h ▸ hintb q.1 hq.1 ii.2 q.2)
  choose ε₁ hε₁ _ hε₁'' using h1
  choose ε₂ hε₂ _ hε₂'' using h2
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_forall_le_of_finite ε₁ hε₁
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_pos_forall_le_of_finite ε₂ hε₂
  obtain ⟨δ₂, hδ₂def⟩ : ∃ δ₂ : ℝ, δ₂ = min (min η₁ η₂) (δ₀ / 2) := ⟨_, rfl⟩
  have hδ₂ : 0 < δ₂ := by rw [hδ₂def]; exact lt_min (lt_min hη₁ hη₂) (half_pos hδ₀)
  have hδ₂0 : δ₂ < δ₀ := by
    rw [hδ₂def]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hδ₂1 : δ₂ ≤ η₁ := by rw [hδ₂def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂2 : δ₂ ≤ η₂ := by rw [hδ₂def]; exact (min_le_left _ _).trans (min_le_right _ _)
  -- the centre lines of the rectangles, at depth at most `δ₂`
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc δ₀ (1 - δ₀), ∀ i, ∀ x ∈ Icc 0 δ₂,
      ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p (a u j (σ, 0)) ≠ (χ i).symm (halfPoint x y) :=
    fun u hu j σ hσ i x hx y hy => hε₁'' (i, j) (u, σ) ⟨hu, hσ⟩ y hy x
      ⟨by linarith [hx.1, hε₁ (i, j)], hx.2.trans (hδ₂1.trans (hη₁' (i, j)))⟩
  -- the closed centre lines
  have hB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i' σ, ∀ i, ∀ x ∈ Icc 0 δ₂,
      ∀ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2), p (b u i' (σ, 0)) ≠ (χ i).symm (halfPoint x y) := by
    intro u hu i' σ i x hx y hy
    have hper : Function.Periodic (fun σ : ℝ => b u i' (σ, 0)) 1 := fun σ =>
      (hba.2.2 u hu).1.2.1 i' σ 0
    obtain ⟨σ', hσ', he⟩ := hper.exists_mem_Ico₀ one_pos σ
    have he' : b u i' (σ, 0) = b u i' (σ', 0) := he
    rw [he']
    exact hε₂'' (i, i') (u, σ') ⟨hu, ⟨hσ'.1, hσ'.2.le⟩⟩ y hy x
      ⟨by linarith [hx.1, hε₂ (i, i')], hx.2.trans (hδ₂2.trans (hη₂' (i, i')))⟩
  -- the width
  have hCc : IsCompact (Icc (0 : ℝ) δ₂ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hδ₂le : δ₂ ≤ 1 := by linarith
  have hfc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => (χ i).symm (halfPoint q.1 q.2))
      (Icc (0 : ℝ) δ₂ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2)) := fun i =>
    (hst.continuousOn_symm_halfPoint i).mono
      (prod_mono (Icc_subset_Icc le_rfl hδ₂le) subset_rfl)
  have hga : ∀ j, ContinuousOn (fun z : (ℝ × ℝ) × ℝ => p (a z.1.1 j (z.1.2, z.2)))
      ((Icc (0 : ℝ) 1 ×ˢ Icc δ₀ (1 - δ₀)) ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    hpc.comp_continuousOn ((hba.2.1 j).continuousOn.comp
      (f := fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.1.2, z.2) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun z hz => hmem z.1 hz.1 z.2 hz.2)
  have h3 : ∀ ij : Fin k × Fin m, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ c ∈ Icc (0 : ℝ) δ₂ ×ˢ Icc (-(3 / 2) : ℝ) (3 / 2),
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc δ₀ (1 - δ₀), ∀ t ∈ Icc (-ε) ε,
          (χ ij.1).symm (halfPoint c.1 c.2) ≠ p (a q.1 ij.2 (q.2, t)) := fun ij =>
    exists_pos_forall_ne_of_isCompact_prod hCc hCa (hfc ij.1) (hga ij.2) fun c hc q hq h =>
      hA q.1 hq.1 ij.2 q.2 hq.2 ij.1 c.1 hc.1 c.2 hc.2 h.symm
  choose ε₃ hε₃ _ hε₃'' using h3
  obtain ⟨η₃, hη₃, hη₃'⟩ := exists_pos_forall_le_of_finite ε₃ hε₃
  refine ⟨δ₂, min (η₃ / 2) (1 / 2), hδ₂, hδ₂0, lt_min (half_pos hη₃) (by norm_num),
    min_le_right _ _, hB, fun u hu j σ hσ t ht i x hx y hy h => ?_⟩
  have hw : 2 * min (η₃ / 2) (1 / 2) ≤ η₃ := by
    have := min_le_left (η₃ / 2) (1 / 2)
    linarith
  exact hε₃'' (i, j) (x, y) ⟨hx, hy⟩ (u, σ) ⟨hu, hσ⟩ t
    ⟨by linarith [ht.1, hη₃' (i, j)], by linarith [ht.2, hη₃' (i, j)]⟩ h.symm

/-! ### Flat germs -/

/-- A map into the closed half-plane with injective differential at a point, followed by the
inverse of a smooth chart of the surface, is differentiable at the point with injective
differential. -/
theorem injective_mfderiv_symm_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} (hχ : IsSmoothChart (𝓡∂ 2) χ)
    {P : E' → EuclideanHalfSpace 2} {r : E'} (hP : MDifferentiableAt 𝓘(ℝ, E') (𝓡∂ 2) P r)
    (hPi : Function.Injective (mfderiv 𝓘(ℝ, E') (𝓡∂ 2) P r)) (hr : P r ∈ χ.target) :
    MDifferentiableAt 𝓘(ℝ, E') (𝓡∂ 2) (fun q => χ.symm (P q)) r ∧
      Function.Injective (mfderiv 𝓘(ℝ, E') (𝓡∂ 2) (fun q => χ.symm (P q)) r) := by
  have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) χ.symm (P r) :=
    (hχ.2.contMDiffAt (χ.open_target.mem_nhds hr)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E') (𝓡∂ 2) (χ.symm ∘ P) r := h1.comp r hP
  have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) χ ((χ.symm ∘ P) r) :=
    (hχ.1.contMDiffAt (χ.open_source.mem_nhds (χ.map_target hr))).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, E') (𝓡∂ 2) (χ ∘ (χ.symm ∘ P)) r =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) χ ((χ.symm ∘ P) r)).comp
        (mfderiv 𝓘(ℝ, E') (𝓡∂ 2) (χ.symm ∘ P) r) := mfderiv_comp r h2 hf
  have h4 : (χ ∘ (χ.symm ∘ P)) =ᶠ[𝓝 r] P := by
    filter_upwards [hP.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds hr)] with q hq
    exact χ.right_inv hq
  refine ⟨hf, fun v w hvw => hPi ?_⟩
  have h5 : ∀ u : TangentSpace 𝓘(ℝ, E') r, mfderiv 𝓘(ℝ, E') (𝓡∂ 2) P r u =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) χ ((χ.symm ∘ P) r) (mfderiv 𝓘(ℝ, E') (𝓡∂ 2) (χ.symm ∘ P) r u) :=
    fun u => DFunLike.congr_fun (h4.mfderiv_eq.symm.trans h3) u
  rw [h5 v, h5 w]
  exact congrArg _ hvw

/-- **Flat germs with embedded shadows are regular.**  Let `g` be a system of maps of the strip
into the total space of a smooth map with a smooth section.  Suppose that near every parameter
of a centre line whose point lies over the subset `Q` of the surface the map is the section
over a map `f` into the surface which is an immersion at the parameter, and that the shadows of
the centre lines have no double point over `Q`.  Then `g` is regular over `Q`: the shadows are
embedded curves, and the twist function does not vanish. -/
theorem isRegularGermOver_of_flat (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I W) {N : ℕ} {g : Fin N → ℝ × ℝ → W} {Q : Set F}
    (hflat : ∀ x σ, p (g x (σ, 0)) ∈ Q → ∃ f : ℝ × ℝ → F,
      (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), g x r = s (f r)) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (σ, 0) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (σ, 0)))
    (hinj : ∀ x y σ σ', p (g x (σ, 0)) ∈ Q → p (g x (σ, 0)) = p (g y (σ', 0)) →
      x = y ∧ ∃ k : ℤ, σ' = σ + k) :
    IsRegularGermOver o p g Q := by
  have key : ∀ e ψ, IsFibreChart o p e ψ → ∀ x σ, p (g x (σ, 0)) ∈ Q →
      p (g x (σ, 0)) ∈ e.source →
      ∃ B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Injective B ∧
        deriv (fun s' => e (p (g x (s', 0)))) σ = B (1, 0) ∧
        deriv (fun t => e (p (g x (σ, t)))) 0 = B (0, 1) := by
    intro e ψ hψ x σ hQ hsrc
    obtain ⟨f, hev, hfd, hfi⟩ := hflat x σ hQ
    have he := hψ.contMDiffOn_chart hps
    have he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ e.symm e.target :=
      (hψ.contMDiff_symm hps.contMDiff_proj).contMDiffOn
    have hpt : p (g x (σ, 0)) = f (σ, 0) := by rw [hev.self_of_nhds, hps.proj_section]
    have hsrc' : f (σ, 0) ∈ e.source := hpt ▸ hsrc
    have hed : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (f (σ, 0)) :=
      (he.contMDiffAt (e.open_source.mem_nhds hsrc')).mdifferentiableAt (by simp)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ f) (σ, 0) :=
      hed.comp _ hfd
    have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ f) (σ, 0) =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (f (σ, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f (σ, 0)) := mfderiv_comp _ hed hfd
    have hΓ : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) (σ, 0)) (σ, 0) :=
      (mdifferentiableAt_iff_differentiableAt.1 hcomp).hasFDerivAt
    have hBinj : Function.Injective (fderiv ℝ (e ∘ f) (σ, 0)) := by
      rw [← mfderiv_eq_fderiv, hmf]
      exact (Diagram.MarkedDiagram.injective_mfderiv_chart he he' hsrc').comp hfi
    refine ⟨fderiv ℝ (e ∘ f) (σ, 0), hBinj, ?_, ?_⟩
    · have h1 : (fun s' : ℝ => e (p (g x (s', 0)))) =ᶠ[𝓝 σ] fun s' => (e ∘ f) (s', 0) := by
        have hc : ContinuousAt (fun s' : ℝ => ((s', 0) : ℝ × ℝ)) σ := by fun_prop
        filter_upwards [hc.eventually hev] with s' hs'
        rw [hs', hps.proj_section]
        rfl
      rw [h1.deriv_eq]
      exact (hΓ.comp_hasDerivAt σ ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ (0 : ℝ)))).deriv
    · have h1 : (fun t : ℝ => e (p (g x (σ, t)))) =ᶠ[𝓝 0] fun t => (e ∘ f) (σ, t) := by
        have hc : ContinuousAt (fun t : ℝ => ((σ, t) : ℝ × ℝ)) 0 := by fun_prop
        filter_upwards [hc.eventually hev] with t ht
        rw [ht, hps.proj_section]
        rfl
      rw [h1.deriv_eq]
      exact (hΓ.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) σ).prodMk (hasDerivAt_id (0 : ℝ)))).deriv
  refine ⟨⟨fun e ψ hψ x σ hQ hsrc => ?_, fun e ψ hψ x y σ σ' hQ hsrc heq hne => ?_,
    fun x y z σ σ' σ'' hQ h1 h2 => ?_⟩, fun e ψ hψ x σ hQ hsrc h0 => ?_⟩
  · obtain ⟨B, hB, h1, -⟩ := key e ψ hψ x σ hQ hsrc
    change deriv (fun s' => e (p (g x (s', 0)))) σ ≠ 0
    rw [h1]
    intro h
    have h2 := hB (h.trans (map_zero B).symm)
    exact one_ne_zero (congrArg Prod.fst h2)
  · exact absurd (hinj x y σ σ' hQ heq) hne
  · exact Or.inl (hinj x y σ σ' hQ h1)
  · exfalso
    obtain ⟨B, hB, h1, h2⟩ := key e ψ hψ x σ hQ hsrc
    have h3 : twistDet p e g x σ = planeDet (B (1, 0)) (B (0, 1)) := by
      unfold twistDet
      rw [h1, h2]
    rw [h3] at h0
    refine planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 fun c d h => ?_) h0
    have h4 : B (c, d) = 0 := by
      have h5 : ((c, d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h5, map_add, map_smul, map_smul]
      exact h
    have h6 := hB (h4.trans (map_zero B).symm)
    exact ⟨congrArg Prod.fst h6, congrArg Prod.snd h6⟩

/-- A map of the plane into the right half-plane with injective derivative at a point, read as
a map into the closed half-plane, is differentiable at the point with injective differential. -/
theorem injective_mfderiv_halfPoint {G : ℝ × ℝ → ℝ × ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {r : ℝ × ℝ}
    (hG : HasFDerivAt G G' r) (hG' : Function.Injective G') (h0 : ∀ q, 0 ≤ (G q).1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => halfPoint (G q).1 (G q).2) r ∧
      Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => halfPoint (G q).1 (G q).2) r) := by
  have hfun : (fun q => halfPoint (G q).1 (G q).2) =
      fun q => HalfPlaneBand.pt (G q).1 (G q).2 := funext fun q => halfPoint_eq_pt _ _
  have h := (HalfPlaneBand.hasMFDerivWithinAt_pt (T := univ) (mem_univ r)
    hG.fst.hasFDerivWithinAt hG.snd.hasFDerivWithinAt fun q _ => h0 q).hasMFDerivAt
      Filter.univ_mem
  rw [hfun]
  refine ⟨h.mdifferentiableAt, ?_⟩
  rw [h.mfderiv]
  exact HalfPlaneBand.injective_planeMap (E' := ℝ × ℝ) fun v h1 h2 =>
    hG' ((Prod.ext h1 h2 : G' v = 0).trans (map_zero G').symm)

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W] in
/-- **The flat model of a thin germ in a collar.**  The stadium read from an end of the
rectangle, as a map into the surface through a chart of standard ends, is an immersion along
the centre line. -/
theorem IsStandardEnds.injective_mfderiv_symm_stadium (hst : IsStandardEnds s ξ χ) {δ w : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w) (hw' : w ≤ δ / 4) (i : Fin k) (e : Bool)
    (σ : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun r => (χ i).symm (halfPoint
        (endFlip e (Real.stadium δ w r)).1 (endFlip e (Real.stadium δ w r)).2)) (σ, 0) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun r => (χ i).symm (halfPoint
        (endFlip e (Real.stadium δ w r)).1 (endFlip e (Real.stadium δ w r)).2)) (σ, 0)) := by
  have hS : DifferentiableAt ℝ (Real.stadium δ w) (σ, 0) :=
    (Real.contDiff_stadium hδ hδ' hw).differentiable (by simp) _
  have hE : DifferentiableAt ℝ (endFlip e) (Real.stadium δ w (σ, 0)) :=
    (contDiff_endFlip e).differentiable (by simp) _
  have hG : HasFDerivAt (fun r => endFlip e (Real.stadium δ w r))
      ((fderiv ℝ (endFlip e) (Real.stadium δ w (σ, 0))).comp
        (fderiv ℝ (Real.stadium δ w) (σ, 0))) (σ, 0) :=
    hE.hasFDerivAt.comp _ hS.hasFDerivAt
  have hG' : Function.Injective ((fderiv ℝ (endFlip e) (Real.stadium δ w (σ, 0))).comp
      (fderiv ℝ (Real.stadium δ w) (σ, 0))) := by
    have h1 := injective_fderivWithin_endFlip e (q := Real.stadium δ w (σ, 0))
      uniqueDiffWithinAt_univ
    rw [fderivWithin_univ] at h1
    exact h1.comp (Real.injective_fderiv_stadium hδ hδ' hw σ)
  have hbox := endFlip_stadium_mem hδ hδ' hw hw' e
  have h0 : ∀ q, 0 ≤ (endFlip e (Real.stadium δ w q)).1 := fun q =>
    le_trans (by positivity) (hbox q).1.1
  obtain ⟨hP, hPi⟩ := injective_mfderiv_halfPoint hG hG' h0
  refine injective_mfderiv_symm_comp (hst.isSmoothChart i) hP hPi
    (hst.halfPoint_mem_target_of_le i ?_ (abs_le.2 ⟨?_, ?_⟩))
  · linarith [(hbox (σ, 0)).1.2]
  · linarith [(hbox (σ, 0)).2.1]
  · linarith [(hbox (σ, 0)).2.2]

/-! ### Clean zones -/

/-- **Clean zones of thin germs.**  Let `b u`, `a u` be a family of parametrised relative
links over a surface with standard ends, all of whose rectangles are collared of size `δ₀`.
Then there are a size `δ₁ < δ₀`, a width `w₁` and an open set `Ω` of the surface containing the
zone of size `δ₁` such that, at all times: the links are clean of every size `δ ≤ δ₁`; and for
the thin germs of sizes `δ ≤ δ₁` and widths `w ≤ w₁`, `w ≤ δ / 4`,

* a point of a centre line over the zone of size `δ` is a point of a thin rectangle whose
  stadium point has depth at most `δ` from one of the two ends;
* at a parameter of a centre line over `Ω` the thin germs at all times agree near the
  parameter;
* every system which along each centre line is the thin germ of some time depending on the
  parameter is regular over `Ω`: there the centre lines are embedded curves in the section and
  the strips are flat. -/
theorem exists_thin_clean [T2Space W] [T2Space F] (hps : IsSectioned I (𝓡∂ 2) p s)
    (o : Manifold.Orientation I W) (hst : IsStandardEnds s ξ χ) {n m : ℕ}
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    {δ₀ : ℝ} (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) :
    ∃ (δ₁ w₁ : ℝ) (Ω : Set F), 0 < δ₁ ∧ δ₁ < δ₀ ∧ 0 < w₁ ∧ IsOpen Ω ∧
      zone χ δ₁ ⊆ Ω ∧
      (∀ δ ∈ Ioc 0 δ₁, ∀ u ∈ Icc (0 : ℝ) 1, IsClean p s χ δ (b u) (a u)) ∧
      ∀ δ ∈ Ioc 0 δ₁, ∀ w ∈ Ioc 0 w₁, w ≤ δ / 4 →
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
          ∃ j, x = Fin.natAdd n j ∧
            ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ Ω →
          ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), ∀ u' ∈ Icc (0 : ℝ) 1,
            thinGerm δ w (b u') (a u') x r = thinGerm δ w (b u) (a u) x r) ∧
        ∀ τ : Fin (n + m) → ℝ → ℝ, (∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) →
          IsRegularGermOver o p (fun x q => thinGerm δ w (b (τ x q.1)) (a (τ x q.1)) x q) Ω := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ₀ : 0 < δ₀ := (hcol 0 h0m).1
  have hδ₀' : δ₀ < 1 / 2 := (hcol 0 h0m).2.1
  obtain ⟨c, hcinj, hc⟩ := exists_chart_forall_endGerm_eq hps hst hba hcol
  obtain ⟨δ₂, w₁, hδ₂, hδ₂0, hw₁, -, hB, hA⟩ := exists_forall_middle_ne hps hst hba hδ₀ hδ₀'
  have hδ₂1 : δ₂ ≤ 1 := by linarith
  -- the points of the half-plane under the open set and under the zones
  obtain ⟨SΩ, hSΩ⟩ : ∃ S : Set (EuclideanHalfSpace 2), S = {z | z.1 0 < δ₂ ∧ |z.1 1| < 3 / 2} :=
    ⟨_, rfl⟩
  have hSΩb : ∀ z ∈ SΩ, z.1 0 ≤ δ₂ ∧ |z.1 1| ≤ 3 / 2 := by
    rw [hSΩ]
    exact fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hSz : ∀ δ ≤ δ₂ / 2, ∀ z ∈ {z : EuclideanHalfSpace 2 | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1},
      z.1 0 ≤ δ₂ ∧ |z.1 1| ≤ 3 / 2 := fun δ hδ z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- the closed components are never over the collars
  have hBS : ∀ S : Set (EuclideanHalfSpace 2), (∀ z ∈ S, z.1 0 ≤ δ₂ ∧ |z.1 1| ≤ 3 / 2) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i' σ, p (b u i' (σ, 0)) ∉ ⋃ i, (χ i).symm '' S := by
    intro S hS u hu i' σ h
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 h
    exact hB u hu i' σ i (z.1 0) ⟨z.2, (hS z hz).1⟩ (z.1 1) (abs_le.1 (hS z hz).2)
      (by rw [halfPoint_eta]; exact he.symm)
  -- the rectangles are over the collars only at collar points
  have hAS : ∀ S : Set (EuclideanHalfSpace 2), (∀ z ∈ S, z.1 0 ≤ δ₂ ∧ |z.1 1| ≤ 3 / 2) →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |q.2| ≤ 2 * w₁ →
        (p (a u j q) ∈ ⋃ i, (χ i).symm '' S ↔
          ∃ e, (endFlip e q).1 < δ₀ ∧ halfPoint (endFlip e q).1 (endFlip e q).2 ∈ S) :=
    fun S hS u hu j q hq hqw =>
      proj_mem_iUnion_iff hps hst hδ₂1 (fun e => hc u hu j e) (hA u hu j) hS hq hqw
  -- a rectangle at a collar point
  have hform : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j e, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (endFlip e q).1 < δ₀ → a u j q = collarBand s (χ (c j e)) (endFlip e q) := by
    intro u hu j e q hq he
    have hm := endFlip_mem (e := e) hq
    rw [← hc u hu j e _ ⟨⟨hm.1.1, he.le⟩, hm.2⟩, endGerm_eq_comp_endFlip, Function.comp_apply,
      endFlip_endFlip]
  refine ⟨δ₂ / 2, w₁, ⋃ i, (χ i).symm '' SΩ, half_pos hδ₂, by linarith, hw₁, ?_, ?_, ?_, ?_⟩
  · -- the set is open
    refine isOpen_iUnion fun i => (χ i).symm.isOpen_image_of_subset_source ?_ fun z hz => ?_
    · rw [hSΩ]
      have h1 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 :=
        (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
      have h2 : Continuous fun z : EuclideanHalfSpace 2 => |z.1 1| :=
        continuous_abs.comp
          ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
      exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
    · have h1 := hSΩb z hz
      rw [← halfPoint_eta z]
      exact hst.halfPoint_mem_target_of_le i (h1.1.trans hδ₂1) h1.2
  · -- it contains the zone
    refine iUnion_mono fun i => image_mono fun z hz => ?_
    rw [hSΩ]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · -- the links are clean
    intro δ hδ u hu x σ hσ hz
    induction x using Fin.addCases with
    | left i' =>
      rw [relGerm_castAdd] at hz
      exact absurd hz (hBS _ (hSz δ hδ.2) u hu i' σ)
    | right j =>
      rw [relGerm_natAdd] at hz ⊢
      rw [window_eq_Icc (relPer_natAdd j)] at hσ
      have hq : ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hσ, by norm_num, zero_le_one⟩
      obtain ⟨e, he, hm⟩ := (hAS _ (hSz δ hδ.2) u hu j (σ, 0) hq (by
        rw [abs_zero]
        positivity)).1 hz
      have hfm := endFlip_mem (e := e) hq
      have h2 : endFlip e (σ, 0) = ((endFlip e (σ, 0)).1, 0) := by
        cases e <;> simp [endFlip]
      refine ⟨c j e, (endFlip e (σ, 0)).1, ⟨hfm.1.1, ?_⟩, ?_⟩
      · have h1 := hm.1
        rwa [halfPoint_val_zero, max_eq_left hfm.1.1] at h1
      · rw [hform u hu j e _ hq he, ← h2]
  · -- the thin germs
    intro δ hδ w hw hwδ
    have hδ' : δ < 1 / 2 := by linarith [hδ.2]
    have hbox := Real.stadium_mem hδ.1 hδ' hw.1 hwδ
    have hrect : ∀ r, Real.stadium δ w r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun r =>
      ⟨⟨by linarith [(hbox r).1.1, hδ.1], by linarith [(hbox r).1.2, hδ.1]⟩,
        by linarith [(hbox r).2.1], by linarith [(hbox r).2.2]⟩
    have hwid : ∀ r, |(Real.stadium δ w r).2| ≤ 2 * w₁ := fun r =>
      abs_le.2 ⟨by linarith [(hbox r).2.1, hw.2], by linarith [(hbox r).2.2, hw.2]⟩
    have hthin : ∀ u j r, thinGerm δ w (b u) (a u) (Fin.natAdd n j) r =
        a u j (Real.stadium δ w r) := fun u j r => by rw [thinGerm_natAdd]
    have hthin' : ∀ u i' r, thinGerm δ w (b u) (a u) (Fin.castAdd m i') r = b u i' r :=
      fun u i' r => by rw [thinGerm_castAdd]
    -- near a collar point the stadium stays in the collar
    have hnear : ∀ (e : Bool) (σ : ℝ), (endFlip e (Real.stadium δ w (σ, 0))).1 < δ₀ →
        ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), (endFlip e (Real.stadium δ w r)).1 < δ₀ := by
      intro e σ he
      have hcont : Continuous fun r : ℝ × ℝ => (endFlip e (Real.stadium δ w r)).1 :=
        continuous_fst.comp ((contDiff_endFlip e).continuous.comp
          (Real.contDiff_stadium hδ.1 hδ' hw.1).continuous)
      exact hcont.continuousAt.eventually (Iio_mem_nhds he)
    refine ⟨fun u hu x σ hz => ?_, fun u hu x σ hΩ => ?_, fun τ hτ => ?_⟩
    · induction x using Fin.addCases with
      | left i' =>
        rw [hthin'] at hz
        exact absurd hz (hBS _ (hSz δ hδ.2) u hu i' σ)
      | right j =>
        rw [hthin] at hz
        refine ⟨j, rfl, ?_⟩
        obtain ⟨e, he, hm⟩ := (hAS _ (hSz δ hδ.2) u hu j _ (hrect _) (hwid _)).1 hz
        have hfm := endFlip_mem (e := e) (hrect (σ, 0))
        have h1 := hm.1
        rw [halfPoint_val_zero, max_eq_left hfm.1.1] at h1
        cases e
        · exact Or.inl h1
        · refine Or.inr ?_
          have h2 : 1 - (Real.stadium δ w (σ, 0)).1 ≤ δ := h1
          linarith
    · induction x using Fin.addCases with
      | left i' =>
        rw [hthin'] at hΩ
        exact absurd hΩ (hBS _ hSΩb u hu i' σ)
      | right j =>
        rw [hthin] at hΩ
        obtain ⟨e, he, -⟩ := (hAS _ hSΩb u hu j _ (hrect _) (hwid _)).1 hΩ
        filter_upwards [hnear e σ he] with r hr u' hu'
        rw [hthin, hthin, hform u' hu' j e _ (hrect r) hr, hform u hu j e _ (hrect r) hr]
    · refine isRegularGermOver_of_flat hps o (fun x σ hQ => ?_) fun x y σ σ' hQ heq => ?_
      · induction x using Fin.addCases with
        | left i' =>
          rw [hthin'] at hQ
          exact absurd hQ (hBS _ hSΩb _ (hτ _ _) i' σ)
        | right j =>
          rw [hthin] at hQ
          obtain ⟨e, he, -⟩ := (hAS _ hSΩb _ (hτ _ _) j _ (hrect _) (hwid _)).1 hQ
          obtain ⟨h1, h2⟩ := hst.injective_mfderiv_symm_stadium hδ.1 hδ' hw.1 hwδ (c j e) e σ
          refine ⟨_, ?_, h1, h2⟩
          filter_upwards [hnear e σ he] with r hr
          rw [hthin, hform _ (hτ _ _) j e _ (hrect r) hr]
          rfl
      · have hQ' : p (thinGerm δ w (b (τ y σ')) (a (τ y σ')) y (σ', 0)) ∈ ⋃ i, (χ i).symm '' SΩ :=
          heq ▸ hQ
        induction x using Fin.addCases with
        | left i' =>
          rw [hthin'] at hQ
          exact absurd hQ (hBS _ hSΩb _ (hτ _ _) i' σ)
        | right j =>
          induction y using Fin.addCases with
          | left i' =>
            rw [hthin'] at hQ'
            exact absurd hQ' (hBS _ hSΩb _ (hτ _ _) i' σ')
          | right j' =>
            rw [hthin] at hQ hQ'
            obtain ⟨e, he, -⟩ := (hAS _ hSΩb _ (hτ _ _) j _ (hrect _) (hwid _)).1 hQ
            obtain ⟨e', he', -⟩ := (hAS _ hSΩb _ (hτ _ _) j' _ (hrect _) (hwid _)).1 hQ'
            have heq' : p (a (τ (Fin.natAdd n j) σ) j (Real.stadium δ w (σ, 0))) =
                p (a (τ (Fin.natAdd n j') σ') j' (Real.stadium δ w (σ', 0))) := by
              have := heq
              simp only [hthin] at this
              exact this
            rw [hform _ (hτ _ _) j e _ (hrect _) he, hform _ (hτ _ _) j' e' _ (hrect _) he',
              collarBand, collarBand, hps.proj_section, hps.proj_section] at heq'
            have hm := endFlip_mem (e := e) (hrect (σ, 0))
            have hm' := endFlip_mem (e := e') (hrect (σ', 0))
            obtain ⟨hcc, hx, hy⟩ := hst.eq_of_symm_halfPoint_eq hm.1
              (abs_le.2 ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩) hm'.1
              (abs_le.2 ⟨by linarith [hm'.2.1], by linarith [hm'.2.2]⟩) heq'
            obtain ⟨rfl, rfl⟩ := hcinj _ _ _ _ hcc
            refine ⟨rfl, Real.exists_int_eq_add_of_stadium_eq hδ.1 hδ' hw.1 ?_⟩
            have h3 := congrArg (endFlip e) (Prod.ext hx hy)
            rwa [endFlip_endFlip, endFlip_endFlip] at h3

end Skein.RelFibred
