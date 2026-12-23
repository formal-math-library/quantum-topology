/-
Link diagrams on a surface: the second Reidemeister move and the removal of a kink, in the model.
-/
import Canon.Lemmas.SurfaceDiagram.BigonCrossing
import Canon.Lemmas.SurfaceDiagram.BigonGraph
import Canon.Lemmas.SurfaceDiagram.BigonSlide
import Canon.Lemmas.SurfaceDiagram.BigonLoop
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.SurfaceDiagram.ChartIsotopy
import Canon.Lemmas.PlaneIsotopy.Slide

/-!
# The second Reidemeister move and the kink

In the module `Skein.LoopSkein T R A B`, in which the Kauffman relation holds and the loops with
the property `T` are removed with the factor `-(A² + A⁻²)`, a link diagram on a surface has the
same class as the diagram obtained by a second Reidemeister move, and a kink multiplies the class
by `-A³` or by `-A⁻³`, as soon as `T` holds for the curves that bound a smooth disc.  Both facts
are proved for the model pictures of `Canon.Lemmas.SurfaceDiagram.BigonModel` in a smooth plane
chart.

The two crossings of the model bigon are smoothed by the Kauffman relation.  Of the four
crossing-free pictures, the one with two cuts contains a loop, which bounds a smooth disc; the
two with one cut and one pass are carried onto the picture of the two caps by an isotopy
supported in the chart, a slide that retracts a finger; the one with two passes is the result of
the move.

## Main results

* `Skein.SurfaceDiagram.IsSurgery.exists_isotopic_bigonCaps`: the picture with a cut on the left
  and a pass on the right is isotopic to the two caps.
* `Skein.SurfaceDiagram.isLoopRemovalOf_bigon`: the picture with two cuts is the two caps and a
  loop that bounds a smooth disc.
* `Skein.LoopSkein.exists_isSurgery_bigonPass`, `Skein.LoopSkein.exists_isSurgery_bigonPass_window`,
  `Skein.LoopSkein.mk_eq_of_bigon`: the second Reidemeister move.
* `Skein.LoopSkein.exists_isSurgery_kink`, `Skein.LoopSkein.exists_isSurgery_kink_window`,
  `Skein.LoopSkein.mk_eq_of_kink`: the kink.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The algebra -/

section Algebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The four terms of the second Reidemeister move add up to the picture with two passes. -/
theorem bigon_smul_eq {x y c : R} (hxy : x * y = 1) (hc : c = -(x * x + y * y)) (m m' : M) :
    x • (y • (c • m) + x • m) + y • (y • m + x • m') = m' := by
  subst hc
  have h : x • (y • ((-(x * x + y * y)) • m) + x • m) + y • (y • m + x • m') =
      ((x * y - 1) * (-(x * x + y * y))) • m + (x * y) • m' := by module
  rw [h, hxy, sub_self, zero_mul, zero_smul, zero_add, one_smul]

/-- The two terms of a kink add up to `-x³` times the picture without the kink. -/
theorem kink_smul_eq {x y c : R} (hxy : x * y = 1) (hc : c = -(x * x + y * y)) (m : M) :
    x • (c • m) + y • m = (-(x ^ 3)) • m := by
  subst hc
  have h : x • ((-(x * x + y * y)) • m) + y • m =
      (-(x ^ 3)) • m + ((1 - x * y) * y) • m := by module
  rw [h, hxy, sub_self, zero_mul, zero_smul, add_zero]

end Algebra

namespace SurfaceDiagram

/-! ### Plane facts -/

/-- A box of the plane is compact. -/
theorem isCompact_plane_box (a b c : ℝ) :
    IsCompact {w : EuclideanSpace ℝ (Fin 2) | a ≤ w 0 ∧ w 0 ≤ b ∧ |w 1| ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const (continuous_plane_apply 0)).inter
      ((isClosed_le (continuous_plane_apply 0) continuous_const).inter
        (isClosed_le (continuous_abs.comp (continuous_plane_apply 1)) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := |a| + |b| + |c|)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : |w 0| ≤ |a| + |b| :=
      abs_le.2 ⟨by linarith [neg_abs_le a, hw.1, abs_nonneg b],
        by linarith [le_abs_self b, hw.2.1, abs_nonneg a]⟩
    have h1 : |w 1| ≤ |c| := hw.2.2.trans (le_abs_self c)
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1), abs_nonneg a,
      abs_nonneg b, abs_nonneg c]

/-- A point of the plane in the closed disc of radius `r` about a point of the first coordinate
axis. -/
theorem mem_closedBall_plane_iff {z : EuclideanSpace ℝ (Fin 2)} {a r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.closedBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) r ↔
      (z 0 - a) ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← dist_sq_plane, sq_le_sq₀ dist_nonneg hr]

/-- The two caps are symmetric in the second coordinate axis. -/
theorem mirrorPlane_mem_bigonCaps_iff (z : EuclideanSpace ℝ (Fin 2)) :
    mirrorPlane z ∈ bigonCaps ↔ z ∈ bigonCaps := by
  simp [bigonCaps, mirrorPlane_apply]

/-- The reflection in the second coordinate axis exchanges the picture with a cut on the left
and a pass on the right with the picture with a pass on the left and a cut on the right. -/
theorem mirrorPlane_mem_bigonMixed_iff (z : EuclideanSpace ℝ (Fin 2)) :
    mirrorPlane z ∈ bigonMixed bigonCut bigonPass ↔ z ∈ bigonMixed bigonPass bigonCut := by
  have hc : mirrorPlane z ∈ bigonCut ↔ z ∈ bigonCut := by
    simp [bigonCut, mirrorPlane_apply, bigonGap_neg]
  have hp : mirrorPlane z ∈ bigonPass ↔ z ∈ bigonPass := by
    simp [bigonPass, mirrorPlane_apply, bigonGap_neg]
  have h0 : (mirrorPlane z) 0 = -z 0 := by simp [mirrorPlane_apply]
  show ((mirrorPlane z) 0 < 0 ∧ mirrorPlane z ∈ bigonCut) ∨
      (0 ≤ (mirrorPlane z) 0 ∧ mirrorPlane z ∈ bigonPass) ↔
    (z 0 < 0 ∧ z ∈ bigonPass) ∨ (0 ≤ z 0 ∧ z ∈ bigonCut)
  rw [h0, hc, hp]
  rcases lt_trichotomy (z 0) 0 with h | h | h
  · simp [h, h.le, not_lt.2 h.le, not_le.2 h]
  · have h3 : |z 0| < 3 := by rw [h, abs_zero]; norm_num
    simp [h, mem_bigonCut_iff_of_abs_lt h3, mem_bigonPass_iff_of_abs_lt h3]
  · simp [h, h.le, not_lt.2 h.le, not_le.2 h]

/-- A point of the closed disc of radius `r` about a point of the first coordinate axis. -/
theorem abs_le_of_mem_closedBall_plane {z : EuclideanSpace ℝ (Fin 2)} {a r : ℝ} (hr : 0 ≤ r)
    (h : z ∈ Metric.closedBall (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) r) :
    |z 0 - a| ≤ r ∧ |z 1| ≤ r := by
  rw [mem_closedBall_plane_iff hr] at h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z 1)]) hr,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z 0 - a)]) hr⟩

/-- The window contains the closed discs of radius `3` about the two crossings. -/
theorem closedBall_subset_bigonWindow {s : ℝ} (hs : |s| ≤ 6) :
    Metric.closedBall (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ bigonWindow := by
  intro z hz
  obtain ⟨h0, h1⟩ := abs_le_of_mem_closedBall_plane (by norm_num) hz
  rw [abs_le] at h0 hs
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, lt_of_le_of_lt h1 (by norm_num)⟩

/-- The window is symmetric in the second coordinate axis. -/
theorem mirrorPlane_mem_bigonWindow {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bigonWindow) :
    mirrorPlane z ∈ bigonWindow := by
  have h0 : (mirrorPlane z) 0 = -z 0 := by simp [mirrorPlane_apply]
  have h1 : (mirrorPlane z) 1 = z 1 := by simp [mirrorPlane_apply]
  show |(mirrorPlane z) 0| < 23 ∧ |(mirrorPlane z) 1| < 34
  rw [h0, h1, abs_neg]
  exact hz

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-! ### The slide -/

/-- **The finger is retracted.**  A link diagram which, in a smooth plane chart, is the picture
with a cut on the left and a pass on the right, the left cap and a finger, is isotopic to the
diagram which is the two caps in the chart and the same outside.  The image of the chart has to
contain the region `-13/2 ≤ x ≤ 22`, `|y| ≤ 2 roundedAbs (bigonGap x)`, in which the finger is
retracted. -/
theorem IsSurgery.exists_isotopic_bigonCaps [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hKe : ∀ w : EuclideanSpace ℝ (Fin 2), -13 / 2 ≤ w 0 → w 0 ≤ 22 → |w 1| ≤ 2 →
      bigonStraighten.symm w ∈ e.target)
    {Y Z : SurfaceDiagram B} (h : IsSurgery Y Z e (bigonMixed bigonCut bigonPass)) :
    ∃ E : SurfaceDiagram B, Z.IsotopicB E ∧ IsSurgery Y E e bigonCaps := by
  obtain ⟨G, θ, hG1, hG0, hGK, hθ, -, hθ₁, hθ₂, -, hG2, hG3⟩ := exists_slide
  have heS := he.transHomeomorph bigonStraighten contDiff_bigonStraighten
    contDiff_bigonStraighten_symm
  have hS : IsSurgery Y Z (e.transHomeomorph bigonStraighten)
      (bigonStraighten.symm ⁻¹' bigonMixed bigonCut bigonPass) :=
    h.congr rfl fun q _ => by
      show bigonStraighten.symm (bigonStraighten (e q)) ∈ bigonMixed bigonCut bigonPass ↔
        e q ∈ bigonMixed bigonCut bigonPass
      rw [bigonStraighten.symm_apply_apply]
  obtain ⟨E, hiso, hE⟩ := hS.exists_isotopic_of_chart hB heS (isCompact_plane_box (-13 / 2) 22 2)
    (fun w hw => hKe w hw.1 hw.2.1 hw.2.2) G hG1 hG0 (fun t x hx => hGK t x hx)
  refine ⟨E, hiso, hE.congr rfl fun q _ => ?_⟩
  show e q ∈ bigonCaps ↔ bigonStraighten (e q) ∈
    (fun x => (G (1, x)).2) '' (bigonStraighten.symm ⁻¹' bigonMixed bigonCut bigonPass)
  constructor
  · intro hq
    obtain ⟨⟨t, w⟩, htw'⟩ := G.surjective (1, bigonStraighten (e q))
    have htw : G (t, w) = (1, bigonStraighten (e q)) := htw'
    have ht : t = 1 := by
      have h1 := hG1 (t, w)
      rw [htw] at h1
      exact h1.symm
    subst ht
    refine ⟨w, ?_, by
      show (G (1, w)).2 = bigonStraighten (e q)
      rw [htw]⟩
    show bigonStraighten.symm w ∈ bigonMixed bigonCut bigonPass
    rw [← slide_mem_bigonCaps_iff G θ hθ hθ₁ hθ₂ hG2 (r := 3 / 2) (by norm_num) hG3 w, htw]
    show bigonStraighten.symm (bigonStraighten (e q)) ∈ bigonCaps
    rwa [bigonStraighten.symm_apply_apply]
  · rintro ⟨w, hw, hwq⟩
    have h1 := (slide_mem_bigonCaps_iff G θ hθ hθ₁ hθ₂ hG2 (r := 3 / 2) (by norm_num) hG3 w).2 hw
    rw [show (G (1, w)).2 = bigonStraighten (e q) from hwq,
      bigonStraighten.symm_apply_apply] at h1
    exact h1

/-- The mirror image of `Skein.SurfaceDiagram.IsSurgery.exists_isotopic_bigonCaps`: the picture
with a pass on the left and a cut on the right is isotopic to the two caps. -/
theorem IsSurgery.exists_isotopic_bigonCaps' [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hKe : ∀ w : EuclideanSpace ℝ (Fin 2), -13 / 2 ≤ w 0 → w 0 ≤ 22 → |w 1| ≤ 2 →
      mirrorPlane (bigonStraighten.symm w) ∈ e.target)
    {Y Z : SurfaceDiagram B} (h : IsSurgery Y Z e (bigonMixed bigonPass bigonCut)) :
    ∃ E : SurfaceDiagram B, Z.IsotopicB E ∧ IsSurgery Y E e bigonCaps := by
  have hem := he.transHomeomorph mirrorPlane contDiff_mirrorPlane
    (mirrorPlane_symm ▸ contDiff_mirrorPlane)
  have hm : IsSurgery Y Z (e.transHomeomorph mirrorPlane) (bigonMixed bigonCut bigonPass) :=
    h.congr rfl fun q _ => mirrorPlane_mem_bigonMixed_iff (e q)
  obtain ⟨E, hiso, hE⟩ := hm.exists_isotopic_bigonCaps hB hem
    (fun w h1 h2 h3 => hKe w h1 h2 h3)
  exact ⟨E, hiso, hE.congr rfl fun q _ => (mirrorPlane_mem_bigonCaps_iff (e q)).symm⟩

/-! ### The loop -/

/-- The loop of the model lies in the square `|x| ≤ 6`, `|y| ≤ 6`. -/
theorem abs_le_of_mem_bigonLoop {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bigonLoop) :
    |z 0| ≤ 6 ∧ |z 1| ≤ 6 := by
  refine ⟨hz.1.le, ?_⟩
  have h1 := abs_le_roundedAbs (z 1)
  have h2 := softAbs_nonneg (z 0)
  have h3 : 6 - softAbs (z 0) = roundedAbs (z 1) := hz.2
  linarith

/-- **The loop is removed.**  Of two link diagrams which, in a smooth plane chart whose image
contains the square `|x| ≤ 6`, `|y| ≤ 6`, are the cut and the two caps of the model, and which
are the same outside the chart, the second is the first with a loop removed; the loop bounds a
smooth disc. -/
theorem isLoopRemovalOf_bigon [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {T : Set F → Prop}
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hsq : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| ≤ 6 → |z 1| ≤ 6 → z ∈ e.target)
    {Y Z E : SurfaceDiagram B} (h : IsSurgery Y Z e bigonCut) (h' : IsSurgery Y E e bigonCaps) :
    IsLoopRemovalOf T Z E := by
  obtain ⟨Ξ, hΞ, hΞ', hsph, hball⟩ := exists_loop_chart
  have hloop : bigonLoop ⊆ e.target := fun z hz =>
    hsq z (abs_le_of_mem_bigonLoop hz).1 (abs_le_of_mem_bigonLoop hz).2
  set C : Set F := e.symm '' bigonLoop with hC
  have hCeq : C = e.source ∩ e ⁻¹' bigonLoop := e.symm_image_eq_source_inter_preimage hloop
  have hLoopEq : bigonLoop = Ξ.symm '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext z
    constructor
    · intro hz
      exact ⟨Ξ z, (hsph z).2 hz, Ξ.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hsph _).1 (by rwa [Ξ.apply_symm_apply])
  -- the loop bounds a smooth disc
  have hdisc : Surface.BoundsSmoothDisk C := by
    refine (Surface.boundsSmoothDisk_iff_exists_isSmoothChart C).2
      ⟨e.transHomeomorph Ξ, he.transHomeomorph Ξ hΞ hΞ', fun w hw => ?_, ?_⟩
    · have h1 := hball (Ξ.symm w) (by rwa [Ξ.apply_symm_apply])
      exact hsq _ h1.1 h1.2
    · rw [hC, hLoopEq, Set.image_image]
      rfl
  -- the loop is connected and closed
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 2)
  have hsc : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have hconn : IsPreconnected C := by
    rw [hC, hLoopEq]
    exact (hsc.isPreconnected.image _ Ξ.symm.continuous.continuousOn).image _
      (e.continuousOn_symm.mono (hLoopEq ▸ hloop))
  have hCc : IsClosed C := by
    rw [hC, hLoopEq]
    exact (((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image
      Ξ.symm.continuous).image_of_continuousOn
        (e.continuousOn_symm.mono (hLoopEq ▸ hloop))).isClosed
  -- the diagram with the cut is the loop and the diagram with the caps
  have hcar : Z.carrier = C ∪ E.carrier := by
    ext q
    by_cases hq : q ∈ e.source
    · rw [(h.1 q hq).1, bigonCut_eq, mem_union, mem_union, (h'.1 q hq).1, hCeq]
      simp only [mem_inter_iff, mem_preimage, hq, true_and]
      exact or_comm
    · rw [(h.2 q hq).1, mem_union, (h'.2 q hq).1, hCeq]
      simp only [mem_inter_iff, hq, false_and, false_or]
  have hdisj : Disjoint C E.carrier := by
    refine Set.disjoint_left.2 fun q hqC hqE => ?_
    rw [hCeq] at hqC
    exact Set.disjoint_left.1 disjoint_bigonCaps_bigonLoop ((h'.1 q hqC.1).1.1 hqE) hqC.2
  obtain ⟨w, hw⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hpC : e.symm (Ξ.symm w) ∈ C :=
    ⟨Ξ.symm w, (hsph _).1 (by rwa [Ξ.apply_symm_apply]), rfl⟩
  have hcomp : connectedComponentIn Z.carrier (e.symm (Ξ.symm w)) = C := by
    rw [hcar]
    exact connectedComponentIn_union_left hconn hCc E.isCompact_carrier.isClosed hdisj hpC
  refine ⟨e.symm (Ξ.symm w), by rw [hcar]; exact Or.inl hpC, by rw [hcomp]; exact hT C hdisc,
    ?_, ?_, ?_⟩
  · rw [hcomp]
    refine Set.disjoint_left.2 fun q hqC hqX => ?_
    rw [hCeq] at hqC
    exact (Z.mem_crossings_iff.1 hqX) (h.1 q hqC.1).2
  · rw [hcomp, hcar]
    ext q
    constructor
    · intro hq
      exact ⟨Or.inr hq, fun hqC => Set.disjoint_left.1 hdisj hqC hq⟩
    · rintro ⟨hq | hq, hn⟩
      · exact absurd hq hn
      · exact hq
  · funext q
    by_cases hq : q ∈ e.source
    · rw [(h'.1 q hq).2, (h.1 q hq).2]
    · rw [(h'.2 q hq).2, (h.2 q hq).2]

/-! ### The discs about the two crossings -/

/-- The open disc of radius `3` about the crossing `(6, 0)` lies to the right of `x = 3`. -/
theorem lt_of_mem_ball_right {z : EuclideanSpace ℝ (Fin 2)}
    (h : z ∈ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3) : 3 < z 0 := by
  rw [mem_ball_plane_iff (by norm_num)] at h
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (z 1), sq_nonneg (z 0 - 3)]

/-- The open disc of radius `3` about the crossing `(-6, 0)` lies to the left of `x = -3`. -/
theorem lt_of_mem_ball_left {z : EuclideanSpace ℝ (Fin 2)}
    (h : z ∈ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3) : z 0 < -3 := by
  rw [mem_ball_plane_iff (by norm_num)] at h
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (z 1), sq_nonneg (z 0 + 3)]

/-- Two surgeries in the discs about the two crossings of the model, the first with the state
`L` and the second with the state `R`, make up one surgery in the chart with the picture that is
`L` on the left and `R` on the right, if the diagram is the cross in the chart and marks nothing
away from the two discs. -/
theorem IsSurgery.bigonMixed [IsManifold (𝓡∂ 2) ∞ F] {Y X Z : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {L R : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      z ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 → (z ∈ L ↔ z ∈ bigonCross))
    (hR : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      z ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 → (z ∈ R ↔ z ∈ bigonCross))
    (hY : ∀ q ∈ e.source, e q ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      e q ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ Y.carrier ↔ e q ∈ bigonCross) ∧
        Y.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop))
    (h₁ : IsSurgery Y X (restrPreimage e (Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
      Metric.isOpen_ball) L)
    (h₂ : IsSurgery X Z (restrPreimage e (Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
      Metric.isOpen_ball) R) :
    IsSurgery Y Z e (bigonMixed L R) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · by_cases hq₂ : e q ∈ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3
    · have h := h₂.1 q ((mem_restrPreimage_source e Metric.isOpen_ball).2 ⟨hq, hq₂⟩)
      have hpos := lt_of_mem_ball_right hq₂
      refine ⟨h.1.trans ?_, h.2⟩
      show e q ∈ R ↔ (e q 0 < 0 ∧ e q ∈ L) ∨ (0 ≤ e q 0 ∧ e q ∈ R)
      constructor
      · intro h'
        exact Or.inr ⟨by linarith, h'⟩
      · rintro (⟨h', -⟩ | ⟨-, h'⟩)
        · exact absurd h' (by linarith)
        · exact h'
    · have hZ := h₂.2 q fun h' => hq₂ ((mem_restrPreimage_source e Metric.isOpen_ball).1 h').2
      by_cases hq₁ : e q ∈ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3
      · have h := h₁.1 q ((mem_restrPreimage_source e Metric.isOpen_ball).2 ⟨hq, hq₁⟩)
        have hneg := lt_of_mem_ball_left hq₁
        refine ⟨hZ.1.trans (h.1.trans ?_), hZ.2.trans h.2⟩
        show e q ∈ L ↔ (e q 0 < 0 ∧ e q ∈ L) ∨ (0 ≤ e q 0 ∧ e q ∈ R)
        constructor
        · intro h'
          exact Or.inl ⟨by linarith, h'⟩
        · rintro (⟨-, h'⟩ | ⟨h', -⟩)
          · exact h'
          · exact absurd h' (by linarith)
      · have hX := h₁.2 q fun h' =>
          hq₁ ((mem_restrPreimage_source e Metric.isOpen_ball).1 h').2
        have hYq := hY q hq hq₁ hq₂
        refine ⟨hZ.1.trans (hX.1.trans (hYq.1.trans ?_)), hZ.2.trans (hX.2.trans hYq.2)⟩
        show e q ∈ bigonCross ↔ (e q 0 < 0 ∧ e q ∈ L) ∨ (0 ≤ e q 0 ∧ e q ∈ R)
        rw [hL _ hq₁ hq₂, hR _ hq₁ hq₂]
        constructor
        · intro h'
          rcases lt_or_ge (e q 0) 0 with h0 | h0
          · exact Or.inl ⟨h0, h'⟩
          · exact Or.inr ⟨h0, h'⟩
        · rintro (⟨-, h'⟩ | ⟨-, h'⟩) <;> exact h'
  · have hZ := h₂.2 q fun h' => hq ((mem_restrPreimage_source e Metric.isOpen_ball).1 h').1
    have hX := h₁.2 q fun h' => hq ((mem_restrPreimage_source e Metric.isOpen_ball).1 h').1
    exact ⟨hZ.1.trans hX.1, hZ.2.trans hX.2⟩

/-! ### The pictures of the kink -/

/-- On the open left half-plane a mixed picture is its left state. -/
theorem mem_bigonMixed_iff_of_neg {L R : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (h : z 0 < 0) : z ∈ bigonMixed L R ↔ z ∈ L :=
  ⟨fun h' => h'.elim (fun h'' => h''.2) fun h'' => absurd h''.1 (not_le.2 h),
    fun h' => Or.inl ⟨h, h'⟩⟩

/-- On the closed right half-plane a mixed picture is its right state. -/
theorem mem_bigonMixed_iff_of_nonneg {L R : Set (EuclideanSpace ℝ (Fin 2))}
    {z : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ z 0) : z ∈ bigonMixed L R ↔ z ∈ R :=
  ⟨fun h' => h'.elim (fun h'' => absurd h''.1 (not_lt.2 h)) fun h'' => h''.2,
    fun h' => Or.inr ⟨h, h'⟩⟩

/-- Away from the crossing `(6, 0)` the kink, a cut on the left and the cross on the right, is
the cut, and it is the picture with a cut on the left and a pass on the right. -/
theorem mem_bigonMixed_cut_cross_iff {z : EuclideanSpace ℝ (Fin 2)}
    (h₂ : z ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3) :
    (z ∈ bigonMixed bigonCut bigonCross ↔ z ∈ bigonCut) ∧
      (z ∈ bigonMixed bigonCut bigonCross ↔ z ∈ bigonMixed bigonCut bigonPass) := by
  rcases lt_or_ge (z 0) 0 with h | h
  · exact ⟨mem_bigonMixed_iff_of_neg h,
      (mem_bigonMixed_iff_of_neg h).trans (mem_bigonMixed_iff_of_neg h).symm⟩
  · have h₁ : z ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 := fun h' => by
      linarith [lt_of_mem_ball_left h']
    have h3 := mem_bigonCut_iff_of_notMem_ball h₁ h₂
    exact ⟨(mem_bigonMixed_iff_of_nonneg h).trans h3.1.symm, (mem_bigonMixed_iff_of_nonneg h).trans
      (h3.2.symm.trans (mem_bigonMixed_iff_of_nonneg h).symm)⟩

/-- The picture with a cut on the left and a pass on the right is a smooth graph near each of
its points. -/
theorem isGraphAt_bigonMixed_cut_pass {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ bigonMixed bigonCut bigonPass) : IsGraphAt (bigonMixed bigonCut bigonPass) z :=
  isGraphAt_bigonMixed (fun _ hw => mem_bigonCut_iff_of_abs_lt hw)
    (fun _ hw => mem_bigonPass_iff_of_abs_lt hw) hz
    (fun h0 => isGraphAt_bigonCut ((mem_bigonMixed_iff_of_neg h0).1 hz))
    (fun h0 => isGraphAt_bigonPass ((mem_bigonMixed_iff_of_nonneg h0.le).1 hz))

/-- The window of the model kink: the open rectangle `-7 < x < 23`, `|y| < 34`. -/
def bigonKinkWindow : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | -7 < z 0 ∧ z 0 < 23 ∧ |z 1| < 34}

/-- The window of the kink is open. -/
theorem isOpen_bigonKinkWindow : IsOpen bigonKinkWindow :=
  (isOpen_lt continuous_const (continuous_plane_apply 0)).inter
    ((isOpen_lt (continuous_plane_apply 0) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_plane_apply 1)) continuous_const))

/-! ### Diagrams that are a model picture in a chart -/

/-- A diagram which is the cross of the model in a chart marks nothing away from the two
crossings. -/
theorem mark_eq_false_of_bigonCross [IsManifold (𝓡∂ 2) ∞ F] {D' : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hD' : ∀ q ∈ e.source, (q ∈ D'.carrier ↔ e q ∈ bigonCross)) {q : F} (hq : q ∈ e.source)
    (h₁ : e q ≠ !₂[-6, 0]) (h₂ : e q ≠ !₂[6, 0]) :
    D'.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
  mark_eq_false_of_isGraphAt D' he hq isOpen_univ (mem_univ _) (fun x hx _ => hD' x hx)
    fun h => isGraphAt_bigonCross h h₁ h₂

/-- A diagram which is the kink of the model in a chart marks nothing away from the crossing. -/
theorem mark_eq_false_of_bigonKink [IsManifold (𝓡∂ 2) ∞ F] {K : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hK : ∀ q ∈ e.source, (q ∈ K.carrier ↔ e q ∈ bigonMixed bigonCut bigonCross)) {q : F}
    (hq : q ∈ e.source) (h₂ : e q ≠ !₂[6, 0]) :
    K.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
  mark_eq_false_of_isGraphAt K he hq isOpen_univ (mem_univ _) (fun x hx _ => hK x hx) fun h =>
    isGraphAt_bigonMixed (fun _ hw => mem_bigonCut_iff_of_abs_lt hw) (fun _ _ => Iff.rfl) h
      (fun h0 => isGraphAt_bigonCut ((mem_bigonMixed_iff_of_neg h0).1 h))
      (fun h0 => isGraphAt_bigonCross ((mem_bigonMixed_iff_of_nonneg h0.le).1 h)
        (fun h' => by rw [h'] at h0; norm_num at h0) h₂)

/-- A link diagram which, in an open part of a smooth plane chart, is a picture that is a smooth
graph near each of its points, and which is another diagram outside, is the result of the
surgery of the other diagram in that part of the chart with the picture. -/
theorem isSurgery_restrPreimage_of_isGraphAt [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : ∀ q ∈ e.source, e q ∈ U → (q ∈ D.carrier ↔ e q ∈ P))
    (hg : ∀ z ∈ U, z ∈ P → IsGraphAt P z)
    (hoff : ∀ q, (q ∈ e.source → e q ∉ U) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    IsSurgery D' D (restrPreimage e U hU) P := by
  refine ⟨fun q hq => ?_, fun q hq => hoff q fun h hU' =>
    hq ((mem_restrPreimage_source e hU).2 ⟨h, hU'⟩)⟩
  obtain ⟨hq1, hq2⟩ := (mem_restrPreimage_source e hU).1 hq
  exact ⟨hD q hq1 hq2, mark_eq_false_of_isGraphAt D he hq1 hU hq2 hD (hg _ hq2)⟩

end SurfaceDiagram

/-! ### The two crossings of the model -/

section Crossings

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  [T2Space F] (T : Set F → Prop) (R : Type*) [CommRing R] (A : Rˣ)

/-- The Kauffman relation at the left crossing `(-6, 0)` of the model. -/
theorem LoopSkein.exists_isSurgery_bigon_left [IsManifold (𝓡∂ 2) ∞ F] {X : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hball : Metric.closedBall (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target)
    (hX : ∀ q ∈ e.source, e q ∈ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ X.carrier ↔ e q ∈ bigonCross))
    (hm : X.mark (e.symm !₂[-6, 0]) =
      ((fun q => 0 < κ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[-6, 0])) Prop)) :
    ∃ Xc Xp : SurfaceDiagram B,
      IsSurgery X Xc (restrPreimage e (Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball) bigonCut ∧
      IsSurgery X Xp (restrPreimage e (Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball) bigonPass ∧
      LoopSkein.mk T R A X =
        (if κ = 1 then (A : R) else ((A⁻¹ : Rˣ) : R)) • LoopSkein.mk T R A Xc +
          (if κ = 1 then ((A⁻¹ : Rˣ) : R) else (A : R)) • LoopSkein.mk T R A Xp := by
  have key := LoopSkein.exists_isSurgery_bigon T R A (X := X) he (s := -1) (κ := κ)
    (by norm_num) hκ
  rw [show (6 : ℝ) * -1 = -6 by norm_num] at key
  exact key hball hX hm

/-- The Kauffman relation at the right crossing `(6, 0)` of the model. -/
theorem LoopSkein.exists_isSurgery_bigon_right [IsManifold (𝓡∂ 2) ∞ F] {X : SurfaceDiagram B}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hball : Metric.closedBall (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target)
    (hX : ∀ q ∈ e.source, e q ∈ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ X.carrier ↔ e q ∈ bigonCross))
    (hm : X.mark (e.symm !₂[6, 0]) =
      ((fun q => 0 < κ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop)) :
    ∃ Xc Xp : SurfaceDiagram B,
      IsSurgery X Xc (restrPreimage e (Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball) bigonCut ∧
      IsSurgery X Xp (restrPreimage e (Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball) bigonPass ∧
      LoopSkein.mk T R A X =
        (if κ = 1 then (A : R) else ((A⁻¹ : Rˣ) : R)) • LoopSkein.mk T R A Xc +
          (if κ = 1 then ((A⁻¹ : Rˣ) : R) else (A : R)) • LoopSkein.mk T R A Xp := by
  have key := LoopSkein.exists_isSurgery_bigon T R A (X := X) he (s := 1) (κ := κ)
    (by norm_num) hκ
  rw [show (6 : ℝ) * 1 = 6 by norm_num] at key
  exact key hball hX hm

end Crossings

/-! ### The second Reidemeister move -/

section Models

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {T : Set F → Prop} (R : Type*) [CommRing R] (A : Rˣ)

/-- **The second Reidemeister move**, in a chart.  A link diagram which, in a smooth plane chart
whose image contains the window, is the cross of the model, with marks of opposite types at the
two crossings, has the same class as the diagram which is the pass in the chart and the same
outside. -/
theorem LoopSkein.exists_isSurgery_bigonPass (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonWindow ⊆ e.target) {D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, (q ∈ D'.carrier ↔ e q ∈ bigonCross))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[-6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[-6, 0])) Prop))
    (hm₂ : D'.mark (e.symm !₂[6, 0]) =
      ((fun q => δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop)) :
    ∃ D : SurfaceDiagram B, IsSurgery D' D e bigonPass ∧
      LoopSkein.mk T R A D' = LoopSkein.mk T R A D := by
  -- the regions of the chart
  have hball₁ : Metric.closedBall (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target :=
    (closedBall_subset_bigonWindow (by norm_num)).trans hW
  have hball₂ : Metric.closedBall (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target :=
    (closedBall_subset_bigonWindow (by norm_num)).trans hW
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| ≤ 6 → |z 1| ≤ 6 → z ∈ e.target :=
    fun z h0 h1 => hW ⟨lt_of_le_of_lt h0 (by norm_num), lt_of_le_of_lt h1 (by norm_num)⟩
  have hKe : ∀ w : EuclideanSpace ℝ (Fin 2), -13 / 2 ≤ w 0 → w 0 ≤ 22 → |w 1| ≤ 2 →
      bigonStraighten.symm w ∈ e.target :=
    fun w h1 h2 h3 => hW (bigonStraighten_symm_mem_bigonWindow ⟨h1, h2, h3⟩)
  have hKe' : ∀ w : EuclideanSpace ℝ (Fin 2), -13 / 2 ≤ w 0 → w 0 ≤ 22 → |w 1| ≤ 2 →
      mirrorPlane (bigonStraighten.symm w) ∈ e.target :=
    fun w h1 h2 h3 =>
      hW (mirrorPlane_mem_bigonWindow (bigonStraighten_symm_mem_bigonWindow ⟨h1, h2, h3⟩))
  have hc₁ : (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 := Metric.mem_ball_self (by norm_num)
  have hc₂ : (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 := Metric.mem_ball_self (by norm_num)
  -- the diagram away from the two discs
  have hY : ∀ q ∈ e.source, e q ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      e q ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      (q ∈ D'.carrier ↔ e q ∈ bigonCross) ∧
        D'.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
    fun q hq h₁ h₂ => ⟨hD' q hq, mark_eq_false_of_bigonCross he hD' hq
      (fun h => h₁ (h ▸ hc₁)) (fun h => h₂ (h ▸ hc₂))⟩
  -- the two discs are disjoint
  have hdisj : ∀ q, q ∈ e.source → e q ∈ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      q ∉ (restrPreimage e (Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3)
        Metric.isOpen_ball).source := by
    intro q _ h2 h1
    have h3 := lt_of_mem_ball_left ((mem_restrPreimage_source e Metric.isOpen_ball).1 h1).2
    have h4 := lt_of_mem_ball_right h2
    linarith
  have hsrc₂ : e.symm !₂[6, 0] ∈ e.source := e.map_target (hball₂ (Metric.mem_closedBall_self
    (by norm_num)))
  have hec₂ : e (e.symm !₂[6, 0]) = !₂[6, 0] := e.right_inv (hball₂ (Metric.mem_closedBall_self
    (by norm_num)))
  have hc₂' : e (e.symm !₂[6, 0]) ∈ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 := by
    rw [hec₂]
    exact hc₂
  -- the sign at the right crossing
  have hδ' : -δ = 1 ∨ -δ = -1 := by
    rcases hδ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hfun : (fun q => δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) < 0 : F → Prop) =
      fun q => 0 < -δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) :=
    funext fun q => propext (by rw [neg_mul, neg_pos])
  -- the left crossing
  obtain ⟨Xc, Xp, hXc, hXp, hrel⟩ := LoopSkein.exists_isSurgery_bigon_left T R A he hδ hball₁
    (fun q hq _ => hD' q hq) hm₁
  -- the right crossing, after the cut at the left crossing
  obtain ⟨CC, CP, hCC, hCP, hrelC⟩ := LoopSkein.exists_isSurgery_bigon_right T R A (X := Xc) he
    hδ' hball₂ (fun q hq h2 => ((hXc.2 q (hdisj q hq h2)).1).trans (hD' q hq))
    (by rw [(hXc.2 _ (hdisj _ hsrc₂ hc₂')).2, hm₂, hfun])
  -- the right crossing, after the pass at the left crossing
  obtain ⟨PC, PP, hPC, hPP, hrelP⟩ := LoopSkein.exists_isSurgery_bigon_right T R A (X := Xp) he
    hδ' hball₂ (fun q hq h2 => ((hXp.2 q (hdisj q hq h2)).1).trans (hD' q hq))
    (by rw [(hXp.2 _ (hdisj _ hsrc₂ hc₂')).2, hm₂, hfun])
  -- the four pictures, in the chart
  have hcut : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      z ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 → (z ∈ bigonCut ↔ z ∈ bigonCross) :=
    fun z h₁ h₂ => (mem_bigonCut_iff_of_notMem_ball h₁ h₂).1
  have hpass : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∉ Metric.ball (!₂[-6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      z ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 → (z ∈ bigonPass ↔ z ∈ bigonCross) :=
    fun z h₁ h₂ => (mem_bigonCut_iff_of_notMem_ball h₁ h₂).2
  have hCC' : IsSurgery D' CC e bigonCut := by
    have h := IsSurgery.bigonMixed hcut hcut hY hXc hCC
    rwa [bigonMixed_self] at h
  have hCP' : IsSurgery D' CP e (bigonMixed bigonCut bigonPass) :=
    IsSurgery.bigonMixed hcut hpass hY hXc hCP
  have hPC' : IsSurgery D' PC e (bigonMixed bigonPass bigonCut) :=
    IsSurgery.bigonMixed hpass hcut hY hXp hPC
  have hPP' : IsSurgery D' PP e bigonPass := by
    have h := IsSurgery.bigonMixed hpass hpass hY hXp hPP
    rwa [bigonMixed_self] at h
  -- the slides and the loop
  obtain ⟨E, hisoE, hE⟩ := hCP'.exists_isotopic_bigonCaps hB he hKe
  obtain ⟨E', hisoE', hE'⟩ := hPC'.exists_isotopic_bigonCaps' hB he hKe'
  obtain rfl : E = E' := hE.unique hE'
  have hloop := LoopSkein.mk_eq_of_isLoopRemovalOf T R A (isLoopRemovalOf_bigon hT he hsq hCC' hE)
  refine ⟨PP, hPP', ?_⟩
  rw [hrel, hrelC, hrelP, hloop, LoopSkein.mk_eq_of_isotopic T R A hisoE,
    LoopSkein.mk_eq_of_isotopic T R A hisoE']
  have h1 : ¬ (-1 : ℝ) = 1 := by norm_num
  have h2 : - (-1 : ℝ) = 1 := neg_neg 1
  rcases hδ with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, if_neg h1, if_neg h1]
    exact bigon_smul_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) rfl _ _
  · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
    exact bigon_smul_eq (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      (by rw [add_comm]) _ _

/-- **The second Reidemeister move**, in the window of a chart.  Let `e` be smooth plane
coordinates whose image contains the window `|x| < 23`, `|y| < 34`, and let the link diagram
`D'` be, in the window, the union of the graphs of `bigonGap` and of `-bigonGap`, which cross at
`(-6, 0)` and at `(6, 0)`, with marks of opposite types at the two crossings (the same strand is
over at both).  Then `D'` has the same class as the diagram which, in the window, is the union
of the two disjoint graphs of `roundedAbs ∘ bigonGap` and of its negative, with no mark, and
which is `D'` outside the window. -/
theorem LoopSkein.exists_isSurgery_bigonPass_window (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonWindow ⊆ e.target) {D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, e q ∈ bigonWindow → (q ∈ D'.carrier ↔ |e q 1| = |bigonGap (e q 0)|))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[-6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[-6, 0])) Prop))
    (hm₂ : D'.mark (e.symm !₂[6, 0]) =
      ((fun q => δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop)) :
    ∃ D : SurfaceDiagram B,
      IsSurgery D' D (restrPreimage e bigonWindow isOpen_bigonWindow) bigonPass ∧
        LoopSkein.mk T R A D' = LoopSkein.mk T R A D :=
  LoopSkein.exists_isSurgery_bigonPass R A hB hT (he.restrPreimage isOpen_bigonWindow)
    (fun _ hz => mem_restrPreimage_target e isOpen_bigonWindow (hW hz) hz)
    (fun q hq => hD' q ((mem_restrPreimage_source e isOpen_bigonWindow).1 hq).1
      ((mem_restrPreimage_source e isOpen_bigonWindow).1 hq).2) hδ hm₁ hm₂

/-- **The second Reidemeister move.**  Let `e` be smooth plane coordinates whose image contains
the window `|x| < 23`, `|y| < 34`.  In the window let `D'` be the union of the graphs of
`bigonGap` and of `-bigonGap`, which cross at `(-6, 0)` and at `(6, 0)`, with marks of opposite
types at the two crossings (the same strand is over at both); let `D` be, in the window, the
union of the two disjoint graphs of `roundedAbs ∘ bigonGap` and of its negative, and coincide
with `D'` outside.  Then `D'` and `D` have the same class. -/
theorem LoopSkein.mk_eq_of_bigon (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonWindow ⊆ e.target) {D D' : SurfaceDiagram B}
    (hD' : ∀ q ∈ e.source, e q ∈ bigonWindow → (q ∈ D'.carrier ↔ |e q 1| = |bigonGap (e q 0)|))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm₁ : D'.mark (e.symm !₂[-6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[-6, 0])) Prop))
    (hm₂ : D'.mark (e.symm !₂[6, 0]) =
      ((fun q => δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) < 0 : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop))
    (hD : ∀ q ∈ e.source, e q ∈ bigonWindow →
      (q ∈ D.carrier ↔ |e q 1| = roundedAbs (bigonGap (e q 0))))
    (hoff : ∀ q, (q ∈ e.source → e q ∉ bigonWindow) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q) :
    LoopSkein.mk T R A D' = LoopSkein.mk T R A D := by
  obtain ⟨D₀, hD₀, h⟩ :=
    LoopSkein.exists_isSurgery_bigonPass_window R A hB hT he hW hD' hδ hm₁ hm₂
  rw [h, hD₀.unique (isSurgery_restrPreimage_of_isGraphAt he isOpen_bigonWindow hD
    (fun z _ hz => isGraphAt_bigonPass hz) hoff)]

end Models

/-! ### The kink -/

section Kink

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {T : Set F → Prop} (R : Type*) [CommRing R] (A : Rˣ)

/-- **A kink**, in a chart.  A link diagram which, in a smooth plane chart whose image contains
the window of the kink, is the kink of the model, a cut on the left and the cross on the right,
has the class of the diagram which is a cut on the left and a pass on the right in the chart and
the same outside, times `-A³` if the marked corners at the crossing are those containing the
vertical direction (`δ = 1`), and times `-A⁻³` if they contain the horizontal direction
(`δ = -1`). -/
theorem LoopSkein.exists_isSurgery_kink (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonKinkWindow ⊆ e.target) {K : SurfaceDiagram B}
    (hK : ∀ q ∈ e.source, (q ∈ K.carrier ↔ e q ∈ bigonMixed bigonCut bigonCross))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm : K.mark (e.symm !₂[6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop)) :
    ∃ D : SurfaceDiagram B, IsSurgery K D e (bigonMixed bigonCut bigonPass) ∧
      LoopSkein.mk T R A K =
        (if δ = 1 then -((A : R) ^ 3) else -(((A⁻¹ : Rˣ) : R) ^ 3)) • LoopSkein.mk T R A D := by
  -- the regions of the chart
  have hball₂ : Metric.closedBall (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 ⊆ e.target := by
    intro z hz
    obtain ⟨h0, h1⟩ := abs_le_of_mem_closedBall_plane (by norm_num) hz
    rw [abs_le] at h0
    exact hW ⟨by linarith, by linarith, lt_of_le_of_lt h1 (by norm_num)⟩
  have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| ≤ 6 → |z 1| ≤ 6 → z ∈ e.target :=
    fun z h0 h1 => hW ⟨by linarith [(abs_le.1 h0).1], by linarith [(abs_le.1 h0).2],
      lt_of_le_of_lt h1 (by norm_num)⟩
  have hKe : ∀ w : EuclideanSpace ℝ (Fin 2), -13 / 2 ≤ w 0 → w 0 ≤ 22 → |w 1| ≤ 2 →
      bigonStraighten.symm w ∈ e.target := by
    intro w h1 h2 h3
    have h4 := bigonStraighten_symm_mem_bigonWindow ⟨h1, h2, h3⟩
    have h5 : (bigonStraighten.symm w) 0 = w 0 := by
      rw [bigonStraighten_symm_apply]
      simp
    exact hW ⟨by rw [h5]; linarith, (abs_lt.1 h4.1).2, h4.2⟩
  have hc₂ : (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 := Metric.mem_ball_self (by norm_num)
  -- the diagram away from the disc
  have hY : ∀ q ∈ e.source, e q ∉ Metric.ball (!₂[6, 0] : EuclideanSpace ℝ (Fin 2)) 3 →
      K.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
    fun q hq h₂ => mark_eq_false_of_bigonKink he hK hq fun h => h₂ (h ▸ hc₂)
  -- the crossing
  obtain ⟨Kc, Kp, hKc, hKp, hrel⟩ := LoopSkein.exists_isSurgery_bigon_right T R A he hδ hball₂
    (fun q hq h2 => (hK q hq).trans
      (mem_bigonMixed_iff_of_nonneg (by linarith [lt_of_mem_ball_right h2]))) hm
  have hKc' : IsSurgery K Kc e bigonCut := hKc.of_restrPreimage (fun z _ => Iff.rfl)
    fun q hq h₂ => ⟨(hK q hq).trans (mem_bigonMixed_cut_cross_iff h₂).1, hY q hq h₂⟩
  have hKp' : IsSurgery K Kp e (bigonMixed bigonCut bigonPass) := hKp.of_restrPreimage
    (fun z hz => mem_bigonMixed_iff_of_nonneg (by linarith [lt_of_mem_ball_right hz]))
    fun q hq h₂ => ⟨(hK q hq).trans (mem_bigonMixed_cut_cross_iff h₂).2, hY q hq h₂⟩
  -- the slide and the loop
  obtain ⟨E, hisoE, hE⟩ := hKp'.exists_isotopic_bigonCaps hB he hKe
  have hloop := LoopSkein.mk_eq_of_isLoopRemovalOf T R A (isLoopRemovalOf_bigon hT he hsq hKc' hE)
  refine ⟨Kp, hKp', ?_⟩
  rw [hrel, hloop, LoopSkein.mk_eq_of_isotopic T R A hisoE]
  have h1 : ¬ (-1 : ℝ) = 1 := by norm_num
  rcases hδ with rfl | rfl
  · rw [if_pos rfl, if_pos rfl, if_pos rfl]
    exact kink_smul_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) rfl _
  · rw [if_neg h1, if_neg h1, if_neg h1]
    exact kink_smul_eq (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      (by rw [add_comm]) _

/-- **A kink**, in the window of a chart.  Let `e` be smooth plane coordinates whose image
contains the window `-7 < x < 23`, `|y| < 34`, and let the link diagram `K` be, in the window:
on the left half `x < 0` the rounded corner `|bigonGap x| = roundedAbs y`, the tip of the kink
through `(-5, 0)`; on the right half `0 ≤ x` the graphs of `bigonGap` and of `-bigonGap`, which
cross at `(6, 0)`.  Then the class of `K` is `-A³` or `-A⁻³`, as the marked corners of `K` at
the crossing contain the vertical direction (`δ = 1`) or the horizontal direction (`δ = -1`),
times the class of the diagram which, in the window, has the same left half and on the right
half the two disjoint graphs of `roundedAbs ∘ bigonGap` and of its negative, with no mark, and
which is `K` outside the window. -/
theorem LoopSkein.exists_isSurgery_kink_window (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonKinkWindow ⊆ e.target) {K : SurfaceDiagram B}
    (hK : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ K.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = |bigonGap (e q 0)|)))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm : K.mark (e.symm !₂[6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop)) :
    ∃ D : SurfaceDiagram B,
      IsSurgery K D (restrPreimage e bigonKinkWindow isOpen_bigonKinkWindow)
        (bigonMixed bigonCut bigonPass) ∧
      LoopSkein.mk T R A K =
        (if δ = 1 then -((A : R) ^ 3) else -(((A⁻¹ : Rˣ) : R) ^ 3)) • LoopSkein.mk T R A D :=
  LoopSkein.exists_isSurgery_kink R A hB hT (he.restrPreimage isOpen_bigonKinkWindow)
    (fun _ hz => mem_restrPreimage_target e isOpen_bigonKinkWindow (hW hz) hz)
    (fun q hq => hK q ((mem_restrPreimage_source e isOpen_bigonKinkWindow).1 hq).1
      ((mem_restrPreimage_source e isOpen_bigonKinkWindow).1 hq).2) hδ hm

/-- **A kink.**  Let `e` be smooth plane coordinates whose image contains the window
`-7 < x < 23`, `|y| < 34`.  In the window let `K` be: on the left half `x < 0` the rounded
corner `|bigonGap x| = roundedAbs y`, the tip of the kink through `(-5, 0)`; on the right half
`0 ≤ x` the graphs of `bigonGap` and of `-bigonGap`, which cross at `(6, 0)`; let `D` have the
same left half and on the right half the two disjoint graphs of `roundedAbs ∘ bigonGap` and of
its negative, and coincide with `K` outside the window.  Then the class of `K` is `-A³` times
the class of `D` if the marked corners of `K` at the crossing are those containing the vertical
direction (`δ = 1`), and `-A⁻³` times it if they contain the horizontal direction
(`δ = -1`). -/
theorem LoopSkein.mk_eq_of_kink (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    (hW : bigonKinkWindow ⊆ e.target) {D K : SurfaceDiagram B}
    (hK : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ K.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = |bigonGap (e q 0)|)))
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hm : K.mark (e.symm !₂[6, 0]) =
      ((fun q => 0 < δ * (e q 1 ^ 2 - bigonGap (e q 0) ^ 2) : F → Prop) :
        Filter.Germ (𝓝 (e.symm !₂[6, 0])) Prop))
    (hD : ∀ q ∈ e.source, e q ∈ bigonKinkWindow →
      (q ∈ D.carrier ↔ (e q 0 < 0 ∧ |bigonGap (e q 0)| = roundedAbs (e q 1)) ∨
        (0 ≤ e q 0 ∧ |e q 1| = roundedAbs (bigonGap (e q 0)))))
    (hoff : ∀ q, (q ∈ e.source → e q ∉ bigonKinkWindow) →
      (q ∈ D.carrier ↔ q ∈ K.carrier) ∧ D.mark q = K.mark q) :
    LoopSkein.mk T R A K =
      (if δ = 1 then -((A : R) ^ 3) else -(((A⁻¹ : Rˣ) : R) ^ 3)) • LoopSkein.mk T R A D := by
  obtain ⟨D₀, hD₀, h⟩ := LoopSkein.exists_isSurgery_kink_window R A hB hT he hW hK hδ hm
  rw [h, hD₀.unique (isSurgery_restrPreimage_of_isGraphAt he isOpen_bigonKinkWindow hD
    (fun z _ hz => isGraphAt_bigonMixed_cut_pass hz) hoff)]

end Kink

end Skein
