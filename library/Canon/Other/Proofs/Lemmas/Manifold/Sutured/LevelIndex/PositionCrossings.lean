import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.FreeBigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SurfaceDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Parallel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PositionRounds
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.PositionedAt
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.RadialIn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.DiscSuture

/-!
# Crossings and trivial curves of a level in position

A level without bigons with the sutures that are not filled crosses each of them least. If it also
has no bigon with the rim away from the circles parallel to filled sutures, and runs from these
circles to filled sutures, its trivial curves bound discs free of sutures and rim. In a window the
middle levels run so.

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.minCrossing_eq`
* `Canon.Sutured.Piece.exists_clean_disc`
* `Canon.Sutured.IsRadialIn.exists_filled_mem_component`
* `Canon.Sutured.IsPositionedAt.crossing_eq`, `Canon.Sutured.IsPositionedAt.trivial_clean`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable {P : Piece N} {z : N → ℝ} {r : ℝ} {φ : N → ℂ} {c : Set N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The curves of a regular level are a curve system. -/
theorem IsRegularLevel.isCurve (hl : P.IsRegularLevel z r) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) :
    P.IsCurve (P.edge ∩ z ⁻¹' {r}) := by
  simpa using isCurve_levels (L := {r}) hz (by simpa using hl)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A set of zeros of `q` on the edge is crossed by a level transversal to it. -/
private theorem crosses_level {A : Set N} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hA : ∀ x ∈ A, z x = r → ∃ (q : N → ℝ) (U : Set N), IsOpen U ∧ x ∈ U ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ A ∩ U = P.edge ∩ U ∩ q ⁻¹' {0} ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, q y, z y)) x)) :
    P.Crosses A (P.edge ∩ z ⁻¹' {r}) := by
  simpa using crosses_levels (L := {r}) hz (by simpa using hA)

omit [T2Space N] in
/-- The curves of a level that crosses the sutures transversally cross those not filled. -/
theorem crosses_sutures_level (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    P.Crosses (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}) :=
  crosses_level hz fun x hx hzx =>
    ⟨P.sign, P.filledᶜ, P.isClosed_filled.isOpen_compl, hx.2, P.contMDiff_sign,
      Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.2⟩, h.1.2⟩, h.1.2⟩⟩, hst x hx.1.1 hx.1.2 hzx⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The curves of a level that crosses the rim of a sheet transversally cross it. -/
theorem crosses_rim_level (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hrt : ∀ x, P.height x = 0 → φ x = 1 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x)) :
    P.Crosses (P.rim φ) (P.edge ∩ z ⁻¹' {r}) :=
  crosses_level hz fun x hx hzx =>
    ⟨fun y => (φ y).im, {y | 0 < (φ y).re},
      isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous),
      by show 0 < (φ x).re; simp [hx.2], hφ.contMDiff_im,
      Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, by simp [h.1.2]⟩,
        fun h => ⟨⟨h.1.1, hφ.eq_one_of_im_eq_zero h.1.1.ge h.2 (le_of_lt h.1.2)⟩, h.1.2⟩⟩,
      hrt x hx.1 hx.2 hzx⟩

/-- Without bigons between the level and the sutures that are not filled a curve of the level
crosses the sutures least. -/
theorem IsRegularLevel.minCrossing_eq [SigmaCompactSpace N] (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    (hc : c ∈ P.levelCurves z r) : P.minCrossing c = (c ∩ P.sutures).ncard := by
  have hsub : c ⊆ P.edge ∩ z ⁻¹' {r} := Pattern.subset_of_mem_curves _ hc
  obtain ⟨γ, hγi, hγr⟩ := hl.exists_circle hz hc
  have hce : c ⊆ P.edge := hsub.trans inter_subset_left
  -- the level crosses the sutures finitely often
  have hcr : P.Crosses P.sutures (P.edge ∩ z ⁻¹' {r}) := crosses_level hz fun x hx hzx =>
    ⟨P.sign, univ, isOpen_univ, mem_univ x, P.contMDiff_sign, by ext; simp [sutures, edge],
      hst x hx.1 hx.2 hzx⟩
  have hfin : (c ∩ P.sutures).Finite :=
    (finite_inter P.isCurve_sutures (hl.isCurve hz) hcr).subset fun x hx => ⟨hx.2, hsub hx.1⟩
  refine (P.pattern.minCrossing_le_ncard_inter hγi hγr hce hfin).antisymm ?_
  have hγfin : (γ ⁻¹' P.pattern.sutures).Finite :=
    Finite.of_finite_image (f := γ) (hfin.subset (by
      rw [← hγr, inter_comm, image_preimage_eq_inter_range]; rfl)) hγi.injOn
  obtain ⟨δ, hδ, hδfin, hδn⟩ := Pattern.exists_isMoved_minCrossing
    (Pattern.isMoved_self hγi hγr hce) hγfin
  rw [← hδn]
  exact ncard_le_of_isMovedCurve hz hst
    (fun f hf hfU hu hlow => hno ⟨f, ⟨hf, hu, hlow⟩, hfU⟩) hsub hδ hδfin

/-- A trivial curve of a level in position bounds a disc free of sutures and rim. -/
theorem exists_clean_disc
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hφ : P.IsSheet φ)
    (hst : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hrt : ∀ x, P.height x = 0 → φ x = 1 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x))
    (hs₀ : NoTrivialCircle (P.edge \ P.filled) (P.sutures \ P.filled))
    (hr₀ : NoTrivialCircle (P.edge \ P.filled) (P.rim φ))
    (hsut : ¬ HasBigon (P.edge \ P.filled) (P.sutures \ P.filled) (P.edge ∩ z ⁻¹' {r}))
    (hrim : ¬ HasBigon (P.edge \ P.filled) (P.rim φ \ {x | P.IsParallelToFilled φ x})
      (P.edge ∩ z ⁻¹' {r}))
    (hpar : ∀ x, P.IsParallelToFilled φ x → z x = r →
      ∃ y ∈ P.filled, y ∈ connectedComponentIn (P.edge ∩ z ⁻¹' {r}) x)
    (hc : c ∈ P.levelCurves z r) (ht : P.IsTrivialCurve c) :
    ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) (P.edge \ (P.sutures ∪ P.rim φ)) ∧
      f '' sphere 0 1 = c := by
  obtain ⟨f, hf, hfU, hfc⟩ := ht
  set L := P.edge ∩ z ⁻¹' {r}
  have hfE : MapsTo f (closedBall 0 1) P.edge := fun v hv => (hfU hv).1
  have hfL : MapsTo f (sphere 0 1) L := fun v hv =>
    Pattern.subset_of_mem_curves _ hc (hfc.subset (mem_image_of_mem f hv))
  have hD : f '' closedBall 0 1 ⊆ P.edge \ P.filled := image_subset_iff.2 hfU
  -- a component of the level at a point of the disc stays in it
  have hcomp : ∀ x ∈ L, x ∈ f '' closedBall 0 1 →
      connectedComponentIn L x ⊆ f '' closedBall 0 1 := by
    intro x hx hxD
    obtain ⟨a, -, rfl⟩ := hc
    by_cases hxc : x ∈ connectedComponentIn L a
    · rw [← connectedComponentIn_eq hxc]
      exact hfc.symm.subset.trans (image_mono sphere_subset_closedBall)
    refine ((hf.subset_or_disjoint_of_disjoint_rim P.hasPlaneCharts_edge hfE
      isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans inter_subset_left) ?_).resolve_right
      fun h => disjoint_left.1 h (mem_connectedComponentIn hx) hxD).trans
      (image_mono ball_subset_closedBall)
    refine disjoint_left.2 fun y hy hy'' => hxc ?_
    have hy' : y ∈ connectedComponentIn L a := hfc.subset hy''
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx
  have hs : Disjoint (P.sutures \ P.filled) (f '' closedBall 0 1) :=
    disjoint_image_closedBall P.isCurve_sutures_diff_filled (crosses_sutures_level hz hst)
      (hs₀.mono hD subset_rfl) (fun h => hsut (h.mono hD subset_rfl subset_rfl)) hf hfE hfL
  have hnb : ¬ HasBigon (f '' closedBall 0 1) (P.rim φ) L := by
    rintro ⟨g, hg, hgD⟩
    refine hrim ⟨g, ⟨hg.isDiscMap, fun v hv => ⟨hg.upper hv, fun hp => ?_⟩, hg.lower⟩,
      hgD.mono_right hD⟩
    -- the upper side runs in one circle, to the level
    have h1 : (1 : ℂ) ∈ {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := ⟨norm_one, by simp⟩
    have hpc : IsPreconnected {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} := by
      rw [show {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} =
        (fun t : ℝ => (Circle.exp t : ℂ)) '' Icc 0 Real.pi by
        ext w
        constructor
        · exact fun hw => ⟨w.arg, ⟨Complex.arg_nonneg_iff.2 hw.2, Complex.arg_le_pi w⟩, by
            show (Circle.exp w.arg : ℂ) = w
            rw [Circle.coe_exp]; simpa [hw.1] using Complex.norm_mul_exp_arg_mul_I w⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨Circle.norm_coe _, by
            show 0 ≤ (Circle.exp t : ℂ).im
            rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
            exact Real.sin_nonneg_of_mem_Icc ht⟩]
      exact isPreconnected_Icc.image _ (by fun_prop)
    have hcc : g 1 ∈ connectedComponentIn (P.rim φ) (g v) :=
      (hpc.image _ (hg.isDiscMap.continuousOn.mono fun w hw =>
        mem_closedBall_zero_iff.2 hw.1.le)).subset_connectedComponentIn (mem_image_of_mem g hv)
        hg.upper.image_subset (mem_image_of_mem g h1)
    have hgL : g 1 ∈ L := hg.lower ⟨norm_one, by simp⟩
    obtain ⟨y, hyf, hy⟩ := hpar _ (IsParallelToFilled.of_mem_component hp hcc) hgL.2
    exact (hD (hcomp _ hgL (hgD (mem_closedBall_zero_iff.2 norm_one.le)) hy)).2 hyf
  have hr : Disjoint (P.rim φ) (f '' closedBall 0 1) :=
    disjoint_image_closedBall (isCurve_rim hφ).1 (crosses_rim_level hφ hz hrt)
      (hr₀.mono hD subset_rfl) hnb hf hfE hfL
  refine ⟨f, hf, fun v hv => ⟨hfE hv, ?_⟩, hfc⟩
  rintro (h | h)
  · exact disjoint_left.1 hs ⟨h, (hfU hv).2⟩ (mem_image_of_mem f hv)
  · exact disjoint_left.1 hr h (mem_image_of_mem f hv)

end Piece

open ThinPosition in
/-- In a middle level of the window a point on a rim circle parallel to a filled suture is joined
in the edge to a filled suture. -/
theorem IsRadialIn.exists_filled_mem_component {K : Knot} {W : Window K} {Q : Piece SphereThree}
    {φ : SphereThree → ℂ} {r : ℝ} (hr : r ∈ Icc W.bottom W.top) (hrad : IsRadialIn W Q φ)
    {x : SphereThree} (hx : Q.IsParallelToFilled φ x) (hxr : levelHeight x = r) :
    ∃ y ∈ Q.filled, y ∈ connectedComponentIn (Q.edge ∩ levelHeight ⁻¹' {r}) x := by
  obtain ⟨points, V, H, S, F, -, hVtips, hpts, hfill, htube, -, -, -, hjoin⟩ := hrad
  obtain ⟨θ, g, hgc, -, hx0, hg1, hg⟩ := hjoin x hx
  have hy : W.tube (θ, g 1) ∈ Q.filled := hfill.ge ⟨(θ, g 1), ⟨mem_univ θ, hg1⟩, rfl⟩
  have hV : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ V ∧ H (g t) = 0 := fun t ht => by
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact ⟨(hg t ⟨ht.1, hlt⟩).1, (hg t ⟨ht.1, hlt⟩).2.1⟩
    · exact ⟨hpts hg1, (htube θ _ (hpts hg1)).1.symm.trans (Q.filled_subset hy).1⟩
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ 1 := fun t ht =>
    (W.norm_tips _ (hVtips (hV t ht).1)).2.le
  have hcore : levelHeight (W.tube (θ, 0)) = r := by
    rw [← hxr, hx0]
    exact (W.straight.straight θ _ (hn 0 (left_mem_Icc.2 zero_le_one))
      (.inl (show levelHeight (W.tube (θ, g 0)) ∈ _ by rw [← hx0, hxr]; exact hr))).symm
  refine ⟨_, hy, ?_⟩
  have hpc : IsPreconnected ((fun t => W.tube (θ, g t)) '' Icc 0 1) :=
    isPreconnected_Icc.image _
      (W.contMDiff_tube.continuous.comp_continuousOn (continuousOn_const.prodMk hgc))
  refine hpc.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, hx0.symm⟩ ?_
    (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(htube θ _ (hV t ht).1).1.trans (hV t ht).2, (W.straight.straight θ _ (hn t ht)
    (.inr (show levelHeight (W.tube (θ, 0)) ∈ _ by rw [hcore]; exact hr))).trans hcore⟩

open ThinPosition in
/-- In position at a level of the sphere the essential curves cross the sutures least. -/
theorem IsPositionedAt.crossing_eq {Q : Piece SphereThree} {φ : SphereThree → ℂ} {r : ℝ}
    (hpos : IsPositionedAt Q φ r) (hl : Q.IsRegularLevel levelHeight r)
    (hst : ∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (Q.height y, Q.sign y, levelHeight y)) x)) :
    ∀ c ∈ Q.essentialCurves levelHeight r, Q.minCrossing c = (c ∩ Q.sutures).ncard :=
  fun _ hc => hl.minCrossing_eq PropertyR.SurgerySphere.contMDiff_sphereHeight hst hpos.sutures
    hc.1

open ThinPosition in
/-- In position at a middle level of a window the trivial curves of a piece with radial sheet
bound discs free of sutures and rim. -/
theorem IsPositionedAt.trivial_clean {K : Knot} {W : Window K} {Q : Piece SphereThree}
    {φ : SphereThree → ℂ} {r : ℝ} (hpos : IsPositionedAt Q φ r) (hr : r ∈ Icc W.bottom W.top)
    (hφ : Q.IsSheet φ) (hn : Q.HasNormalRim φ) (hrad : IsRadialIn W Q φ) (ht : Q.IsTaut)
    (hf : Q.filled.Nonempty)
    (hst : ∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (Q.height y, Q.sign y, levelHeight y)) x)) :
    ∀ c ∈ Q.levelCurves levelHeight r, Q.IsTrivialCurve c → ∃ f : ℂ → SphereThree,
      IsDiscMap f ∧ MapsTo f (closedBall 0 1) (Q.edge \ (Q.sutures ∪ Q.rim φ)) ∧
        f '' sphere 0 1 = c :=
  fun _ hc htc => Piece.exists_clean_disc PropertyR.SurgerySphere.contMDiff_sphereHeight hφ hst
    hpos.rim (ht.noTrivialCircle_sutures isOrientableManifold_sphere hf) hn.1 hpos.sutures
    hpos.no_bigon (fun _ hx hxr => hrad.exists_filled_mem_component hr hx hxr) hc htc

end Canon.Sutured

end
