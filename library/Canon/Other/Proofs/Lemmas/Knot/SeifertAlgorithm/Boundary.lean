import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.BottomLink
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Carrier

/-!
# The surface of Seifert's algorithm along the link

The bottom link runs on the edges of the bands and, away from the crossings, on the feet of the
domes. Near each of its points the surface is cut out by an equation and an inequality, and lies
to the left of the link.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace Matrix
open Set Function Filter

namespace Canon.LinkDiagram.ProjectionFrame

open SeifertBand (ground spacePoint width bend edgeHeight gradP gradQ gradZ unitGradient)

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

lemma bottomLink_curve_eq (i : Fin L.numComponents) (t : ℝ) :
    F.bottomLink.curve i t = spacePoint (L.shadow i t) (F.bottomHeight i t) := rfl

/-- In a window the bottom link runs along the edges. -/
lemma curve_window (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| ≤ 3) (k : ℤ) :
    F.bottomLink.curve (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q + k) =
      F.bandPoint c (branchSign b * q, q, edgeHeight (branchSign b) q) := by
  refine (F.bottomLink.curve_add_int (F.strand (c, b)).1 _ k).trans ?_
  rw [F.bottomLink_curve_eq, F.bottomHeight_near (c, b) hq, bandPoint, F.chart_branch]

lemma edge_mem_openSquare (b : Bool) {q : ℝ} (hq : |q| < 3) :
    (branchSign b * q, q) ∈ openSquare 3 :=
  mem_openSquare.2 ⟨by rw [branchSign_mul_abs]; exact hq, hq⟩

/-- An edge below height zero is on its band, and its slope is that of its line. -/
lemma edge_mem_band (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| ≤ 1) :
    F.bandPoint c (branchSign b * q, q, edgeHeight (branchSign b) q) ∈ F.band c := by
  refine ⟨_, ?_, rfl⟩
  rcases hq.eq_or_lt with h | h
  · have h1 : 1 ≤ q ^ 2 := by nlinarith [sq_abs q]
    exact Or.inr ⟨SeifertBand.edgeHeight_eq_zero _ h1,
      (branchSign_mul_abs b q).trans (SeifertBand.width_eq_abs h1).symm, hq⟩
  · have h1 := (sq_lt_one_iff_abs_lt_one q).2 h
    refine Or.inl ⟨SeifertBand.edgeHeight_neg (branchSign_cases b) h1,
      SeifertBand.bandEqn_edge (branchSign_cases b) q, ?_⟩
    show |SeifertBand.slope (branchSign b * q) q (edgeHeight (branchSign b) q)| ≤ 1
    rw [SeifertBand.slope_edge (branchSign_cases b) h1]
    rcases branchSign_cases b with h | h <;> simp [h]

/-- The velocity of the bottom link in a window. -/
lemma deriv_curve_window (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| < 3) (k : ℤ) :
    let v := deriv (F.bottomLink.curve (F.strand (c, b)).1)
      ((F.strand (c, b)).2 + F.size * q + k)
    F.size • ground v = F.chartDeriv c (branchSign b * q, q) (branchSign b, 1) ∧
      F.size * v 2 = deriv (edgeHeight (branchSign b)) q := by
  intro v
  set i := (F.strand (c, b)).1
  have h1 : HasDerivAt (fun q' : ℝ => F.bottomLink.curve i ((F.strand (c, b)).2 + F.size * q' + k))
      (F.size • v) q := by
    refine ((F.bottomLink.smooth i).differentiable (by simp) _).hasDerivAt.scomp q ?_
    simpa using
      (((hasDerivAt_id q).const_mul F.size).const_add (F.strand (c, b)).2).add_const (k : ℝ)
  have hev : (fun q' : ℝ => F.bottomLink.curve i ((F.strand (c, b)).2 + F.size * q' + k)) =ᶠ[𝓝 q]
      fun q' => F.bandPoint c (branchSign b * q', q', edgeHeight (branchSign b) q') := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hq)] with q' hq'
    exact F.curve_window c b (le_of_lt hq') k
  have h2 := h1.congr_of_eventuallyEq hev.symm
  constructor
  · have hg : HasDerivAt (fun q' => F.chart c (branchSign b * q', q'))
        (F.chartDeriv c (branchSign b * q, q) (branchSign b, 1)) q :=
      (F.hasFDerivAt_chart c _).comp_hasDerivAt q
        (by simpa using ((hasDerivAt_id q).const_mul (branchSign b)).prodMk (hasDerivAt_id q))
    rw [← map_smul]
    exact (ground.hasFDerivAt.comp_hasDerivAt q h2).unique hg
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt q h2).unique
      (SeifertBand.hasDerivAt_edgeHeight (branchSign_cases b) q)

/-- A point outside the middles of the windows is at height zero, on the foot of a dome that it
passes forwards, and on no band. -/
lemma exists_foot (i : Fin L.numComponents) (t : ℝ)
    (h : ∀ (x : Fin D.numCrossings × Bool) (q : ℝ) (k : ℤ), (F.strand x).1 = i → |q| ≤ 1 →
      t ≠ (F.strand x).2 + F.size * q + k) :
    F.bottomHeight i t = 0 ∧ (∀ c, F.bottomLink.curve i t ∉ F.band c) ∧
      ∃ k s, F.loop k s = L.shadow i t ∧
        ∃ a : ℝ, 0 < a ∧ deriv (F.loop k) s = a • deriv (L.shadow i) t := by
  have hz : F.bottomHeight i t = 0 :=
    F.bottomHeight_eq_zero fun x q k hx hq => h x q k hx hq.le
  refine ⟨hz, fun c hc => ?_, ?_⟩
  · have hy := F.band_subset_windowSpace c hc
    obtain ⟨hw, he⟩ := F.bandPoint_bandCoord hy
    obtain ⟨-, hq⟩ := corner_of_mem_piece ((F.mem_band_iff hy).1 hc)
      (show F.bottomHeight i t = 0 from hz)
    have he' : L.shadow i t = F.chart c ((F.bandCoord c (F.bottomLink.curve i t)).1,
        (F.bandCoord c (F.bottomLink.curve i t)).2.1) := (congrArg ground he).symm
    rcases F.eq_axis c _ hw (i, t) he' with ⟨-, h1, m, hm⟩ | ⟨-, h1, m, hm⟩
    · exact h (c, true) _ (-m) h1.symm hq (by simp only at hm; push_cast; linarith)
    · exact h (c, false) _ (-m) h1.symm hq (by simp only at hm; push_cast; linarith)
  rcases F.param_cases i t with ⟨⟨c, b⟩, q, hq, rfl, m, rfl⟩ | ⟨v, u, hu, rfl, m, rfl⟩ | hfree
  · have hq1 : 1 < |q| := not_le.1 fun hle => h (c, b) q m rfl hle rfl
    have hd : HasDerivAt
        (fun q' => L.shadow (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q'))
        (F.size • deriv (L.shadow (F.strand (c, b)).1) ((F.strand (c, b)).2 + F.size * q)) q := by
      refine ((L.contDiff_shadow_infty _).differentiable (by simp) _).hasDerivAt.scomp q ?_
      simpa using ((hasDerivAt_id q).const_mul F.size).const_add (F.strand (c, b)).2
    obtain ⟨b', hev⟩ : ∃ b', F.arc (c, b') =ᶠ[𝓝 q]
        fun q' => L.shadow (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q') := by
      rcases lt_abs.1 hq1 with h1 | h1
      · exact ⟨b, by filter_upwards [eventually_gt_nhds h1] with q' hq' using
          F.arc_of_one_le (c, b) hq'.le⟩
      · refine ⟨!b, ?_⟩
        filter_upwards [eventually_lt_nhds (show q < -1 by linarith)] with q' hq'
        simpa using F.arc_of_le_neg_one (c, !b) hq'.le
    obtain ⟨s, hs, a, ha, hds⟩ := F.exists_loop_eq_arc c b' hq
    refine ⟨F.circleThrough (c, b'), s, ?_, a * F.size, mul_pos ha F.size_pos, ?_⟩
    · rw [hs, hev.eq_of_nhds, L.shadow_add_int]
    · rw [hds, ← (F.hasDerivAt_arc (c, b') q).deriv, hev.deriv_eq, hd.deriv, smul_smul,
        L.deriv_shadow_add_int]
  · obtain ⟨s, hs, a, ha, hds⟩ := F.exists_loop_eq_edgeShadow v hu
    exact ⟨_, s, by rw [hs, edgeShadow, L.shadow_add_int], a, ha,
      by rw [hds, L.deriv_shadow_add_int]⟩
  · exact ⟨.inr ⟨i, hfree⟩, t, rfl, 1, one_pos, (one_smul ℝ _).symm⟩

/-- The bottom link lies on the surface. -/
lemma image_bottomLink_subset : F.bottomLink.image ⊆ F.seifertCarrier := by
  refine iUnion_subset fun i => ?_
  rintro _ ⟨t, rfl⟩
  by_cases h : ∃ (x : Fin D.numCrossings × Bool) (q : ℝ) (k : ℤ),
      (F.strand x).1 = i ∧ |q| ≤ 1 ∧ t = (F.strand x).2 + F.size * q + k
  · obtain ⟨⟨c, b⟩, q, k, rfl, hq, rfl⟩ := h
    rw [F.curve_window c b (by linarith) k]
    exact F.band_subset_seifertCarrier c (F.edge_mem_band c b hq)
  · obtain ⟨hz, -, k, s, hs, -⟩ :=
      F.exists_foot i t fun x q k hx hq he => h ⟨x, q, k, hx, hq, he⟩
    refine F.dome_subset_seifertCarrier k ?_
    show spacePoint (L.shadow i t) (F.bottomHeight i t) ∈ F.dome k
    rw [hz, F.mem_dome_iff_of_le
      (by simpa using zero_le_one.trans (F.one_le_capStart k))]
    exact ⟨le_rfl, s, hs⟩

/-- The property required of a surface along the link, at one of its points. -/
def HasBoundaryChart (i : Fin L.numComponents) (t : ℝ) : Prop :=
  let x := F.bottomLink.curve i t
  ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ x ∈ U ∧
    ∃ f h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ h U ∧
      F.seifertCarrier ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y} ∧ h x = 0 ∧
      0 < fderiv ℝ f x (F.seifertNormal x) ∧
      (∀ v, ⟪F.seifertNormal x, v⟫ = 0 → fderiv ℝ f x v = 0) ∧
      0 < fderiv ℝ h x (WithLp.toLp 2 (WithLp.ofLp (F.seifertNormal x) ⨯₃
        WithLp.ofLp (deriv (F.bottomLink.curve i) t)))

/-- An equation and an inequality that cut out the surface make a chart along the link, with the
surface to the left, as soon as their derivatives in one vertical and one horizontal direction
have the right signs. -/
lemma hasBoundaryChart_of {i : Fin L.numComponents} {t : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} {f h : EuclideanSpace ℝ (Fin 3) → ℝ} {T : ℝ × ℝ}
    (hU : IsOpen U) (hx : F.bottomLink.curve i t ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiffOn ℝ ∞ h U) (hcar : F.seifertCarrier ∩ U = {y ∈ U | f y = 0 ∧ 0 ≤ h y})
    (h0 : h (F.bottomLink.curve i t) = 0)
    (hn : F.seifertNormal (F.bottomLink.curve i t) = unitGradient f (F.bottomLink.curve i t))
    (hpos : 0 < (fderiv ℝ h (F.bottomLink.curve i t) (spacePoint 0 1) *
        fderiv ℝ f (F.bottomLink.curve i t) (spacePoint T 0) -
      fderiv ℝ h (F.bottomLink.curve i t) (spacePoint T 0) *
        fderiv ℝ f (F.bottomLink.curve i t) (spacePoint 0 1)) *
      Link.planeCross T (ground (deriv (F.bottomLink.curve i) t))) :
    F.HasBoundaryChart i t := by
  set γ := F.bottomLink.curve i
  have hγ : HasDerivAt γ (deriv γ t) t :=
    ((F.bottomLink.smooth i).differentiable (by simp) t).hasDerivAt
  have hmem : ∀ᶠ τ in 𝓝 t, f (γ τ) = 0 ∧ 0 ≤ h (γ τ) := by
    filter_upwards [(F.bottomLink.smooth i).continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hx)] with τ hτ
    have h1 : γ τ ∈ F.seifertCarrier ∩ U :=
      ⟨F.image_bottomLink_subset (mem_iUnion.2 ⟨i, τ, rfl⟩), hτ⟩
    rw [hcar] at h1
    exact h1.2
  have hfv : fderiv ℝ f (γ t) (deriv γ t) = 0 :=
    ((((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      hγ).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
        (hmem.mono fun τ hτ => hτ.1.symm)).unique (hasDerivAt_const t 0)
  have hhv : fderiv ℝ h (γ t) (deriv γ t) = 0 := by
    have hd := ((hh.contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
    have hmin : IsLocalMin (h ∘ γ) t :=
      hmem.mono fun τ hτ => show h (γ t) ≤ h (γ τ) from h0.trans_le hτ.2
    exact hd.deriv.symm.trans hmin.deriv_eq_zero
  have hne : fderiv ℝ f (γ t) ≠ 0 := fun h1 => by simp [h1] at hpos
  refine ⟨U, hU, hx, f, h, hf, hh, hcar, h0, (F.fderiv_seifertNormal hne hn).1,
    (F.fderiv_seifertNormal hne hn).2, ?_⟩
  rw [hn]
  exact SeifertBand.fderiv_cross_unitGradient_pos hfv hhv hpos

/-- Away from the middles of the windows the foot of the dome is the boundary. -/
lemma hasBoundaryChart_foot {i : Fin L.numComponents} {t : ℝ}
    (h : ∀ (x : Fin D.numCrossings × Bool) (q : ℝ) (k : ℤ), (F.strand x).1 = i → |q| ≤ 1 →
      t ≠ (F.strand x).2 + F.size * q + k) :
    F.HasBoundaryChart i t := by
  obtain ⟨hz, hband, k, s, hs, a, ha, hds⟩ := F.exists_foot i t h
  set x := F.bottomLink.curve i t with hxdef
  have hxe : x = spacePoint (L.shadow i t) 0 := by rw [hxdef, F.bottomLink_curve_eq, hz]
  have ha0 : (0 : ℝ) ≤ F.capStart k := zero_le_one.trans (F.one_le_capStart k)
  have hmem : x ∈ F.dome k := by
    rw [hxe, F.mem_dome_iff_of_le (by simpa using ha0)]
    exact ⟨le_rfl, s, hs⟩
  let C : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋃ c, F.band c) ∪ ⋃ k' : {k' // k' ≠ k}, F.dome k'.1
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun c => (F.isCompact_band c).isClosed).union
    (isClosed_iUnion_of_finite fun k' : {k' // k' ≠ k} => F.isClosed_dome k'.1)
  have hxC : x ∉ C := by
    simp only [C, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨hband, fun k' hk' => disjoint_left.1 (F.disjoint_dome k'.2) hk' hmem⟩
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  refine F.hasBoundaryChart_of (U := {y | y 2 < 1} ∩ Cᶜ) (T := rightOf (deriv (L.shadow i) t))
    ((isOpen_height_lt 1).inter hC.isOpen_compl) ⟨show x 2 < 1 by simp [hxe], hxC⟩
    (F.contDiff_capEqn k).contDiffOn h2.contDiffOn ?_ (show x 2 = 0 by simp [hxe])
    (F.seifertNormal_of_mem_dome hmem) ?_
  · refine Set.ext fun y => ⟨fun ⟨hy, hyU⟩ => ⟨hyU, ?_⟩, fun ⟨hyU, h1, h2⟩ =>
      ⟨F.dome_subset_seifertCarrier k ⟨h2, ?_, h1⟩, hyU⟩⟩
    · rcases F.mem_seifertCarrier.1 hy with ⟨c, hc⟩ | ⟨k', hk'⟩
      · exact absurd (Or.inl (mem_iUnion.2 ⟨c, hc⟩)) hyU.2
      · obtain rfl : k' = k := by
          by_contra hne
          exact hyU.2 (Or.inr (mem_iUnion.2 ⟨⟨k', hne⟩, hk'⟩))
        exact ⟨hk'.2.2, hk'.1⟩
    · linarith [show y 2 < 1 from hyU.1]
  · have hd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 2) x =
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).fderiv
    have hground : ground (deriv (F.bottomLink.curve i) t) = deriv (L.shadow i) t := by
      have h1 := ground.hasFDerivAt.comp_hasDerivAt t
        ((F.bottomLink.smooth i).differentiable (by simp) t).hasDerivAt
      exact (h1.congr_of_eventuallyEq (f₁ := L.shadow i)
        (Eventually.of_forall fun τ => rfl)).deriv.symm
    have hR := (F.isJordanLevel k).fderiv_right s
    rw [hs, hds] at hR
    set R := rightOf (deriv (L.shadow i) t) with hRdef
    rw [show rightOf (a • deriv (L.shadow i) t) = a • R by ext <;> simp [R, rightOf], map_smul,
      smul_eq_mul, mul_left_comm] at hR
    have hRpos := pos_of_mul_pos_right hR ha.le
    rw [hd, F.fderiv_capEqn_of_mem_wall hmem (by rw [hxe]; simpa using ha0), hground]
    simp only [hxe, SeifertBand.ground_spacePoint, SeifertBand.spacePoint_two,
      PiLp.proj_apply, sub_zero, one_mul, zero_mul]
    refine mul_pos (mul_pos (by linarith) hRpos) ?_
    have hneg := planeCross_rightOf_neg (F.isGeneric.immersed i t)
    simp only [R, Link.planeCross] at hneg ⊢
    linarith

/-- In a window the velocity and the horizontal direction of `p` have the orientation of the
window. -/
lemma orient_mul_planeCross_pos' (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| < 3)
    (k : ℤ) :
    0 < orient c * Link.planeCross (F.chartDeriv c (branchSign b * q, q) (1, 0))
      (ground (deriv (F.bottomLink.curve (F.strand (c, b)).1)
        ((F.strand (c, b)).2 + F.size * q + k))) := by
  have h := F.orient_mul_planeCross_chartDeriv_pos c (u := (1, 0)) (v := (branchSign b, 1))
    (edge_mem_openSquare b hq) (by simp)
  rw [← (F.deriv_curve_window c b hq k).1] at h
  refine pos_of_mul_pos_right (a := F.size) ?_ F.size_pos.le
  refine h.trans_eq ?_
  simp [Link.planeCross]
  ring

/-- The edge of a band below height zero is the boundary. -/
lemma hasBoundaryChart_edge (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| < 1) (k : ℤ) :
    F.HasBoundaryChart (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q + k) := by
  set s := branchSign b with hsdef
  have hs : s = 1 ∨ s = -1 := branchSign_cases b
  have hq2 := (sq_lt_one_iff_abs_lt_one q).2 hq
  set z := edgeHeight s q
  have hz : z < 0 := SeifertBand.edgeHeight_neg hs hq2
  have hw : (s * q, q) ∈ openSquare 3 := edge_mem_openSquare b (by linarith)
  set x := F.bandPoint c (s * q, q, z)
  have hcur := F.curve_window c b (q := q) (by linarith) k
  have hband : x ∈ F.band c := F.edge_mem_band c b hq.le
  have hslope : F.bandSlope c x = s := by
    rw [bandSlope, F.bandCoord_bandPoint c (v := (s * q, q, z)) hw]
    exact SeifertBand.slope_edge hs hq2
  have hss : s * s = 1 := by rcases hs with h | h <;> simp [h]
  have hsm : ∀ m : ℝ, 0 < s * m → (|m| ≤ 1 ↔ s * m ≤ 1) := fun m hm => by
    rw [← branchSign_mul_abs b m, ← hsdef, abs_of_pos hm]
  have hpos : IsOpen ((F.windowSpace c ∩ {y | y 2 < 0}) ∩ F.bandSlope c ⁻¹' {m | 0 < s * m}) :=
    (F.contDiffOn_bandSlope c).continuousOn.isOpen_inter_preimage
      ((F.isOpen_windowSpace c).inter (isOpen_height_lt 0))
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  refine F.hasBoundaryChart_of (T := F.chartDeriv c (s * q, q) (1, 0))
    (f := F.bandEqn c) (h := fun y => 1 - s * F.bandSlope c y) hpos ?_
    ((F.contDiffOn_bandEqn c).mono fun y hy => hy.1.1)
    (contDiffOn_const.sub (contDiffOn_const.mul
      ((F.contDiffOn_bandSlope c).mono fun y hy => hy.1))) (Set.ext fun y => ?_) ?_ ?_ ?_
  · rw [hcur]
    exact ⟨⟨F.band_subset_windowSpace c hband, hz⟩, show 0 < s * F.bandSlope c x by
      rw [hslope, hss]; exact one_pos⟩
  · refine and_comm.trans (and_congr_right fun hyU => ?_)
    rw [F.mem_seifertCarrier_iff_of_neg hyU.1.1 hyU.1.2]
    exact and_congr_right fun _ => (hsm _ hyU.2).trans sub_nonneg.symm
  · rw [hcur, hslope, hss, sub_self]
  · rw [hcur]
    exact F.seifertNormal_of_mem_band hband
  · have hd : DifferentiableAt ℝ (F.bandSlope c) x :=
      ((F.contDiffOn_bandSlope c).contDiffAt (((F.isOpen_windowSpace c).inter
        (isOpen_height_lt 0)).mem_nhds ⟨F.band_subset_windowSpace c hband, hz⟩)).differentiableAt
        (by simp)
    have hh : ∀ v, fderiv ℝ (fun y => 1 - s * F.bandSlope c y) x v =
        -(s * fderiv ℝ (F.bandSlope c) x v) := fun v => by
      rw [((hd.hasFDerivAt.const_mul s).const_sub 1).fderiv]
      simp
    obtain ⟨ha, hb⟩ := SeifertBand.tangent_edge hs hq2
    have hκ := SeifertBand.middle_pos_of_tripleProduct_pos ha hb
      (SeifertBand.tripleProduct_edge hs hq2)
    rw [hcur, hh, hh,
      F.fderiv_bandEqn c hw z (spacePoint 0 1) (u := 0) (by simp [SeifertBand.ground_spacePoint]),
      F.fderiv_bandEqn c hw z _ (SeifertBand.ground_spacePoint _ _),
      F.fderiv_bandSlope c hw hz (spacePoint 0 1) (u := 0)
        (by simp [SeifertBand.ground_spacePoint]),
      F.fderiv_bandSlope c hw hz _ (SeifertBand.ground_spacePoint _ _)]
    simp only [SeifertBand.spacePoint_two, Prod.fst_zero, Prod.snd_zero]
    have hc := F.orient_mul_planeCross_pos' c b (q := q) (by linarith) k
    refine (mul_pos (mul_pos (div_pos two_pos (SeifertBand.bend_pos hz)) hκ) hc).trans_eq ?_
    ring

/-- At an end of an edge the wall begins, and the boundary is the foot of the wall beyond. -/
lemma hasBoundaryChart_end (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| = 1) (k : ℤ) :
    F.HasBoundaryChart (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q + k) := by
  set s := branchSign b with hsdef
  have hs : s = 1 ∨ s = -1 := branchSign_cases b
  have hq2 : q ^ 2 = 1 := by rw [← sq_abs, hq, one_pow]
  have hw : (s * q, q) ∈ openSquare 3 := edge_mem_openSquare b (by linarith)
  set x := F.bandPoint c (s * q, q, 0)
  have hz0 : edgeHeight s q = 0 := SeifertBand.edgeHeight_eq_zero _ hq2.ge
  have hcur :
      F.bottomLink.curve (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q + k) = x := by
    rw [F.curve_window c b (by linarith) k, hz0]
  have hband : x ∈ F.band c := by simpa [← hsdef, hz0] using F.edge_mem_band c b hq.le
  set S := {v : ℝ × ℝ × ℝ | 1 / 2 < |v.1| ∧ (1 / 2 < |v.2.1| ∧ |v.2.1| < 2) ∧
    0 < v.1 * (s * v.2.1)}
  have hS : IsOpen S := by
    have h1 : Continuous fun v : ℝ × ℝ × ℝ => |v.1| := by fun_prop
    have h2 : Continuous fun v : ℝ × ℝ × ℝ => |v.2.1| := by fun_prop
    have h3 : Continuous fun v : ℝ × ℝ × ℝ => v.1 * (s * v.2.1) := by fun_prop
    exact (isOpen_lt continuous_const h1).inter
      (((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)).inter
        (isOpen_lt continuous_const h3))
  have hxc : F.bandCoord c x = (s * q, q, 0) := F.bandCoord_bandPoint c (v := (s * q, q, 0)) hw
  have hopen : IsOpen ((F.windowSpace c ∩ {y | y 2 < 1}) ∩ F.bandCoord c ⁻¹' S) :=
    ((F.contDiffOn_bandCoord c).continuousOn.mono inter_subset_left).isOpen_inter_preimage
      ((F.isOpen_windowSpace c).inter (isOpen_height_lt 1)) hS
  have hcoord : ContDiffOn ℝ ∞ (fun y => edgeHeight s (F.bandCoord c y).2.1) (F.windowSpace c) :=
    (SeifertBand.contDiff_edgeHeight hs).comp_contDiffOn (F.contDiffOn_bandCoord c).snd.fst
  have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  refine F.hasBoundaryChart_of (T := F.chartDeriv c (s * q, q) (1, 0))
    (f := F.bandEqn c) (h := fun y => y 2 - edgeHeight s (F.bandCoord c y).2.1) hopen ?_
    ((F.contDiffOn_bandEqn c).mono fun y hy => hy.1.1)
    (h2.contDiffOn.sub (hcoord.mono fun y hy => hy.1.1)) (Set.ext fun y => ?_) ?_ ?_ ?_
  · rw [hcur]
    refine ⟨⟨F.band_subset_windowSpace c hband, show (0 : ℝ) < 1 from one_pos⟩, ?_⟩
    show F.bandCoord c x ∈ S
    rw [hxc]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> simp only [hsdef, branchSign_mul_abs, hq]
    · norm_num
    · norm_num
    · norm_num
    · rw [← hsdef, show s * q * (s * q) = s ^ 2 * q ^ 2 by ring, hq2]
      rcases hs with h | h <;> simp [h]
  · refine and_comm.trans (and_congr_right fun hyU => ?_)
    obtain ⟨⟨hyw, hy1⟩, hp, ⟨hql, hqu⟩, hpq⟩ := hyU
    have hp0 : (F.bandCoord c y).1 ≠ 0 := fun h0 => by simp [h0] at hp; linarith
    rcases lt_or_ge (y 2) 0 with hz | hz
    · rw [F.mem_seifertCarrier_iff_of_neg hyw hz, sub_nonneg]
      exact and_congr_right fun h => (F.abs_bandSlope_le_one_iff hz h hp0).trans
        (SeifertBand.slope_side_iff hs (z := (F.bandCoord c y).2.2) hz hp.le hql.le hpq
          (F.bandEqn_eq_zero_iff.1 h))
    · rw [F.mem_seifertCarrier_iff_of_nonneg hyw hqu hz hy1, F.bandEqn_eq_zero_iff,
        SeifertBand.bandEqn_eq_zero_iff_of_nonneg (show 0 ≤ (F.bandCoord c y).2.2 from hz),
        or_iff_right hp0, and_iff_left]
      linarith [SeifertBand.edgeHeight_nonpos hs (F.bandCoord c y).2.1]
  · rw [hcur, hxc]
    simp [hz0]
    rfl
  · rw [hcur]
    exact F.seifertNormal_of_mem_band hband
  · have hh : ∀ v, fderiv ℝ (fun y => y 2 - edgeHeight s (F.bandCoord c y).2.1) x v = v 2 := by
      intro v
      have hd : HasFDerivAt (fun y => edgeHeight s (F.bandCoord c y).2.1)
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := by
        have h1 : DifferentiableAt ℝ (fun y => (F.bandCoord c y).2.1) x :=
          ((F.contDiffOn_bandCoord c).snd.fst.contDiffAt ((F.isOpen_windowSpace c).mem_nhds
            (F.band_subset_windowSpace c hband))).differentiableAt (by simp)
        have h2 := (SeifertBand.hasDerivAt_edgeHeight hs
          (F.bandCoord c x).2.1).comp_hasFDerivAt x h1.hasFDerivAt
        rw [hxc, SeifertBand.deriv_edgeHeight_eq_zero hs hq2.ge, zero_smul] at h2
        exact h2
      have hs2 : HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin 3) => y 2 - edgeHeight s (F.bandCoord c y).2.1) _ x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.sub hd
      rw [hs2.fderiv]
      simp
    rw [hcur, hh, hh,
      F.fderiv_bandEqn c hw 0 _ (SeifertBand.ground_spacePoint _ _)]
    simp only [SeifertBand.spacePoint_two, one_mul, zero_mul, sub_zero, mul_one, mul_zero,
      add_zero]
    have hc := F.orient_mul_planeCross_pos' c b (q := q) (by linarith) k
    have hP : 0 < gradP (s * q) q 0 := by
      rw [gradP, SeifertBand.bend_eq_zero le_rfl, SeifertBand.gap_eq_zero hq2.ge, mul_pow]
      rcases hs with h | h <;> simp [h, hq2]
    exact (mul_pos hP hc).trans_eq (by ring)

/-- Along the bottom link the surface lies to the left. -/
theorem hasBoundaryChart (i : Fin L.numComponents) (t : ℝ) : F.HasBoundaryChart i t := by
  by_cases h : ∃ (x : Fin D.numCrossings × Bool) (q : ℝ) (k : ℤ),
      (F.strand x).1 = i ∧ |q| ≤ 1 ∧ t = (F.strand x).2 + F.size * q + k
  · obtain ⟨⟨c, b⟩, q, k, rfl, hq, rfl⟩ := h
    rcases hq.eq_or_lt with hq' | hq'
    exacts [F.hasBoundaryChart_end c b hq' k, F.hasBoundaryChart_edge c b hq' k]
  · exact F.hasBoundaryChart_foot fun x q k hx hq he => h ⟨x, q, k, hx, hq, he⟩

end Canon.LinkDiagram.ProjectionFrame
