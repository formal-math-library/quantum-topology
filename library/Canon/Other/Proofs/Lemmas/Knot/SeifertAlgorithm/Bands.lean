import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Domes
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Edge

/-!
# The bands at the crossings

In the window of each crossing stands a copy of the twisted band. It meets the domes in the two
corners of the smoothing, and there its equation varies as those of the domes.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function

namespace Canon.LinkDiagram.ProjectionFrame

open SeifertBand (ground spacePoint width bend gradP gradQ gradZ)

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- The point of space with given coordinates in the window of a crossing. -/
def bandPoint (c : Fin D.numCrossings) (v : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (F.chart c (v.1, v.2.1)) v.2.2

/-- The band at a crossing. -/
def band (c : Fin D.numCrossings) : Set (EuclideanSpace ℝ (Fin 3)) :=
  F.bandPoint c '' SeifertBand.piece

/-- The space over a window. -/
def windowSpace (c : Fin D.numCrossings) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ground ⁻¹' (F.chart c '' openSquare 3)

/-- The coordinates of a point over a window. -/
def bandCoord (c : Fin D.numCrossings) (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  ((F.coord c (ground y)).1, (F.coord c (ground y)).2, y 2)

/-- The equation of a band, increasing to the right of the Seifert circles. -/
def bandEqn (c : Fin D.numCrossings) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  orient c * SeifertBand.bandEqn (F.bandCoord c y).1 (F.bandCoord c y).2.1 (F.bandCoord c y).2.2

/-- The slope in a band. -/
def bandSlope (c : Fin D.numCrossings) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  SeifertBand.slope (F.bandCoord c y).1 (F.bandCoord c y).2.1 (F.bandCoord c y).2.2

lemma orient_ne_zero (c : Fin D.numCrossings) : orient c ≠ 0 := by
  cases h : D.isPositive c <;> simp [orient, h]

lemma bandEqn_eq_zero_iff {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)} :
    F.bandEqn c y = 0 ↔
      SeifertBand.bandEqn (F.bandCoord c y).1 (F.bandCoord c y).2.1 (F.bandCoord c y).2.2 = 0 := by
  simp [bandEqn, orient_ne_zero c]

lemma isOpen_windowSpace (c : Fin D.numCrossings) : IsOpen (F.windowSpace c) :=
  (F.isOpen_image_chart c (isOpen_openSquare 3) subset_rfl).preimage ground.continuous

lemma mem_openSquare_of_mem_piece {v : ℝ × ℝ × ℝ} (hv : v ∈ SeifertBand.piece) :
    (v.1, v.2.1) ∈ openSquare 3 ∧ |v.2.1| < 2 :=
  ⟨mem_openSquare.2 ⟨(SeifertBand.piece_bounds hv).1.trans (by norm_num),
    (SeifertBand.piece_bounds hv).2.1.trans (by norm_num)⟩, (SeifertBand.piece_bounds hv).2.1⟩

/-- A point of the band at height zero is on a corner of the smoothing. -/
lemma corner_of_mem_piece {v : ℝ × ℝ × ℝ} (hv : v ∈ SeifertBand.piece) (h : v.2.2 = 0) :
    |v.1| = width v.2.1 ∧ |v.2.1| ≤ 1 := by
  rcases hv with ⟨h0, -⟩ | ⟨-, h1, h2⟩
  exacts [absurd h h0.ne, ⟨h1, h2⟩]

lemma exists_branchSign_mul {p a : ℝ} (h : |p| = a) : ∃ b, p = branchSign b * a := by
  rcases abs_choice p with h' | h'
  · exact ⟨true, by simp [branchSign, ← h, h']⟩
  · exact ⟨false, by simp [branchSign, ← h, h']⟩

lemma bandPoint_mem_windowSpace (c : Fin D.numCrossings) {v : ℝ × ℝ × ℝ}
    (hv : (v.1, v.2.1) ∈ openSquare 3) : F.bandPoint c v ∈ F.windowSpace c :=
  ⟨_, hv, rfl⟩

lemma bandCoord_bandPoint (c : Fin D.numCrossings) {v : ℝ × ℝ × ℝ}
    (hv : (v.1, v.2.1) ∈ openSquare 3) : F.bandCoord c (F.bandPoint c v) = v := by
  simp [bandCoord, bandPoint, SeifertBand.ground_spacePoint, F.coord_chart c hv]

lemma bandPoint_bandCoord {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.windowSpace c) :
    ((F.bandCoord c y).1, (F.bandCoord c y).2.1) ∈ openSquare 3 ∧
      F.bandPoint c (F.bandCoord c y) = y := by
  obtain ⟨w, hw, he⟩ := hy
  have hc : F.coord c (ground y) = w := he ▸ F.coord_chart c hw
  simp only [bandCoord, bandPoint, hc, Prod.mk.eta, he, SeifertBand.spacePoint_ground]
  exact ⟨hw, trivial⟩

lemma band_subset_windowSpace (c : Fin D.numCrossings) : F.band c ⊆ F.windowSpace c := by
  rintro _ ⟨v, hv, rfl⟩
  exact F.bandPoint_mem_windowSpace c (mem_openSquare_of_mem_piece hv).1

lemma mem_band_iff {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.windowSpace c) : y ∈ F.band c ↔ F.bandCoord c y ∈ SeifertBand.piece := by
  refine ⟨?_, fun h => ⟨_, h, (F.bandPoint_bandCoord hy).2⟩⟩
  rintro ⟨v, hv, rfl⟩
  rwa [F.bandCoord_bandPoint c (mem_openSquare_of_mem_piece hv).1]

lemma eq_of_mem_windowSpace {c c' : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.windowSpace c) (hy' : y ∈ F.windowSpace c') : c = c' := by
  by_contra hne
  exact disjoint_left.1 (F.disjoint_window c c' hne) hy hy'

lemma disjoint_band {c c' : Fin D.numCrossings} (h : c ≠ c') :
    Disjoint (F.band c) (F.band c') :=
  disjoint_left.2 fun _ hy hy' => h (F.eq_of_mem_windowSpace (F.band_subset_windowSpace c hy)
    (F.band_subset_windowSpace c' hy'))

lemma continuous_bandPoint (c : Fin D.numCrossings) : Continuous (F.bandPoint c) :=
  SeifertBand.continuous_spacePoint.comp (((F.contDiff_chart c).continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

lemma isCompact_band (c : Fin D.numCrossings) : IsCompact (F.band c) :=
  SeifertBand.isCompact_piece.image (F.continuous_bandPoint c)

lemma contDiffOn_bandCoord (c : Fin D.numCrossings) :
    ContDiffOn ℝ ∞ (F.bandCoord c) (F.windowSpace c) := by
  have h := (F.contDiffOn_coord c).comp ground.contDiff.contDiffOn (mapsTo_preimage ground _)
  exact h.fst.prodMk (h.snd.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn)

lemma contDiffOn_bandEqn (c : Fin D.numCrossings) :
    ContDiffOn ℝ ∞ (F.bandEqn c) (F.windowSpace c) := by
  have hp : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => SeifertBand.bandEqn v.1 v.2.1 v.2.2 := by
    have := SeifertBand.contDiff_gap
    have := SeifertBand.contDiff_bend
    unfold SeifertBand.bandEqn
    fun_prop
  exact contDiffOn_const.mul (hp.comp_contDiffOn (F.contDiffOn_bandCoord c))

lemma contDiffOn_bandSlope (c : Fin D.numCrossings) :
    ContDiffOn ℝ ∞ (F.bandSlope c) (F.windowSpace c ∩ {y | y 2 < 0}) := by
  have hp : ContDiffOn ℝ ∞ (fun v : ℝ × ℝ × ℝ => SeifertBand.slope v.1 v.2.1 v.2.2)
      {v | v.2.2 < 0} := by
    have := SeifertBand.contDiff_gap
    have := SeifertBand.contDiff_bend
    unfold SeifertBand.slope
    exact ContDiffOn.div (by fun_prop) (by fun_prop) fun v hv => (SeifertBand.bend_pos hv).ne'
  exact hp.comp ((F.contDiffOn_bandCoord c).mono inter_subset_left) fun y hy => hy.2

lemma hasFDerivAt_coord (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3) :
    HasFDerivAt (F.coord c) (fderiv ℝ (F.coord c) (F.chart c w)) (F.chart c w) :=
  (((F.contDiffOn_coord c).contDiffAt
    ((F.isOpen_image_chart c (isOpen_openSquare 3) subset_rfl).mem_nhds
      (mem_image_of_mem _ hw))).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of the equation of a band in a direction given by its coordinates. -/
lemma fderiv_bandEqn (c : Fin D.numCrossings) {p q : ℝ} (hw : (p, q) ∈ openSquare 3) (z : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) {u : ℝ × ℝ} (hu : ground v = F.chartDeriv c (p, q) u) :
    fderiv ℝ (F.bandEqn c) (F.bandPoint c (p, q, z)) v =
      orient c * (gradP p q z * u.1 + gradQ p q z * u.2 + gradZ p q z * v 2) := by
  have hg : ground (F.bandPoint c (p, q, z)) = F.chart c (p, q) := rfl
  have hc := ((hg.symm ▸ F.hasFDerivAt_coord c hw :
    HasFDerivAt (F.coord c) (fderiv ℝ (F.coord c) (F.chart c (p, q)))
      (ground (F.bandPoint c (p, q, z))))).comp (F.bandPoint c (p, q, z))
    (ground.hasFDerivAt (x := F.bandPoint c (p, q, z)))
  have h : HasFDerivAt (F.bandEqn c) _ (F.bandPoint c (p, q, z)) :=
    (SeifertBand.hasFDerivAt_bandEqn hc.fst hc.snd
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).const_mul (orient c)
  rw [h.fderiv]
  simp [Function.comp, bandPoint, SeifertBand.ground_spacePoint, F.coord_chart c hw, hu,
    F.fderiv_coord_chartDeriv c hw]
  ring

/-- The derivative of the slope in a direction given by its coordinates. -/
lemma fderiv_bandSlope (c : Fin D.numCrossings) {p q : ℝ} (hw : (p, q) ∈ openSquare 3) {z : ℝ}
    (hz : z < 0) (v : EuclideanSpace ℝ (Fin 3)) {u : ℝ × ℝ}
    (hu : ground v = F.chartDeriv c (p, q) u) :
    fderiv ℝ (F.bandSlope c) (F.bandPoint c (p, q, z)) v = 2 / bend z *
      ((2 * q + deriv SeifertBand.gap q) * u.2 - 2 * p * u.1 -
        (q ^ 2 + SeifertBand.gap q - p ^ 2) * deriv bend z / bend z * v 2) := by
  have hg : ground (F.bandPoint c (p, q, z)) = F.chart c (p, q) := rfl
  have hc := ((hg.symm ▸ F.hasFDerivAt_coord c hw :
    HasFDerivAt (F.coord c) (fderiv ℝ (F.coord c) (F.chart c (p, q)))
      (ground (F.bandPoint c (p, q, z))))).comp (F.bandPoint c (p, q, z))
    (ground.hasFDerivAt (x := F.bandPoint c (p, q, z)))
  have h : HasFDerivAt (F.bandSlope c) _ (F.bandPoint c (p, q, z)) :=
    SeifertBand.hasFDerivAt_slope hc.fst hc.snd
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      (by simpa [bandPoint, bandCoord] using hz)
  rw [h.fderiv]
  simp [bandCoord, bandPoint, SeifertBand.ground_spacePoint, F.coord_chart c hw, hu,
    F.fderiv_coord_chartDeriv c hw]

/-- The bands are regular. -/
lemma fderiv_bandEqn_ne_zero {c : Fin D.numCrossings} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ F.band c) : fderiv ℝ (F.bandEqn c) y ≠ 0 := by
  obtain ⟨⟨p, q, z⟩, hv, rfl⟩ := hy
  have hw := (mem_openSquare_of_mem_piece hv).1
  intro h0
  have h : SeifertBand.bandEqn p q z = 0 ∧ (z < 0 ∨ |p| = width q) := by
    rcases hv with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> simp only at h1 h2
    · exact ⟨h2, Or.inl h1⟩
    · exact ⟨(SeifertBand.bandEqn_eq_zero_iff_of_nonneg h1.ge).2 (Or.inr h2), Or.inr h2⟩
  refine SeifertBand.grad_ne_zero h.1 h.2 ?_
  have key : ∀ (u : ℝ × ℝ) (r : ℝ), gradP p q z * u.1 + gradQ p q z * u.2 + gradZ p q z * r = 0 :=
    fun u r => by
      have h1 := F.fderiv_bandEqn c hw z (spacePoint (F.chartDeriv c (p, q) u) r)
        (SeifertBand.ground_spacePoint _ _)
      simpa [h0, orient_ne_zero c] using h1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa using key (1, 0) 0
  · simpa using key (0, 1) 0
  · simpa using key 0 1

lemma continuousOn_unitGradient_bandEqn (c : Fin D.numCrossings) :
    ContinuousOn (SeifertBand.unitGradient (F.bandEqn c)) (F.band c) :=
  SeifertBand.continuousOn_unitGradient (F.isOpen_windowSpace c) (F.contDiffOn_bandEqn c)
    (F.band_subset_windowSpace c) fun _ => F.fderiv_bandEqn_ne_zero

lemma two_width_mul_deriv (q : ℝ) :
    2 * width q * deriv width q = 2 * q + deriv SeifertBand.gap q := by
  have h : HasDerivAt (fun t => width t ^ 2) _ q :=
    (((SeifertBand.contDiff_width.differentiable (by simp)) q).hasDerivAt).pow 2
  rw [show (fun t => width t ^ 2) = fun t => t ^ 2 + SeifertBand.gap t from
    funext SeifertBand.sq_width] at h
  have := h.unique ((hasDerivAt_pow 2 q).add
    ((SeifertBand.contDiff_gap.differentiable (by simp)) q).hasDerivAt)
  simpa using this

/-- At a corner of the smoothing the band and the dome increase to the same side. -/
lemma exists_pos_fderiv_capEqn_eq (c : Fin D.numCrossings) (b : Bool) {q : ℝ} (hq : |q| < 2) :
    ∃ a : ℝ, 0 < a ∧
      fderiv ℝ (F.capEqn (F.circleThrough (c, b))) (spacePoint (F.arc (c, b) q) 0) =
        a • fderiv ℝ (F.bandEqn c) (spacePoint (F.arc (c, b) q) 0) := by
  set s := branchSign b with hs
  set k := F.circleThrough (c, b)
  set w : ℝ × ℝ := (s * width q, q) with hwdef
  have hw : w ∈ openSquare 3 := window_mem hq.le
  obtain ⟨t, ht, a₀, ha₀, hT⟩ := F.exists_loop_eq_arc c b hq
  set T := deriv (F.loop k) t with hTdef
  set A := F.levelSign k • fderiv ℝ (F.level k) (F.arc (c, b) q)
  set G : ℝ × ℝ →L[ℝ] ℝ := orient c • (gradP (s * width q) q 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    gradQ (s * width q) q 0 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  set B := G.comp (fderiv ℝ (F.coord c) (F.arc (c, b) q))
  set R := rightOf T with hR
  have hTR : Link.planeCross T R < 0 :=
    planeCross_rightOf_neg ((F.isSmoothJordanCurve_loop k).deriv_ne_zero t)
  have hs2 : s ^ 2 = 1 := by rcases branchSign_cases b with h | h <;> rw [hs, h] <;> norm_num
  have hP : gradP (s * width q) q 0 = 2 * width q ^ 2 := by
    simp only [gradP, SeifertBand.bend_eq_zero le_rfl, mul_pow, hs2, one_mul, SeifertBand.sq_width]
    ring
  have hQ : gradP (s * width q) q 0 * (s * deriv width q) + gradQ (s * width q) q 0 = 0 := by
    simp only [hP, gradQ, SeifertBand.bend_eq_zero le_rfl, ← two_width_mul_deriv q]
    ring
  have hBu : ∀ u, B (F.chartDeriv c w u) =
      orient c * (gradP (s * width q) q 0 * u.1 + gradQ (s * width q) q 0 * u.2) := fun u => by
    simp [B, G, show F.arc (c, b) q = F.chart c w from rfl, F.fderiv_coord_chartDeriv c hw]
    ring
  obtain ⟨u, hu⟩ : ∃ u, F.chartDeriv c w u = R := (F.chartDerivEquiv c hw).surjective R
  have hA : A T = 0 := by
    simp [A, T, ← ht]
    exact Or.inr (F.fderiv_level_deriv_loop k t)
  have hB : B T = 0 := by
    rw [hT, map_smul,
      hBu]
    simp only [mul_one, ← hs, hQ, mul_zero, smul_zero]
  have hAR : 0 < A R := by
    simpa [A, ← ht, R, T] using (F.isJordanLevel k).fderiv_right t
  have hBR : 0 < B R := by
    rw [← hu, hBu]
    have h1 := F.planeCross_chartDeriv c w (s * deriv width q, 1) u
    have h2 : Link.planeCross T R = a₀ * Link.planeCross (F.chartDeriv c w (s * deriv width q, 1))
        (F.chartDeriv c w u) := by
      rw [hu, hT]; simp [Link.planeCross, w]; ring
    rw [h1] at h2
    have h3 := F.orient_mul_planeCross_pos c hw
    have h4 := F.size_pos
    have h5 : a₀ * (F.size ^ 2 / 2) * ((s * deriv width q * u.2 - 1 * u.1) *
        Link.planeCross (F.branchVelocity c w true) (F.branchVelocity c w false)) < 0 := by
      linarith
    have h6 : orient c * (s * deriv width q * u.2 - u.1) < 0 := by
      have h7 : (s * deriv width q * u.2 - 1 * u.1) *
          Link.planeCross (F.branchVelocity c w true) (F.branchVelocity c w false) < 0 :=
        neg_of_mul_neg_right h5 (by positivity)
      rcases F.orient_cases c with h | h <;> rw [h] at h3 ⊢ <;> nlinarith
    have h8 : orient c * (gradP (s * width q) q 0 * u.1 + gradQ (s * width q) q 0 * u.2) =
        2 * width q ^ 2 * -(orient c * (s * deriv width q * u.2 - u.1)) := by
      linear_combination (orient c * u.2) * hQ + (orient c * u.1 -
        orient c * u.2 * (s * deriv width q)) * hP
    rw [h8]
    exact mul_pos (mul_pos two_pos (pow_pos (SeifertBand.width_pos q) 2)) (neg_pos.2 h6)
  obtain ⟨a, ha, hAB⟩ := SeifertBand.exists_pos_smul_eq hTR.ne hA hB hAR hBR
  have hmem : spacePoint (F.arc (c, b) q) 0 ∈ F.dome k := by
    rw [F.mem_dome_iff_of_le (by simpa using zero_le_one.trans (F.one_le_capStart k))]
    exact ⟨le_rfl, t, ht⟩
  refine ⟨(F.capStart k + 1) * a, mul_pos (by linarith [F.one_le_capStart k]) ha,
    ContinuousLinearMap.ext fun v => ?_⟩
  rw [F.fderiv_capEqn_of_mem_wall hmem
    (by simpa using zero_le_one.trans (F.one_le_capStart k)) v]
  have hv : ground v = F.chartDeriv c w (fderiv ℝ (F.coord c) (F.arc (c, b) q) (ground v)) := by
    obtain ⟨u, hu⟩ : ∃ u, F.chartDeriv c w u = ground v :=
      (F.chartDerivEquiv c hw).surjective (ground v)
    rw [show F.arc (c, b) q = F.chart c w from rfl, ← hu, F.fderiv_coord_chartDeriv c hw]
  have h1 : A (ground v) = a * B (ground v) := by rw [hAB]; rfl
  have h2 := F.fderiv_bandEqn c (p := s * width q) (q := q) hw 0 v hv
  rw [show F.bandPoint c (s * width q, q, 0) = spacePoint (F.arc (c, b) q) 0 from rfl] at h2
  simp only [smul_apply, smul_eq_mul, h2, SeifertBand.ground_spacePoint,
    SeifertBand.spacePoint_two, sub_zero]
  simp [A, B, G, gradZ, show deriv bend 0 = 0 from
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
      rw [SeifertBand.bend_eq_zero le_rfl]; exact expNegInvGlue.nonneg _)] at h1 ⊢
  linear_combination (F.capStart k + 1) * h1

end Canon.LinkDiagram.ProjectionFrame
