/-
Small arcs of stated tangles given by framed curves and by bands.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap

/-!
# Small arcs of stated tangles given by framed curves and by bands

A small arc added to a tangle of framed curves is a half circle over a half disc at the boundary, a
small arc added to a tangle of bands is an upright band over a parabola. The half circle is isotopic
to the parabola, inside a column which the tangle misses.

## Main results

* `Links5.exists_isFreeColumn`: a small arc is a parabola in a free column.
* `Links5.exists_isTrivialArcUnion`: a small arc added to a tangle of framed curves gives one added
  to a tangle of bands.
-/

noncomputable section

open Set Function Skein
open Canon.Skein (FramedPoint IsCapExtension IsFreeColumn IsTangleBand TangleClass capBand capModel
  capStated column halfBox halfPlanePoint insertMap insertPoint isTangleBand_single shrinkHalf
  val_halfPlanePoint verticalPoint)
open Canon.Skein.StatedCharacter (capArc_ends capModel_inter_halfBox)
open scoped Manifold ContDiff

namespace Links5

/-! ### The half circle and the parabola -/

/-- The first coordinate on the way from the parabola to the half circle. -/
def bowX (σ t : ℝ) : ℝ := (1 - σ) * (t * (1 - t)) + σ * (Real.sin (Real.pi * t) / 2)

/-- The second coordinate on the way from the parabola to the half circle. -/
def bowY (σ t : ℝ) : ℝ := (1 - σ) * (2 * t - 1) + σ * (-Real.cos (Real.pi * t) / 2)

/-- The framed arcs on the way from the parabola to the half circle. -/
def bow (σ t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (bowX σ t) (bowY σ t) (1 / 2 - (1 + 3 * σ) / 16 * bowY σ t) (1 / 2)

variable {σ : ℝ}

theorem bowX_nonneg (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ bowX σ t :=
  add_nonneg (mul_nonneg (sub_nonneg.2 h₁) (mul_nonneg ht.1 (sub_nonneg.2 ht.2)))
    (mul_nonneg h₀ (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht.2)) two_pos.le))

/-- The arcs on the way are tangles. -/
theorem isTangleBand_bow (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) :
    IsTangleBand (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => bow σ) := by
  have hπ := Real.pi_pos
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - σ) * a + σ * b := fun ha hb =>
    (convex_Ioi (0 : ℝ)) ha hb (sub_nonneg.2 h₁) h₀ (by ring)
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ ht.1) (mul_lt_of_lt_one_right hπ ht.2)
  have hx : ∀ t, HasDerivAt (bowX σ)
      ((1 - σ) * (1 - 2 * t) + σ * (Real.cos (Real.pi * t) * Real.pi / 2)) t := fun t =>
    ((((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).const_mul (1 - σ)).add
      (((((hasDerivAt_id' t).const_mul Real.pi).sin).div_const 2).const_mul σ)).congr_deriv
        (by ring)
  have hy : ∀ t, HasDerivAt (bowY σ)
      ((1 - σ) * 2 + σ * (Real.sin (Real.pi * t) * Real.pi / 2)) t := fun t =>
    ((((hasDerivAt_id' t).const_mul 2).sub_const 1).const_mul (1 - σ) |>.add
      ((((((hasDerivAt_id' t).const_mul Real.pi).cos).neg).div_const 2).const_mul σ)).congr_deriv
        (by ring)
  have hy' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (bowY σ) t := fun t ht => by
    rw [(hy t).deriv]
    exact hpos two_pos (div_pos (mul_pos (hsin t ht) hπ) two_pos)
  have hmono : StrictMonoOn (bowY σ) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ => (hy t).continuousAt.continuousWithinAt)
      fun t ht => hy' t (by rwa [interior_Icc] at ht)
  have hxs : ContDiff ℝ ∞ (bowX σ) := by unfold bowX; fun_prop
  have hys : ContDiff ℝ ∞ (bowY σ) := by unfold bowY; fun_prop
  have y0 : bowY σ 0 = -(1 - σ / 2) := by simp [bowY]; ring
  have y1 : bowY σ 1 = 1 - σ / 2 := by simp [bowY]; ring
  have d0 : deriv (bowX σ) 0 ≠ 0 := by
    rw [(hx 0).deriv]
    simpa using (hpos one_pos (half_pos hπ)).ne'
  have d1 : deriv (bowX σ) 1 ≠ 0 := by
    rw [(hx 1).deriv]
    have := hpos one_pos (half_pos hπ)
    simp only [mul_one, Real.cos_pi]
    linarith
  refine isTangleBand_single one_half_pos hxs hys (contDiff_const.sub (contDiff_const.mul hys))
    (by simp [bowX]) (by simp [bowX]) (fun t ht => hpos (mul_pos ht.1 (sub_pos.2 ht.2))
      (half_pos (hsin t ht))) (fun t ht => ?_) ?_ d0 d1 (fun t ht => ?_)
    fun s hs t ht _ e _ => hmono.injOn hs ht e
  · have h0 := hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1
    have h1 := hmono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2
    rw [y0] at h0
    rw [y1] at h1
    constructor <;> nlinarith
  · rw [y0, y1]
    intro e
    nlinarith
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [.inl d0, .inl d1, .inr (hy' t h).ne']

/-- The arc over a parabola with signs at its higher and its lower end. -/
def bowStated (μ ν : ℤˣ) : Canon.Skein.StatedTangle (EuclideanHalfSpace 2) :=
  ⟨⟨0, 1, _, _, isTangleBand_bow le_rfl zero_le_one⟩, fun p => cond p.2 ν μ⟩

/-- The half circle is isotopic to the parabola. -/
theorem capStated_isIsotopic_bowStated (μ ν : ℤˣ) :
    (capStated μ ν).IsIsotopic (bowStated μ ν) := by
  have h₀ := Real.smoothTransition.nonneg
  have h₁ := Real.smoothTransition.le_one
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine .symm _ _ (.rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun i => i.elim0,
    fun i => i.elim0, fun _ p => bow (Real.smoothTransition p.1) p.2, fun i => i.elim0,
    fun _ => ?_, fun s => ?_, fun i => i.elim0, fun _ t _ => ?_, fun i => i.elim0,
    fun _ t _ => ?_⟩, fun i b => ?_⟩)
  · have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => bowY (Real.smoothTransition p.1) p.2 := by
      unfold bowY; fun_prop
    refine Canon.Skein.contMDiffOn_verticalPoint _ (ContDiff.contDiffOn (by unfold bowX; fun_prop))
      hY.contDiffOn (contDiff_const.sub (((contDiff_const.add (contDiff_const.mul hs)).div_const
        16).mul hY)).contDiffOn fun p hp => bowX_nonneg (h₀ _) (h₁ _) hp.2
  · exact Eq.mp (by congr 1; funext i; exact i.elim0) (isTangleBand_bow (h₀ s) (h₁ s))
  · simp [bowStated]
  · simp [bow, bowX, bowY, capStated, Canon.Skein.capTangle, capBand]
    congr 1
    ring
  · cases b <;> rfl

/-! ### The free column -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- A small arc added to a tangle is a parabola added in a free column. -/
theorem exists_isFreeColumn {o : Canon.ManifoldOrientation (𝓡∂ 2) F} {μ ν : ℤˣ}
    {β α : Canon.Skein.StatedTangle F} (h : IsCapExtension o μ ν β α) :
    ∃ (f : EuclideanHalfSpace 2 → F) (c r : ℝ) (hf : IsFreeColumn o f c r β),
      α.IsIsotopic (hf.insert (bowStated μ ν)) := by
  obtain ⟨ψ, c, r, hψ, ⟨hr, h0, h1, hk⟩, hgap, hα⟩ := h
  have hnorm : ∀ x : EuclideanHalfSpace 2,
      (shrinkHalf x).1 0 ^ 2 + (shrinkHalf x).1 1 ^ 2 < 1 := fun x => by
    have e := Canon.Skein.norm_sq_shrinkPlane x.1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at e
    refine e.trans_lt ((div_lt_one (by positivity)).2 ?_)
    linarith [sq_nonneg ‖x.1‖]
  have hfix : ∀ x : EuclideanHalfSpace 2, x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 4 →
      shrinkHalf x = x := fun x hx => Subtype.ext (by
    show √(2 / (1 + 4 * ‖x.1‖ ^ 2)) • x.1 = x.1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx]
    norm_num)
  have hzero : shrinkHalf (halfPlanePoint 0) = halfPlanePoint 0 := by
    have e : (halfPlanePoint 0).1 = 0 := by
      ext i
      fin_cases i <;> simp [halfPlanePoint]
    exact Subtype.ext (by simp [shrinkHalf, Canon.Skein.shrinkPlane, e])
  have hf : IsFreeColumn o (ψ ∘ shrinkHalf) c r β := by
    refine ⟨hψ.comp Canon.Skein.isPositiveHalfPlaneChart_shrinkHalf, hr, h0, h1, fun x z hz hx =>
      disjoint_left.1 hk hx ?_, by rwa [comp_apply, hzero]⟩
    obtain ⟨hx0, hx1⟩ : |(shrinkHalf x).1 0| < 1 ∧ |(shrinkHalf x).1 1| < 1 := by
      constructor <;> refine (sq_lt_one_iff_abs_lt_one _).1 ?_ <;>
        nlinarith [hnorm x, sq_nonneg ((shrinkHalf x).1 0), sq_nonneg ((shrinkHalf x).1 1)]
    set y := shrinkHalf x
    have hz' : |(z - c) / r| < 1 := by
      rw [abs_div, abs_of_pos hr, div_lt_one hr, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    refine ⟨!₂[y.1 0, y.1 1, (z - c) / r], ⟨y.2, fun i => ?_⟩, Prod.ext (congrArg ψ ?_) ?_⟩
    · fin_cases i
      exacts [hx0, hx1, hz']
    · refine Subtype.ext ?_
      rw [val_halfPlanePoint (by exact y.2)]
      ext i
      fin_cases i <;> rfl
    · show c + r * ((z - c) / r) = z
      rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel]
  refine ⟨_, c, r, hf, .trans _ _ _ ?_ (hf.insert_isIsotopic (capStated_isIsotopic_bowStated μ ν))⟩
  obtain ⟨hs, he⟩ := hf.agreesInColumn_insert (Canon.Skein.cap_agrees μ ν)
  rw [image_empty, union_empty, show 2 * r * (1 / 2) + (c - r) = c by ring,
    show 2 * r * (1 / 2) = r by ring] at hs he
  have key : ∀ p ∈ capModel ∩ halfBox, column (ψ ∘ halfPlanePoint) c r p =
      column ((ψ ∘ shrinkHalf) ∘ id ∘ halfPlanePoint) c r p := fun p hp =>
    Prod.ext (congrArg ψ (hfix _ (by
      rw [val_halfPlanePoint hp.2.1]
      exact hp.1.1)).symm) rfl
  refine Canon.Skein.StatedTangle.isIsotopic_of_statedEnds_eq (hα.1.trans ?_) (hα.2.trans ?_)
  · rw [hs]
    exact congrArg _ (image_congr fun p hp => Canon.Skein.framedPoint_ext (key p hp) rfl)
  · rw [he]
    refine congrArg _ (image_congr fun q hq => Prod.ext (key q.1 ?_) rfl)
    rw [capModel_inter_halfBox]
    rcases hq with rfl | rfl
    exacts [⟨0, left_mem_Icc.2 zero_le_one, capArc_ends.1⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, capArc_ends.2⟩]

/-! ### The bands of the arc -/

omit [T2Space F] in
/-- The standard band in a free column runs along the parabola. -/
theorem isAlong_bow {o : Canon.ManifoldOrientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F}
    {c r : ℝ} {β : Canon.Skein.StatedTangle F} (hf : IsFreeColumn o f c r β) (μ ν : ℤˣ) :
    IsAlong (fun i t => insertPoint f c r ((bowStated μ ν).loop i t))
      (fun j t => insertPoint f c r ((bowStated μ ν).arc j t))
      (fun i : Fin 0 => Prod.map f (fun h => r / 4 * h + (c - r / 8)) ∘ i.elim0)
      (fun _ : Fin 1 => Prod.map f (fun h => r / 4 * h + (c - r / 8)) ∘
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)) := by
  refine ⟨fun i => i.elim0, fun j t ht => Prod.ext (congrArg f (Subtype.ext ?_)) ?_,
    fun i => i.elim0, fun j t ht => ?_⟩
  · simp [arch, bowStated, bow, verticalPoint, halfPlanePoint, bowX, bowY]
  · simp [verticalBand_apply, insertPoint, insertMap, bowStated, bow, verticalPoint, bowY]
    ring
  · have hd : HasDerivAt (fun s => r / 4 * (1 + (0 - 1) * t + 1 / 4 * s) + (c - r / 8))
        (r / 16) 0 := (((((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 4)).const_add
          (1 + (0 - 1) * t)).const_mul (r / 4)).add_const (c - r / 8)).congr_deriv (by ring)
    have e : bandWidth (Prod.map f (fun h => r / 4 * h + (c - r / 8)) ∘
        verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)) t =
          (1 / 16 : ℝ) • (insertPoint f c r ((bowStated μ ν).arc j t)).vector := by
      refine (bandWidth_of_vertical (fun s => rfl) hd.differentiableAt).trans ?_
      rw [hf.vector_insertPoint]
      refine Prod.ext ((congrArg _ (map_zero _)).trans (smul_zero _)).symm (hd.deriv.trans ?_)
      show r / 16 = 1 / 16 * (2 * r * (1 / 2))
      ring
    rw [e]
    exact (isBeside_self.2 ((hf.isTangleBand_insertPoint (isTangleBand_bow le_rfl
      zero_le_one)).independent 0 t ht)).smul_right (by norm_num)

/-- **Small arcs.**  A tangle of framed curves and the same with a small arc correspond to a tangle
of bands and the same with a trivial arc. -/
theorem exists_isTrivialArcUnion (o : Manifold.Orientation (𝓡∂ 2) F) {μ ν : ℤˣ}
    {β α : Canon.Skein.StatedTangle F} (h : IsCapExtension o.toOther μ ν β α) :
    ∃ T T' : StatedSurfaceTangle (𝓡∂ 2) F, StatedTangle.IsTrivialArcUnion o μ ν T T' ∧
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk β ∧
        tangleClassEquiv o (Quot.mk _ T') = TangleClass.mk α := by
  obtain ⟨f, c, r, hf, hα⟩ := exists_isFreeColumn h
  have hr := hf.pos
  set g : ℝ → ℝ := fun h => r / 4 * h + (c - r / 8) with hg
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hgd : ∀ z, 0 < deriv g z := fun z => by
    rw [(((hasDerivAt_id' z).const_mul (r / 4)).add_const (c - r / 8)).deriv]
    positivity
  have hgI : ∀ z ∈ Icc (-3 : ℝ) 3, g z ∈ Ioo (c - r) (c + r) := fun z hz => by
    constructor <;> simp only [hg] <;> nlinarith [hz.1, hz.2]
  have hψ := Export.isOrientedHalfDisc_of_isPositiveHalfPlaneChart hf.chart
  have h₀ := (hψ.isMarkedEmbedding hf.chart.1.injective).isTangleParam_height hgs hgd
    isTangleParam_returnArc
  have hzero : halfPlanePoint 0 = 0 := Subtype.ext (by
    ext i
    fin_cases i
    exacts [max_self 0, rfl])
  -- the part of the thickened surface that the bands of the tangle have to avoid
  set C := connectedComponentIn ((𝓡∂ 2).boundary F) (f 0) with hC
  have hK : IsClosed (Prod.map f g '' standardHalfBall ∪ C ×ˢ Icc (g (-1 / 4)) (g (5 / 4))) := by
    refine ((TwoPunctures.isCompact_standardHalfDisc.prod isCompact_Icc).image
      (hψ.1.continuous.prodMap hgs.continuous)).isClosed.union (IsClosed.prod ?_ isClosed_Icc)
    have hB : IsClosed ((𝓡∂ 2).boundary F) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
    rw [hC, connectedComponentIn_eq_image ((hψ.2.2.2 0).2 rfl)]
    exact hB.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hβ : Disjoint (Prod.map f g '' standardHalfBall ∪ C ×ˢ Icc (g (-1 / 4)) (g (5 / 4)))
      β.image := by
    rw [disjoint_union_left]
    constructor
    · rw [disjoint_left]
      rintro _ ⟨p, hp, rfl⟩
      exact hf.free p.1 _ (hgI _ hp.2)
    · rw [disjoint_left]
      rintro _ ⟨h1, h2⟩ ⟨k, hk, rfl⟩
      refine hf.gap k hk (by rwa [hzero]) ⟨?_, ?_⟩
      · exact (hgI (-1 / 4) (by constructor <;> norm_num)).1.trans_le h2.1
      · exact h2.2.trans_lt (hgI (5 / 4) (by constructor <;> norm_num)).2
  obtain ⟨b, a, hp, -, hal, hd⟩ := exists_isAlong_disjoint β hK hβ
  rw [disjoint_union_left] at hd
  -- the bands of the arc
  have hset : bandSystemSet (fun i : Fin 0 => Prod.map f g ∘ i.elim0) (fun _ : Fin 1 =>
      Prod.map f g ∘ verticalBand (arch fun t => 2 * t - 1) (fun t => 1 + (0 - 1) * t) (1 / 4)) =
        Prod.map f g '' returnArc :=
    (TangleStack.bandSystemSet_comp (Prod.map f g) _ _).trans
      (congrArg _ (returnTangle_bands μ ν))
  have hsub : returnArc ⊆ standardHalfDisc ×ˢ Icc (-1 / 4) (5 / 4) := by
    rintro p ⟨h1, h2⟩
    have hx0 : 0 ≤ p.1.val 0 := p.1.2
    have hx1 : |p.1.val 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have h3 := abs_le.1 h2
    have h4 := abs_le.1 hx1
    refine ⟨fun k => ?_, by constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]⟩
    fin_cases k
    exacts [(abs_of_nonneg hx0).trans_le (by nlinarith), hx1.trans (by norm_num)]
  have hmono : Monotone g := (strictMono_of_deriv_pos hgd).monotone
  have hball : returnArc ⊆ standardHalfBall := hsub.trans
    (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num)))
  have happ := TangleStack.isTangleParam_append_of_ends hp h₀ (by
      rw [hset]
      exact (hd.1.mono_left (image_mono hball)).symm) (by
    rw [hset]
    rintro p hp _ ⟨q, hq, rfl⟩ hpb hqb hpq e
    have hq1 : f q.1 ∈ C := hf.chart.sameBoundaryEdge (p := 0) rfl
      ((hψ.2.2.2 _).1 (mem_boundary_thickening.1 hqb))
    refine disjoint_left.1 hd.2 ⟨?_, ?_⟩ hp
    · rw [hC, connectedComponentIn_eq hq1]
      exact hpq ▸ mem_connectedComponentIn (mem_boundary_thickening.1 hpb)
    · rw [e]
      exact ⟨hmono (hsub hq).2.1, hmono (hsub hq).2.2⟩)
  refine ⟨StatedTangle.ofParam hp fun j b => β.state (j, b),
    StatedTangle.ofParam happ fun j b => (hf.insert (bowStated μ ν)).state (j, b),
    ⟨f, g, hψ, ⟨hgs, hgd⟩, hd.1, ?_, ?_, ?_⟩, tangleClassEquiv_mk o ⟨b, a, hp, hal, rfl⟩,
    (tangleClassEquiv_mk o (α := hf.insert (bowStated μ ν)) ⟨_, _, happ,
      hal.append (isAlong_bow hf μ ν), rfl⟩).trans (Quotient.sound hα).symm⟩
  · rintro p hp hpb hpc _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ ⟨h1, h2⟩
    exact disjoint_left.1 hd.2 ⟨hpc.subset (mem_connectedComponentIn hpb),
      (hmono (by linarith [(abs_le.1 hq.2.2).1])).trans h1,
      h2.trans (hmono (by linarith [(abs_le.1 hq'.2.2).2]))⟩ hp
  · exact (TangleStack.bandSystemSet_append _ _ _ _).trans (congrArg _ hset)
  · funext l
    refine (TangleStack.bandEnds_append a _ (fun j b => β.state (j, b))
      (fun (_ : Fin 1) b => cond b ν μ) l).trans ((congrArg _ (TangleStack.bandEnds_comp
        (Prod.map f g) _ _ l)).trans (Set.ext fun q => ⟨?_, ?_⟩))
    · rintro (hq | ⟨p, hp, rfl⟩)
      · exact .inl (.inl hq)
      · rcases (mem_returnTangle_ends μ ν l p).1 hp with ⟨hu, hl⟩ | ⟨hu, hl⟩
        exacts [.inl (.inr ⟨⟨p, hu, rfl⟩, hl⟩), .inr ⟨⟨p, hu, rfl⟩, hl⟩]
    · rintro ((hq | ⟨⟨p, hp, rfl⟩, hl⟩) | ⟨⟨p, hp, rfl⟩, hl⟩)
      exacts [.inl hq, .inr ⟨p, (mem_returnTangle_ends μ ν l p).2 (.inl ⟨hp, hl⟩), rfl⟩,
        .inr ⟨p, (mem_returnTangle_ends μ ν l p).2 (.inr ⟨hp, hl⟩), rfl⟩]

end Links5
