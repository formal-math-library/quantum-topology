/-
The passage through the chart of the neck arm for a picture with two strands.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePassage
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeStrands
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli

/-!
# Two strands across the neck

The local relation for a full twist of two parallel bands is stated for a chart on a solid
cylinder `Skein.TwoStrand.cylinder δ ρ` whose two bands lie in the plane `p 2 = 0`, along the
first axis.  For the neck twist of the neighbourhood of the standard handlebody that chart is
the inverse `Surface.StandardModel.plusChartSymm g` of the plus chart itself: the model point
`p` goes to the point with chart coordinates `(X, Y, W) = (p 0, p 1, p 2)`, the axis of the
neck twist is the first axis, and the plane `W = 0` is what the bend of the central box makes
of the sheet of level `1`.  On the slab `Surface.twistBall (1 / (4 g)) 4` of the open ball of
radius `2` the chart is smooth, injective and orientation-preserving, with values in the
handlebody and further than `3/2 ρ` from the vertical line through the centre of the hole `0`;
it carries the model twist `Surface.axisTwist (Surface.twistAngle (1 / (6 g)))` to the neck
twist.

Let `S` be a picture in sheet coordinates whose part over the strip `|x - x₀| ≤ δ` consists of
the two horizontal strips `||y| - h| ≤ w` at the level `1`, and `K` the set drawn by the bend of
`S`.  Then `K` meets the image of the cylinder in the image of the straight pair, its image
under the neck twist meets it in the image of the twisted pair, and the two sets agree outside
the cylinder.  Replacing the straight pair by the turn-backs gives the bend of the picture in
which the two strips over `|x - x₀| ≤ δ` are replaced by the planar turn-backs.

## Main statements

* `Surface.StandardModel.contDiffOn_plusChartSymm_twistBall`,
  `Surface.StandardModel.injOn_plusChartSymm_twistBall`,
  `Surface.StandardModel.det_fderiv_plusChartSymm_pos`,
  `Surface.StandardModel.mapsTo_plusChartSymm_twistBall`,
  `Surface.StandardModel.cylinder_subset_twistBall_neck`: the chart.
* `Surface.StandardModel.armTwist_plusChartSymm`: the neck twist in the chart.
* `Surface.StandardModel.sheetChart_boxBend_eq_plusChartSymm_strip`: the bend of a strip in
  the chart.
* `Surface.StandardModel.image_inter_plusChartSymm_cylinder`,
  `Surface.StandardModel.image_armTwist_inter_plusChartSymm_cylinder`,
  `Surface.StandardModel.image_diff_plusChartSymm_cylinder`: the three set conditions.
* `Surface.StandardModel.image_diff_union_plusChartSymm_turnBacks`: the picture with the
  turn-backs.
* `Surface.StandardModel.bandIsotopic_boxBend_of_forall_mem`: the bend of a picture in an open
  subset which need not contain the whole handlebody.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g n : ℕ} {ε κ : ℝ}

/-! ### The inverse of the plus chart on a slab of a ball -/

/-- A slab `|p 0| < 1 / (4 g)` of a ball lies in the image of the neck slab under the plus
chart. -/
theorem twistBall_subset_neckImage (hg : 2 ≤ g) (r : ℝ) :
    twistBall (1 / (4 * g)) r ⊆ neckImage g := by
  obtain ⟨h0, -, h3, -, -⟩ := twist_consts hg
  obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
  intro p hp
  have h1 : |p 0| < 1 / (4 * (g : ℝ)) := hp.1
  show |p 0| < 1 / (3 * (g : ℝ))
  rw [h3]
  rw [e4] at h1
  linarith

/-- The inverse of the plus chart is smooth on the slabs `|p 0| < 1 / (4 g)` of balls. -/
theorem contDiffOn_plusChartSymm_twistBall (hg : 2 ≤ g) (r : ℝ) :
    ContDiffOn ℝ ∞ (plusChartSymm g) (twistBall (1 / (4 * g)) r) :=
  (contDiffOn_plusChartSymm hg).mono fun _ hp => Or.inl (twistBall_subset_neckImage hg r hp)

/-- The inverse of the plus chart is injective on the slabs `|p 0| < 1 / (4 g)` of balls. -/
theorem injOn_plusChartSymm_twistBall (hg : 2 ≤ g) (r : ℝ) :
    InjOn (plusChartSymm g) (twistBall (1 / (4 * g)) r) := fun p hp p' hp' h => by
  rw [← plusChart_plusChartSymm hg (Or.inl (twistBall_subset_neckImage hg r hp)), h,
    plusChart_plusChartSymm hg (Or.inl (twistBall_subset_neckImage hg r hp'))]

/-- **The inverse of the plus chart preserves the orientation**: the determinant of its
derivative in the standard basis is positive at every point of the image of the chart. -/
theorem det_fderiv_plusChartSymm_pos (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ neckImage g ∪ bridgeImage g) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (plusChartSymm g) p (EuclideanSpace.single j (1 : ℝ)) := by
  have hq := plusChartSymm_mem hg hp
  have hopen : neckImage g ∪ bridgeImage g ∈ nhds p := (isOpen_plusImage hg).mem_nhds hp
  have hd' : HasFDerivAt (plusChartSymm g) (fderiv ℝ (plusChartSymm g) p) p :=
    (((contDiffOn_plusChartSymm hg).contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (plusChart g) (fderiv ℝ (plusChart g) (plusChartSymm g p))
      (plusChartSymm g p) :=
    (((contDiffOn_plusChart hg).contDiffAt
      (((isOpen_neckSlab g).union (isOpen_bridgeSlab g)).mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (fun p => plusChart g (plusChartSymm g p))
      ((fderiv ℝ (plusChart g) (plusChartSymm g p)).comp (fderiv ℝ (plusChartSymm g) p)) p :=
    hd.comp p hd'
  have hid : HasFDerivAt (fun p => plusChart g (plusChartSymm g p))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
    refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with p' hp'
    exact plusChart_plusChartSymm hg hp'
  have heq := hcomp.unique hid
  have hdet : LinearMap.det (fderiv ℝ (plusChart g) (plusChartSymm g p) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) *
      LinearMap.det (fderiv ℝ (plusChartSymm g) p :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [← LinearMap.det_comp]
    have h := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      LinearMap.det (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) heq
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h
    exact h
  have h1 : 0 < LinearMap.det (fderiv ℝ (plusChart g) (plusChartSymm g p) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [← basisFun_det_apply_single]
    exact det_fderiv_plusChart_pos hg hq
  rw [basisFun_det_apply_single]
  exact (pos_iff_pos_of_mul_pos (by rw [hdet]; exact one_pos)).1 h1

/-- The points whose first coordinate is closer than `3/2 ρ` to `x₀` lie further than `3/2 ρ`
from the vertical line through the centre of the hole `0`. -/
theorem lt_norm_planeProj_sub_of_abs_lt (hg : 0 < g) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : |q 0 - neckCentre g| < 3 / 2 * holeRadius g) :
    3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖ := by
  have h3 := Complex.abs_re_le_norm (planeProj q - (holeCentre g 0 : ℂ))
  have h4 : (planeProj q).re = q 0 := rfl
  rw [Complex.sub_re, Complex.ofReal_re, h4] at h3
  have h5 := (abs_lt.1 hq).1
  have h6 := le_abs_self (q 0 - holeCentre g 0)
  have h7 := holeCentre_zero hg
  linarith

/-- The inverse of the plus chart carries the slab `|p 0| < 1 / (4 g)` of the open ball of
radius `2` into the handlebody bounded by the standard surface, further than `3/2 ρ` from the
vertical line through the centre of the hole `0`. -/
theorem plusChartSymm_mem_of_mem_twistBall (hg : 2 ≤ g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ twistBall (1 / (4 * g)) 4) :
    defect g (plusChartSymm g p) ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj (plusChartSymm g p) - (holeCentre g 0 : ℂ)‖ := by
  obtain ⟨h0, -, -, -, -⟩ := twist_consts hg
  obtain ⟨e4, -, -, -, -, -⟩ := cutoff_consts g
  have hpI := twistBall_subset_neckImage hg 4 hp
  have hslab := plusChartSymm_mem_neckSlab hg hpI
  have hchart := plusChart_plusChartSymm hg (Or.inl hpI)
  constructor
  · have h1 : defect g (plusChartSymm g p) < 0 * plusWeight g (plusChartSymm g p) := by
      rw [defect_lt_iff hg (Or.inl hslab), hchart, ← norm_sq_eq_three, add_zero]
      exact hp.2
    rw [zero_mul] at h1
    exact h1.le
  · refine lt_norm_planeProj_sub_of_abs_lt (by omega) ?_
    rw [← plusChart_apply_zero_of_mem_neckSlab hg hslab, hchart]
    have h1 : |p 0| < 1 / (4 * (g : ℝ)) := hp.1
    have h2 : holeRadius g = 1 / (g : ℝ) / 3 := by
      unfold holeRadius
      ring
    rw [e4] at h1
    rw [h2]
    linarith

/-- The inverse of the plus chart carries the slab `|p 0| < 1 / (4 g)` of the open ball of
radius `2` into every set which contains the points of the handlebody further than `3/2 ρ` from
the vertical line through the centre of the hole `0`. -/
theorem mapsTo_plusChartSymm_twistBall (hg : 2 ≤ g) {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆ V) :
    MapsTo (plusChartSymm g) (twistBall (1 / (4 * g)) 4) V := fun _ hp =>
  hV (plusChartSymm_mem_of_mem_twistBall hg hp)

/-- The model cylinders of half-length at most `1 / (5 g)` and radius at most `1 / (10 g)` lie
in the slab `|p 0| < 1 / (4 g)` of the open ball of radius `2`. -/
theorem cylinder_subset_twistBall_neck (hg : 2 ≤ g) {δ ρ : ℝ} (hδ : δ ≤ 1 / (5 * g))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (10 * g)) : cylinder δ ρ ⊆ twistBall (1 / (4 * g)) 4 := by
  obtain ⟨h0, hhalf, e5, e4, e10, -, -, -⟩ := bend_consts hg
  rintro p ⟨hp0, hp⟩
  rw [e5] at hδ
  rw [e10] at hρ
  have hp0' := abs_le.1 hp0
  refine ⟨?_, ?_⟩
  · rw [e4]
    exact hp0.trans_lt (by linarith)
  · rw [norm_sq_eq_three]
    have h1 : p 0 ^ 2 ≤ 1 := by nlinarith
    have h2 : ρ ^ 2 ≤ 1 := by nlinarith
    linarith

/-- **The neck twist in the chart** is the rigid twist about the first axis over the slab
`|p 0| ≤ 1 / (6 g)`. -/
theorem armTwist_plusChartSymm (hg : 2 ≤ g) (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ twistBall (1 / (4 * g)) (4 + ε)) :
    armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) (plusChartSymm g p) =
      plusChartSymm g (axisTwist (twistAngle (1 / (6 * g))) p) := by
  have harm := isTwistArm_neck hg hε
  rw [armTwist, conjOn_of_mem (harm.mapsTo_symm hp)]
  show plusChartSymm g (axisTwist _ (plusChart g (plusChartSymm g p))) = _
  rw [harm.rightInvOn hp]

/-! ### The bend in the chart -/

/-- The bend of a horizontal strip of the straight box at the level `1` is the image under the
inverse of the plus chart of a straight strip of the model. -/
theorem sheetChart_boxBend_eq_plusChartSymm_strip (hg : 2 ≤ g) {h w t s : ℝ}
    (h1 : |t| ≤ 1 / (5 * g)) (h2 : |h + w * s| ≤ 1 / (10 * g)) :
    sheetChart g (boxBend g κ 1 ((⟨neckCentre g + t, h + w * s⟩ : ℂ), 1)) =
      plusChartSymm g (strip h w (t, s)) := by
  rw [sheetChart_boxBend_eq_plusChartSymm hg (by
    show |neckCentre g + t - neckCentre g| ≤ 1 / (5 * (g : ℝ))
    rwa [add_sub_cancel_left]) h2]
  congr 1
  ext i
  fin_cases i
  · show neckCentre g + t - neckCentre g = t
    ring
  · rfl
  · show κ * (1 - 1) = 0
    ring

/-! ### Two strands across the neck -/

section Passage

variable {h w δ ρ : ℝ} {S : Set (ℂ × ℝ)}

/-- The bend of a point of the picture over the strip `|x - x₀| ≤ δ` lies in the image of the
straight pair. -/
theorem sheetChart_boxBend_mem_image_straightPair (hg : 2 ≤ g) (hρ : h + w ≤ ρ)
    (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g))
    (hS : ∀ q ∈ S, |q.1.re - neckCentre g| ≤ δ → q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w)
    {q : ℂ × ℝ} (hq : q ∈ S) (hre : |q.1.re - neckCentre g| ≤ δ) :
    sheetChart g (boxBend g κ 1 q) ∈ plusChartSymm g '' straightPair h w δ := by
  obtain ⟨z, ℓ⟩ := q
  obtain ⟨hlev, hstrip⟩ := hS _ hq hre
  have hlev' : ℓ = 1 := hlev
  subst hlev'
  have hstrip' : |(|z.im|) - h| ≤ w := hstrip
  have hre' : |z.re - neckCentre g| ≤ δ := hre
  have him : |z.im| ≤ 1 / (10 * (g : ℝ)) := by linarith [(abs_le.1 hstrip').2]
  refine ⟨!₂[z.re - neckCentre g, z.im, 0], ⟨hre', rfl, hstrip'⟩, ?_⟩
  rw [sheetChart_boxBend_eq_plusChartSymm hg (hre'.trans hδ) him]
  congr 1
  ext i
  fin_cases i
  · rfl
  · rfl
  · show (0 : ℝ) = κ * (1 - 1)
    ring

/-- **The bent picture in the cylinder.**  Let `S` be a picture in sheet coordinates whose part
over the strip `|x - x₀| ≤ δ` consists of the two horizontal strips `||y| - h| ≤ w` at the
level `1`.  The bend of `S` meets the image of the model cylinder in the image of the straight
pair. -/
theorem image_inter_plusChartSymm_cylinder (hg : 2 ≤ g) (hκ : 0 < κ) (hw : 0 < w)
    (hwh : w < h) (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g))
    (hS : ∀ q ∈ S, |q.1.re - neckCentre g| ≤ δ → q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w)
    (hS' : ∀ z : ℂ, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w → (z, 1) ∈ S) :
    sheetChart g '' (boxBend g κ 1 '' S) ∩ plusChartSymm g '' cylinder δ ρ =
      plusChartSymm g '' straightPair h w δ := by
  have hρ0 : 0 ≤ ρ := by linarith
  ext q
  constructor
  · rintro ⟨hq, p, ⟨hp0, hp⟩, rfl⟩
    have hp1 : |p 1| ≤ ρ := by
      refine abs_le_of_sq_le_sq ?_ hρ0
      nlinarith [sq_nonneg (p 2)]
    have hmem := (plusChartSymm_mem_image_boxBend_iff hg hκ (hp0.trans hδ)
      (hp1.trans hρ')).1 hq
    obtain ⟨hlev, hstrip⟩ := hS _ hmem (by
      show |neckCentre g + p 0 - neckCentre g| ≤ δ
      rwa [add_sub_cancel_left])
    have hp2 : p 2 = 0 := by
      have h3 : (1 : ℝ) + p 2 / κ = 1 := hlev
      have h4 : p 2 / κ = 0 := by linarith
      rcases div_eq_zero_iff.1 h4 with h5 | h5
      · exact h5
      · exact absurd h5 hκ.ne'
    exact ⟨p, ⟨hp0, hp2, hstrip⟩, rfl⟩
  · rintro ⟨p, ⟨hp0, hp2, hp1⟩, rfl⟩
    have hp1' : |p 1| ≤ ρ := by linarith [(abs_le.1 hp1).2]
    refine ⟨?_, p, straightPair_subset_cylinder hρ ⟨hp0, hp2, hp1⟩, rfl⟩
    rw [plusChartSymm_mem_image_boxBend_iff hg hκ (hp0.trans hδ) (hp1'.trans hρ'), hp2,
      zero_div, add_zero]
    refine hS' _ ?_ hp1
    show |neckCentre g + p 0 - neckCentre g| ≤ δ
    rwa [add_sub_cancel_left]

/-- The points of the bent picture in the support of the neck twist lie in the image of the
straight pair. -/
theorem mem_image_straightPair_of_mem_neckBand (hg : 2 ≤ g) (hρ : h + w ≤ ρ)
    (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) ≤ δ)
    (hS : ∀ q ∈ S, |q.1.re - neckCentre g| ≤ δ → q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ sheetChart g '' (boxBend g κ 1 '' S))
    (hqB : q ∈ neckBand g) : q ∈ plusChartSymm g '' straightPair h w δ := by
  obtain ⟨_, ⟨⟨z, ℓ⟩, hzS, rfl⟩, rfl⟩ := hq
  have hB : |z.re - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := hqB
  exact sheetChart_boxBend_mem_image_straightPair hg hρ hρ' hδ hS hzS (hB.trans hδ')

/-- **The twisted picture in the cylinder.**  Let `S` be a picture in sheet coordinates whose
part over the strip `|x - x₀| ≤ δ` consists of the two horizontal strips `||y| - h| ≤ w` at
the level `1`.  The image under the neck twist of the bend of `S` meets the image of the model
cylinder in the image of the twisted pair. -/
theorem image_armTwist_inter_plusChartSymm_cylinder (hg : 2 ≤ g) (hε : 0 < ε) (hκ : 0 < κ)
    (hw : 0 < w) (hwh : w < h) (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (10 * g))
    (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) ≤ δ)
    (hS : ∀ q ∈ S, |q.1.re - neckCentre g| ≤ δ → q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w)
    (hS' : ∀ z : ℂ, |z.re - neckCentre g| ≤ δ → |(|z.im|) - h| ≤ w → (z, 1) ∈ S) :
    armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) ''
        (sheetChart g '' (boxBend g κ 1 '' S)) ∩ plusChartSymm g '' cylinder δ ρ =
      plusChartSymm g '' twistedPair h w (1 / (6 * g)) δ := by
  have harm := isTwistArm_neck hg hε
  have hin := image_inter_plusChartSymm_cylinder hg hκ hw hwh hρ hρ' hδ hS hS'
  have hZ : straightPair h w δ ⊆ twistBall (1 / (4 * (g : ℝ))) (4 + ε) := fun p hp => by
    have h1 := cylinder_subset_twistBall_neck hg hδ (by linarith) hρ'
      (straightPair_subset_cylinder hρ hp)
    exact ⟨h1.1, h1.2.trans (by linarith)⟩
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxp : x ∈ plusChartSymm g '' straightPair h w δ := by
      by_cases hxB : x ∈ neckBand g
      · exact mem_image_straightPair_of_mem_neckBand hg hρ hρ' hδ hδ' hS hx hxB
      · rw [harm.armTwist_of_notMem hxB] at hy
        rw [← hin]
        exact ⟨hx, hy⟩
    obtain ⟨p, hp, rfl⟩ := hxp
    exact ⟨_, ⟨p, hp, rfl⟩, (armTwist_plusChartSymm hg hε (hZ hp)).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hxp : plusChartSymm g p ∈ sheetChart g '' (boxBend g κ 1 '' S) := by
      have h1 : plusChartSymm g p ∈ plusChartSymm g '' straightPair h w δ :=
        mem_image_of_mem _ hp
      rw [← hin] at h1
      exact h1.1
    refine ⟨⟨_, hxp, armTwist_plusChartSymm hg hε (hZ hp)⟩, _, ?_, rfl⟩
    exact (axisTwist_mem_cylinder_iff _).2 (straightPair_subset_cylinder hρ hp)

/-- **The picture and its twist agree outside the cylinder.**  Under the hypotheses of
`Surface.StandardModel.image_armTwist_inter_plusChartSymm_cylinder`, the bend of `S` and its
image under the neck twist have the same points outside the image of the model cylinder. -/
theorem image_diff_plusChartSymm_cylinder (hg : 2 ≤ g) (hε : 0 < ε) (hρ : h + w ≤ ρ)
    (hρ0 : 0 ≤ ρ) (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) (hδ' : 1 / (6 * g) ≤ δ)
    (hS : ∀ q ∈ S, |q.1.re - neckCentre g| ≤ δ → q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w) :
    sheetChart g '' (boxBend g κ 1 '' S) \ plusChartSymm g '' cylinder δ ρ =
      armTwist (neckCore g ε) (plusChart g) (plusChartSymm g) (1 / (6 * g)) ''
        (sheetChart g '' (boxBend g κ 1 '' S)) \ plusChartSymm g '' cylinder δ ρ := by
  have harm := isTwistArm_neck hg hε
  have hZ : straightPair h w δ ⊆ twistBall (1 / (4 * (g : ℝ))) (4 + ε) := fun p hp => by
    have h1 := cylinder_subset_twistBall_neck hg hδ hρ0 hρ'
      (straightPair_subset_cylinder hρ hp)
    exact ⟨h1.1, h1.2.trans (by linarith)⟩
  have hband : ∀ x ∈ sheetChart g '' (boxBend g κ 1 '' S), x ∈ neckBand g →
      x ∈ plusChartSymm g '' straightPair h w δ := fun x hx hxB =>
    mem_image_straightPair_of_mem_neckBand hg hρ hρ' hδ hδ' hS hx hxB
  ext y
  constructor
  · rintro ⟨hy, hyc⟩
    have hyB : y ∉ neckBand g := fun hyB =>
      hyc (image_mono (straightPair_subset_cylinder hρ) (hband y hy hyB))
    exact ⟨⟨y, hy, harm.armTwist_of_notMem hyB⟩, hyc⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxB : x ∉ neckBand g := by
      intro hxB
      obtain ⟨p, hp, rfl⟩ := hband x hx hxB
      refine hy ⟨_, ?_, (armTwist_plusChartSymm hg hε (hZ hp)).symm⟩
      exact (axisTwist_mem_cylinder_iff _).2 (straightPair_subset_cylinder hρ hp)
    rw [harm.armTwist_of_notMem hxB] at hy ⊢
    exact ⟨hx, hy⟩

/-- **The picture with the turn-backs.**  Let `S` be a picture in sheet coordinates whose part
over the strip `|x - x₀| ≤ δ` consists of the two horizontal strips `||y| - h| ≤ w` at the
level `1`.  The bend of `S` outside the image of the model cylinder, together with the image of
the turn-backs, is the bend of the picture obtained from `S` by replacing its part over the
strip by the planar turn-backs at the level `1`. -/
theorem image_diff_union_plusChartSymm_turnBacks (hg : 2 ≤ g) (hρ : h + w ≤ ρ)
    (hρ' : ρ ≤ 1 / (10 * g)) (hδ : δ ≤ 1 / (5 * g)) {μ : ℝ} (hμ : 0 < μ)
    (hμw : μ ≤ 2 * w) (hμh : 9 * μ ≤ h)
    (hS : ∀ q ∈ S, |q.1.re - neckCentre g| ≤ δ → q.2 = 1 ∧ |(|q.1.im|) - h| ≤ w) :
    sheetChart g '' (boxBend g κ 1 '' S) \ plusChartSymm g '' cylinder δ ρ ∪
        plusChartSymm g '' turnBacks h w μ δ =
      sheetChart g '' (boxBend g κ 1 '' (S \ {q | |q.1.re - neckCentre g| ≤ δ} ∪
        (fun p : EuclideanSpace ℝ (Fin 3) => ((⟨neckCentre g + p 0, p 1⟩ : ℂ), (1 : ℝ))) ''
          turnBacks h w μ δ)) := by
  obtain ⟨h0, -, e5, -, -, -, e3, -⟩ := bend_consts hg
  rw [image_union, image_union]
  congr 1
  · ext y
    constructor
    · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hyc⟩
      refine ⟨_, ⟨q, ⟨hq, fun hre => hyc ?_⟩, rfl⟩, rfl⟩
      exact image_mono (straightPair_subset_cylinder hρ)
        (sheetChart_boxBend_mem_image_straightPair hg hρ hρ' hδ hS hq hre)
    · rintro ⟨_, ⟨q, ⟨hq, hre⟩, rfl⟩, rfl⟩
      refine ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨p, ⟨hp0, -⟩, hpq⟩
      have hpI : p ∈ neckImage g := by
        show |p 0| < 1 / (3 * (g : ℝ))
        rw [e3]
        rw [e5] at hδ
        linarith
      have hslab := plusChartSymm_mem_neckSlab hg hpI
      have h1 := plusChart_apply_zero_of_mem_neckSlab hg hslab
      rw [plusChart_plusChartSymm hg (Or.inl hpI), hpq] at h1
      have h2 : sheetChart g (boxBend g κ 1 q) 0 = q.1.re := rfl
      refine hre ?_
      show |q.1.re - neckCentre g| ≤ δ
      rw [← h2, ← h1]
      exact hp0
  · rw [image_image, image_image]
    refine image_congr fun p hp => ?_
    obtain ⟨hp2, -, hp0, hp1⟩ := turnBacks_subset hμ hμw hμh hp
    rw [sheetChart_boxBend_eq_plusChartSymm hg (by
      show |neckCentre g + p 0 - neckCentre g| ≤ 1 / (5 * (g : ℝ))
      rw [add_sub_cancel_left]
      exact hp0.trans hδ) (by
      show |p 1| ≤ 1 / (10 * (g : ℝ))
      linarith)]
    congr 1
    ext i
    fin_cases i
    · show p 0 = neckCentre g + p 0 - neckCentre g
      ring
    · rfl
    · show p 2 = κ * (1 - 1)
      rw [hp2]
      ring

end Passage

/-! ### The bend of a picture in an open subset -/

/-- **A picture is isotopic to its bend**, in an open subset `U` of `ℝ³` which contains the
vertical segments of the closed handlebody over the points of the picture: the framed link of
`U` drawn by a family of bands of the region of sheet coordinates at levels between `-1` and
`1` and the framed link drawn by its bend are joined by an isotopy of bands. -/
theorem bandIsotopic_boxBend_of_forall_mem (hg : 2 ≤ g) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    {b : Fin n → ℝ × ℝ → ℂ × ℝ} (hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b)
    (hΩ : ∀ i p, b i p ∈ sheetDomain g) (hlev : ∀ i p, |(b i p).2| ≤ 1)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i p, ∀ ℓ : ℝ, |ℓ| ≤ 1 → sheetChart g ((b i p).1, ℓ) ∈ U)
    {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) = sheetChart g '' bandSet b)
    (h1 : Subtype.val '' (N₁ : Set U) = sheetChart g '' (boxBend g κ 1 '' bandSet b)) :
    N₀.BandIsotopic N₁ := by
  refine bandIsotopic_sheetChart (B := fun u i p => boxBend g κ u (b i p)) (fun i => ?_)
    (fun u _ => isBandFamily_boxBend hg hκ hb u) (fun u i p => hΩ i p) (fun u i p => ?_) ?_ ?_
  · have hbi : ContDiff ℝ ∞ (b i) := contMDiff_iff_contDiff.1 (hb.1 i)
    exact (contDiff_boxBend hg κ).comp (contDiff_fst.prodMk (hbi.comp contDiff_snd))
  · exact hU i p _ (abs_boxBend_snd_le_one hg hκ hκ' u (hlev i p))
  · rw [h0]
    congr 2
    funext i p
    exact (boxBend_zero g κ (b i p)).symm
  · rw [h1, bandSet_comp]

/-- The point at a level between `-1` and `1` over a point of the region of the sheets further
than `3/2 ρ` from the centre of the hole `0` lies in every set which contains the points of the
handlebody further than `3/2 ρ` from the vertical line through this centre. -/
theorem sheetChart_mem_of_lt_norm {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : {q | defect g q ≤ 0 ∧
      3 / 2 * holeRadius g < ‖planeProj q - (holeCentre g 0 : ℂ)‖} ⊆ V)
    {p : ℂ × ℝ} (hp : p ∈ sheetDomain g) (hs : |p.2| ≤ 1)
    (hoff : 3 / 2 * holeRadius g < ‖p.1 - (holeCentre g 0 : ℂ)‖) : sheetChart g p ∈ V :=
  hV ⟨defect_sheetChart_nonpos hp hs, by
    show 3 / 2 * holeRadius g < ‖planeProj (sheet g p.2 p.1) - (holeCentre g 0 : ℂ)‖
    rw [planeProj_sheet]
    exact hoff⟩

end Surface.StandardModel
