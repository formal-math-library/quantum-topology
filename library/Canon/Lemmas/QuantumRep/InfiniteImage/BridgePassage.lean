/-
The passage through the chart of the bridge arm for a picture with two strands.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeBend
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.TwoStrand.ModelBasic

/-!
# Two strands across the bridge

The local relation for a full twist of two parallel bands is stated for a chart on a solid
cylinder `Skein.TwoStrand.cylinder δ ρ` whose two bands lie in the plane `p 2 = 0`, along the
first axis.  This file provides that chart for the bridge twist of the neighbourhood of the
standard handlebody, and reads a picture drawn in sheet coordinates in it.

`Surface.StandardModel.bridgeModelChart g` is the inverse chart of the bridge arm after a quarter
turn about the axis: the model point `p` goes to the point with chart coordinates
`(Y, W, X) = (p 0, -p 2, p 1)`.  It is smooth, injective and orientation-preserving on the slab
`Surface.twistBall (1 / (9 g)) (4 + ε)` of a ball, with values in the neighbourhood, and it
carries the model twist `Surface.axisTwist (Surface.twistAngle (1 / (12 g)))` to the bridge
twist.  At time `1` the bend of the central box carries the point at the level `ℓ` over the
point `z` of the straight box to the image of the model point
`(im z, re z - x₀, -κ (ℓ - 1))`.

Let `S` be a picture in sheet coordinates whose part over the rectangle `|y| ≤ δ`,
`|x - x₀| < 1 / g` consists of the two vertical strips `||x - x₀| - h| ≤ w` at the level `1`,
`L` the framed link drawn by the bend of `S` and `LT` its image under the bridge twist.  Then
`L` meets the image of the cylinder in the image of the straight pair, `LT` in the image of the
twisted pair, and the two links agree outside it.  Hence a two-strand relation
`[LT] = A⁸ [L] + (A⁶ - A²) [Le]` in the model chart, with caps `C` in the plane `p 2 = 0` of the
cylinder, computes the bridge twist on the class of the lift of a planar picture with two
vertical strips: the link `Le` is the bend of the lift of the picture with the strips cut out
and the caps put in.

## Main definitions and statements

* `Surface.StandardModel.bridgeModelChart`, with `contDiffOn_bridgeModelChart`,
  `mapsTo_bridgeModelChart`, `injOn_bridgeModelChart`, `det_fderiv_bridgeModelChart_pos`,
  `cylinder_subset_twistBall`.
* `Surface.StandardModel.bridgeTwist_bridgeModelChart`: the bridge twist in the model chart.
* `Surface.StandardModel.sheetChart_boxBend_eq_bridgeModelChart`,
  `Surface.StandardModel.bridgeModelChart_mem_image_boxBend_iff`: the bend in the model chart.
* `Surface.StandardModel.image_inter_bridgeModelChart_cylinder`,
  `Surface.StandardModel.image_bridgeTwist_inter_bridgeModelChart_cylinder`,
  `Surface.StandardModel.image_diff_bridgeModelChart_cylinder`: the three set conditions.
* `Surface.StandardModel.image_diff_bridgeModelChart_cylinder_union`: the picture with the
  strips replaced by caps.
* `Surface.StandardModel.exists_map_bridgeTwist_mk_eq`,
  `Surface.StandardModel.map_bridgeTwist_mk_eq_of_bandSet_eq`: the bridge twist on the class of a
  planar picture with two vertical strips, from a two-strand relation in the model chart.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g : ℕ} {ε κ : ℝ}

/-! ### The model chart of the bridge arm -/

/-- The quarter turn about the first axis is `(p₀, p₁, p₂) ↦ (p₀, -p₂, p₁)`. -/
theorem rotAxis_pi_div_two (p : EuclideanSpace ℝ (Fin 3)) :
    rotAxis (Real.pi / 2) p = !₂[p 0, -p 2, p 1] := by
  rw [rotAxis_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i
  fin_cases i <;> simp

/-- The model chart of the bridge arm: the inverse of the chart of the bridge arm after a
quarter turn about the axis.  The model point `p` goes to the point of the neighbourhood of the
handlebody with chart coordinates `(Y, W, X) = (p 0, -p 2, p 1)`, so that the plane `p 2 = 0`
of the model is the plane `W = 0` of the chart, which the bend of the central box makes the
sheet of level `1`. -/
def bridgeModelChart (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  bridgeChartSymm g (rotAxis (Real.pi / 2) p)

/-- The chart of the bridge model in coordinates: the point `p` goes to the point of the
handlebody with chart coordinates `(p 0, -p 2, p 1)`. -/
theorem bridgeModelChart_apply (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    bridgeModelChart g p = bridgeChartSymm g !₂[p 0, -p 2, p 1] := by
  rw [bridgeModelChart, rotAxis_pi_div_two]

/-- Rotations about the first axis preserve the slabs of balls. -/
theorem rotAxis_mem_twistBall (θ : ℝ) {δ r : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p ∈ twistBall δ r) : rotAxis θ p ∈ twistBall δ r :=
  axisTwist_mem_twistBall (fun _ => θ) h

/-- The quarter turn commutes with the twists about the same axis. -/
theorem rotAxis_axisTwist (α : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    rotAxis α (axisTwist θ p) = axisTwist θ (rotAxis α p) := by
  have h0 : (rotAxis α p) 0 = p 0 := axisTwist_apply_zero (fun _ => α) p
  unfold axisTwist
  rw [h0]
  show rotAxisLinear α (rotAxisLinear (θ (p 0)) p) = rotAxisLinear (θ (p 0)) (rotAxisLinear α p)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, rotAxisLinear_comp, rotAxisLinear_comp,
    add_comm]

/-- The model chart is smooth on the slab of the ball. -/
theorem contDiffOn_bridgeModelChart (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    ContDiffOn ℝ ∞ (bridgeModelChart g) (twistBall (1 / (9 * g)) (4 + ε)) :=
  (isTwistArm_bridge hg hε hε').contDiffOn_symm.comp
    (rotAxis (Real.pi / 2)).toContinuousLinearEquiv.contDiff.contDiffOn
    fun _ hp => rotAxis_mem_twistBall _ hp

/-- The model chart carries the slab of the ball into the solid cylinder about the bridge
disc. -/
theorem bridgeModelChart_mem_bridgeCore (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall (1 / (9 * g)) (4 + ε)) :
    bridgeModelChart g p ∈ bridgeCore g ε :=
  (isTwistArm_bridge hg hε hε').mapsTo_symm (rotAxis_mem_twistBall _ hp)

/-- The model chart carries the slab of the ball into the neighbourhood of the handlebody. -/
theorem mapsTo_bridgeModelChart (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    MapsTo (bridgeModelChart g) (twistBall (1 / (9 * g)) (4 + ε))
      (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) := fun _ hp =>
  (isTwistArm_bridge hg hε hε').subset (bridgeModelChart_mem_bridgeCore hg hε hε' hp)

/-- The chart of the bridge arm undoes the model chart up to the quarter turn. -/
theorem bridgeChart_bridgeModelChart (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall (1 / (9 * g)) (4 + ε)) :
    bridgeChart g (bridgeModelChart g p) = rotAxis (Real.pi / 2) p :=
  (isTwistArm_bridge hg hε hε').rightInvOn (rotAxis_mem_twistBall _ hp)

/-- The model chart is injective on the slab of the ball. -/
theorem injOn_bridgeModelChart (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    InjOn (bridgeModelChart g) (twistBall (1 / (9 * g)) (4 + ε)) := fun p hp p' hp' h => by
  have h1 := bridgeChart_bridgeModelChart hg hε hε' hp
  rw [h, bridgeChart_bridgeModelChart hg hε hε' hp'] at h1
  exact (rotAxis (Real.pi / 2)).injective h1.symm

/-- **The bridge twist in the model chart** is the rigid twist about the first axis over the
slab `|p 0| ≤ 1 / (12 g)`. -/
theorem bridgeTwist_bridgeModelChart (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall (1 / (9 * g)) (4 + ε))
    {q : handleNbhd hg ε} (hq : (q : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p) :
    (bridgeTwist hg hε hε' q : EuclideanSpace ℝ (Fin 3)) =
      bridgeModelChart g (axisTwist (twistAngle (1 / (12 * g))) p) := by
  have harm := isTwistArm_bridge hg hε hε'
  have hqD : (q : EuclideanSpace ℝ (Fin 3)) ∈ bridgeCore g ε := by
    rw [hq]
    exact bridgeModelChart_mem_bridgeCore hg hε hε' hp
  have hTD : (bridgeTwist hg hε hε' q : EuclideanSpace ℝ (Fin 3)) ∈ bridgeCore g ε :=
    (bridgeTwist_mem_bridgeCore_iff hg hε hε').2 hqD
  have h1 := bridgeChart_bridgeTwist hg hε hε' hqD
  rw [hq, bridgeChart_bridgeModelChart hg hε hε' hp, ← rotAxis_axisTwist] at h1
  rw [← harm.leftInvOn hTD, h1]
  rfl

/-- The model cylinders of half-length at most `1 / (10 g)` and radius at most `1 / (5 g)` lie in
the slab of the ball. -/
theorem cylinder_subset_twistBall (hg : 2 ≤ g) (hε : 0 < ε) {δ ρ : ℝ}
    (hδ : δ ≤ 1 / (10 * g)) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (5 * g)) :
    cylinder δ ρ ⊆ twistBall (1 / (9 * g)) (4 + ε) := by
  obtain ⟨h0, hhalf, e5, -, e10, e9, -, -⟩ := bend_consts hg
  rintro p ⟨hp0, hp⟩
  rw [e10] at hδ
  rw [e5] at hρ
  have hp0' := abs_le.1 hp0
  refine ⟨?_, ?_⟩
  · rw [e9]
    exact hp0.trans_lt (by linarith)
  · rw [norm_sq_eq_three]
    have h1 : p 0 ^ 2 ≤ 1 := by nlinarith
    have h2 : ρ ^ 2 ≤ 1 := by nlinarith
    linarith

/-! ### The model chart preserves the orientation -/

/-- The determinant in the standard basis of the images of the basis vectors under a linear map
of `ℝ³` is the determinant of the map. -/
theorem basisFun_det_apply_single
    (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      D (EuclideanSpace.single j (1 : ℝ))) =
      LinearMap.det (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  have h : (fun j => D (EuclideanSpace.single j (1 : ℝ))) =
      (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j
    simp
  rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- The cyclic permutation of the coordinates has positive determinant: its cube is the
identity. -/
theorem det_coordCycle_pos :
    0 < LinearMap.det (coordCycle.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) := by
  set f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    coordCycle.toLinearEquiv.toLinearMap
  have h3 : f ∘ₗ f ∘ₗ f = LinearMap.id := by
    ext p i
    fin_cases i <;> rfl
  have hd : LinearMap.det f * (LinearMap.det f * LinearMap.det f) = 1 := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp, h3, LinearMap.det_id]
  by_contra hneg
  push Not at hneg
  nlinarith [sq_nonneg (LinearMap.det f)]

/-- **The inverse chart of the bridge arm preserves the orientation**: the determinant of its
derivative in the standard basis is positive on the slab of the ball. -/
theorem det_fderiv_bridgeChartSymm_pos (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall (1 / (9 * g)) (4 + ε)) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (bridgeChartSymm g) p (EuclideanSpace.single j (1 : ℝ)) := by
  have harm := isTwistArm_bridge hg hε hε'
  have hqs : bridgeChartSymm g p ∈ bridgeSlab g :=
    bridgeCore_subset_bridgeSlab hg ε (harm.mapsTo_symm hp)
  have hopen : twistBall (1 / (9 * (g : ℝ))) (4 + ε) ∈ nhds p :=
    (isOpen_twistBall _ _).mem_nhds hp
  have hd' : HasFDerivAt (bridgeChartSymm g) (fderiv ℝ (bridgeChartSymm g) p) p :=
    ((harm.contDiffOn_symm.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (plusChart g) (fderiv ℝ (plusChart g) (bridgeChartSymm g p))
      (bridgeChartSymm g p) :=
    ((contDiffAt_plusChart_of_mem_bridgeSlab hg hqs).differentiableAt (by simp)).hasFDerivAt
  have h12 : HasFDerivAt (fun p => plusChart g (bridgeChartSymm g p))
      ((fderiv ℝ (plusChart g) (bridgeChartSymm g p)).comp (fderiv ℝ (bridgeChartSymm g) p)) p :=
    hd.comp p hd'
  have hcomp : HasFDerivAt (fun p => bridgeChart g (bridgeChartSymm g p))
      ((coordCycle.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((fderiv ℝ (plusChart g) (bridgeChartSymm g p)).comp (fderiv ℝ (bridgeChartSymm g) p))) p :=
    coordCycle.toContinuousLinearEquiv.hasFDerivAt.comp p h12
  have hid : HasFDerivAt (fun p => bridgeChart g (bridgeChartSymm g p))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
    refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with p' hp'
    exact harm.rightInvOn hp'
  have heq := hcomp.unique hid
  have hdet : LinearMap.det (coordCycle.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) *
      (LinearMap.det (fderiv ℝ (plusChart g) (bridgeChartSymm g p) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3)) *
        LinearMap.det (fderiv ℝ (bridgeChartSymm g) p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 3))) = 1 := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]
    have h := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      LinearMap.det (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) heq
    simp only [ContinuousLinearMap.coe_id, LinearMap.det_id] at h
    exact h
  have h1 : 0 < LinearMap.det (fderiv ℝ (plusChart g) (bridgeChartSymm g p) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [← basisFun_det_apply_single]
    exact det_fderiv_plusChart_pos hg (Or.inr hqs)
  rw [basisFun_det_apply_single]
  have h2 := mul_pos det_coordCycle_pos h1
  rw [← mul_assoc] at hdet
  exact (pos_iff_pos_of_mul_pos (by rw [hdet]; exact one_pos)).1 h2

/-- **The model chart preserves the orientation**: the determinant of its derivative in the
standard basis is positive on the slab of the ball. -/
theorem det_fderiv_bridgeModelChart_pos (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall (1 / (9 * g)) (4 + ε)) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ (bridgeModelChart g) p (EuclideanSpace.single j (1 : ℝ)) := by
  have harm := isTwistArm_bridge hg hε hε'
  have hp' : rotAxis (Real.pi / 2) p ∈ twistBall (1 / (9 * (g : ℝ))) (4 + ε) :=
    rotAxis_mem_twistBall _ hp
  have hd' : HasFDerivAt (bridgeChartSymm g)
      (fderiv ℝ (bridgeChartSymm g) (rotAxis (Real.pi / 2) p)) (rotAxis (Real.pi / 2) p) :=
    ((harm.contDiffOn_symm.contDiffAt ((isOpen_twistBall _ _).mem_nhds hp')).differentiableAt
      (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (bridgeModelChart g)
      ((fderiv ℝ (bridgeChartSymm g) (rotAxis (Real.pi / 2) p)).comp
        ((rotAxis (Real.pi / 2)).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) p :=
    hd'.comp p (rotAxis (Real.pi / 2)).toContinuousLinearEquiv.hasFDerivAt
  rw [hcomp.fderiv, basisFun_det_apply_single]
  have h1 := det_fderiv_bridgeChartSymm_pos hg hε hε' hp'
  rw [basisFun_det_apply_single] at h1
  have h2 := det_rotAxis_pos (Real.pi / 2)
  have h3 : LinearMap.det (((fderiv ℝ (bridgeChartSymm g) (rotAxis (Real.pi / 2) p)).comp
      ((rotAxis (Real.pi / 2)).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      LinearMap.det (fderiv ℝ (bridgeChartSymm g) (rotAxis (Real.pi / 2) p) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) *
      LinearMap.det ((rotAxis (Real.pi / 2)).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) := by
    rw [← LinearMap.det_comp]
    rfl
  rw [h3]
  exact mul_pos h1 h2

/-! ### The bend in the model chart -/

/-- **The dictionary of the bend in the model chart.**  A model point `p` with
`|p 0| ≤ 1 / (10 g)` and `|p 1| ≤ 1 / (5 g)` is carried by the model chart into the image of the
bend of a set `S` of sheet coordinates exactly when `S` contains the point at the level
`1 - p 2 / κ` over the point `(x₀ + p 1, p 0)` of the plane. -/
theorem bridgeModelChart_mem_image_boxBend_iff (hg : 2 ≤ g) (hκ : 0 < κ) {S : Set (ℂ × ℝ)}
    {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| ≤ 1 / (10 * g)) (h1 : |p 1| ≤ 1 / (5 * g)) :
    bridgeModelChart g p ∈ sheetChart g '' (boxBend g κ 1 '' S) ↔
      ((⟨neckCentre g + p 1, p 0⟩ : ℂ), 1 - p 2 / κ) ∈ S := by
  rw [bridgeModelChart_apply, bridgeChartSymm_mem_image_boxBend_iff hg hκ (by simpa using h0)
    (by simpa using h1)]
  have e : (1 : ℝ) + (!₂[p 0, -p 2, p 1] : EuclideanSpace ℝ (Fin 3)) 1 / κ = 1 - p 2 / κ := by
    show 1 + -p 2 / κ = 1 - p 2 / κ
    ring
  rw [e]
  rfl

/-- **The bend in the model chart.**  At time `1` the bend of the point at the level `ℓ` over
the point `z` of the straight box is the image under the model chart of the point
`(im z, re z - x₀, -κ (ℓ - 1))`. -/
theorem sheetChart_boxBend_eq_bridgeModelChart (hg : 2 ≤ g) (hκ : 0 < κ) {z : ℂ}
    (h1 : |z.re - neckCentre g| ≤ 1 / (5 * g)) (h2 : |z.im| ≤ 1 / (10 * g)) (ℓ : ℝ) :
    sheetChart g (boxBend g κ 1 (z, ℓ)) =
      bridgeModelChart g !₂[z.im, z.re - neckCentre g, -(κ * (ℓ - 1))] := by
  have h := (bridgeModelChart_mem_image_boxBend_iff hg hκ (S := {(z, ℓ)})
    (p := !₂[z.im, z.re - neckCentre g, -(κ * (ℓ - 1))]) h2 h1).2 (by
      rw [mem_singleton_iff]
      refine Prod.ext (Complex.ext ?_ rfl) ?_
      · show neckCentre g + (z.re - neckCentre g) = z.re
        ring
      · show 1 - -(κ * (ℓ - 1)) / κ = ℓ
        field_simp
        ring)
  rw [image_singleton, image_singleton, mem_singleton_iff] at h
  exact h.symm

/-- The bend of a vertical strip of the straight box at the level `1` is the image under the
model chart of a straight strip of the model. -/
theorem sheetChart_boxBend_eq_bridgeModelChart_strip (hg : 2 ≤ g) (hκ : 0 < κ) {h w t s : ℝ}
    (h1 : |h + w * s| ≤ 1 / (5 * g)) (h2 : |t| ≤ 1 / (10 * g)) :
    sheetChart g (boxBend g κ 1 ((⟨neckCentre g + (h + w * s), t⟩ : ℂ), 1)) =
      bridgeModelChart g (strip h w (t, s)) := by
  rw [sheetChart_boxBend_eq_bridgeModelChart hg hκ (by
    show |neckCentre g + (h + w * s) - neckCentre g| ≤ 1 / (5 * (g : ℝ))
    rwa [add_sub_cancel_left]) h2]
  congr 1
  ext i
  fin_cases i
  · rfl
  · show neckCentre g + (h + w * s) - neckCentre g = h + w * s
    ring
  · show -(κ * (1 - 1)) = 0
    ring

/-! ### Two strands across the bridge -/

section Passage

variable {h w δ ρ : ℝ} {S : Set (ℂ × ℝ)}

/-- **The bent picture in the cylinder.**  Let `S` be a picture in sheet coordinates whose part
over the rectangle `|y| ≤ δ`, `|x - x₀| < 1 / g` consists of the two vertical strips
`||x - x₀| - h| ≤ w` at the level `1`.  The bend of `S` meets the image of the model cylinder in
the image of the straight pair. -/
theorem image_inter_bridgeModelChart_cylinder (hg : 2 ≤ g) (hκ : 0 < κ) (hw : 0 < w)
    (hwh : w < h) (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g))
    (hS : ∀ q ∈ S, |q.1.im| ≤ δ → |q.1.re - neckCentre g| < 1 / g →
      q.2 = 1 ∧ |(|q.1.re - neckCentre g|) - h| ≤ w)
    (hS' : ∀ z : ℂ, |z.im| ≤ δ → |(|z.re - neckCentre g|) - h| ≤ w → (z, 1) ∈ S) :
    sheetChart g '' (boxBend g κ 1 '' S) ∩ bridgeModelChart g '' cylinder δ ρ =
      bridgeModelChart g '' straightPair h w δ := by
  obtain ⟨h0, hhalf, e5, -, e10, -, -, -⟩ := bend_consts hg
  have hρ0 : 0 ≤ ρ := by linarith
  ext q
  constructor
  · rintro ⟨hq, p, ⟨hp0, hp⟩, rfl⟩
    have hp1 : |p 1| ≤ ρ := by
      refine abs_le_of_sq_le_sq ?_ hρ0
      nlinarith [sq_nonneg (p 2)]
    have hmem := (bridgeModelChart_mem_image_boxBend_iff hg hκ (hp0.trans hδ)
      (hp1.trans hρ')).1 hq
    obtain ⟨hlev, hstrip⟩ := hS _ hmem hp0 (by
      show |neckCentre g + p 1 - neckCentre g| < 1 / (g : ℝ)
      rw [add_sub_cancel_left]
      rw [e5] at hρ'
      linarith)
    have hp2 : p 2 = 0 := by
      have h3 : (1 : ℝ) - p 2 / κ = 1 := hlev
      have h4 : p 2 / κ = 0 := by linarith
      rcases div_eq_zero_iff.1 h4 with h5 | h5
      · exact h5
      · exact absurd h5 hκ.ne'
    refine ⟨p, ⟨hp0, hp2, ?_⟩, rfl⟩
    have h3 : |(|neckCentre g + p 1 - neckCentre g|) - h| ≤ w := hstrip
    rwa [add_sub_cancel_left] at h3
  · rintro ⟨p, ⟨hp0, hp2, hp1⟩, rfl⟩
    have hp1' : |p 1| ≤ ρ := by linarith [(abs_le.1 hp1).2]
    refine ⟨?_, p, straightPair_subset_cylinder hρ ⟨hp0, hp2, hp1⟩, rfl⟩
    rw [bridgeModelChart_mem_image_boxBend_iff hg hκ (hp0.trans hδ) (hp1'.trans hρ'), hp2,
      zero_div, sub_zero]
    refine hS' _ hp0 ?_
    show |(|neckCentre g + p 1 - neckCentre g|) - h| ≤ w
    rwa [add_sub_cancel_left]

/-- The points of the bent picture in the support of the bridge twist lie in the image of the
straight pair. -/
theorem mem_image_straightPair_of_mem_bridgeBand (hg : 2 ≤ g) (hκ : 0 < κ)
    (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g)) (hδ' : 1 / (12 * g) ≤ δ)
    (hS : ∀ q ∈ S, |q.1.im| ≤ δ → |q.1.re - neckCentre g| < 1 / g →
      q.2 = 1 ∧ |(|q.1.re - neckCentre g|) - h| ≤ w)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ sheetChart g '' (boxBend g κ 1 '' S))
    (hqB : q ∈ bridgeBand g) : q ∈ bridgeModelChart g '' straightPair h w δ := by
  obtain ⟨h0, hhalf, e5, -, e10, -, -, -⟩ := bend_consts hg
  obtain ⟨_, ⟨⟨z, ℓ⟩, hzS, rfl⟩, rfl⟩ := hq
  obtain ⟨hB1, hB2⟩ := hqB
  have hq0 : sheetChart g (boxBend g κ 1 (z, ℓ)) 0 = z.re := rfl
  have hq1 : sheetChart g (boxBend g κ 1 (z, ℓ)) 1 = z.im := rfl
  rw [hq1] at hB1
  rw [hq0] at hB2
  have him : |z.im| ≤ δ := hB1.trans hδ'
  have hre : |z.re - neckCentre g| < 1 / (g : ℝ) := by
    refine hB2.trans_lt ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hg0 : (0 : ℝ) < g := by positivity
    nlinarith
  obtain ⟨hlev, hstrip⟩ := hS _ hzS him hre
  have hlev' : ℓ = 1 := hlev
  subst hlev'
  have hstrip' : |(|z.re - neckCentre g|) - h| ≤ w := hstrip
  have hre' : |z.re - neckCentre g| ≤ 1 / (5 * (g : ℝ)) := by
    linarith [(abs_le.1 hstrip').2]
  refine ⟨!₂[z.im, z.re - neckCentre g, 0], ⟨him, rfl, hstrip'⟩, ?_⟩
  rw [sheetChart_boxBend_eq_bridgeModelChart hg hκ hre' (him.trans hδ)]
  congr 1
  ext i
  fin_cases i
  · rfl
  · rfl
  · show (0 : ℝ) = -(κ * (1 - 1))
    ring

/-- **The twisted picture in the cylinder.**  Let `S` be a picture in sheet coordinates whose
part over the rectangle `|y| ≤ δ`, `|x - x₀| < 1 / g` consists of the two vertical strips
`||x - x₀| - h| ≤ w` at the level `1`, and `K` the set of the neighbourhood of the handlebody
drawn by the bend of `S`.  The image of `K` under the bridge twist meets the image of the model
cylinder in the image of the twisted pair. -/
theorem image_bridgeTwist_inter_bridgeModelChart_cylinder (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) (hκ : 0 < κ) (hw : 0 < w) (hwh : w < h) (hρ : h + w ≤ ρ)
    (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g)) (hδ' : 1 / (12 * g) ≤ δ)
    (hS : ∀ q ∈ S, |q.1.im| ≤ δ → |q.1.re - neckCentre g| < 1 / g →
      q.2 = 1 ∧ |(|q.1.re - neckCentre g|) - h| ≤ w)
    (hS' : ∀ z : ℂ, |z.im| ≤ δ → |(|z.re - neckCentre g|) - h| ≤ w → (z, 1) ∈ S)
    {K : Set (handleNbhd hg ε)}
    (hK : Subtype.val '' K = sheetChart g '' (boxBend g κ 1 '' S)) :
    Subtype.val '' (bridgeTwist hg hε hε' '' K) ∩ bridgeModelChart g '' cylinder δ ρ =
      bridgeModelChart g '' twistedPair h w (1 / (12 * g)) δ := by
  have hin := image_inter_bridgeModelChart_cylinder hg hκ hw hwh hρ hρ' hδ hS hS'
  rw [← hK] at hin
  have hZ : straightPair h w δ ⊆ twistBall (1 / (9 * (g : ℝ))) (4 + ε) :=
    (straightPair_subset_cylinder hρ).trans
      (cylinder_subset_twistBall hg hε hδ (by linarith) hρ')
  ext y
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hxp : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeModelChart g '' straightPair h w δ := by
      by_cases hxB : (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeBand g
      · exact mem_image_straightPair_of_mem_bridgeBand hg hκ hρ hρ' hδ hδ' hS
          (hK ▸ mem_image_of_mem _ hx) hxB
      · rw [bridgeTwist_of_notMem hg hε hε' hxB] at hy
        rw [← hin]
        exact ⟨mem_image_of_mem _ hx, hy⟩
    obtain ⟨p, hp, hpx⟩ := hxp
    exact ⟨_, ⟨p, hp, rfl⟩, (bridgeTwist_bridgeModelChart hg hε hε' (hZ hp) hpx.symm).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hxp : bridgeModelChart g p ∈ Subtype.val '' K := by
      have h1 : bridgeModelChart g p ∈ bridgeModelChart g '' straightPair h w δ :=
        mem_image_of_mem _ hp
      rw [← hin] at h1
      exact h1.1
    obtain ⟨x, hx, hxp⟩ := hxp
    refine ⟨⟨_, ⟨x, hx, rfl⟩, bridgeTwist_bridgeModelChart hg hε hε' (hZ hp) hxp⟩, _, ?_, rfl⟩
    exact (axisTwist_mem_cylinder_iff _).2 (straightPair_subset_cylinder hρ hp)

/-- **The picture and its twist agree outside the cylinder.**  Under the hypotheses of
`Surface.StandardModel.image_bridgeTwist_inter_bridgeModelChart_cylinder`, the set `K` and its
image under the bridge twist have the same points outside the image of the model cylinder. -/
theorem image_diff_bridgeModelChart_cylinder (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) (hκ : 0 < κ) (hw : 0 < w) (hwh : w < h) (hρ : h + w ≤ ρ)
    (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g)) (hδ' : 1 / (12 * g) ≤ δ)
    (hS : ∀ q ∈ S, |q.1.im| ≤ δ → |q.1.re - neckCentre g| < 1 / g →
      q.2 = 1 ∧ |(|q.1.re - neckCentre g|) - h| ≤ w)
    {K : Set (handleNbhd hg ε)}
    (hK : Subtype.val '' K = sheetChart g '' (boxBend g κ 1 '' S)) :
    Subtype.val '' K \ bridgeModelChart g '' cylinder δ ρ =
      Subtype.val '' (bridgeTwist hg hε hε' '' K) \ bridgeModelChart g '' cylinder δ ρ := by
  have hZ : straightPair h w δ ⊆ twistBall (1 / (9 * (g : ℝ))) (4 + ε) :=
    (straightPair_subset_cylinder hρ).trans
      (cylinder_subset_twistBall hg hε hδ (by linarith) hρ')
  have hband : ∀ x ∈ K, (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeBand g →
      (x : EuclideanSpace ℝ (Fin 3)) ∈ bridgeModelChart g '' straightPair h w δ := fun x hx hxB =>
    mem_image_straightPair_of_mem_bridgeBand hg hκ hρ hρ' hδ hδ' hS
      (hK ▸ mem_image_of_mem _ hx) hxB
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    have hxB : (x : EuclideanSpace ℝ (Fin 3)) ∉ bridgeBand g := fun hxB =>
      hy (image_mono (straightPair_subset_cylinder hρ) (hband x hx hxB))
    exact ⟨⟨_, ⟨x, hx, rfl⟩, by rw [bridgeTwist_of_notMem hg hε hε' hxB]⟩, hy⟩
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
    have hxB : (x : EuclideanSpace ℝ (Fin 3)) ∉ bridgeBand g := by
      intro hxB
      obtain ⟨p, hp, hpx⟩ := hband x hx hxB
      refine hy ⟨_, ?_, (bridgeTwist_bridgeModelChart hg hε hε' (hZ hp) hpx.symm).symm⟩
      exact (axisTwist_mem_cylinder_iff _).2 (straightPair_subset_cylinder hρ hp)
    rw [bridgeTwist_of_notMem hg hε hε' hxB] at hy ⊢
    exact ⟨mem_image_of_mem _ hx, hy⟩

/-- **Replacing the strips by caps.**  Let `T` be a set of the plane and `C` a set of model
points in the plane `p 2 = 0` of the model cylinder.  Removing the image of the model cylinder
from the bend of the lift of `T` to the level `1` and adding the image of `C` gives the bend of
the lift of the set obtained from `T` by removing the rectangle `|y| ≤ δ`, `|x - x₀| ≤ ρ` and
adding the points `(x₀ + p 1, p 0)` for `p` in `C`. -/
theorem image_diff_bridgeModelChart_cylinder_union (hg : 2 ≤ g) (hκ : 0 < κ) (hρ0 : 0 ≤ ρ)
    (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g)) {T : Set ℂ}
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : ∀ p ∈ C, p 2 = 0 ∧ |p 0| ≤ δ ∧ |p 1| ≤ ρ) :
    sheetChart g '' (boxBend g κ 1 '' ((fun z : ℂ => (z, (1 : ℝ))) '' T)) \
        bridgeModelChart g '' cylinder δ ρ ∪ bridgeModelChart g '' C =
      sheetChart g '' (boxBend g κ 1 '' ((fun z : ℂ => (z, (1 : ℝ))) ''
        (T \ {z | |z.im| ≤ δ ∧ |z.re - neckCentre g| ≤ ρ} ∪
          (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) '' C))) := by
  have hcap : ∀ p ∈ C, sheetChart g (boxBend g κ 1 ((⟨neckCentre g + p 1, p 0⟩ : ℂ), 1)) =
      bridgeModelChart g p := by
    intro p hp
    obtain ⟨hp2, hp0, hp1⟩ := hC p hp
    rw [sheetChart_boxBend_eq_bridgeModelChart hg hκ (by
      show |neckCentre g + p 1 - neckCentre g| ≤ 1 / (5 * (g : ℝ))
      rw [add_sub_cancel_left]
      exact hp1.trans hρ') (hp0.trans hδ)]
    congr 1
    ext i
    fin_cases i
    · rfl
    · show neckCentre g + p 1 - neckCentre g = p 1
      ring
    · show -(κ * (1 - 1)) = p 2
      rw [hp2]
      ring
  ext q
  constructor
  · rintro (⟨⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, hq⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨_, ⟨_, ⟨z, Or.inl ⟨hz, fun hbox => hq ?_⟩, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hbox
      rw [sheetChart_boxBend_eq_bridgeModelChart hg hκ (h2.trans hρ') (h1.trans hδ)]
      refine mem_image_of_mem _ (mem_cylinder_of_abs_le h1 h2 ?_)
      show -(κ * (1 - 1)) = 0
      ring
    · exact ⟨_, ⟨_, ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, hcap p hp⟩
  · rintro ⟨_, ⟨_, ⟨z, (⟨hz, hbox⟩ | ⟨p, hp, rfl⟩), rfl⟩, rfl⟩, rfl⟩
    · refine Or.inl ⟨⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨p, ⟨hp0, hp⟩, hpq⟩
      have hp1 : |p 1| ≤ ρ := by
        refine abs_le_of_sq_le_sq ?_ hρ0
        nlinarith [sq_nonneg (p 2)]
      have hmem : bridgeModelChart g p ∈ sheetChart g '' (boxBend g κ 1 '' {(z, (1 : ℝ))}) := by
        rw [image_singleton, image_singleton, mem_singleton_iff]
        exact hpq
      rw [bridgeModelChart_mem_image_boxBend_iff hg hκ (hp0.trans hδ) (hp1.trans hρ'),
        mem_singleton_iff] at hmem
      have hz' : z = ⟨neckCentre g + p 1, p 0⟩ := (congrArg Prod.fst hmem).symm
      refine hbox ⟨?_, ?_⟩
      · rw [hz']
        exact hp0
      · rw [hz']
        show |neckCentre g + p 1 - neckCentre g| ≤ ρ
        rwa [add_sub_cancel_left]
    · exact Or.inr ⟨p, hp, (hcap p hp).symm⟩

end Passage

/-! ### The bridge twist on a planar picture with two vertical strips -/

section Planar

variable {n : ℕ} {K : Fin n → ℝ × ℝ → ℂ}

/-- A family of bands of the plane, carried at one constant level, is a family of bands of the
space of sheet coordinates. -/
theorem isBandFamily_levelBand_of_isBandFamily (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (ℓ : ℝ) :
    IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun i => levelBand (K i) fun _ => ℓ := by
  refine isBandFamily_levelBand (fun i => contMDiff_iff_contDiff.1 (hK.1 i))
    (fun _ => contDiff_const) hK.2.1 (fun _ _ _ => rfl) (fun i s t ht => ?_)
    (fun i j s t s' t' ht ht' h _ => hK.2.2.2.1 i j s t s' t' ht ht' h)
  have h := hK.2.2.1 i s t ht
  rwa [mfderiv_eq_fderiv] at h

/-- The set swept out by planar bands carried at one constant level is the lift of the set
swept out in the plane. -/
theorem bandSet_levelBand_const (K : Fin n → ℝ × ℝ → ℂ) (ℓ : ℝ) :
    bandSet (fun i => levelBand (K i) fun _ => ℓ) = (fun z : ℂ => (z, ℓ)) '' bandSet K :=
  bandSet_comp (fun z : ℂ => (z, ℓ)) K

/-- **The bridge twist on a picture with two vertical strips.**  Let `K` be a family of bands of
the region of the sheets which crosses the rectangle `|y| ≤ δ`, `|x - x₀| < 1 / g` in the two
vertical strips `||x - x₀| - h| ≤ w`, parametrised affinely as lengthwise windows of the bands
`i₁` and `i₂`, and `N` the framed link of the neighbourhood of the handlebody which is the lift
of `K` to the upper sheet.  Let `C` be a set of model points in the plane `p 2 = 0` of the model
cylinder, and suppose the two-strand relation with the caps `C` holds in the model chart of the
bridge arm: for framed links `L`, `LT` which meet the image of the cylinder in the images of the
straight and of the twisted pair and agree outside, `L` having a band family with the two
strips as windows, there is a framed link `Le` which is `L` outside the image of the cylinder
and the image of `C` inside, with `[LT] = A⁸ [L] + (A⁶ - A²) [Le]`.  Then the bridge twist
sends the class of `N` to `A⁸ [N] + (A⁶ - A²) [Le]`, for a framed link `Le` which is the bend of
the lift of the planar set obtained from `K` by removing the rectangle `|y| ≤ δ`,
`|x - x₀| ≤ ρ` and adding the points `(x₀ + p 1, p 0)` for `p` in `C`. -/
theorem exists_map_bridgeTwist_mk_eq (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) {h w δ ρ : ℝ} (hw : 0 < w)
    (hwh : w < h) (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g))
    (hδ' : 1 / (12 * g) ≤ δ) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : ∀ p ∈ C, p 2 = 0 ∧ |p 0| ≤ δ ∧ |p 1| ≤ ρ)
    (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (hΩ : ∀ i p, K i p ∈ sheetRegion g)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + (h + w * s), t⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + (-h + w * s), t⟩)
    (hbox : ∀ z ∈ bandSet K, |z.im| ≤ δ → |z.re - neckCentre g| < 1 / g →
      |(|z.re - neckCentre g|) - h| ≤ w)
    (hrel : ∀ (L LT : FramedLink (𝓡 3) (handleNbhd hg ε))
      (β : Fin n → ℝ × ℝ → handleNbhd hg ε), IsBandFamily (𝓡 3) β →
      (L : Set (handleNbhd hg ε)) = bandSet β →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
          bridgeModelChart g (strip h w (t, s))) →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
          bridgeModelChart g (strip (-h) w (t, s))) →
      Subtype.val '' (L : Set (handleNbhd hg ε)) ∩ bridgeModelChart g '' cylinder δ ρ =
        bridgeModelChart g '' straightPair h w δ →
      Subtype.val '' (LT : Set (handleNbhd hg ε)) ∩ bridgeModelChart g '' cylinder δ ρ =
        bridgeModelChart g '' twistedPair h w (1 / (12 * g)) δ →
      Subtype.val '' (L : Set (handleNbhd hg ε)) \ bridgeModelChart g '' cylinder δ ρ =
        Subtype.val '' (LT : Set (handleNbhd hg ε)) \ bridgeModelChart g '' cylinder δ ρ →
      ∃ Le : FramedLink (𝓡 3) (handleNbhd hg ε),
        Subtype.val '' (Le : Set (handleNbhd hg ε)) =
          Subtype.val '' (L : Set (handleNbhd hg ε)) \ bridgeModelChart g '' cylinder δ ρ ∪
            bridgeModelChart g '' C ∧
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
            R A LT =
          ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
              ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
              ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Le)
    {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) = sheet g 1 '' bandSet K) :
    ∃ Le : FramedLink (𝓡 3) (handleNbhd hg ε),
      Subtype.val '' (Le : Set (handleNbhd hg ε)) =
        sheetChart g '' (boxBend g κ 1 '' ((fun z : ℂ => (z, (1 : ℝ))) ''
          (bandSet K \ {z | |z.im| ≤ δ ∧ |z.re - neckCentre g| ≤ ρ} ∪
            (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) '' C))) ∧
      SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
          (bridgeTwist hg hε hε')
          (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
            R A N) =
        ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
            ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N +
          (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
            ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Le := by
  have hU0 : {q | defect g q ≤ 0} ⊆
      (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    defect_nonpos_subset_handleSet hg hε
  -- the picture in sheet coordinates and its bend
  set b : Fin n → ℝ × ℝ → ℂ × ℝ := fun i => levelBand (K i) fun _ => 1
  have hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b := isBandFamily_levelBand_of_isBandFamily hK 1
  have hbΩ : ∀ i p, b i p ∈ sheetDomain g := fun i p => hΩ i p
  have hlev : ∀ i p, |(b i p).2| ≤ 1 := fun i p => by
    show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  have hbU : ∀ i p, sheetChart g (boxBend g κ 1 (b i p)) ∈ handleNbhd hg ε := fun i p =>
    sheetChart_mem_of_abs_le_one hU0 (hbΩ i p) (abs_boxBend_snd_le_one hg hκ hκ' 1 (hlev i p))
  set β : Fin n → ℝ × ℝ → handleNbhd hg ε := fun i p =>
    ⟨sheetChart g (boxBend g κ 1 (b i p)), hbU i p⟩
  have hβ : IsBandFamily (𝓡 3) β :=
    IsBandFamily.of_subtype_val
      (isBandFamily_sheetChart (isBandFamily_boxBend hg hκ hb 1) fun i p => hbΩ i p)
  set L : FramedLink (𝓡 3) (handleNbhd hg ε) := ⟨bandSet β, n, β, hβ, rfl⟩
  have hLβ : (L : Set (handleNbhd hg ε)) = bandSet β := rfl
  have hLval : Subtype.val '' (L : Set (handleNbhd hg ε)) =
      sheetChart g '' (boxBend g κ 1 '' bandSet b) := by
    rw [hLβ, ← bandSet_comp Subtype.val β, ← bandSet_comp (boxBend g κ 1) b,
      ← bandSet_comp (sheetChart g)]
  -- the two strips
  have hS : ∀ q ∈ bandSet b, |q.1.im| ≤ δ → |q.1.re - neckCentre g| < 1 / g →
      q.2 = 1 ∧ |(|q.1.re - neckCentre g|) - h| ≤ w := by
    rintro _ ⟨i, σ, t, ht, rfl⟩ h1 h2
    exact ⟨rfl, hbox _ ⟨i, σ, t, ht, rfl⟩ h1 h2⟩
  have hS' : ∀ z : ℂ, |z.im| ≤ δ → |(|z.re - neckCentre g|) - h| ≤ w → (z, 1) ∈ bandSet b := by
    intro z hz1 hz2
    rcases le_total 0 (z.re - neckCentre g) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hz2
      have hs : (z.re - neckCentre g - h) / w ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_one hw]
        exact hz2
      refine ⟨i₁, t₁ + c₁ * z.im, e₁ * ((z.re - neckCentre g - h) / w), ?_, ?_⟩
      · rw [abs_mul, he₁, one_mul]
        exact abs_le.2 hs
      · show (K i₁ (t₁ + c₁ * z.im, e₁ * ((z.re - neckCentre g - h) / w)), (1 : ℝ)) = (z, 1)
        rw [hwin₁ _ (abs_le.1 hz1) _ hs]
        refine Prod.ext (Complex.ext ?_ rfl) rfl
        show neckCentre g + (h + w * ((z.re - neckCentre g - h) / w)) = z.re
        field_simp
        ring
    · rw [abs_of_nonpos hneg] at hz2
      have hs : (z.re - neckCentre g + h) / w ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hw, div_le_one hw]
        rwa [show z.re - neckCentre g + h = -(-(z.re - neckCentre g) - h) by ring, abs_neg]
      refine ⟨i₂, t₂ + c₂ * z.im, e₂ * ((z.re - neckCentre g + h) / w), ?_, ?_⟩
      · rw [abs_mul, he₂, one_mul]
        exact abs_le.2 hs
      · show (K i₂ (t₂ + c₂ * z.im, e₂ * ((z.re - neckCentre g + h) / w)), (1 : ℝ)) = (z, 1)
        rw [hwin₂ _ (abs_le.1 hz1) _ hs]
        refine Prod.ext (Complex.ext ?_ rfl) rfl
        show neckCentre g + (-h + w * ((z.re - neckCentre g + h) / w)) = z.re
        field_simp
        ring
  -- the windows of the bent bands
  have hρ5 : h + w ≤ 1 / (5 * (g : ℝ)) := hρ.trans hρ'
  have hwin₁' : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
        bridgeModelChart g (strip h w (t, s)) := by
    intro t ht s hs
    show sheetChart g (boxBend g κ 1 (K i₁ (t₁ + c₁ * t, e₁ * s), (1 : ℝ))) = _
    rw [hwin₁ t ht s hs]
    refine sheetChart_boxBend_eq_bridgeModelChart_strip hg hκ ?_ ((abs_le.2 ht).trans hδ)
    rw [abs_le]
    constructor <;> nlinarith [hs.1, hs.2, hρ5]
  have hwin₂' : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        bridgeModelChart g (strip (-h) w (t, s)) := by
    intro t ht s hs
    show sheetChart g (boxBend g κ 1 (K i₂ (t₂ + c₂ * t, e₂ * s), (1 : ℝ))) = _
    rw [hwin₂ t ht s hs]
    refine sheetChart_boxBend_eq_bridgeModelChart_strip hg hκ ?_ ((abs_le.2 ht).trans hδ)
    rw [abs_le]
    constructor <;> nlinarith [hs.1, hs.2, hρ5]
  -- the twisted link
  have hT := (bridgeTwist hg hε hε').contMDiff
  have hTi := (bridgeTwist hg hε hε').injective
  have hTo := preserves_bridgeTwist hg hε hε'
  set LT : FramedLink (𝓡 3) (handleNbhd hg ε) := L.map (bridgeTwist hg hε hε')
  have hLT : (LT : Set (handleNbhd hg ε)) =
      bridgeTwist hg hε hε' '' (L : Set (handleNbhd hg ε)) :=
    FramedLink.coe_map hT hTi hTo L
  have hin := image_inter_bridgeModelChart_cylinder hg hκ hw hwh hρ hρ' hδ hS hS'
  rw [← hLval] at hin
  have hinT := image_bridgeTwist_inter_bridgeModelChart_cylinder hg hε hε' hκ hw hwh hρ hρ' hδ
    hδ' hS hS' hLval
  rw [← hLT] at hinT
  have hout := image_diff_bridgeModelChart_cylinder hg hε hε' hκ hw hwh hρ hρ' hδ hδ' hS hLval
  rw [← hLT] at hout
  obtain ⟨Le, hLe, hmk⟩ := hrel L LT β hβ hLβ hwin₁' hwin₂' hin hinT hout
  refine ⟨Le, ?_, ?_⟩
  · rw [hLe, hLval, bandSet_levelBand_const]
    exact image_diff_bridgeModelChart_cylinder_union hg hκ (by linarith) hρ' hδ hC
  · have hNL : SkeinModule.mk
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N =
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A L :=
      SkeinModule.mk_eq_of_isotopic _ R A
        (bandIsotopic_boxBend hg hκ hκ' hb hbΩ hlev hU0
          (hN.trans (image_sheetChart_bandSet_levelBand g K 1).symm) hLval).isotopic
    rw [hNL, SkeinModule.map_mk hT hTi hTo L]
    exact hmk

/-- **The lift of a planar picture is isotopic to its bend.**  Let `K` be a family of bands of
the region of the sheets and `U` an open subset of `ℝ³` containing the closed handlebody.  The
framed link of `U` which is the lift of `K` to the upper sheet and the framed link drawn by the
bend of the lift of `K` to the level `1` are joined by an isotopy of bands. -/
theorem bandIsotopic_sheet_boxBend (hg : 2 ≤ g) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (hΩ : ∀ i p, K i p ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))))
    {N₀ N₁ : FramedLink (𝓡 3) U} (h0 : Subtype.val '' (N₀ : Set U) = sheet g 1 '' bandSet K)
    (h1 : Subtype.val '' (N₁ : Set U) =
      sheetChart g '' (boxBend g κ 1 '' ((fun z : ℂ => (z, (1 : ℝ))) '' bandSet K))) :
    N₀.BandIsotopic N₁ := by
  refine bandIsotopic_boxBend hg hκ hκ' (isBandFamily_levelBand_of_isBandFamily hK 1)
    (fun i p => hΩ i p) (fun i p => ?_) hU
    (h0.trans (image_sheetChart_bandSet_levelBand g K 1).symm) ?_
  · show |(1 : ℝ)| ≤ 1
    rw [abs_one]
  · rw [h1, bandSet_levelBand_const]

/-- **The bridge twist on a picture with two vertical strips, in planar terms.**  Under the
hypotheses of `Surface.StandardModel.exists_map_bridgeTwist_mk_eq`, let `Ke` be a family of
bands of the region of the sheets which sweeps out the picture `K` with the rectangle
`|y| ≤ δ`, `|x - x₀| ≤ ρ` removed and the points `(x₀ + p 1, p 0)`, for `p` in the caps `C`,
added, and `Ne` the framed link which is the lift of `Ke` to the upper sheet.  Then the bridge
twist sends the class of the lift `N` of `K` to `A⁸ [N] + (A⁶ - A²) [Ne]`. -/
theorem map_bridgeTwist_mk_eq_of_bandSet_eq (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) {h w δ ρ : ℝ} (hw : 0 < w)
    (hwh : w < h) (hρ : h + w ≤ ρ) (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g))
    (hδ' : 1 / (12 * g) ≤ δ) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : ∀ p ∈ C, p 2 = 0 ∧ |p 0| ≤ δ ∧ |p 1| ≤ ρ)
    (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (hΩ : ∀ i p, K i p ∈ sheetRegion g)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + (h + w * s), t⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + (-h + w * s), t⟩)
    (hbox : ∀ z ∈ bandSet K, |z.im| ≤ δ → |z.re - neckCentre g| < 1 / g →
      |(|z.re - neckCentre g|) - h| ≤ w)
    (hrel : ∀ (L LT : FramedLink (𝓡 3) (handleNbhd hg ε))
      (β : Fin n → ℝ × ℝ → handleNbhd hg ε), IsBandFamily (𝓡 3) β →
      (L : Set (handleNbhd hg ε)) = bandSet β →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
          bridgeModelChart g (strip h w (t, s))) →
      (∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (β i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
          bridgeModelChart g (strip (-h) w (t, s))) →
      Subtype.val '' (L : Set (handleNbhd hg ε)) ∩ bridgeModelChart g '' cylinder δ ρ =
        bridgeModelChart g '' straightPair h w δ →
      Subtype.val '' (LT : Set (handleNbhd hg ε)) ∩ bridgeModelChart g '' cylinder δ ρ =
        bridgeModelChart g '' twistedPair h w (1 / (12 * g)) δ →
      Subtype.val '' (L : Set (handleNbhd hg ε)) \ bridgeModelChart g '' cylinder δ ρ =
        Subtype.val '' (LT : Set (handleNbhd hg ε)) \ bridgeModelChart g '' cylinder δ ρ →
      ∃ Le : FramedLink (𝓡 3) (handleNbhd hg ε),
        Subtype.val '' (Le : Set (handleNbhd hg ε)) =
          Subtype.val '' (L : Set (handleNbhd hg ε)) \ bridgeModelChart g '' cylinder δ ρ ∪
            bridgeModelChart g '' C ∧
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
            R A LT =
          ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
              ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A L +
            (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
              ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Le)
    {m : ℕ} {Ke : Fin m → ℝ × ℝ → ℂ} (hKe : IsBandFamily 𝓘(ℝ, ℂ) Ke)
    (hΩe : ∀ i p, Ke i p ∈ sheetRegion g)
    (hKeK : bandSet Ke = bandSet K \ {z | |z.im| ≤ δ ∧ |z.re - neckCentre g| ≤ ρ} ∪
      (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) '' C)
    {N Ne : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) = sheet g 1 '' bandSet K)
    (hNe : Subtype.val '' (Ne : Set (handleNbhd hg ε)) = sheet g 1 '' bandSet Ke) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N +
        (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Ne := by
  obtain ⟨Le, hLe, hmap⟩ := exists_map_bridgeTwist_mk_eq (κ := 1 / 2) hg hε hε' A (by norm_num)
    le_rfl hw hwh hρ hρ' hδ hδ' hC hK hΩ he₁ he₂ hwin₁ hwin₂ hbox hrel hN
  rw [← hKeK] at hLe
  rw [hmap, SkeinModule.mk_eq_of_isotopic _ R A
    (bandIsotopic_sheet_boxBend hg (by norm_num) le_rfl hKe hΩe
      (defect_nonpos_subset_handleSet hg hε) hNe hLe).isotopic]

end Planar

end Surface.StandardModel
