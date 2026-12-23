import Canon.AlgebraicTopology.FactorizationHomology.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt


noncomputable section

namespace PlanarAnnulus

open Set Manifold
open scoped ContDiff

/-- The open planar annulus `{1/2 < ‖x‖ < 1}` in `ℝ²`. -/
def annulusOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- The annulus is a smooth surface (not shown here to be a finitary one): its atlas from `ℝ²` is smooth. -/
theorem annulusOpens_isManifold :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⊤ annulusOpens :=
  inferInstance

/-- The open unit disk `{‖x‖ < 1}` in `ℝ²`, the carrier of the disk `D` of an `AnnulusAlgebra`. -/
def unitDiskOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The open unit disk is diffeomorphic to `ℝ²`, by `y ↦ (1 - ‖y‖²)^(-1/2) y` (Mathlib's
`univUnitBall`, smooth both ways). -/
def unitDiskDiffeo : unitDiskOpens ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toFun y := OpenPartialHomeomorph.univUnitBall.symm y.1
  invFun x := ⟨OpenPartialHomeomorph.univUnitBall x,
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x)⟩
  left_inv y := Subtype.ext (OpenPartialHomeomorph.univUnitBall.right_inv y.2)
  right_inv x := OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ x)
  contMDiff_toFun :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn.comp_contMDiff
      contMDiff_subtype_val fun y => y.2
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff unitDiskOpens _).1
    OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff

/-- The top open set of the open unit disk is the disk itself. -/
def unitDiskTopDiffeo : (⊤ : TopologicalSpace.Opens unitDiskOpens) ≃ₘ^∞⟮
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ unitDiskOpens where
  toEquiv := (Homeomorph.Set.univ _).toEquiv
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff
    (⊤ : TopologicalSpace.Opens unitDiskOpens) (Homeomorph.Set.univ _).symm).1 contMDiff_id

/-- The open unit disk as a finitary smooth surface, covered by itself (it is `ℝ²` up to
`unitDiskDiffeo`). -/
def unitDiskSmoothMfld : SmoothMfld 2 where
  carrier := unitDiskOpens
  isFinitary := ⟨Unit, inferInstance, fun _ ↦ ⊤, iSup_const, fun S _ _ ↦ by
    rw [show S.inf (fun _ ↦ ⊤) = ⊤ from eq_top_iff.2 (Finset.le_inf fun _ _ ↦ le_rfl)]
    exact ⟨unitDiskTopDiffeo.trans unitDiskDiffeo⟩⟩

/-- `t ↦ t / √(1 - t²)` undoes `t ↦ t / √(1 + t²)`, on `(-1, 1)`. -/
theorem squash_unsquash {t : ℝ} (ht : |t| < 1) :
    t / √(1 - t ^ 2) / √(1 + (t / √(1 - t ^ 2)) ^ 2) = t := by
  have ha : 0 < 1 - t ^ 2 := by nlinarith [abs_lt.1 ht]
  have hs : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 ha
  have h1 : 1 + (t / √(1 - t ^ 2)) ^ 2 = (√(1 - t ^ 2))⁻¹ ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le, inv_pow, Real.sq_sqrt ha.le]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (inv_nonneg.2 hs.le)]
  field_simp

/-- `t ↦ t / √(1 + t²)` lands in `(-1, 1)`. -/
theorem abs_squash_lt (t : ℝ) : |t / √(1 + t ^ 2)| < 1 := by
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hs, div_lt_one hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

/-- `t ↦ t / √(1 + t²)` undoes `t ↦ t / √(1 - t²)`. -/
theorem unsquash_squash (t : ℝ) :
    t / √(1 + t ^ 2) / √(1 - (t / √(1 + t ^ 2)) ^ 2) = t := by
  have ha : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 ha
  have h1 : 1 - (t / √(1 + t ^ 2)) ^ 2 = (√(1 + t ^ 2))⁻¹ ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le, inv_pow, Real.sq_sqrt ha.le]
    field_simp
    ring
  rw [h1, Real.sqrt_sq (inv_nonneg.2 hs.le)]
  field_simp

/-- The open square `(-1, 1)²` in `ℝ²`. -/
def squareOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | ∀ i, |x i| < 1}, by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const⟩

/-- The open square is diffeomorphic to `ℝ²`, coordinatewise by `t ↦ t / √(1 - t²)`. -/
def squareDiffeo : squareOpens ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toFun q := WithLp.toLp 2 fun i => q.1 i / √(1 - q.1 i ^ 2)
  invFun y := ⟨WithLp.toLp 2 fun i => y i / √(1 + y i ^ 2), fun i => abs_squash_lt (y i)⟩
  left_inv q := Subtype.ext <| PiLp.ext fun i => squash_unsquash (q.2 i)
  right_inv y := PiLp.ext fun i => unsquash_squash (y i)
  contMDiff_toFun := by
    have h : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) =>
        WithLp.toLp 2 fun i => x i / √(1 - x i ^ 2)) squareOpens := by
      refine contDiffOn_piLp' _ fun i => ?_
      have hi : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i := contDiff_piLp_apply _
      refine hi.contDiffOn.div ((contDiffOn_const.sub (hi.contDiffOn.pow 2)).sqrt fun x hx => ?_)
        fun x hx => ?_ <;>
      · have : 0 < 1 - x i ^ 2 := by nlinarith [abs_lt.1 (hx i)]
        first | exact this.ne' | exact (Real.sqrt_pos.2 this).ne'
    exact h.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y => y.2
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff squareOpens _).1 (ContDiff.contMDiff ?_)
    refine contDiff_piLp' _ fun i => ?_
    have hi : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x i := contDiff_piLp_apply _
    exact hi.div ((contDiff_const.add (hi.pow 2)).sqrt fun x => by positivity)
      fun x => (Real.sqrt_pos.2 (by positivity)).ne'

/-- `‖x‖² = x₀² + x₁²` in `ℝ²`. -/
theorem norm_sq_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The piece `{1/2 < ‖x‖ < 1, x₀ > 0, c < x₁/‖x‖ < d}` of the annulus (`-1 ≤ c < d ≤ 1`): a half
annulus for `(c, d) = (-1, 1)`, a quarter for `(0, 1)` or `(-1, 0)`. -/
def halfPiece (c d : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 < x 0 ∧ c < x 1 / ‖x‖ ∧ x 1 / ‖x‖ < d}, by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
      (EuclideanSpace.proj 0).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
      (EuclideanSpace.proj 1).continuous
    have hU : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖x‖} :=
      isOpen_lt continuous_const continuous_norm
    have hq : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) => x 1 / ‖x‖) {x | 1 / 2 < ‖x‖} :=
      h1.continuousOn.div continuous_norm.continuousOn fun x hx => by
        have : (1 : ℝ) / 2 < ‖x‖ := hx
        positivity
    have e : {x : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 < x 0 ∧
        c < x 1 / ‖x‖ ∧ x 1 / ‖x‖ < d} = {x | 1 / 2 < ‖x‖} ∩
          (({x | ‖x‖ < 1} ∩ {x | 0 < x 0}) ∩ ({x | 1 / 2 < ‖x‖} ∩
            (fun x => x 1 / ‖x‖) ⁻¹' Ioo c d)) := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioo]
      tauto
    rw [e]
    exact hU.inter (((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const h0)).inter (hq.isOpen_inter_preimage hU isOpen_Ioo))⟩

variable {c d : ℝ}

/-- The chart of a piece onto the square: `x ↦ (4‖x‖ - 3, (2 x₁/‖x‖ - c - d)/(d - c))`. -/
def halfPieceToSquare (c d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4 * ‖x‖ - 3, (2 * (x 1 / ‖x‖) - c - d) / (d - c)]

/-- The inverse chart: `q ↦ r (√(1 - s²), s)`, `r = (q₀ + 3)/4`, `s = ((d - c) q₁ + c + d)/2`. -/
def squareToHalfPiece (c d : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(q 0 + 3) / 4 * √(1 - (((d - c) * q 1 + c + d) / 2) ^ 2),
    (q 0 + 3) / 4 * (((d - c) * q 1 + c + d) / 2)]

/-- The inverse chart lands at radius `(q 0 + 3)/4`, and the sine of its angle has absolute value
below `1`. -/
theorem norm_squareToHalfPiece (hc : -1 ≤ c) (hd : d ≤ 1) (hcd : c < d)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ squareOpens) :
    ‖squareToHalfPiece c d q‖ = (q 0 + 3) / 4 ∧
      |((d - c) * q 1 + c + d) / 2| < 1 := by
  have h0 := abs_lt.1 (hq 0)
  have h1 := abs_lt.1 (hq 1)
  have hs : |((d - c) * q 1 + c + d) / 2| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  have hs2 : 0 < 1 - (((d - c) * q 1 + c + d) / 2) ^ 2 := by
    nlinarith [abs_lt.1 hs]
  refine ⟨?_, hs⟩
  rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (q 0 + 3) / 4), ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_two]
  congr 1
  simp only [squareToHalfPiece, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, Real.sq_sqrt hs2.le]
  ring

/-- The chart of a half piece maps it into the open square. -/
theorem halfPieceToSquare_mem (hcd : c < d) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPiece c d) : halfPieceToSquare c d x ∈ squareOpens := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hx
  have hdc : 0 < d - c := sub_pos.2 hcd
  intro i
  fin_cases i
  · simp only [halfPieceToSquare, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    rw [abs_lt]; constructor <;> linarith
  · simp only [halfPieceToSquare, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_lt, lt_div_iff₀ hdc, div_lt_iff₀ hdc]; constructor <;> linarith

/-- The inverse chart maps the open square into the half piece. -/
theorem squareToHalfPiece_mem (hc : -1 ≤ c) (hd : d ≤ 1) (hcd : c < d)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ squareOpens) :
    squareToHalfPiece c d q ∈ halfPiece c d := by
  obtain ⟨hn, hs⟩ := norm_squareToHalfPiece hc hd hcd hq
  have h0 := abs_lt.1 (hq 0)
  have h1 := abs_lt.1 (hq 1)
  have hr : 0 < (q 0 + 3) / 4 := by linarith
  have hs2 : 0 < 1 - (((d - c) * q 1 + c + d) / 2) ^ 2 := by nlinarith [abs_lt.1 hs]
  have hx1 : (squareToHalfPiece c d q) 1 / ‖squareToHalfPiece c d q‖ =
      ((d - c) * q 1 + c + d) / 2 := by
    have h3 : q 0 + 3 ≠ 0 := by linarith
    rw [hn]
    simp only [squareToHalfPiece, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  refine ⟨by rw [hn]; linarith, by rw [hn]; linarith, ?_, ?_, ?_⟩
  · simp only [squareToHalfPiece, PiLp.toLp_apply, Matrix.cons_val_zero]
    exact mul_pos hr (Real.sqrt_pos.2 hs2)
  · rw [hx1]; nlinarith
  · rw [hx1]; nlinarith

/-- The inverse chart undoes the chart on the half piece. -/
theorem squareToHalfPiece_halfPieceToSquare (hcd : c < d) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPiece c d) : squareToHalfPiece c d (halfPieceToSquare c d x) = x := by
  obtain ⟨h1, -, h3, -, -⟩ := hx
  have hn : 0 < ‖x‖ := by linarith
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  have hr : (4 * ‖x‖ - 3 + 3) / 4 = ‖x‖ := by ring
  have hs : ((d - c) * ((2 * (x 1 / ‖x‖) - c - d) / (d - c)) + c + d) / 2 = x 1 / ‖x‖ := by
    field_simp
    ring
  have h0 : √(1 - (x 1 / ‖x‖) ^ 2) = x 0 / ‖x‖ := by
    rw [← Real.sqrt_sq (div_pos h3 hn).le]
    congr 1
    have := norm_sq_two x
    field_simp
    linarith
  ext i
  fin_cases i
  · simp only [squareToHalfPiece, halfPieceToSquare, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hr, hs, h0]
    field_simp
  · simp only [squareToHalfPiece, halfPieceToSquare, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hr, hs]
    field_simp

/-- The chart undoes the inverse chart on the open square. -/
theorem halfPieceToSquare_squareToHalfPiece (hc : -1 ≤ c) (hd : d ≤ 1) (hcd : c < d)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ squareOpens) :
    halfPieceToSquare c d (squareToHalfPiece c d q) = q := by
  obtain ⟨hn, -⟩ := norm_squareToHalfPiece hc hd hcd hq
  have h0 := abs_lt.1 (hq 0)
  have hr : 0 < (q 0 + 3) / 4 := by linarith
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  ext i
  fin_cases i
  · simp only [halfPieceToSquare, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    rw [hn]; ring
  · simp only [halfPieceToSquare, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : q 0 + 3 ≠ 0 := by linarith
    rw [hn]
    simp only [squareToHalfPiece, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring

/-- The chart of a half piece is smooth on it. -/
theorem contDiffOn_halfPieceToSquare :
    ContDiffOn ℝ ∞ (halfPieceToSquare c d) (halfPiece c d) := by
  have hn : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖) (halfPiece c d) :=
    fun x hx => (contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith [hx.1]))).contDiffWithinAt
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 := contDiff_piLp_apply _
  refine contDiffOn_piLp' _ fun i => ?_
  fin_cases i
  · simp only [halfPieceToSquare, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    exact (contDiffOn_const.mul hn).sub contDiffOn_const
  · simp only [halfPieceToSquare, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ((((contDiffOn_const.mul (h1.contDiffOn.div hn fun x hx => ?_)).sub
      contDiffOn_const).sub contDiffOn_const).div_const _)
    linarith [hx.1]

/-- The inverse chart is smooth on the open square. -/
theorem contDiffOn_squareToHalfPiece (hc : -1 ≤ c) (hd : d ≤ 1) (hcd : c < d) :
    ContDiffOn ℝ ∞ (squareToHalfPiece c d) squareOpens := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 := contDiff_piLp_apply _
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 := contDiff_piLp_apply _
  have hr : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => (q 0 + 3) / 4 :=
    (h0.add contDiff_const).div_const _
  have hs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => ((d - c) * q 1 + c + d) / 2 :=
    (((contDiff_const.mul h1).add contDiff_const).add contDiff_const).div_const _
  refine contDiffOn_piLp' _ fun i => ?_
  fin_cases i
  · simp only [squareToHalfPiece, PiLp.toLp_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    refine hr.contDiffOn.mul ((contDiffOn_const.sub (hs.contDiffOn.pow 2)).sqrt fun q hq => ?_)
    obtain ⟨-, hs'⟩ := norm_squareToHalfPiece hc hd hcd hq
    nlinarith [abs_lt.1 hs']
  · simp only [squareToHalfPiece, PiLp.toLp_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hr.mul hs).contDiffOn

/-- A piece of the annulus is diffeomorphic to the open square. -/
def halfPieceSquareDiffeo (hc : -1 ≤ c) (hd : d ≤ 1) (hcd : c < d) :
    halfPiece c d ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      squareOpens where
  toFun x := ⟨halfPieceToSquare c d x, halfPieceToSquare_mem hcd x.2⟩
  invFun q := ⟨squareToHalfPiece c d q, squareToHalfPiece_mem hc hd hcd q.2⟩
  left_inv x := Subtype.ext (squareToHalfPiece_halfPieceToSquare hcd x.2)
  right_inv q := Subtype.ext (halfPieceToSquare_squareToHalfPiece hc hd hcd q.2)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff squareOpens _).1
    (contDiffOn_halfPieceToSquare.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun x => x.2)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (halfPiece c d) _).1
    ((contDiffOn_squareToHalfPiece hc hd hcd).contMDiffOn.comp_contMDiff contMDiff_subtype_val
      fun q => q.2)

/-- A piece of the annulus is diffeomorphic to `ℝ²`. -/
def halfPieceDiffeo (hc : -1 ≤ c) (hd : d ≤ 1) (hcd : c < d) :
    halfPiece c d ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      EuclideanSpace ℝ (Fin 2) :=
  (halfPieceSquareDiffeo hc hd hcd).trans squareDiffeo

/-- The quarter turn `(x, y) ↦ (-y, x)` preserves the norm. -/
theorem norm_rotFun (x : EuclideanSpace ℝ (Fin 2)) :
    ‖(WithLp.toLp 2 ![-x 1, x 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x), norm_sq_two,
    norm_sq_two]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- The quarter turn `(x₀, x₁) ↦ (-x₁, x₀)` of `ℝ²`. -/
def rot : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  invFun x := WithLp.toLp 2 ![x 1, -x 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' := norm_rotFun

/-- The first coordinate of the quarter turn. -/
theorem rot_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot x 0 = -x 1 := rfl

/-- The second coordinate of the quarter turn. -/
theorem rot_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot x 1 = x 0 := rfl

/-- Two quarter turns make the half turn `x ↦ -x`. -/
theorem rot_rot (x : EuclideanSpace ℝ (Fin 2)) : rot (rot x) = -x := by
  ext i; fin_cases i <;> simp [rot_apply_zero, rot_apply_one]

/-- The quarter turns `rot^k`. -/
def rotPow : ℕ → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)
  | 0 => LinearIsometryEquiv.refl ℝ _
  | n + 1 => (rotPow n).trans rot

/-- One more quarter turn, with the exponent read in `Fin 4`. -/
theorem rotPow_succ_fin (k : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    rotPow (k + 1 : Fin 4) x = rot (rotPow k x) := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  · change x = rot (rot (rot (rot x)))
    rw [rot_rot, rot_rot, neg_neg]

/-- Two more quarter turns negate, with the exponent read in `Fin 4`. -/
theorem rotPow_add_two_fin (k : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    rotPow (k + 2 : Fin 4) x = -rotPow k x := by
  fin_cases k
  · change rot (rot x) = -x
    exact rot_rot x
  · change rot (rot (rot x)) = -rot x
    exact rot_rot _
  · change x = -rot (rot x)
    rw [rot_rot, neg_neg]
  · change rot x = -rot (rot (rot x))
    rw [rot_rot, neg_neg]

/-- A point of the annulus with `x₀ > 0` lies in the half annulus. -/
theorem mem_halfPiece_full {y : EuclideanSpace ℝ (Fin 2)} (h1 : 1 / 2 < ‖y‖) (h2 : ‖y‖ < 1)
    (h0 : 0 < y 0) : y ∈ halfPiece (-1) 1 := by
  have hn : 0 < ‖y‖ := by linarith
  have hy : |y 1| < ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y), norm_sq_two, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have h' : |y 1 / ‖y‖| < 1 := by
    rw [abs_div, abs_of_pos hn]
    exact (div_lt_one hn).2 hy
  have := abs_lt.1 h'
  exact ⟨h1, h2, h0, this.1, this.2⟩

/-- The open set of the annulus sent by `L` into the piece `(c, d)`. -/
def annPiece (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (c d : ℝ) :
    TopologicalSpace.Opens annulusOpens :=
  ⟨{x | L x.1 ∈ halfPiece c d},
    (halfPiece c d).2.preimage (L.continuous.comp continuous_subtype_val)⟩

/-- `L` carries its piece of the annulus onto the piece `(c, d)`. -/
def annPieceDiffeo (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (c d : ℝ) :
    annPiece L c d ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯
      halfPiece c d where
  toFun v := ⟨L v.1.1, v.2⟩
  invFun w := ⟨⟨L.symm w.1, by
      have h := w.2
      simp only [halfPiece, TopologicalSpace.Opens.mem_mk, mem_ofPred_eq] at h
      change 1 / 2 < ‖L.symm w.1‖ ∧ ‖L.symm w.1‖ < 1
      rw [LinearIsometryEquiv.norm_map]
      exact ⟨h.1, h.2.1⟩⟩, by
    change L (L.symm w.1) ∈ halfPiece c d
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact w.2⟩
  left_inv v := Subtype.ext (Subtype.ext (L.symm_apply_apply _))
  right_inv w := Subtype.ext (L.apply_symm_apply _)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (halfPiece c d) _).1
    (L.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_subtype_val))
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (annPiece L c d) _).1
    ((ContMDiff.subtypeVal_comp_iff annulusOpens _).1
      (L.symm.contDiff.contMDiff.comp contMDiff_subtype_val))

/-- The four half annuli `{(rot^k x)₀ > 0}` covering the annulus. -/
def annCover (k : Fin 4) : TopologicalSpace.Opens annulusOpens := annPiece (rotPow k) (-1) 1

/-- A point of the annulus is in the `k`-th piece of the cover exactly when its `k`-fold quarter
turn has positive first coordinate. -/
theorem mem_annCover {k : Fin 4} {x : annulusOpens} : x ∈ annCover k ↔ 0 < rotPow k x.1 0 := by
  refine ⟨fun h => h.2.2.1, fun h => ?_⟩
  have hx : 1 / 2 < ‖x.1‖ ∧ ‖x.1‖ < 1 := x.2
  change rotPow k x.1 ∈ halfPiece (-1) 1
  exact mem_halfPiece_full ((rotPow k).norm_map x.1 ▸ hx.1) ((rotPow k).norm_map x.1 ▸ hx.2) h

/-- The four half annuli cover the annulus. -/
theorem iSup_annCover : iSup annCover = ⊤ := by
  refine eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ?_
  have hx : 1 / 2 < ‖x.1‖ := x.2.1
  have hn := norm_sq_two x.1
  rcases lt_trichotomy (x.1 0) 0 with h0 | h0 | h0
  · refine ⟨2, mem_annCover.2 ?_⟩
    change 0 < rot (rot x.1) 0
    rw [rot_rot]; simp only [PiLp.neg_apply]; linarith
  · rcases lt_trichotomy (x.1 1) 0 with h1 | h1 | h1
    · refine ⟨1, mem_annCover.2 ?_⟩
      change 0 < rot x.1 0
      rw [rot_apply_zero]; linarith
    · rw [h0, h1] at hn; nlinarith
    · refine ⟨3, mem_annCover.2 ?_⟩
      change 0 < rot (rot (rot x.1)) 0
      rw [rot_rot]; simp only [PiLp.neg_apply, rot_apply_zero, neg_neg]; exact h1
  · exact ⟨0, mem_annCover.2 h0⟩

/-- Opposite pieces of the cover are disjoint. -/
theorem annCover_disjoint (k : Fin 4) (x : annulusOpens) (h : x ∈ annCover k)
    (h' : x ∈ annCover (k + 2)) : False := by
  have a := mem_annCover.1 h
  have b := mem_annCover.1 h'
  rw [rotPow_add_two_fin] at b
  simp only [PiLp.neg_apply] at b
  linarith

/-- Adjacent pieces of the cover meet in a quarter annulus. -/
theorem annCover_inf (k : Fin 4) :
    annCover k ⊓ annCover (k + 1) = annPiece (rotPow k) (-1) 0 := by
  ext x
  change rotPow k x.1 ∈ halfPiece (-1) 1 ∧ rotPow (k + 1 : Fin 4) x.1 ∈ halfPiece (-1) 1 ↔
    rotPow k x.1 ∈ halfPiece (-1) 0
  rw [rotPow_succ_fin]
  generalize rotPow k x.1 = y
  constructor
  · rintro ⟨⟨h1, h2, h0, hc, -⟩, ⟨-, -, hr, -, -⟩⟩
    rw [rot_apply_zero] at hr
    exact ⟨h1, h2, h0, hc, div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  · rintro ⟨h1, h2, h0, hc, hd⟩
    have hy1 : y 1 < 0 := by
      by_contra hy
      exact absurd hd (not_lt.2 (div_nonneg (not_lt.1 hy) (norm_nonneg y)))
    refine ⟨mem_halfPiece_full h1 h2 h0, mem_halfPiece_full ?_ ?_ ?_⟩
    · rw [LinearIsometryEquiv.norm_map]; exact h1
    · rw [LinearIsometryEquiv.norm_map]; exact h2
    · rw [rot_apply_zero]; linarith

/-- A nonempty set of indices in `Fin 4` that holds no two opposite ones is one index or two
adjacent ones. -/
theorem fin4_cases : ∀ S : Finset (Fin 4), S.Nonempty → (∀ k ∈ S, k + 2 ∉ S) →
    ∃ k, S = {k} ∨ S = {k, k + 1} := by
  decide

/-- The open planar annulus `{1/2 < ‖x‖ < 1}` as a finitary smooth surface: its four half annuli
meet in quarter annuli (or not at all), each diffeomorphic to `ℝ²`. -/
def annulusSmoothMfld : SmoothMfld 2 where
  carrier := annulusOpens
  isFinitary := ⟨Fin 4, inferInstance, annCover, iSup_annCover, fun S hS ⟨x, hx⟩ => by
    have hopp : ∀ k ∈ S, k + 2 ∉ S := fun k hk hk2 =>
      annCover_disjoint k x (SetLike.le_def.1 (Finset.inf_le (f := annCover) hk) hx)
        (SetLike.le_def.1 (Finset.inf_le (f := annCover) hk2) hx)
    obtain ⟨k, rfl | rfl⟩ := fin4_cases S hS hopp
    · rw [Finset.inf_singleton]
      exact ⟨(annPieceDiffeo _ _ _).trans (halfPieceDiffeo le_rfl le_rfl (by norm_num))⟩
    · rw [Finset.inf_insert, Finset.inf_singleton, annCover_inf]
      exact ⟨(annPieceDiffeo _ _ _).trans (halfPieceDiffeo le_rfl (by norm_num) (by norm_num))⟩⟩

/-- The derivative of a map into an open set of `ℝ²` is that of its composite with the
inclusion. -/
theorem mfderiv_into_opens {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → U} {y : EuclideanSpace ℝ (Fin 2)}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ y =
      fderiv ℝ (fun z => (φ z).1) y := by
  rw [hφ.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- A finitary open set of `ℝ²` with the standard orientation of `ℝ²` (sign `+1` everywhere). -/
def opensOriented (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (hU : Manifold.IsFinitary 2 U) : OrientedMfld 2 where
  carrier := U
  isFinitary := hU
  orientation := ⟨fun _ => 1, fun _ => by decide, fun ψ => by
    have htop : (∞ : WithTop ℕ∞) ≠ 0 := by
      simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
    have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (ψ.1 : EuclideanSpace ℝ (Fin 2) → U) := ψ.2.2.contMDiff
    have hm : ∀ z, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (ψ.1 : EuclideanSpace ℝ (Fin 2) → U) z = fderiv ℝ (fun w => (ψ.1 w : U).1) z :=
      fun z => mfderiv_into_opens (hψ.mdifferentiableAt htop)
    have hd : ContDiff ℝ ∞ fun w => (ψ.1 w : U).1 :=
      contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp hψ)
    have hc : Continuous fun z =>
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (ψ.1 : EuclideanSpace ℝ (Fin 2) → U) z :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det := by
      simp only [hm]
      exact ContinuousLinearMap.continuous_det.comp (hd.continuous_fderiv htop)
    simp only [SmoothMfld.jacobianSign, one_mul]
    refine (IsLocallyConstant.iff_continuous _).2 <| continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (ψ.1 : EuclideanSpace ℝ (Fin 2) → U) p :=
      ⟨_, ψ.2.2.mfderivToContinuousLinearEquiv_coe htop p⟩
    have h2 : (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).det ≠ 0 :=
      (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
    rw [he] at h2
    refine ContinuousAt.comp (continuousAt_sign_of_ne_zero ?_) hc.continuousAt
    exact h2⟩

/-- The open planar annulus `{1/2 < ‖x‖ < 1}` as an oriented finitary surface, an object of
`Mfld_2^{or}`: the carrier `Ann` of an `AnnulusAlgebra`. -/
def orientedAnnulus : OrientedMfld 2 := opensOriented annulusOpens annulusSmoothMfld.isFinitary

/-- The open unit disk as an oriented finitary surface: the carrier `D` of an `AnnulusAlgebra`. -/
def orientedUnitDisk : OrientedMfld 2 := opensOriented unitDiskOpens unitDiskSmoothMfld.isFinitary

end PlanarAnnulus
