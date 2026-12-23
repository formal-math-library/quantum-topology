import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Arc
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Characteristic maps of triangles in the disc

For each quarter turn and each pair `(α, β)` with `α > 0`, `-1 ≤ β` and `α + β ≤ 1`, the standard
triangle is mapped onto the region `β √(1 - x²) ≤ y ≤ (α + β) √(1 - x²)` of the turned disc, the
bottom side going to the lower edge of the region and the two other sides to the two halves of
the upper edge.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

namespace SmoothDisc

/-- The abscissa of the image of a point of the standard triangle. -/
def faceX (v : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * v 0 + v 1 - 1

/-- The height, from `0` on the bottom side to `1` on the other two. -/
def faceParam (v : EuclideanSpace ℝ (Fin 2)) : ℝ := v 1 / (v 1 + 4 * v 0 * (1 - v 0 - v 1))

/-- The face map before the turn. -/
def faceCore (α β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (faceX v) (√(1 - faceX v ^ 2) * (α * faceParam v + β))

/-- The face map. -/
def facePath (k : Fin 4) (α β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  turn k (faceCore α β v)

/-- The region of a face. -/
def faceSet (k : Fin 4) (α β : ℝ) : Set SmoothDisc :=
  {z | coord k z 0 ^ 2 < 1 ∧ β * √(1 - coord k z 0 ^ 2) < coord k z 1 ∧
    coord k z 1 < (α + β) * √(1 - coord k z 0 ^ 2)}

variable {α β : ℝ} {k : Fin 4} {v : EuclideanSpace ℝ (Fin 2)}

lemma sq_faceX_le (hv : v ∈ stdTriangle) : faceX v ^ 2 ≤ 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := hv
  rw [sq_le_one_iff_abs_le_one, abs_le, faceX]
  constructor <;> linarith

lemma sq_faceX_lt (hv : v ∈ stdTriangleInterior) : faceX v ^ 2 < 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := hv
  rw [sq_lt_one_iff_abs_lt_one, abs_lt, faceX]
  constructor <;> linarith

lemma faceParam_mem (hv : v ∈ stdTriangle) : faceParam v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁, h₂⟩ := hv
  have hP : 0 ≤ 4 * v 0 * (1 - v 0 - v 1) := by
    apply mul_nonneg <;> linarith
  exact ⟨div_nonneg h₁ (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma stdTriangleInterior_subset : stdTriangleInterior ⊆ stdTriangle :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

lemma isOpen_stdTriangleInterior : IsOpen stdTriangleInterior :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).and
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).and
      (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
        continuous_const))

lemma sq_level_le (hα : 0 < α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (α * u + β) ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> nlinarith [hu.1, hu.2]

lemma norm_facePath_le (hα : 0 < α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 1) (hv : v ∈ stdTriangle) :
    ‖facePath k α β v‖ ≤ 1 := by
  have h := sq_faceX_le hv
  rw [facePath, norm_turn, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp [faceCore, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - faceX v ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left (sq_level_le hα hβ hαβ (faceParam_mem hv))
    (by linarith : 0 ≤ 1 - faceX v ^ 2)]

lemma coord_clamp_facePath (hα : 0 < α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 1)
    (hv : v ∈ stdTriangle) : coord k (clamp (facePath k α β v)) = faceCore α β v := by
  rw [coord, val_clamp (norm_facePath_le hα hβ hαβ hv), facePath, unturn_turn]

lemma continuousOn_faceCore (α β : ℝ) : ContinuousOn (faceCore α β) stdTriangle := by
  have hX : Continuous faceX := by unfold faceX; fun_prop
  have hc : ContinuousOn (fun v => √(1 - faceX v ^ 2) * (α * faceParam v + β)) stdTriangle := by
    intro v hv
    by_cases hD : v 1 + 4 * v 0 * (1 - v 0 - v 1) = 0
    · obtain ⟨h₀, h₁, h₂⟩ := hv
      have hP : 0 ≤ 4 * v 0 * (1 - v 0 - v 1) := by
        apply mul_nonneg <;> linarith
      have hb : v 1 = 0 := by linarith
      have hx : 1 - faceX v ^ 2 = 0 := by
        rw [hb] at hD
        rw [faceX, hb]
        nlinarith [hD]
      rw [ContinuousWithinAt, hx, Real.sqrt_zero, zero_mul]
      refine squeeze_zero_norm' (a := fun w => √(1 - faceX w ^ 2) * (|α| + |β|)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Real.sqrt_nonneg _)
        obtain ⟨hu₀, hu₁⟩ := faceParam_mem hw
        rw [abs_mul, abs_of_nonneg hu₀]
        nlinarith [abs_nonneg α]
      · have h : Continuous fun w => √(1 - faceX w ^ 2) * (|α| + |β|) := by fun_prop
        simpa [hx] using (h.tendsto v).mono_left nhdsWithin_le_nhds
    · refine ContinuousAt.continuousWithinAt ?_
      unfold faceParam
      fun_prop (disch := assumption)
  intro v hv
  exact ((PiLp.continuous_toLp 2 _).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun i => by
      fin_cases i
      · exact hX.continuousWithinAt
      · exact hc v hv))

lemma denom_pos (hv : v ∈ stdTriangleInterior) : 0 < v 1 + 4 * v 0 * (1 - v 0 - v 1) := by
  obtain ⟨h₀, h₁, h₂⟩ := hv
  nlinarith [mul_pos h₀ (by linarith : 0 < 1 - v 0 - v 1)]

lemma contDiffAt_faceCore (hv : v ∈ stdTriangleInterior) {n : ℕ∞ω} :
    ContDiffAt ℝ n (faceCore α β) v := by
  have h₀ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h₁ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  have hX : ContDiffAt ℝ n faceX v := ((contDiffAt_const.mul h₀).add h₁).sub contDiffAt_const
  refine contDiffAt_planePoint hX (((contDiffAt_const.sub (hX.pow 2)).sqrt
    (by linarith [sq_faceX_lt hv])).mul ((contDiffAt_const.mul ?_).add contDiffAt_const))
  exact h₁.div (h₁.add ((contDiffAt_const.mul h₀).mul
    ((contDiffAt_const.sub h₀).sub h₁))) (denom_pos hv).ne'

lemma facePath_positive (hα : 0 < α) (hv : v ∈ stdTriangleInterior) :
    0 < cross (fderiv ℝ (facePath k α β) v (planePoint 1 0))
      (fderiv ℝ (facePath k α β) v (planePoint 0 1)) := by
  have hd : DifferentiableAt ℝ (faceCore α β) v :=
    (contDiffAt_faceCore (n := 1) hv).differentiableAt one_ne_zero
  set L := fderiv ℝ (faceCore α β) v
  have hturn : LinearMap.det (turn k : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      = 1 := by
    simpa [(turn k).fderiv, turn] using (hasUnitJacobian_planeTurn (turnCos_sq_add k) 0).2
  have hF : fderiv ℝ (facePath k α β) v = (turn k).comp L := by
    show fderiv ℝ (turn k ∘ faceCore α β) v = _
    rw [fderiv_comp v (turn k).differentiableAt hd, (turn k).fderiv]
  have hc : cross (fderiv ℝ (facePath k α β) v (planePoint 1 0))
      (fderiv ℝ (facePath k α β) v (planePoint 0 1)) =
      cross (L (planePoint 1 0)) (L (planePoint 0 1)) := by
    rw [hF]
    refine (cross_map
      (turn k : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) _ _).trans ?_
    rw [hturn, one_mul]
    rfl
  rw [hc]
  have p₀ : ∀ w, L w 0 = 2 * w 0 + w 1 := fun w => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v
      hd.hasFDerivAt).unique
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul 2).add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).sub_const 1)
    simpa using DFunLike.congr_fun h w
  set d := planePoint (-1 / 2) 1
  have hline : HasDerivAt (fun t : ℝ => v + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add v
  have h₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp L).hasFDerivAt
    (x := (0 : EuclideanSpace ℝ (Fin 2)))
  have hL : HasFDerivAt (faceCore α β) L (v + (0 : ℝ) • d) := by simpa using hd.hasFDerivAt
  have hder := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hL.comp_hasDerivAt (0 : ℝ) hline)
  obtain ⟨h₀', h₁', h₂'⟩ := hv
  set x := faceX v with hx
  set C := √(1 - x ^ 2)
  have hC : 0 < C := Real.sqrt_pos.2 (by linarith [sq_faceX_lt ⟨h₀', h₁', h₂'⟩])
  set b := v 1
  have hP : 0 < (1 - b) ^ 2 - x ^ 2 := by
    rw [hx, faceX]
    nlinarith [mul_pos h₀' (by linarith : 0 < 1 - v 0 - v 1)]
  have hD : 0 < b + ((1 - b) ^ 2 - x ^ 2) := by linarith
  have hb' : HasDerivAt (fun t : ℝ => b + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add b
  have hu : HasDerivAt
      (fun t : ℝ => C * (α * ((b + t) / ((b + t) + ((1 - (b + t)) ^ 2 - x ^ 2))) + β))
      (C * (α * ((((b + ((1 - b) ^ 2 - x ^ 2))) - b * (1 - 2 * (1 - b))) /
        (b + ((1 - b) ^ 2 - x ^ 2)) ^ 2))) 0 := by
    have h := ((((hb'.div (hb'.add (((hb'.const_sub 1).pow 2).sub_const (x ^ 2)))
      (by simpa using hD.ne')).const_mul α).add_const β).const_mul C)
    refine h.congr_deriv ?_
    simp
    ring_nf
    simp
  have hfun : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ faceCore α β ∘ fun t : ℝ => v + t • d)
      = fun t : ℝ => C * (α * ((b + t) / ((b + t) + ((1 - (b + t)) ^ 2 - x ^ 2))) + β) := by
    funext t
    have hX : faceX (v + t • d) = x := by
      simp [hx, faceX, d]
      ring
    simp [faceCore, hX, C, faceParam, d, b]
    left
    left
    congr 1
    rw [hx, faceX]
    ring
  rw [hfun] at hder
  have hd₁ := hder.unique hu
  simp at hd₁
  have hpos : 0 < L d 1 := by
    rw [hd₁]
    refine mul_pos hC (mul_pos hα (div_pos ?_ (by positivity)))
    nlinarith [mul_pos h₁' (by linarith : 0 < 1 - b), hP]
  have he : planePoint 0 1 = d + (1 / 2 : ℝ) • planePoint 1 0 :=
    plane_ext (by simp [d]; norm_num) (by simp [d])
  rw [he, map_add, map_smul]
  simp [cross, p₀, d] at hpos ⊢
  linarith

lemma facePath_image_interior (hα : 0 < α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 1) :
    (fun v => clamp (facePath k α β v)) '' stdTriangleInterior = faceSet k α β := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    simp only [faceSet, mem_ofPred_eq,
      coord_clamp_facePath hα hβ hαβ (stdTriangleInterior_subset hv)]
    have hs : 0 < √(1 - faceX v ^ 2) := Real.sqrt_pos.2 (by linarith [sq_faceX_lt hv])
    have hu₀ : 0 < faceParam v := div_pos hv.2.1 (denom_pos hv)
    have hu₁ : faceParam v < 1 := by
      rw [faceParam, div_lt_one (denom_pos hv)]
      nlinarith [mul_pos hv.1 (by linarith [hv.2.2] : 0 < 1 - v 0 - v 1)]
    refine ⟨sq_faceX_lt hv, ?_, ?_⟩
    · simp [faceCore]; nlinarith [mul_pos hs (mul_pos hα hu₀)]
    · simp [faceCore]; nlinarith [mul_pos hs (mul_pos hα (by linarith : 0 < 1 - faceParam v))]
  · rintro z ⟨hx, hlo, hhi⟩
    set x := coord k z 0
    set C := √(1 - x ^ 2)
    have hC : 0 < C := Real.sqrt_pos.2 (by linarith)
    set u := (coord k z 1 / C - β) / α with hu
    have hu₀ : 0 < u := div_pos (by rw [sub_pos, lt_div_iff₀ hC]; exact hlo) hα
    have hu₁ : u < 1 := by
      rw [hu, div_lt_one hα, sub_lt_iff_lt_add, div_lt_iff₀ hC]
      exact hhi
    have hax : |x| < 1 := (sq_lt_one_iff_abs_lt_one _).1 hx
    set g := fun b : ℝ => b - u * (b + ((1 - b) ^ 2 - x ^ 2))
    obtain ⟨b, ⟨hb₀, hb₁⟩, hgb⟩ : (0 : ℝ) ∈ g '' Ioo 0 (1 - |x|) := by
      refine intermediate_value_Ioo (by linarith) (by fun_prop) ⟨?_, ?_⟩
      · simp only [g]; nlinarith [mul_pos hu₀ (by linarith : 0 < 1 - x ^ 2)]
      · simp only [g, sub_sub_cancel, sq_abs, sub_self, add_zero]
        nlinarith [mul_pos (by linarith : 0 < 1 - u) (by linarith : 0 < 1 - |x|)]
    set w := planePoint ((x + 1 - b) / 2) b with hw
    have hwI : w ∈ stdTriangleInterior := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 (le_refl |x|)
      refine ⟨?_, hb₀, ?_⟩ <;> simp [hw] <;> linarith
    refine ⟨w, hwI, val_injective ?_⟩
    have hX : faceX w = x := by simp [faceX, hw]; ring
    have hU : faceParam w = u := by
      rw [faceParam, div_eq_iff (denom_pos hwI).ne']
      simp only [hw, planePoint_zero, planePoint_one]
      simp only [g] at hgb
      linear_combination hgb
    have hc : faceCore α β w = coord k z := by
      refine plane_ext hX ?_
      simp only [faceCore, planePoint_one, hX, hU, hu]
      field_simp
      ring
    show (clamp _).val = z.val
    rw [facePath, hc, coord, turn_unturn, clamp_val]

lemma injOn_facePath (hα : 0 < α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 1) :
    InjOn (fun v => clamp (facePath k α β v)) stdTriangleInterior := by
  intro v hv w hw h
  have h' := congrArg (coord k) h
  simp only [coord_clamp_facePath hα hβ hαβ (stdTriangleInterior_subset hv),
    coord_clamp_facePath hα hβ hαβ (stdTriangleInterior_subset hw)] at h'
  have hx : faceX v = faceX w := by simpa [faceCore] using congrArg (fun p => p 0) h'
  have hy : √(1 - faceX v ^ 2) * (α * faceParam v + β) =
      √(1 - faceX w ^ 2) * (α * faceParam w + β) := by
    simpa [faceCore] using congrArg (fun p => p 1) h'
  rw [hx] at hy
  have hu : faceParam v = faceParam w := by
    have := mul_left_cancel₀ (Real.sqrt_pos.2 (by linarith [sq_faceX_lt hw])).ne' hy
    exact mul_left_cancel₀ hα.ne' (add_right_cancel this)
  rw [faceParam, faceParam, div_eq_div_iff (denom_pos hv).ne' (denom_pos hw).ne'] at hu
  obtain ⟨a₀, b₀, c₀⟩ := hv
  obtain ⟨a₁, b₁, c₁⟩ := hw
  simp only [faceX] at hx
  have ha : v 0 = w 0 + (w 1 - v 1) / 2 := by linarith
  have hb : v 1 = w 1 := by
    rw [ha] at hu
    have hfac : (v 1 - w 1) * (v 1 * w 1 - (1 - (2 * w 0 + w 1 - 1) ^ 2)) = 0 := by
      linear_combination -hu
    rcases mul_eq_zero.1 hfac with h₀ | h₀
    · linarith
    · exfalso
      nlinarith [mul_pos b₀ b₁, mul_pos a₁ (by linarith : 0 < 1 - w 0 - w 1),
        mul_pos a₀ (by linarith : 0 < 1 - v 0 - v 1)]
  exact plane_ext (by linarith) hb

/-- The first abscissa on each side of the face map. -/
def sideStart : Fin 3 → ℝ := ![-1, 1, 0]

/-- The change of abscissa along each side. -/
def sideStep : Fin 3 → ℝ := ![2, -1, -1]

/-- The level of each side. -/
def sideLevel (α β : ℝ) : Fin 3 → ℝ := ![β, α + β, α + β]

/-- A point of a side of the standard triangle. -/
def sidePoint (n : Fin 3) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ![planePoint θ 0, planePoint (1 - θ) θ, planePoint 0 (1 - θ)] n

lemma stdTriangleSide_eq (n : Fin 3) : stdTriangleSide n = sidePoint n '' Ioo 0 1 := by
  rw [stdTriangleSide, openSegment_eq_image]
  refine image_congr fun θ _ => ?_
  fin_cases n <;> refine plane_ext ?_ ?_ <;>
    simp [stdTriangleVertex, sidePoint]

lemma sidePoint_mem (n : Fin 3) {θ : ℝ} (h : θ ∈ Ioo (0 : ℝ) 1) : sidePoint n θ ∈ stdTriangle := by
  obtain ⟨h₀, h₁⟩ := h
  fin_cases n <;> refine ⟨?_, ?_, ?_⟩ <;> simp [sidePoint] <;> linarith

lemma bijOn_facePath_side (hα : 0 < α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 1) (n : Fin 3) :
    BijOn (fun v => clamp (facePath k α β v)) (stdTriangleSide n)
      (graphSet k (sideStart n) (sideStep n) (sideLevel α β n)) := by
  have key : ∀ θ ∈ Ioo (0 : ℝ) 1, clamp (facePath k α β (sidePoint n θ)) =
      clamp (graphPath k (sideStart n) (sideStep n) (sideLevel α β n) θ) := by
    rintro θ ⟨h₀, h₁⟩
    rw [facePath, graphPath]
    congr 2
    fin_cases n <;> refine plane_ext ?_ ?_ <;>
      simp [faceCore, faceX, faceParam, sidePoint, sideStart, sideStep, sideLevel,
        div_self h₀.ne', div_self (sub_pos.2 h₁).ne'] <;> ring_nf
  have hl : sideLevel α β n ^ 2 ≤ 1 := by
    fin_cases n <;> simp [sideLevel] <;> rw [abs_le] <;> constructor <;> linarith
  have hs₀ : sideStart n ^ 2 ≤ 1 := by fin_cases n <;> simp [sideStart]
  have hs₁ : (sideStart n + sideStep n) ^ 2 ≤ 1 := by
    fin_cases n <;> norm_num [sideStart, sideStep]
  have hs₂ : sideStep n ≠ 0 := by fin_cases n <;> simp [sideStep]
  have him : (fun v => clamp (facePath k α β v)) '' stdTriangleSide n =
      graphSet k (sideStart n) (sideStep n) (sideLevel α β n) := by
    rw [stdTriangleSide_eq, image_image, ← image_graphPath hs₀ hs₁ hs₂ hl]
    exact image_congr key
  refine ⟨fun v hv => him ▸ mem_image_of_mem _ hv, ?_, fun z hz => by rwa [him]⟩
  rw [stdTriangleSide_eq]
  rintro _ ⟨θ, hθ, rfl⟩ _ ⟨θ', hθ', rfl⟩ h
  simp only [key θ hθ, key θ' hθ'] at h
  have h' := congrArg (fun z => coord k z 0) h
  simp only [coord_clamp_graphPath (sq_abscissa_le hs₀ hs₁ (Ioo_subset_Icc_self hθ)) hl,
    coord_clamp_graphPath (sq_abscissa_le hs₀ hs₁ (Ioo_subset_Icc_self hθ')) hl,
    planePoint_zero] at h'
  rw [mul_left_cancel₀ hs₂ (add_left_cancel h')]

end SmoothDisc

open SmoothDisc

/-- A triangulation of a marked disc all of whose faces are turned standard regions. -/
def discTriangulation (P : Finset SmoothDisc) {n m : ℕ}
    (edge : Fin n → IdealArc (discSurface P)) (E : Fin n → Set SmoothDisc)
    (hE : ∀ i, (edge i).inner = E i) (side : Fin m → Fin 3 → Fin n) (k : Fin m → Fin 4)
    (α β : Fin m → ℝ) (hα : ∀ f, 0 < α f) (hβ : ∀ f, -1 ≤ β f) (hαβ : ∀ f, α f + β f ≤ 1)
    (hside : ∀ f s, graphSet (k f) (sideStart s) (sideStep s) (sideLevel (α f) (β f) s) =
      E (side f s))
    (hP : ∀ f, ∀ z ∈ P, z ∉ faceSet (k f) (α f) (β f))
    (hee : ∀ i j, i ≠ j → ∀ z ∈ E i, z ∉ E j)
    (hff : Pairwise fun f g => Disjoint (faceSet (k f) (α f) (β f)) (faceSet (k g) (α g) (β g)))
    (hef : ∀ i f, ∀ z ∈ E i, z ∉ faceSet (k f) (α f) (β f))
    (hcover : ∀ x : SmoothDisc, x ∈ P ∨ (∃ i, x ∈ E i) ∨
      ∃ f, x ∈ faceSet (k f) (α f) (β f))
    (hb : ∀ i, (edge i).IsBoundary → {p : Fin m × Fin 3 | side p.1 p.2 = i}.ncard = 1)
    (hi : ∀ i, (edge i).IsInterior → {p : Fin m × Fin 3 | side p.1 p.2 = i}.ncard = 2) :
    IdealTriangulation (discSurface P) where
  numEdges := n
  numFaces := m
  edge := edge
  side := side
  face f v := clamp (facePath (k f) (α f) (β f) v)
  face_continuousOn f := continuous_clamp.comp_continuousOn
    ((turn (k f)).continuous.comp_continuousOn (continuousOn_faceCore (α f) (β f)))
  face_injOn f := injOn_facePath (hα f) (hβ f) (hαβ f)
  face_contMDiffOn f v hv := by
    refine (SmoothDisc.contMDiffAt_of_plane ?_).contMDiffWithinAt
    refine ContDiffAt.congr_of_eventuallyEq
      ((turn (k f)).contDiff.contDiffAt.comp v
        (contDiffAt_faceCore (α := α f) (β := β f) hv)) ?_
    filter_upwards [isOpen_stdTriangleInterior.mem_nhds hv] with w hw
    exact val_clamp (norm_facePath_le (hα f) (hβ f) (hαβ f) (stdTriangleInterior_subset hw))
  face_positive f v hv := by
    have hev : val ∘ (fun v => clamp (facePath (k f) (α f) (β f) v)) =ᶠ[𝓝 v]
        facePath (k f) (α f) (β f) := by
      filter_upwards [isOpen_stdTriangleInterior.mem_nhds hv] with w hw
      exact val_clamp (norm_facePath_le (hα f) (hβ f) (hαβ f) (stdTriangleInterior_subset hw))
    have hd : DifferentiableAt ℝ (facePath (k f) (α f) (β f)) v :=
      (turn (k f)).differentiableAt.comp v
        ((contDiffAt_faceCore (n := 1) hv).differentiableAt one_ne_zero)
    refine discSurface.isPositiveFrame_iff.2 ?_
    erw [mfderiv_of_plane (hd.congr_of_eventuallyEq hev)]
    erw [cross_chartJac, hev.fderiv_eq]
    have h := facePath_positive (k := k f) (β := β f) (hα f) hv
    rwa [show planePoint 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from
        plane_ext (by simp) (by simp),
      show planePoint 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
        plane_ext (by simp) (by simp)] at h
  face_side f s := ((hside f s).trans (hE (side f s)).symm) ▸
    bijOn_facePath_side (hα f) (hβ f) (hαβ f) s
  notMem_marked f v hv h := hP f _ h
    (facePath_image_interior (hα f) (hβ f) (hαβ f) ▸
      mem_image_of_mem (fun v => clamp (facePath (k f) (α f) (β f) v)) hv)
  edge_disjoint i j hij := disjoint_left.2 fun z hz hz' =>
    hee i j hij z ((hE i).subset hz) ((hE j).subset hz')
  face_disjoint f g hfg :=
    (hff hfg).mono (facePath_image_interior (hα f) (hβ f) (hαβ f)).subset
      (facePath_image_interior (hα g) (hβ g) (hαβ g)).subset
  edge_face_disjoint i f :=
    disjoint_left.2 fun z hz hz' => hef i f z ((hE i).subset hz)
      ((facePath_image_interior (hα f) (hβ f) (hαβ f)).subset hz')
  cover x := (hcover x).imp id <| Or.imp (fun ⟨i, hi⟩ => ⟨i, (hE i).symm.subset hi⟩)
    fun ⟨f, hf⟩ => ⟨f, (facePath_image_interior (hα f) (hβ f) (hαβ f)).symm ▸ hf⟩
  ncard_boundary := hb
  ncard_interior := hi

end Canon
