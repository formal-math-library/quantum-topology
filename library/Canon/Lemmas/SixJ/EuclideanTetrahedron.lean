/-
Volume and exterior angles of a Euclidean tetrahedron from its edge lengths.
-/
import Canon.Geometry.Tetrahedron
import Canon.Lemmas.Kontsevich.LevelSimplex
import Canon.Lemmas.SixJ.SaddleValues
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Determinant

/-!
# A Euclidean tetrahedron from its edge lengths

The square of six times the volume is the Gram determinant, and the exterior angle at an edge is
the argument of `-N + i l √G`, by the law of cosines.
-/

noncomputable section

open MeasureTheory Set Tetrahedron InnerProductGeometry
open scoped RealInnerProductSpace Real

namespace SixJ

/-- The vertices `0`, `(1,0,0)`, `(1,1,0)`, `(1,1,1)`. -/
def orthoVertex : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]

theorem volume_convexHull_orthoVertex :
    volume (convexHull ℝ (range orthoVertex)) = ENNReal.ofReal (1 / 6) := by
  set L := Kontsevich.levelSimplex 3 1
  have hLval : volume L = ENNReal.ofReal (1 / 6) := by
    rw [Kontsevich.volume_levelSimplex 3 zero_le_one]
    norm_num [Nat.factorial]
  have hmem : ∀ y : Fin 3 → ℝ, y ∈ L ↔ y 1 < y 0 ∧ y 2 < y 1 ∧ 0 < y 2 ∧ y 0 < 1 := fun y => by
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha (show (0 : Fin 3) < 1 by decide), ha (show (1 : Fin 3) < 2 by decide), (hb 2).1,
        (hb 0).2⟩
    · rintro ⟨a, b, c, d⟩
      refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun j => ?_⟩
      · fin_cases i <;> assumption
      · fin_cases j <;> constructor <;> simp <;> linarith
  have hconv : Convex ℝ L := fun x hx y hy s t hs ht hst => by
    rw [hmem] at hx hy ⊢
    obtain ⟨a1, a2, a3, a4⟩ := hx
    obtain ⟨b1, b2, b3, b4⟩ := hy
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst
      subst hst
      simp [b1, b2, b3, b4]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have hsub : L ⊆ convexHull ℝ (range orthoVertex) := fun y hy => by
    rw [hmem] at hy
    rw [convexHull_range_eq_exists_affineCombination]
    refine ⟨Finset.univ, ![1 - y 0, y 0 - y 1, y 1 - y 2, y 2], fun i _ => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simp [Fin.sum_univ_four])]
      ext i
      fin_cases i <;> simp [Fin.sum_univ_four, orthoVertex]
  have hsup : convexHull ℝ (range orthoVertex) ⊆ closure L := by
    refine convexHull_min ?_ hconv.closure
    rintro _ ⟨i, rfl⟩
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t := min (ε / 2) (1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    refine ⟨(1 - t) • orthoVertex i + t • ![3 / 4, 1 / 2, 1 / 4], (hmem _).2 ?_, ?_⟩
    · fin_cases i <;> simp [orthoVertex] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · refine lt_of_le_of_lt ((dist_pi_le_iff ht.le).2 fun j => ?_)
        ((min_le_left _ _).trans_lt (by linarith))
      rw [Real.dist_eq, abs_le]
      fin_cases i <;> fin_cases j <;> simp [orthoVertex] <;> constructor <;> linarith
  refine le_antisymm ?_ (hLval ▸ measure_mono hsub)
  calc volume (convexHull ℝ (range orthoVertex)) ≤ volume (L ∪ frontier L) :=
        measure_mono (hsup.trans (closure_eq_self_union_frontier L).le)
    _ ≤ volume L + volume (frontier L) := measure_union_le _ _
    _ = ENNReal.ofReal (1 / 6) := by rw [hconv.addHaar_frontier volume, add_zero, hLval]

variable {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} {l : Fin 6 → ℝ}

theorem twice_inner_sub (a b c : EuclideanSpace ℝ (Fin 3)) :
    2 * ⟪b - a, c - a⟫ = dist a c ^ 2 + dist a b ^ 2 - dist b c ^ 2 := by
  rw [dist_eq_norm', dist_eq_norm', dist_eq_norm', show c - b = (c - a) - (b - a) by abel,
    norm_sub_sq_real (c - a), real_inner_comm (b - a) (c - a)]
  ring

/-- The law of cosines at the vertex `1`. -/
theorem edge_products (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) :
    ‖p 2 - p 1‖ ^ 2 = l 0 ^ 2 ∧ ‖p 0 - p 1‖ ^ 2 = l 2 ^ 2 ∧ ‖p 3 - p 1‖ ^ 2 = l 4 ^ 2 ∧
      2 * ⟪p 2 - p 1, p 0 - p 1⟫ = twiceDotUX l ∧ 2 * ⟪p 2 - p 1, p 3 - p 1⟫ = twiceDotUY l ∧
      2 * ⟪p 0 - p 1, p 3 - p 1⟫ = twiceDotXY l := by
  have h0 : dist (p 1) (p 2) = l 0 := hlen 0
  have h1 : dist (p 2) (p 0) = l 1 := hlen 1
  have h2 : dist (p 1) (p 0) = l 2 := (dist_comm _ _).trans (hlen 2)
  have h3 : dist (p 0) (p 3) = l 3 := hlen 3
  have h4 : dist (p 1) (p 3) = l 4 := hlen 4
  have h5 : dist (p 2) (p 3) = l 5 := hlen 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0, dist_eq_norm']
  · rw [← h2, dist_eq_norm']
  · rw [← h4, dist_eq_norm']
  · rw [twice_inner_sub, h0, h1, h2, twiceDotUX]
  · rw [twice_inner_sub, h0, h4, h5, twiceDotUY]
  · rw [twice_inner_sub, h2, h3, h4, twiceDotXY]
    ring

/-- Six times the volume is the root of the Gram determinant. -/
theorem euclideanVolume_eq (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) :
    euclideanVolume p = gramRoot l / 6 := by
  obtain ⟨e0, e2, e4, eux, euy, exy⟩ := edge_products hlen
  set u := (p 2 - p 1).ofLp with hu
  set x := (p 0 - p 1).ofLp with hx
  set y := (p 3 - p 1).ofLp with hy
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i => ![u i, x i - u i, y i - x i] with hM
  set q : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![p 1, p 2, p 0, p 3] with hq
  have hrange : range p = range q := by
    ext v
    simp [hq, Set.mem_range, Fin.exists_fin_succ, eq_comm]
    tauto
  have himage : WithLp.ofLp '' convexHull ℝ (range q) =
      (fun v => (p 1).ofLp + v) '' (Matrix.toLin' M '' convexHull ℝ (range orthoVertex)) := by
    have h1 : IsLinearMap ℝ (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    rw [h1.image_convexHull, (Matrix.toLin' M).image_convexHull]
    rw [show (fun v => (p 1).ofLp + v) = ⇑(AffineMap.const ℝ (Fin 3 → ℝ) (p 1).ofLp +
      (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] _).toAffineMap) from rfl, AffineMap.image_convexHull]
    congr 1
    simp only [← range_comp]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hq, orthoVertex, hM, hu, hx, hy]
  have hdet : M.det ^ 2 = gramDet l / 8 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three] at eux euy exy
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at e0 e2 e4
    simp only [gramDet, ← eux, ← euy, ← exy, ← e0, ← e2, ← e4]
    simp [Matrix.det_fin_three, hM, hu, hx, hy]
    ring
  have hpre : convexHull ℝ (range q) = WithLp.ofLp ⁻¹' (WithLp.ofLp '' convexHull ℝ (range q)) :=
    (preimage_image_eq _ (WithLp.ofLp_injective 2)).symm
  rw [euclideanVolume, hrange, hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage, himage,
    image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    volume_convexHull_orthoVertex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by norm_num), gramRoot, ← hdet, Real.sqrt_sq_eq_abs]
  · ring
  · exact ((((finite_range q).isCompact_convexHull (𝕜 := ℝ)).image
      (PiLp.continuous_ofLp 2 _)).measurableSet).nullMeasurableSet

/-- The image of the vertices `0, 1, 2, 3` under the permutation of `edgeRelabel e`. -/
def vertexRelabel (e : Fin 6) : Fin 4 → Fin 4 :=
  ![(edgeEnds (e + 3)).1, (edgeEnds e).1, (edgeEnds e).2, (edgeEnds (e + 3)).2]

theorem edgeEnds_edgeRelabel : ∀ e i : Fin 6,
    edgeEnds (edgeRelabel e i) =
        (vertexRelabel e (edgeEnds i).1, vertexRelabel e (edgeEnds i).2) ∨
      edgeEnds (edgeRelabel e i) =
        (vertexRelabel e (edgeEnds i).2, vertexRelabel e (edgeEnds i).1) := by
  decide

theorem euclideanExteriorAngle_zero (h : IsTetrahedral l)
    (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) :
    euclideanExteriorAngle p 0 =
      Complex.arg (((-edgeDot l : ℝ) : ℂ) + (4 * l 0 * gramRoot l : ℝ) * Complex.I) := by
  obtain ⟨e0, e2, e4, eux, euy, exy⟩ := edge_products hlen
  set u := p 2 - p 1
  set x := p 0 - p 1
  set y := p 3 - p 1
  have hu : 0 < ‖u‖ ^ 2 := by
    rw [e0]
    exact pow_pos (h.pos 0) 2
  set c := ((-edgeDot l : ℝ) : ℂ) + (4 * l 0 * gramRoot l : ℝ) * Complex.I with hc
  have hun : ‖u‖ ≠ 0 := fun e => by simp [e] at hu
  have hre : c.re = -edgeDot l := by simp [hc, -Complex.ofReal_mul]
  have him : c.im = 4 * l 0 * gramRoot l := by simp [hc, -Complex.ofReal_mul]
  have hcim : 0 < c.im := by
    have := h.pos 0
    have := h.gramRoot_pos
    simp [hc]
    positivity
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 fun e => by simp [e] at hcim
  have hproj : ∀ v : EuclideanSpace ℝ (Fin 3), (ℝ ∙ u)ᗮ.starProjection v = v - (⟪u,
      v⟫ / ‖u‖ ^ 2) • u := fun v => by
    rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
    simp
  have hinner : ∀ v w : EuclideanSpace ℝ (Fin 3), ⟪(ℝ ∙ u)ᗮ.starProjection v,
      (ℝ ∙ u)ᗮ.starProjection w⟫ =
      (‖u‖ ^ 2 * ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫) / ‖u‖ ^ 2 := fun v w => by
    rw [hproj, hproj]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm u]
    field_simp
    ring
  set x' := (ℝ ∙ u)ᗮ.starProjection x
  set y' := (ℝ ∙ u)ᗮ.starProjection y
  have hxy : ⟪x', y'⟫ = edgeDot l / (4 * ‖u‖ ^ 2) := by
    rw [hinner, edgeDot, ← eux, ← euy, ← exy, ← e0]
    field_simp
    ring
  have hnorm : ‖x'‖ * ‖y'‖ = ‖c‖ / (4 * ‖u‖ ^ 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner, hinner,
        div_pow,
      Complex.sq_norm, Complex.normSq_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hG := h.gramRoot_sq
    simp only [gramDet, ← eux, ← euy, ← exy, ← e2, ← e4, ← e0] at hG
    rw [hre, him, edgeDot, ← eux, ← euy, ← exy]
    field_simp
    linear_combination (-2 * l 0 ^ 2) * hG + (16 * (‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖u‖ ^ 2 -
      ‖x‖ ^ 2 * ⟪u, y⟫ ^ 2 - ⟪u, x⟫ ^ 2 * ‖y‖ ^ 2 + l 0 ^ 2 * ⟪x, y⟫ ^ 2)) * e0
  rw [show euclideanExteriorAngle p 0 = π - angle x' y' from rfl, Complex.arg_of_im_pos hcim, angle,
    hxy, hnorm, div_div_div_cancel_right₀ (by positivity), ← Real.arccos_neg]
  congr 1
  simp [hc]
  ring

/-- The exterior angle at any edge. -/
theorem euclideanExteriorAngle_eq (h : IsTetrahedral l)
    (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) (e : Fin 6) :
    euclideanExteriorAngle p e = edgeAngle l e := by
  have hlen' : ∀ i, dist ((p ∘ vertexRelabel e) (edgeEnds i).1) ((p ∘ vertexRelabel e)
      (edgeEnds i).2) =
      (l ∘ edgeRelabel e) i := fun i => by
    have := hlen (edgeRelabel e i)
    rcases edgeEnds_edgeRelabel e i with he | he <;> rw [he] at this
    · exact this
    · rw [dist_comm] at this
      exact this
  have h' := euclideanExteriorAngle_zero (h.edgeRelabel_tetrahedral e) hlen'
  have e0 : edgeRelabel e 0 = e := (by decide : ∀ e, edgeRelabel e 0 = e) e
  rw [show euclideanExteriorAngle (p ∘ vertexRelabel e) 0 =
      euclideanExteriorAngle p e from rfl] at h'
  rw [h', edgeAngle]
  simp [e0, gramRoot, gramDet_edgeRelabel]

/-- The edge lengths of a tetrahedron of positive volume. -/
theorem isTetrahedral_of_volume_pos (hpos : ∀ e, 0 < l e)
    (hlen : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e) (hvol : 0 < euclideanVolume p) :
    IsTetrahedral l := by
  rw [euclideanVolume_eq hlen] at hvol
  have h0 : dist (p 1) (p 2) = l 0 := hlen 0
  have h1 : dist (p 2) (p 0) = l 1 := hlen 1
  have h2 : dist (p 0) (p 1) = l 2 := hlen 2
  have h3 : dist (p 0) (p 3) = l 3 := hlen 3
  have h4 : dist (p 1) (p 3) = l 4 := hlen 4
  have h5 : dist (p 2) (p 3) = l 5 := hlen 5
  refine ⟨hpos, ?_, fun a b => ?_⟩
  · have := Real.sqrt_pos.1 (show 0 < √(gramDet l / 8) by rw [gramRoot] at hvol; linarith)
    linarith
  have t012 := dist_triangle (p 0) (p 1) (p 2)
  have t102 := dist_triangle (p 1) (p 0) (p 2)
  have t021 := dist_triangle (p 0) (p 2) (p 1)
  have t013 := dist_triangle (p 0) (p 1) (p 3)
  have t103 := dist_triangle (p 1) (p 0) (p 3)
  have t031 := dist_triangle (p 0) (p 3) (p 1)
  have t023 := dist_triangle (p 0) (p 2) (p 3)
  have t203 := dist_triangle (p 2) (p 0) (p 3)
  have t032 := dist_triangle (p 0) (p 3) (p 2)
  have t123 := dist_triangle (p 1) (p 2) (p 3)
  have t213 := dist_triangle (p 2) (p 1) (p 3)
  have t132 := dist_triangle (p 1) (p 3) (p 2)
  simp only [dist_comm (p 2) (p 1), dist_comm (p 1) (p 0), dist_comm (p 3) (p 1),
      dist_comm (p 3) (p 2),
    dist_comm (p 0) (p 2), h0, h1, h2, h3, h4, h5] at *
  fin_cases a <;> fin_cases b <;> simp [faceSum, pairSum] <;> linarith

theorem gramRoot_smul {k : ℝ} (hk : 0 ≤ k) (l : Fin 6 → ℝ) :
    gramRoot (fun e => k * l e) = k ^ 3 * gramRoot l := by
  rw [gramRoot, gramRoot, ← Real.sqrt_sq (pow_nonneg hk 3), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp [gramDet, twiceDotUX, twiceDotUY, twiceDotXY]
  ring

theorem edgeAngle_smul {k : ℝ} (hk : 0 < k) (l : Fin 6 → ℝ) (e : Fin 6) :
    edgeAngle (fun e => k * l e) e = edgeAngle l e := by
  rw [edgeAngle, edgeAngle, gramRoot_smul hk.le]
  conv_rhs => rw [← Complex.arg_real_mul _ (pow_pos hk 4)]
  congr 1
  apply Complex.ext <;>
    simp [edgeDot, twiceDotUX, twiceDotUY, twiceDotXY, Function.comp_apply, -Complex.ofReal_mul,
      -Complex.ofReal_pow] <;> ring

end SixJ
