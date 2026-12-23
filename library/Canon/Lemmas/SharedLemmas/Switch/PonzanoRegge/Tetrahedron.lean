/-
Volume and exterior angles of a Euclidean tetrahedron in terms of its edge lengths.
-/
import Canon.Geometry.Tetrahedron
import Canon.Lemmas.Kontsevich.LevelSimplex
import Canon.Lemmas.SixJ.EdgeAlgebra
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Determinant

/-!
# Volume and exterior angles of a tetrahedron with given edge lengths

Let `p` be a Euclidean tetrahedron of volume `V` with the edge lengths `l`.  By the formula of
Cayley and Menger `288 V ^ 2` is the polynomial `SixJ.gramDet l`, and by the law of cosines the
exterior angle at the edge `e` is the argument of `-N + 24 (l e) V i`, with `N` the polynomial
`SixJ.edgeDot` of the lengths renumbered from `e`.

## Main results

* `HasLengths.volume_sq`: the formula of Cayley and Menger.
* `HasLengths.euclideanExteriorAngle_eq`: the exterior angles.
* `euclideanVolume_smul`, `euclideanExteriorAngle_smul`: scaling.
-/

noncomputable section

open MeasureTheory Set Tetrahedron InnerProductGeometry SixJ
open scoped RealInnerProductSpace Real Pointwise

namespace SharedLemmas.PonzanoRegge

/-- The vertices `0`, `(1,0,0)`, `(1,1,0)`, `(1,1,1)`. -/
def orthoVertex : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]

/-- The tetrahedron with the vertices `orthoVertex` is the closure of the simplex of decreasing
triples between `0` and `1`, so its volume is `1 / 6`. -/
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

/-! ### Scaling -/

/-- The volume is homogeneous of degree three. -/
theorem euclideanVolume_smul {k : ℝ} (hk : 0 ≤ k) (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    euclideanVolume (fun i => k • p i) = k ^ 3 * euclideanVolume p := by
  rw [euclideanVolume, euclideanVolume, ← smul_set_range k p, convexHull_smul,
    Measure.addHaar_smul_of_nonneg _ hk, ENNReal.toReal_mul, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (pow_nonneg hk 3)]

/-- Scaling does not change the exterior angles. -/
theorem euclideanExteriorAngle_smul {k : ℝ} (hk : k ≠ 0) (p : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (e : Fin 6) : euclideanExteriorAngle (fun i => k • p i) e = euclideanExteriorAngle p e := by
  simp only [euclideanExteriorAngle, dihedralAngle, ← smul_sub,
    Submodule.span_singleton_smul_eq hk.isUnit, map_smul, angle_smul_smul hk]

/-! ### Tetrahedra with given edge lengths -/

/-- The tetrahedron with the vertices `p` has positive volume and the positive edge lengths `l`. -/
structure HasLengths (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (l : Fin 6 → ℝ) : Prop where
  pos : ∀ e, 0 < l e
  dist_eq : ∀ e, dist (p (edgeEnds e).1) (p (edgeEnds e).2) = l e
  volume_pos : 0 < euclideanVolume p

/-- The images of the vertices under the permutation that brings the edge `e` to the edge `0`. -/
def vertexRelabel (e : Fin 6) : Fin 4 → Fin 4 :=
  ![(edgeEnds (e + 3)).1, (edgeEnds e).1, (edgeEnds e).2, (edgeEnds (e + 3)).2]

theorem edgeEnds_edgeRelabel : ∀ e i : Fin 6,
    edgeEnds (edgeRelabel e i) =
        (vertexRelabel e (edgeEnds i).1, vertexRelabel e (edgeEnds i).2) ∨
      edgeEnds (edgeRelabel e i) =
        (vertexRelabel e (edgeEnds i).2, vertexRelabel e (edgeEnds i).1) := by
  decide

theorem edgeRelabel_zero : ∀ e, edgeRelabel e 0 = e := by decide

theorem vertexRelabel_surjective (e : Fin 6) : Function.Surjective (vertexRelabel e) := by
  revert e
  decide

theorem euclideanVolume_vertexRelabel (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) (e : Fin 6) :
    euclideanVolume (p ∘ vertexRelabel e) = euclideanVolume p := by
  rw [euclideanVolume, (vertexRelabel_surjective e).range_comp, euclideanVolume]

namespace HasLengths

variable {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} {l : Fin 6 → ℝ} (h : HasLengths p l)
include h

/-- The tetrahedron with its vertices renumbered from the edge `e`. -/
theorem relabel (e : Fin 6) : HasLengths (p ∘ vertexRelabel e) (l ∘ edgeRelabel e) where
  pos _ := h.pos _
  dist_eq i := by
    have := h.dist_eq (edgeRelabel e i)
    rcases edgeEnds_edgeRelabel e i with he | he <;> rw [he] at this
    · exact this
    · rw [dist_comm] at this
      exact this
  volume_pos := (euclideanVolume_vertexRelabel p e).symm ▸ h.volume_pos

/-- The law of cosines at the vertex `1`. -/
theorem edge_products :
    ‖p 2 - p 1‖ ^ 2 = l 0 ^ 2 ∧ ‖p 0 - p 1‖ ^ 2 = l 2 ^ 2 ∧ ‖p 3 - p 1‖ ^ 2 = l 4 ^ 2 ∧
      2 * ⟪p 2 - p 1, p 0 - p 1⟫ = twiceDotUX l ∧ 2 * ⟪p 2 - p 1, p 3 - p 1⟫ = twiceDotUY l ∧
      2 * ⟪p 0 - p 1, p 3 - p 1⟫ = twiceDotXY l := by
  have key (a b c : EuclideanSpace ℝ (Fin 3)) :
      2 * ⟪b - a, c - a⟫ = dist a c ^ 2 + dist a b ^ 2 - dist b c ^ 2 := by
    rw [dist_eq_norm', dist_eq_norm', dist_eq_norm', show c - b = (c - a) - (b - a) by abel,
      norm_sub_sq_real (c - a), real_inner_comm (b - a) (c - a)]
    ring
  have h0 : dist (p 1) (p 2) = l 0 := h.dist_eq 0
  have h1 : dist (p 2) (p 0) = l 1 := h.dist_eq 1
  have h2 : dist (p 1) (p 0) = l 2 := (dist_comm _ _).trans (h.dist_eq 2)
  have h3 : dist (p 0) (p 3) = l 3 := h.dist_eq 3
  have h4 : dist (p 1) (p 3) = l 4 := h.dist_eq 4
  have h5 : dist (p 2) (p 3) = l 5 := h.dist_eq 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0, dist_eq_norm']
  · rw [← h2, dist_eq_norm']
  · rw [← h4, dist_eq_norm']
  · rw [key, h0, h1, h2, twiceDotUX]
  · rw [key, h0, h4, h5, twiceDotUY]
  · rw [key, h2, h3, h4, twiceDotXY]
    ring

/-- **Formula of Cayley and Menger**: the volume in terms of the edge lengths. -/
theorem volume_sq : 288 * euclideanVolume p ^ 2 = gramDet l := by
  obtain ⟨e0, e2, e4, eux, euy, exy⟩ := h.edge_products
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
  have hdet : 8 * M.det ^ 2 = gramDet l := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three] at eux euy exy
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] at e0 e2 e4
    simp only [gramDet, ← eux, ← euy, ← exy, ← e0, ← e2, ← e4]
    simp [Matrix.det_fin_three, hM, hu, hx, hy]
    ring
  have hpre : convexHull ℝ (range q) = WithLp.ofLp ⁻¹' (WithLp.ofLp '' convexHull ℝ (range q)) :=
    (preimage_image_eq _ (WithLp.ofLp_injective 2)).symm
  have hmeas : NullMeasurableSet (WithLp.ofLp '' convexHull ℝ (range q)) :=
    (((finite_range q).isCompact_convexHull (𝕜 := ℝ)).image
      (PiLp.continuous_ofLp 2 _)).measurableSet.nullMeasurableSet
  rw [euclideanVolume, hrange, hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hmeas,
    himage, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', volume_convexHull_orthoVertex, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by norm_num), mul_pow, sq_abs,
    ← hdet]
  ring

/-- The exterior angle at the edge `0`, by the law of cosines. -/
theorem euclideanExteriorAngle_zero :
    euclideanExteriorAngle p 0 =
      Complex.arg (((-edgeDot l : ℝ) : ℂ) + (24 * l 0 * euclideanVolume p : ℝ) * Complex.I) := by
  obtain ⟨e0, e2, e4, eux, euy, exy⟩ := h.edge_products
  have hG := h.volume_sq
  have hV := h.volume_pos
  have hl := h.pos 0
  set u := p 2 - p 1
  set x := p 0 - p 1
  set y := p 3 - p 1
  have hu : 0 < ‖u‖ ^ 2 := e0 ▸ pow_pos hl 2
  have hun : ‖u‖ ≠ 0 := pow_ne_zero_iff two_ne_zero |>.1 hu.ne'
  set c := ((-edgeDot l : ℝ) : ℂ) + (24 * l 0 * euclideanVolume p : ℝ) * Complex.I with hc
  have hre : c.re = -edgeDot l := by simp [hc, -Complex.ofReal_mul]
  have him : c.im = 24 * l 0 * euclideanVolume p := by simp [hc, -Complex.ofReal_mul]
  have hcim : 0 < c.im := him ▸ by positivity
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 fun e => by simp [e] at hcim
  have hinner (v w : EuclideanSpace ℝ (Fin 3)) :
      ⟪(ℝ ∙ u)ᗮ.starProjection v, (ℝ ∙ u)ᗮ.starProjection w⟫ =
        (‖u‖ ^ 2 * ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫) / ‖u‖ ^ 2 := by
    simp only [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
      RCLike.ofReal_real_eq_id, id_eq, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm u]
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
      div_pow, Complex.sq_norm, Complex.normSq_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    simp only [gramDet, ← eux, ← euy, ← exy, ← e2, ← e4, ← e0] at hG
    rw [hre, him, edgeDot, ← eux, ← euy, ← exy]
    field_simp
    linear_combination (-2 * l 0 ^ 2) * hG + (16 * (‖x‖ ^ 2 * ‖y‖ ^ 2 * ‖u‖ ^ 2 -
      ‖x‖ ^ 2 * ⟪u, y⟫ ^ 2 - ⟪u, x⟫ ^ 2 * ‖y‖ ^ 2 + l 0 ^ 2 * ⟪x, y⟫ ^ 2)) * e0
  rw [show euclideanExteriorAngle p 0 = π - angle x' y' from rfl, Complex.arg_of_im_pos hcim, angle,
    hxy, hnorm, div_div_div_cancel_right₀ (by positivity), ← Real.arccos_neg, hre, neg_div]

/-- The exterior angle at any edge. -/
theorem euclideanExteriorAngle_eq (e : Fin 6) :
    euclideanExteriorAngle p e = Complex.arg (((-edgeDot (l ∘ edgeRelabel e) : ℝ) : ℂ) +
      (24 * l e * euclideanVolume p : ℝ) * Complex.I) := by
  rw [show euclideanExteriorAngle p e = euclideanExteriorAngle (p ∘ vertexRelabel e) 0 from rfl,
    (h.relabel e).euclideanExteriorAngle_zero, euclideanVolume_vertexRelabel, Function.comp_apply,
    edgeRelabel_zero]

end HasLengths

end SharedLemmas.PonzanoRegge
