/-
The truncated tetrahedra of a fundamental shadow link with small parameters.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Strands
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.BlockMap
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Realisation
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Normals

/-!
# The tetrahedra of the blocks

For parameters `a` near `0` the block of each vertex is a truncated tetrahedron near the regular
ideal octahedron, with angle `π |a|` at the edge of each component.

## Main results

* `FundamentalShadowLink.eventually_exists_tetrahedra`.
* `FundamentalShadowLink.gramMatrix_edgeAngle_gluing`: glued triangles are congruent.
* `FundamentalShadowLink.vertexGram_eq_sq_iff`: the ideal edges are those of parameter zero.
-/

noncomputable section

open Real Matrix Topology Filter
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The angles of the block at the vertex `v`, in the order of the pairs of faces. -/
def edgeAngle (a : ConnectedComponents D.link → ℝ) (v : Fin g) : Fin 6 → ℝ :=
  fun k => π * |a (D.strand v (![3, 4, 2, 0, 1, 5] k))|

/-- The edge cut out by two faces joins the two other corners. -/
theorem edgeAngle_edgeIndex (a : ConnectedComponents D.link → ℝ) (v : Fin g)
    (e : Equiv.Perm (Fin 4)) : D.edgeAngle a v (edgeIndex (e 0) (e 1)) =
      π * |a (D.strand v (strandBetween (e 2) (e 3)))| := by
  have key : ∀ e : Equiv.Perm (Fin 4), (![3, 4, 2, 0, 1, 5] : Fin 6 → Fin 6)
      (edgeIndex (e 0) (e 1)) = strandBetween (e 2) (e 3) := by decide
  rw [edgeAngle, key]

/-- The Gram matrix of the dual vertices from the angles. -/
theorem vertexGram_eq_adjugate (T : TruncatedTetrahedron) :
    T.vertexGram = (-(gramMatrix T.angles).det)⁻¹ • (gramMatrix T.angles).adjugate := by
  ext t s
  rw [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div, ← T.minkowskiPairing_dualVertex]
  rfl

/-- **Near `0` each block is a tetrahedron near the regular ideal octahedron.** -/
theorem eventually_exists_tetrahedra :
    ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      (∀ v j, π * |a (D.strand v j)| < π / 3) ∧
      ∃ T : Fin g → TruncatedTetrahedron, ∀ v, (T v).angles = D.edgeAngle a v ∧
        IsNearRegular (T v).vertexGram := by
  have hsmall : ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ),
      ∀ v j, π * |a (D.strand v j)| < π / 3 := by
    refine eventually_all.2 fun v => eventually_all.2 fun j => ?_
    have hc : Continuous fun a : ConnectedComponents D.link → ℝ => π * |a (D.strand v j)| := by
      fun_prop
    exact hc.continuousAt.eventually (eventually_lt_nhds (by simp [pi_pos]))
  have hnear : ∀ᶠ a in 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ v i j,
      |((-(gramMatrix (D.edgeAngle a v)).det)⁻¹ • (gramMatrix (D.edgeAngle a v)).adjugate) i j -
        if i = j then -(1 / 4) else 1 / 4| ≤ 1 / 100 := by
    refine eventually_all.2 fun v => eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hc : Continuous fun a => gramMatrix (D.edgeAngle a v) := by
      refine continuous_matrix fun k l => ?_
      simp only [gramMatrix, of_apply, edgeAngle]
      split_ifs
      · exact continuous_const
      · fun_prop
    have h0 : gramMatrix (D.edgeAngle 0 v) =
        of fun i j : Fin 4 => if i = j then (1 : ℝ) else -1 := by
      ext k l
      simp [gramMatrix, edgeAngle]
    set M : Matrix (Fin 4) (Fin 4) ℝ := of fun i j : Fin 4 => if i = j then (1 : ℝ) else -1
    have hdet : M.det = -16 := by
      simp [M, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      norm_num
    have hadj : M.adjugate i j = if i = j then -4 else 4 := by
      fin_cases i <;> fin_cases j <;>
        simp [M, adjugate_fin_succ_eq_det_submatrix, det_succ_row_zero, Fin.sum_univ_succ,
          Fin.succAbove] <;> norm_num
    have hcont : ContinuousAt (fun a =>
        |((-(gramMatrix (D.edgeAngle a v)).det)⁻¹ • (gramMatrix (D.edgeAngle a v)).adjugate) i j -
          if i = j then -(1 / 4) else 1 / 4|) 0 := by
      refine (((((hc.matrix_det).neg.continuousAt (x := 0)).inv₀ ?_).mul
        (hc.matrix_adjugate.matrix_elem i j).continuousAt).sub continuousAt_const).abs
      show -(gramMatrix (D.edgeAngle 0 v)).det ≠ 0
      rw [h0, hdet]
      norm_num
    refine (hcont.eventually (eventually_lt_nhds ?_)).mono fun a ha => ha.le
    show |((-(gramMatrix (D.edgeAngle 0 v)).det)⁻¹ • (gramMatrix (D.edgeAngle 0 v)).adjugate)
      i j - _| < _
    rw [h0, Matrix.smul_apply, smul_eq_mul, hdet, hadj]
    split_ifs <;> norm_num
  filter_upwards [hsmall, hnear] with a ha hn
  have h0 : ∀ v k, 0 ≤ D.edgeAngle a v k ∧ D.edgeAngle a v k < π / 3 := fun v k =>
    ⟨mul_nonneg pi_pos.le (abs_nonneg _), ha v _⟩
  have hang : ∀ v, ∃ T : TruncatedTetrahedron, T.angles = D.edgeAngle a v := fun v => by
    refine exists_angles_eq (fun i j k _ _ _ => ?_)
      fun k => ⟨(h0 v k).1, by linarith [(h0 v k).2, pi_pos]⟩
    simp only [abs_of_nonneg (h0 v _).1]
    linarith [(h0 v (edgeIndex i j)).2, (h0 v (edgeIndex i k)).2, (h0 v (edgeIndex j k)).2]
  choose T hT using hang
  refine ⟨ha, T, fun v => ⟨hT v, ⟨IsSymm.ext fun i j => minkowskiPairing_comm _ _, fun i j => ?_,
    fun i j hij => ((T v).dualVertex_pairing_bounds hij).2⟩⟩⟩
  rw [vertexGram_eq_adjugate, hT v]
  exact hn v i j

variable {D} {a : ConnectedComponents D.link → ℝ} {T : Fin g → TruncatedTetrahedron}

/-- **Glued triangles are congruent.** -/
theorem gramMatrix_edgeAngle_gluing (hT : ∀ v, (T v).angles = D.edgeAngle a v) (v : Fin g)
    (i j k : Fin 4) (hj : j ≠ i) (hk : k ≠ i) :
    gramMatrix (T (D.partner (v, i)).1).angles (D.gluing (v, i) j) (D.gluing (v, i) k) =
      gramMatrix (T v).angles j k := by
  rcases eq_or_ne j k with rfl | hjk
  · simp [gramMatrix]
  obtain ⟨e, rfl, rfl, rfl⟩ := exists_perm_apply_zero_one_two hjk hj hk
  rw [hT, hT]
  simp only [gramMatrix, of_apply, if_neg hjk, if_neg ((D.gluing (v, e 2)).injective.ne hjk)]
  have h := D.edgeAngle_edgeIndex a (D.partner (v, e 2)).1 (D.gluing (v, e 2) * e)
  simp only [Equiv.Perm.mul_apply] at h
  rw [h, D.edgeAngle_edgeIndex a v e, D.gluing_apply,
    D.strand_strandBetween_gluing (v, e 2) (k := e 3) (e.injective.ne (by decide))]

/-- **The ideal edges**: two dual vertices span a null line exactly when the parameter of the
component between their corners is zero. -/
theorem vertexGram_eq_sq_iff (hT : ∀ v, (T v).angles = D.edgeAngle a v)
    (ha : ∀ v j, π * |a (D.strand v j)| < π / 3) (v : Fin g) {i j : Fin 4} (hij : i ≠ j) :
    (T v).vertexGram i i * (T v).vertexGram j j = (T v).vertexGram i j ^ 2 ↔
      a (D.strand v (strandBetween i j)) = 0 := by
  obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hij
  have hd := ((T v).isHyperidealAngles_angles).det_gramMatrix_neg
  have key := adjugate_sq_sub_mul (T v).angles e
  rw [vertexGram_eq_adjugate]
  simp only [Matrix.smul_apply, smul_eq_mul]
  set c := (-(gramMatrix (T v).angles).det)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (neg_ne_zero.2 hd.ne)
  set x := (gramMatrix (T v).angles).adjugate
  have hangle : (T v).angles (edgeIndex (e 0) (e 1)) =
      π * |a (D.strand v (strandBetween (e 2) (e 3)))| := by
    rw [hT, D.edgeAngle_edgeIndex]
  rw [hangle] at key
  constructor
  · intro h
    have h1 : x (e 2) (e 3) ^ 2 - x (e 2) (e 2) * x (e 3) (e 3) = 0 := by
      refine mul_left_cancel₀ (mul_ne_zero hc hc) ?_
      linear_combination -h
    rw [h1, eq_comm, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at key
    have hs := key.resolve_left (neg_ne_zero.2 hd.ne)
    by_contra hne
    exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (abs_pos.2 hne))
      (by linarith [ha v (strandBetween (e 2) (e 3)), pi_pos])).ne' hs
  · intro h
    rw [h, abs_zero, mul_zero, sin_zero] at key
    linear_combination -(c * c) * key

end FundamentalShadowLink
