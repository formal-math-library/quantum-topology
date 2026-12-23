import Canon.Lemmas.SharedLemmas.Bridges.SphericalShape

/-!
# Exterior angles from edge lengths

The asymptotics of the quantum `6j`-symbols read the exterior dihedral angle of a spherical
tetrahedron off its six edge lengths, by a formula in the cofactors of the Gram matrix, whereas
the official `Tetrahedron.sphericalExteriorAngle` measures it between the two faces at an edge.
The two agree for every non-degenerate tetrahedron and at each of its edges, and more generally
for four points of the sphere as soon as the two ends of the edge are neither equal nor antipodal.
In these last two cases the formula gives the default `π / 2`, and the two may differ.
-/

open Matrix Real Tetrahedron InnerProductGeometry

namespace SharedLemmas

open QuantumGroup.SixJAsymptotic

variable {p : Fin 4 → Metric.sphere (0 : E4) 1} {a l : Fin 6 → ℝ}

/-- The two notions agree for every non-degenerate spherical tetrahedron, whose lengths the formula
takes in units in which a great circle has length one. -/
theorem edgeAngle_eq_sphericalExteriorAngle (h : IsSphericalWith p fun e => 2 * π * a e) :
    edgeAngle a = sphericalExteriorAngle p 0 :=
  (sphericalExteriorAngle_eq (isShape_iff_exists_isSphericalWith.2 ⟨p, h⟩) h 0).symm

/-- Every exterior dihedral angle of a non-degenerate spherical tetrahedron is given by the formula,
after a renumbering of the vertices that moves its edge to the edge `0`. -/
theorem sphericalExteriorAngle_eq_edgeAngle (h : IsSphericalWith p l) (e : Fin 6) :
    sphericalExteriorAngle p e = edgeAngle fun i => l (edgeMove e i) / (2 * π) := by
  have h' : IsSphericalWith p fun i => 2 * π * (l i / (2 * π)) := by
    simpa only [mul_div_cancel₀ _ two_pi_pos.ne'] using h
  exact sphericalExteriorAngle_eq (isShape_iff_exists_isSphericalWith.2 ⟨p, h'⟩) h' e

/-- Four points of the sphere have the Gram matrix of their six distances, even if they are
linearly dependent. -/
theorem inner_eq_edgeGram_of_angle
    (h : ∀ e, angle (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) = l e) (i j : Fin 4) :
    inner ℝ (p i : E4) (p j) = edgeGram l i j := by
  have hn : ∀ i, ‖(p i : E4)‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (p i).2
  have key : ∀ e, inner ℝ (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) = cos (l e) := fun e => by
    rw [← h e, cos_angle, hn, hn, mul_one, div_one]
  have hsame : ∀ i, inner ℝ (p i : E4) (p i) = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h0 := key 0; have h1 := key 1; have h2 := key 2
  have h3 := key 3; have h4 := key 4; have h5 := key 5
  simp only [edgeEnds, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  fin_cases i <;> fin_cases j <;> simp [edgeGram, h0, h1, h2, h3, h4, h5] <;>
    (rw [real_inner_comm]; assumption)

/-- The formula gives the exterior dihedral angle at the edge `0` of any four points of the sphere
for which the ends of this edge are neither equal nor antipodal. -/
theorem edgeAngle_eq_of_mem_Ioo
    (h : ∀ e, angle (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) = 2 * π * a e)
    (h0 : 2 * π * a 0 ∈ Set.Ioo 0 π) : edgeAngle a = sphericalExteriorAngle p 0 := by
  have hn : ∀ i, ‖(p i : E4)‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (p i).2
  have hG := inner_eq_edgeGram_of_angle h
  have hlt : inner ℝ (p (edgeEnds 0).1 : E4) (p (edgeEnds 0).2) ^ 2 < (1 : ℝ) := by
    have hs := sin_pos_of_mem_Ioo h0
    rw [hG]
    change cos (2 * π * a 0) ^ 2 < 1
    nlinarith [sin_sq_add_cos_sq (2 * π * a 0)]
  rw [sphericalExteriorAngle, pi_sub_dihedralAngle (hn _) (hn _) (hn _) (hn _) hlt, edgeAngle]
  simp only [hG]
  refine congrArg arccos (congrArg₂ (· / ·) ?_ (congrArg sqrt ?_)) <;>
    simp [edgeEnds, edgeGram, oppFace, oppCofactor, faceGram] <;> ring

/-- For four points of the sphere the formula gives the default `π / 2` where the ends of the edge
`0` are equal or antipodal. -/
theorem edgeAngle_eq_pi_div_two
    (h : ∀ e, angle (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) = 2 * π * a e)
    (h0 : 2 * π * a 0 ∉ Set.Ioo 0 π) : edgeAngle a = π / 2 := by
  have hn : ∀ i, ‖(p i : E4)‖ = 1 := fun i => mem_sphere_zero_iff_norm.1 (p i).2
  have hG := inner_eq_edgeGram_of_angle h
  have h01 : cos (2 * π * a 2) = _ := (hG 0 1).symm
  have h02 : cos (2 * π * a 1) = _ := (hG 0 2).symm
  have h12 : inner ℝ (p 1 : E4) (p 2) = cos (2 * π * a 0) := hG 1 2
  have hF : faceGram (cos (2 * π * a 0)) (cos (2 * π * a 1)) (cos (2 * π * a 2)) = 0 := by
    rcases (h 0 ▸ angle_nonneg _ _ : 0 ≤ 2 * π * a 0).eq_or_lt with h' | h'
    · rw [← h', cos_zero, inner_eq_one_iff_of_norm_eq_one (hn 1) (hn 2)] at h12
      rw [h01, h02, ← h', h12, cos_zero, faceGram]
      ring
    · have hπ : 2 * π * a 0 = π :=
        (h 0 ▸ angle_le_pi _ _ : 2 * π * a 0 ≤ π).eq_of_not_lt fun hlt => h0 ⟨h', hlt⟩
      rw [hπ, cos_pi, inner_eq_neg_one_iff_of_norm_eq_one (hn 1) (hn 2)] at h12
      rw [h01, h02, hπ, h12, inner_neg_right, cos_pi, faceGram]
      ring
  rw [edgeAngle, hF, mul_zero, sqrt_zero, div_zero, arccos_zero]

/-- In the remaining cases the two may differ: four points `y, x, x, y` with `x` and `y`
orthogonal. -/
theorem exists_edgeAngle_ne_sphericalExteriorAngle :
    ∃ (p : Fin 4 → Metric.sphere (0 : E4) 1) (a : Fin 6 → ℝ),
      (∀ e, angle (p (edgeEnds e).1 : E4) (p (edgeEnds e).2) = 2 * π * a e) ∧
        edgeAngle a = π / 2 ∧ sphericalExteriorAngle p 0 = π := by
  let x : Metric.sphere (0 : E4) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let y : Metric.sphere (0 : E4) 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  have hi : inner ℝ (x : E4) y = 0 := by simp [x, y, EuclideanSpace.inner_single_left]
  have hxy := (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hi
  have hyx : angle (y : E4) x = π / 2 := angle_comm (x : E4) y ▸ hxy
  have hx : (x : E4) ≠ 0 := by simp [x]
  have hy : (y : E4) ≠ 0 := by simp [y]
  have ha : ∀ e, angle ((![y, x, x, y] : Fin 4 → _) (edgeEnds e).1 : E4)
      ((![y, x, x, y] : Fin 4 → _) (edgeEnds e).2) =
        2 * π * (![0, 1 / 4, 1 / 4, 0, 1 / 4, 1 / 4] : Fin 6 → ℝ) e := fun e => by
    fin_cases e <;> simp [edgeEnds, hxy, hyx, angle_self, hx, hy] <;> ring
  refine ⟨![y, x, x, y], _, ha, edgeAngle_eq_pi_div_two ha (by simp), ?_⟩
  set W := Submodule.span ℝ {(x : E4), (x : E4)}
  have hq : Wᗮ.starProjection (y : E4) = y := by
    refine Submodule.starProjection_eq_self_iff.2 ((Submodule.mem_orthogonal _ _).2 fun u hu => ?_)
    obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [← add_smul, real_inner_smul_left, hi, mul_zero]
  change π - angle (Wᗮ.starProjection (y : E4)) (Wᗮ.starProjection (y : E4)) = π
  rw [hq, angle_self hy, sub_zero]

end SharedLemmas
