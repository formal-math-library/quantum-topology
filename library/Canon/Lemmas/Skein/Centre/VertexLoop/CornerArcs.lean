/-
Straightening arcs around the corners of the ideal triangle.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Surface.IdealRealization.CornerCoord
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Straightening arcs around the corners of the ideal triangle

In the corner coordinate at the vertex `i` the part `3 / 4 ≤ x i` of the closed triangle is the
closed triangle with vertices `0`, `1 / 4` and `cornerUnit / 4` of the complex plane, a compact
convex set.  An arc of the ideal triangle which joins the two sides of the corner inside this
cell is a crosscut of the cell, and so is the arc of the circle of radius `ρ ≤ 1 / 8` around the
vertex with the same ends.  A homeomorphism of the plane which moves no point off the interior
of the cell carries the one onto the other; read in barycentric coordinates it is a
homeomorphism of the ideal triangle which fixes the sides pointwise.  The cells of the three
corners are disjoint, so arcs in several corners are straightened at once.

## Main statements

* `Surface.exists_homeomorph_cornerCoord`: a homeomorphism of the plane that moves only points
  of the open corner cell acts on the ideal triangle through the corner coordinate.
* `Surface.exists_homeomorph_idealTriangle_cornerArc`: straightening one arc in one corner.
* `Surface.exists_homeomorph_idealTriangle_cornerArcs`: straightening arcs in several corners.
-/

open Set Complex

noncomputable section

namespace Surface

/-! ### The corner cell -/

/-- The function on the plane of corner coordinates that is negative exactly on the open
triangle with vertices `0`, `1 / 4` and `cornerUnit / 4`: the largest of `-a`, `-b` and
`a + b - 1 / 4`, where `a = u.re - u.im / √3` and `b = 2 * u.im / √3` are the two barycentric
coordinates of the point with corner coordinate `u` at the far vertices. -/
def cornerCellFun (u : ℂ) : ℝ :=
  max (max (u.im / √3 - u.re) (-(2 * u.im / √3))) (u.re + u.im / √3 - 1 / 4)

/-- The function `Surface.cornerCellFun` is negative exactly when the two barycentric
coordinates at the far vertices are positive and their sum is less than `1 / 4`. -/
theorem cornerCellFun_lt_zero_iff (u : ℂ) :
    cornerCellFun u < 0 ↔
      0 < u.re - u.im / √3 ∧ 0 < 2 * u.im / √3 ∧ u.re + u.im / √3 < 1 / 4 := by
  unfold cornerCellFun
  rw [max_lt_iff, max_lt_iff, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro h <;> linarith

/-- The value of `Surface.cornerCellFun` at the corner coordinate of a point `x` of the plane of
the triangle, in the barycentric coordinates of `x`. -/
theorem cornerCellFun_cornerCoord (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x i + x (i + 1) + x (i + 2) = 1) :
    cornerCellFun (cornerCoord i x) = max (max (-x (i + 1)) (-x (i + 2))) (3 / 4 - x i) := by
  have h3 := sqrt_three_pos
  have e1 : x (i + 2) * (√3 / 2) / √3 = x (i + 2) / 2 := by field_simp
  have e2 : 2 * (x (i + 2) * (√3 / 2)) / √3 = x (i + 2) := by field_simp
  have e3 : x (i + 2) / 2 - (x (i + 1) + x (i + 2) / 2) = -x (i + 1) := by ring
  have e4 : x (i + 1) + x (i + 2) / 2 + x (i + 2) / 2 - 1 / 4 = 3 / 4 - x i := by linarith
  unfold cornerCellFun
  rw [cornerCoord_re, cornerCoord_im, e1, e2, e3, e4]

/-- At the corner coordinate of a point `x` of the plane of the triangle,
`Surface.cornerCellFun` is negative exactly when `x` lies in the open corner cell: its
coordinates at the far vertices are positive and `3 / 4 < x i`. -/
theorem cornerCellFun_cornerCoord_lt_zero_iff (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x i + x (i + 1) + x (i + 2) = 1) :
    cornerCellFun (cornerCoord i x) < 0 ↔ 0 < x (i + 1) ∧ 0 < x (i + 2) ∧ 3 / 4 < x i := by
  rw [cornerCellFun_cornerCoord i hx, max_lt_iff, max_lt_iff, and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro h <;> linarith

/-- The function `Surface.cornerCellFun` is continuous. -/
theorem continuous_cornerCellFun : Continuous cornerCellFun := by
  unfold cornerCellFun
  fun_prop

/-- The function `Surface.cornerCellFun` is convex: it is the largest of three affine
functions. -/
theorem convexOn_cornerCellFun : ConvexOn ℝ univ cornerCellFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hx1 : x.im / √3 - x.re ≤ cornerCellFun x := le_max_of_le_left (le_max_left _ _)
  have hx2 : -(2 * x.im / √3) ≤ cornerCellFun x := le_max_of_le_left (le_max_right _ _)
  have hx3 : x.re + x.im / √3 - 1 / 4 ≤ cornerCellFun x := le_max_right _ _
  have hy1 : y.im / √3 - y.re ≤ cornerCellFun y := le_max_of_le_left (le_max_left _ _)
  have hy2 : -(2 * y.im / √3) ≤ cornerCellFun y := le_max_of_le_left (le_max_right _ _)
  have hy3 : y.re + y.im / √3 - 1 / 4 ≤ cornerCellFun y := le_max_right _ _
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  rw [smul_eq_mul, smul_eq_mul]
  refine max_le (max_le ?_ ?_) ?_
  · calc (a • x + b • y).im / √3 - (a • x + b • y).re
        = a * (x.im / √3 - x.re) + b * (y.im / √3 - y.re) := by rw [hre, him]; ring
      _ ≤ a * cornerCellFun x + b * cornerCellFun y :=
        add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
  · calc -(2 * (a • x + b • y).im / √3)
        = a * -(2 * x.im / √3) + b * -(2 * y.im / √3) := by rw [him]; ring
      _ ≤ a * cornerCellFun x + b * cornerCellFun y :=
        add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
  · calc (a • x + b • y).re + (a • x + b • y).im / √3 - 1 / 4
        = a * (x.re + x.im / √3 - 1 / 4) + b * (y.re + y.im / √3 - 1 / 4) := by
          rw [hre, him]
          linear_combination (1 / 4 : ℝ) * hab
      _ ≤ a * cornerCellFun x + b * cornerCellFun y :=
        add_le_add (mul_le_mul_of_nonneg_left hx3 ha) (mul_le_mul_of_nonneg_left hy3 hb)

/-- The closed corner cell `{cornerCellFun ≤ 0}` is compact. -/
theorem isCompact_cornerCell : IsCompact {u : ℂ | cornerCellFun u ≤ 0} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_cornerCellFun continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun u hu => ?_
  have h3 := sqrt_three_pos
  have h3' := sqrt_three_mul_self
  have h32 : √3 ≤ 2 := by nlinarith
  have hu' : cornerCellFun u ≤ 0 := hu
  unfold cornerCellFun at hu'
  rw [max_le_iff, max_le_iff] at hu'
  obtain ⟨⟨h1, h2⟩, h4⟩ := hu'
  have him : 0 ≤ u.im := by
    by_contra hneg
    push Not at hneg
    have : 2 * u.im / √3 < 0 := div_neg_of_neg_of_pos (by linarith) h3
    linarith
  have hd : 0 ≤ u.im / √3 := div_nonneg him h3.le
  have him1 : u.im / √3 ≤ 1 / 4 := by linarith
  have him2 : u.im ≤ 1 := by
    rw [div_le_iff₀ h3] at him1
    nlinarith
  rw [mem_closedBall_zero_iff]
  calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
    _ ≤ 2 := by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ u.re), abs_of_nonneg him]; linarith

/-- A homeomorphism of the plane that moves only points of the open corner cell maps the open
corner cell into itself. -/
theorem cornerCellFun_apply_lt_zero {Φ : ℂ ≃ₜ ℂ} (hΦ : ∀ z, ¬ cornerCellFun z < 0 → Φ z = z)
    {z : ℂ} (hz : cornerCellFun z < 0) : cornerCellFun (Φ z) < 0 := by
  by_contra hcon
  rw [Φ.injective (hΦ _ hcon)] at hcon
  exact hcon hz

/-! ### Points with a given corner coordinate -/

/-- The barycentric coordinates of `Surface.cornerPoint i u` add up to one. -/
theorem cornerPoint_sum (i : Fin 3) (u : ℂ) :
    cornerPoint i u i + cornerPoint i u (i + 1) + cornerPoint i u (i + 2) = 1 := by
  rw [cornerPoint_self, cornerPoint_add_one, cornerPoint_add_two]
  ring

/-- A point of the plane of the triangle is the point with its own corner coordinate. -/
theorem cornerPoint_cornerCoord (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x i + x (i + 1) + x (i + 2) = 1) : cornerPoint i (cornerCoord i x) = x :=
  eq_of_cornerCoord_eq i (cornerPoint_sum i _) hx (cornerCoord_cornerPoint i _)

/-- The point with a given corner coordinate depends continuously on the coordinate. -/
theorem continuous_cornerPoint (i : Fin 3) : Continuous (cornerPoint i) := by
  refine continuous_pi fun j => ?_
  unfold cornerPoint
  split_ifs <;> fun_prop

/-- The point whose corner coordinate lies in the open corner cell is a point of the ideal
triangle. -/
theorem cornerPoint_mem_idealTriangle_of_cornerCellFun_lt (i : Fin 3) {u : ℂ}
    (h : cornerCellFun u < 0) : cornerPoint i u ∈ idealTriangle := by
  obtain ⟨h1, h2, h3⟩ := (cornerCellFun_lt_zero_iff u).1 h
  have key : ∀ j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := eq_or_eq_add_one_or_eq_add_two i
  have e2 : 2 * u.im / √3 = 2 * (u.im / √3) := by ring
  rw [e2] at h2
  refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_⟩
  · rcases key j with rfl | rfl | rfl
    · rw [cornerPoint_self]; linarith
    · rw [cornerPoint_add_one]; linarith
    · rw [cornerPoint_add_two, e2]; linarith
  · have : ∑ j, cornerPoint i u j
        = cornerPoint i u i + cornerPoint i u (i + 1) + cornerPoint i u (i + 2) := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    rw [this, cornerPoint_sum]
  · rcases key j with rfl | rfl | rfl
    · rw [cornerPoint_self]; intro h; linarith
    · rw [cornerPoint_add_one]; intro h; linarith
    · rw [cornerPoint_add_two, e2]; intro h; linarith

/-- **A homeomorphism of the plane supported in the open corner cell acts on the ideal
triangle.**  If `Φ` moves only points of the open corner cell at the vertex `i`, there is a
homeomorphism `ψ` of the ideal triangle with `cornerCoord i (ψ x) = Φ (cornerCoord i x)`. -/
theorem exists_homeomorph_cornerCoord (i : Fin 3) (Φ : ℂ ≃ₜ ℂ)
    (hΦ : ∀ z, ¬ cornerCellFun z < 0 → Φ z = z) :
    ∃ ψ : idealTriangle ≃ₜ idealTriangle, ∀ x : idealTriangle,
      cornerCoord i ((ψ x : idealTriangle) : Fin 3 → ℝ) = Φ (cornerCoord i (x : Fin 3 → ℝ)) := by
  have hΦs : ∀ z, ¬ cornerCellFun z < 0 → Φ.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hΦ z hz]
  have hmem : ∀ Ψ : ℂ ≃ₜ ℂ, (∀ z, ¬ cornerCellFun z < 0 → Ψ z = z) → ∀ x : idealTriangle,
      cornerPoint i (Ψ (cornerCoord i (x : Fin 3 → ℝ))) ∈ idealTriangle := by
    intro Ψ hΨ x
    by_cases hx : cornerCellFun (cornerCoord i (x : Fin 3 → ℝ)) < 0
    · exact cornerPoint_mem_idealTriangle_of_cornerCellFun_lt i (cornerCellFun_apply_lt_zero hΨ hx)
    · rw [hΨ _ hx, cornerPoint_cornerCoord i (idealTriangle_sum x.2 i)]
      exact x.2
  have hcont : ∀ Ψ : ℂ ≃ₜ ℂ, Continuous fun x : idealTriangle =>
      cornerPoint i (Ψ (cornerCoord i (x : Fin 3 → ℝ))) := fun Ψ =>
    (continuous_cornerPoint i).comp
      (Ψ.continuous.comp ((continuous_cornerCoord i).comp continuous_subtype_val))
  refine ⟨{ toFun := fun x => ⟨_, hmem Φ hΦ x⟩
            invFun := fun x => ⟨_, hmem Φ.symm hΦs x⟩
            left_inv := fun x => Subtype.ext ?_
            right_inv := fun x => Subtype.ext ?_
            continuous_toFun := (hcont Φ).subtype_mk _
            continuous_invFun := (hcont Φ.symm).subtype_mk _ },
    fun x => cornerCoord_cornerPoint i _⟩
  · change cornerPoint i (Φ.symm (cornerCoord i (cornerPoint i (Φ (cornerCoord i x.1))))) = x.1
    rw [cornerCoord_cornerPoint, Φ.symm_apply_apply,
      cornerPoint_cornerCoord i (idealTriangle_sum x.2 i)]
  · change cornerPoint i (Φ (cornerCoord i (cornerPoint i (Φ.symm (cornerCoord i x.1))))) = x.1
    rw [cornerCoord_cornerPoint, Φ.apply_symm_apply,
      cornerPoint_cornerCoord i (idealTriangle_sum x.2 i)]

/-! ### The ends of the arcs -/

/-- The corner coordinate at the vertex `i` of the point of the side `i` at the parameter `ρ` is
the real number `ρ`. -/
theorem cornerCoord_sideAt (i : Fin 3) (ρ : ℝ) : cornerCoord i (sideAt i ρ) = ρ := by
  simp [cornerCoord]

/-- The corner coordinate at the vertex `i` of the point of the side `i + 2` at the parameter
`1 - ρ` is `ρ` times `Surface.cornerUnit`. -/
theorem cornerCoord_sideAt_add_two (i : Fin 3) (ρ : ℝ) :
    cornerCoord i (sideAt (i + 2) (1 - ρ)) = ρ * cornerUnit := by
  have h1 : sideAt (i + 2) (1 - ρ) (i + 1) = 0 := by
    rw [← add_two_add_two i]
    exact sideAt_add_two _ _
  have h2 : sideAt (i + 2) (1 - ρ) (i + 2) = ρ := by
    rw [sideAt_self]
    ring
  rw [cornerCoord, h1, h2]
  simp

/-- A point of the ideal triangle with a coordinate larger than `3 / 4` has its other
coordinates less than `1 / 4`. -/
theorem lt_quarter_of_three_quarters_lt {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {j k : Fin 3}
    (hkj : k ≠ j) (h : 3 / 4 < x j) : x k < 1 / 4 := by
  have hs := idealTriangle_sum hx j
  have h1 := idealTriangle_nonneg hx (j + 1)
  have h2 := idealTriangle_nonneg hx (j + 2)
  rcases eq_or_eq_add_one_or_eq_add_two j k with rfl | rfl | rfl
  · exact absurd rfl hkj
  · linarith
  · linarith

/-- A point of the ideal triangle whose corner coordinate at `i` has modulus at most `1 / 8` has
its barycentric coordinate at `i` larger than `3 / 4`. -/
theorem three_quarters_lt_of_norm_cornerCoord_le {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (i : Fin 3) (h : ‖cornerCoord i x‖ ≤ 1 / 8) : 3 / 4 < x i := by
  have hs := idealTriangle_sum hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  have h3 : ‖cornerCoord i x‖ ^ 2 ≤ (1 / 8) ^ 2 := by gcongr
  rw [sq_norm_cornerCoord] at h3
  by_contra hcon
  push Not at hcon
  nlinarith [sq_nonneg (x (i + 1) - x (i + 2))]

/-! ### One corner -/

/-- **Straightening an arc in one corner.**  Let `y` be an arc of the ideal triangle from the
point of the side `i` at the parameter `ρ` to the point of the side `i + 2` at the parameter
`1 - ρ`, which runs in the open triangle in between and stays in the corner `3 / 4 < x i`.
Then some homeomorphism of the ideal triangle moves only points of the open triangle with
`3 / 4 < x i`, keeps them there, and carries the arc onto the circular arc of radius `ρ` around
the vertex `i`. -/
theorem exists_homeomorph_idealTriangle_cornerArc {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8)
    (i : Fin 3) (y : ℝ → Fin 3 → ℝ) (hcont : ContinuousOn y (Icc 0 1))
    (hinj : InjOn y (Icc 0 1)) (hmem : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ idealTriangle)
    (h0 : y 0 = sideAt i ρ) (h1 : y 1 = sideAt (i + 2) (1 - ρ))
    (hpos : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j, 0 < y s j) (hcell : ∀ s ∈ Icc (0 : ℝ) 1, 3 / 4 < y s i) :
    ∃ ψ : idealTriangle ≃ₜ idealTriangle,
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) i ≤ 3 / 4 → ψ x = x) ∧
      (∀ x : idealTriangle, (∃ j, (x : Fin 3 → ℝ) j = 0) → ψ x = x) ∧
      (∀ x : idealTriangle, 3 / 4 < (x : Fin 3 → ℝ) i →
        3 / 4 < ((ψ x : idealTriangle) : Fin 3 → ℝ) i) ∧
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) ∈ y '' Icc 0 1 ↔
        ‖cornerCoord i ((ψ x : idealTriangle) : Fin 3 → ℝ)‖ = ρ := by
  have h3 := sqrt_three_pos
  have h3' := sqrt_three_mul_self
  have hsum : ∀ s ∈ Icc (0 : ℝ) 1, y s i + y s (i + 1) + y s (i + 2) = 1 := fun s hs =>
    idealTriangle_sum (hmem s hs) i
  -- the cell, its interior and its boundary
  have hz₀ : cornerCellFun (cornerCoord i (y (1 / 2))) < 0 := by
    have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    exact (cornerCellFun_cornerCoord_lt_zero_iff i (hsum _ (Ioo_subset_Icc_self hs))).2
      ⟨hpos _ hs _, hpos _ hs _, hcell _ (Ioo_subset_Icc_self hs)⟩
  have hint : interior {u : ℂ | cornerCellFun u ≤ 0} = {u | cornerCellFun u < 0} :=
    Jordan.interior_sublevel_of_convexOn convexOn_cornerCellFun continuous_cornerCellFun hz₀
  have hfr : frontier {u : ℂ | cornerCellFun u ≤ 0} = {u | cornerCellFun u = 0} :=
    Jordan.frontier_sublevel_of_convexOn convexOn_cornerCellFun continuous_cornerCellFun hz₀
  have hconv : Convex ℝ {u : ℂ | cornerCellFun u ≤ 0} := by
    simpa using convexOn_cornerCellFun.convex_le 0
  -- the two ends
  have hy0 : cornerCoord i (y 0) = (ρ : ℂ) := by rw [h0, cornerCoord_sideAt]
  have hy1 : cornerCoord i (y 1) = ρ * cornerUnit := by rw [h1, cornerCoord_sideAt_add_two]
  have hpf : (ρ : ℂ) ∈ frontier {u : ℂ | cornerCellFun u ≤ 0} := by
    rw [hfr, ← hy0]
    change cornerCellFun (cornerCoord i (y 0)) = 0
    rw [cornerCellFun_cornerCoord i (hsum 0 (left_mem_Icc.2 zero_le_one)), h0, sideAt_add_one,
      sideAt_add_two, sideAt_self, neg_zero, max_eq_right (by linarith : -ρ ≤ (0 : ℝ)),
      max_eq_left (by linarith : 3 / 4 - (1 - ρ) ≤ (0 : ℝ))]
  have hqf : (ρ : ℂ) * cornerUnit ∈ frontier {u : ℂ | cornerCellFun u ≤ 0} := by
    have e1 : sideAt (i + 2) (1 - ρ) (i + 1) = 0 := by
      rw [← add_two_add_two i]
      exact sideAt_add_two _ _
    have e2 : sideAt (i + 2) (1 - ρ) (i + 2) = ρ := by
      rw [sideAt_self]
      ring
    have e3 : sideAt (i + 2) (1 - ρ) i = 1 - ρ := by
      have := sideAt_add_one (i + 2) (1 - ρ)
      rwa [add_two_add_one] at this
    rw [hfr, ← hy1]
    change cornerCellFun (cornerCoord i (y 1)) = 0
    rw [cornerCellFun_cornerCoord i (hsum 1 (right_mem_Icc.2 zero_le_one)), h1, e1, e2, e3,
      neg_zero, max_eq_left (by linarith : -ρ ≤ (0 : ℝ)),
      max_eq_left (by linarith : 3 / 4 - (1 - ρ) ≤ (0 : ℝ))]
  -- the arc in corner coordinates
  have hL : Jordan.IsArc ((fun s => cornerCoord i (y s)) '' Icc 0 1) (ρ : ℂ)
      (ρ * cornerUnit) := by
    refine ⟨fun s => cornerCoord i (y s), (continuous_cornerCoord i).comp_continuousOn hcont,
      fun s hs t ht hst => ?_, rfl, hy0, hy1⟩
    exact hinj hs ht (eq_of_cornerCoord_eq i (hsum s hs) (hsum t ht) hst)
  have hLA : (fun s => cornerCoord i (y s)) '' Icc 0 1 ⊆
      interior {u : ℂ | cornerCellFun u ≤ 0} ∪ {(ρ : ℂ), ρ * cornerUnit} := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact Or.inr (Or.inl hy0)
    rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · exact Or.inr (Or.inr hy1)
    · left
      rw [hint]
      exact (cornerCellFun_cornerCoord_lt_zero_iff i (hsum s hs)).2
        ⟨hpos s ⟨hs0, hs1⟩ _, hpos s ⟨hs0, hs1⟩ _, hcell s hs⟩
  -- the arc of the circle
  have hre : ∀ θ : ℝ, ((ρ : ℂ) * exp ((θ * (Real.pi / 3) : ℝ) * I)).re
      = ρ * Real.cos (θ * (Real.pi / 3)) := fun θ => by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ : ℝ, ((ρ : ℂ) * exp ((θ * (Real.pi / 3) : ℝ) * I)).im
      = ρ * Real.sin (θ * (Real.pi / 3)) := fun θ => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hL' : Jordan.IsArc ((fun θ : ℝ => (ρ : ℂ) * exp ((θ * (Real.pi / 3) : ℝ) * I)) '' Icc 0 1)
      (ρ : ℂ) (ρ * cornerUnit) := by
    refine ⟨_, by fun_prop, fun s hs t ht hst => ?_, rfl, by simp, ?_⟩
    · have hc := congrArg Complex.re hst
      simp only [hre] at hc
      have hcos := mul_left_cancel₀ hρ.ne' hc
      have hpi := Real.pi_pos
      have hmem : ∀ r ∈ Icc (0 : ℝ) 1, r * (Real.pi / 3) ∈ Icc 0 Real.pi := fun r hr =>
        ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      have := Real.injOn_cos (hmem s hs) (hmem t ht) hcos
      exact mul_right_cancel₀ (by positivity) this
    · simp only [one_mul]
      rw [cornerUnit_eq_exp]
  have hL'A : (fun θ : ℝ => (ρ : ℂ) * exp ((θ * (Real.pi / 3) : ℝ) * I)) '' Icc 0 1 ⊆
      interior {u : ℂ | cornerCellFun u ≤ 0} ∪ {(ρ : ℂ), ρ * cornerUnit} := by
    rintro _ ⟨θ, hθ, rfl⟩
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · exact Or.inr (Or.inl (by simp))
    rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · refine Or.inr (Or.inr ?_)
      simp only [one_mul]
      rw [cornerUnit_eq_exp]
      rfl
    · left
      rw [hint]
      have hpi := Real.pi_pos
      have hφ0 : 0 < θ * (Real.pi / 3) := by positivity
      have hφ1 : θ * (Real.pi / 3) < Real.pi / 3 := by nlinarith
      have hsin : 0 < Real.sin (θ * (Real.pi / 3)) :=
        Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
      have hsin1 := Real.sin_le_one (θ * (Real.pi / 3))
      have hcos1 := Real.cos_le_one (θ * (Real.pi / 3))
      have hsub : 0 < Real.sin (Real.pi / 3 - θ * (Real.pi / 3)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at hsub
      have h31 : 1 < √3 := by nlinarith
      change cornerCellFun _ < 0
      rw [cornerCellFun_lt_zero_iff, hre, him]
      refine ⟨?_, ?_, ?_⟩
      · have e : ρ * Real.cos (θ * (Real.pi / 3)) - ρ * Real.sin (θ * (Real.pi / 3)) / √3
            = 2 * ρ / √3 * (√3 / 2 * Real.cos (θ * (Real.pi / 3))
              - 1 / 2 * Real.sin (θ * (Real.pi / 3))) := by
          field_simp
        rw [e]
        exact mul_pos (by positivity) hsub
      · positivity
      · have e : ρ * Real.sin (θ * (Real.pi / 3)) / √3 < ρ := by
          rw [div_lt_iff₀ h3]
          nlinarith [mul_pos hρ hsin]
        nlinarith
  -- the homeomorphism of the plane, and of the triangle
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex hconv isCompact_cornerCell
    hL hL' hpf hqf hLA hL'A
  have hΦ' : ∀ z, ¬ cornerCellFun z < 0 → Φ z = z := fun z hz => hΦ z (by rw [hint]; exact hz)
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_cornerCoord i Φ hΦ'
  have hfix : ∀ x : idealTriangle, ¬ cornerCellFun (cornerCoord i (x : Fin 3 → ℝ)) < 0 →
      ψ x = x := fun x hx =>
    Subtype.ext (eq_of_cornerCoord_eq i (idealTriangle_sum (ψ x).2 i) (idealTriangle_sum x.2 i)
      (by rw [hψ, hΦ' _ hx]))
  have hiff := fun x : idealTriangle =>
    cornerCellFun_cornerCoord_lt_zero_iff i (idealTriangle_sum x.2 i)
  refine ⟨ψ, fun x hx => hfix x fun h => ?_, fun x hx => hfix x fun h => ?_, fun x hx => ?_,
    fun x => ⟨?_, fun hn => ?_⟩⟩
  · exact absurd ((hiff x).1 h).2.2 (not_lt.2 hx)
  · obtain ⟨j, hj⟩ := hx
    obtain ⟨ha, hb, hc⟩ := (hiff x).1 h
    rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
    · linarith
    · exact ha.ne' hj
    · exact hb.ne' hj
  · by_cases h : cornerCellFun (cornerCoord i (x : Fin 3 → ℝ)) < 0
    · have h2 := cornerCellFun_apply_lt_zero hΦ' h
      rw [← hψ] at h2
      exact ((hiff (ψ x)).1 h2).2.2
    · rwa [hfix x h]
  · rintro ⟨s, hs, hxs⟩
    have hin : Φ (cornerCoord i (y s)) ∈ Φ '' ((fun s => cornerCoord i (y s)) '' Icc 0 1) :=
      mem_image_of_mem _ (mem_image_of_mem _ hs)
    rw [hΦL] at hin
    obtain ⟨θ, -, hθ⟩ := hin
    rw [hψ, ← hxs, ← hθ, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, abs_of_pos hρ]
  · set u := cornerCoord i ((ψ x : idealTriangle) : Fin 3 → ℝ) with hu
    have hpi := Real.pi_pos
    have hin : u ∈ (fun θ : ℝ => (ρ : ℂ) * exp ((θ * (Real.pi / 3) : ℝ) * I)) '' Icc 0 1 := by
      refine ⟨arg u / (Real.pi / 3), ⟨div_nonneg (arg_cornerCoord_nonneg (ψ x).2 i) (by positivity),
        (div_le_one (by positivity)).2 (arg_cornerCoord_le (ψ x).2 i)⟩, ?_⟩
      have e : arg u / (Real.pi / 3) * (Real.pi / 3) = arg u := by field_simp
      change (ρ : ℂ) * exp ((arg u / (Real.pi / 3) * (Real.pi / 3) : ℝ) * I) = u
      rw [e, ← hn]
      exact Complex.norm_mul_exp_arg_mul_I u
    rw [← hΦL] at hin
    obtain ⟨_, ⟨s, hs, rfl⟩, hs2⟩ := hin
    rw [hu, hψ] at hs2
    exact ⟨s, hs, eq_of_cornerCoord_eq i (hsum s hs) (idealTriangle_sum x.2 i)
      (Φ.injective hs2)⟩

/-! ### Several corners -/

/-- **(C3b)**  For every corner `i` in `A` let `y i` be an arc of the triangle from the point
of the side `i` at the parameter `ρ` to the point of the side `i + 2` at the parameter `1 - ρ`,
which runs in the open triangle in between and stays in the corner `3 / 4 < x i`.  Then some
homeomorphism of the ideal triangle fixes the points of the sides and carries, for every `i` in
`A`, the arc `y i` onto the circular arc of radius `ρ` around the vertex `i`. -/
theorem exists_homeomorph_idealTriangle_cornerArcs {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8)
    (A : Set (Fin 3)) (y : Fin 3 → ℝ → Fin 3 → ℝ)
    (hcont : ∀ i ∈ A, ContinuousOn (y i) (Icc 0 1)) (hinj : ∀ i ∈ A, InjOn (y i) (Icc 0 1))
    (hmem : ∀ i ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, y i s ∈ idealTriangle)
    (h0 : ∀ i ∈ A, y i 0 = sideAt i ρ) (h1 : ∀ i ∈ A, y i 1 = sideAt (i + 2) (1 - ρ))
    (hpos : ∀ i ∈ A, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j, 0 < y i s j)
    (hcell : ∀ i ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, 3 / 4 < y i s i) :
    ∃ ψ : idealTriangle ≃ₜ idealTriangle,
      (∀ x : idealTriangle, (∃ j, (x : Fin 3 → ℝ) j = 0) → ψ x = x) ∧
      ∀ i ∈ A, ∀ x : idealTriangle, (x : Fin 3 → ℝ) ∈ y i '' Icc 0 1 ↔
        ‖cornerCoord i ((ψ x : idealTriangle) : Fin 3 → ℝ)‖ = ρ := by
  -- one homeomorphism for every corner, the identity off `A`
  have key : ∀ i : Fin 3, ∃ ψ : idealTriangle ≃ₜ idealTriangle,
      (∀ x : idealTriangle, (x : Fin 3 → ℝ) i ≤ 3 / 4 → ψ x = x) ∧
      (∀ x : idealTriangle, (∃ j, (x : Fin 3 → ℝ) j = 0) → ψ x = x) ∧
      (∀ x : idealTriangle, 3 / 4 < (x : Fin 3 → ℝ) i →
        3 / 4 < ((ψ x : idealTriangle) : Fin 3 → ℝ) i) ∧
      (i ∈ A → ∀ x : idealTriangle, (x : Fin 3 → ℝ) ∈ y i '' Icc 0 1 ↔
        ‖cornerCoord i ((ψ x : idealTriangle) : Fin 3 → ℝ)‖ = ρ) := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨ψ, ha, hb, hc, hd⟩ := exists_homeomorph_idealTriangle_cornerArc hρ hρ' i (y i)
        (hcont i hi) (hinj i hi) (hmem i hi) (h0 i hi) (h1 i hi) (hpos i hi) (hcell i hi)
      exact ⟨ψ, ha, hb, hc, fun _ => hd⟩
    · exact ⟨Homeomorph.refl _, fun x _ => rfl, fun x _ => rfl, fun x h => h,
        fun h => absurd h hi⟩
  choose ψ ha hb hc hd using key
  -- every one of them preserves the three corners
  have he : ∀ (j k : Fin 3) (x : idealTriangle),
      3 / 4 < ((ψ j x : idealTriangle) : Fin 3 → ℝ) k ↔ 3 / 4 < (x : Fin 3 → ℝ) k := by
    intro j k x
    by_cases hx : (x : Fin 3 → ℝ) j ≤ 3 / 4
    · rw [ha j x hx]
    · push Not at hx
      have hx' := hc j x hx
      by_cases hkj : k = j
      · subst hkj
        exact ⟨fun _ => hx, fun _ => hx'⟩
      · have e1 := lt_quarter_of_three_quarters_lt x.2 hkj hx
        have e2 := lt_quarter_of_three_quarters_lt (ψ j x).2 hkj hx'
        constructor <;> intro h <;> linarith
  -- in the corner `i` the composite is the homeomorphism of that corner
  have hΨ : ∀ (i : Fin 3) (x : idealTriangle), 3 / 4 < (x : Fin 3 → ℝ) i →
      ψ 2 (ψ 1 (ψ 0 x)) = ψ i x := by
    intro i x hx
    have hfix : ∀ (j : Fin 3) (z : idealTriangle), j ≠ i → 3 / 4 < (z : Fin 3 → ℝ) i →
        ψ j z = z := fun j z hji hz =>
      ha j z ((lt_quarter_of_three_quarters_lt z.2 hji hz).le.trans (by norm_num))
    fin_cases i
    · rw [hfix 1 _ (by decide) (hc 0 x hx), hfix 2 _ (by decide) (hc 0 x hx)]
      rfl
    · rw [hfix 0 x (by decide) hx, hfix 2 _ (by decide) (hc 1 x hx)]
      rfl
    · rw [hfix 0 x (by decide) hx, hfix 1 x (by decide) hx]
      rfl
  refine ⟨(ψ 0).trans ((ψ 1).trans (ψ 2)), fun x hx => ?_, fun i hi x => ⟨?_, fun hn => ?_⟩⟩
  · change ψ 2 (ψ 1 (ψ 0 x)) = x
    rw [hb 0 x hx, hb 1 x hx, hb 2 x hx]
  · rintro ⟨s, hs, hxs⟩
    have hx34 : 3 / 4 < (x : Fin 3 → ℝ) i := by
      rw [← hxs]
      exact hcell i hi s hs
    change ‖cornerCoord i ((ψ 2 (ψ 1 (ψ 0 x)) : idealTriangle) : Fin 3 → ℝ)‖ = ρ
    rw [hΨ i x hx34]
    exact (hd i hi x).1 ⟨s, hs, hxs⟩
  · change ‖cornerCoord i ((ψ 2 (ψ 1 (ψ 0 x)) : idealTriangle) : Fin 3 → ℝ)‖ = ρ at hn
    have h34 := three_quarters_lt_of_norm_cornerCoord_le (ψ 2 (ψ 1 (ψ 0 x))).2 i (hn.le.trans hρ')
    rw [he, he, he] at h34
    rw [hΨ i x h34] at hn
    exact (hd i hi x).2 hn

end Surface
