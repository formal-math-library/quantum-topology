/-
Intersection numbers on the torus and on the standard surface of genus two, for the filtrations of
their skein algebras.
-/
import Canon.Lemmas.Skein.TorusMulticurve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.GenusTwoCurves
import Canon.Lemmas.Torus.CircleCurve

/-!
# Intersection numbers for the degree filtration

The link of the torus labelled by a pair of integers `(p, q)` meets the meridian `Circle × {1}`
in at most `|q|` points, the longitude `{1} × Circle` in at most `|p|` points and the diagonal
in at most `|p - q|` points, which bounds its geometric intersection numbers with these three
curves.  On the standard surface of genus two the section by the plane `x = 0` is a simple
diagram which meets the outer seam in at most two points and misses the boundary circles of the
holes.

## Main results

* `Skein.geometricIntersection_torusMulticurve_meridian_le`,
  `Skein.geometricIntersection_torusMulticurve_longitude_le`,
  `Skein.geometricIntersection_torusMulticurve_diagonal_le`: the three bounds on the torus.
* `Surface.GenusTwo.isMulticurve_range_sepLoop`,
  `Surface.GenusTwo.geometricIntersection_range_sepLoop_range_outerLoop_le`,
  `Surface.GenusTwo.geometricIntersection_range_sepLoop_range_holeLoop`: the section `x = 0` of
  the standard surface of genus two.
-/

open Set

namespace Skein

/-! ### The torus -/

/-- The circle contains at most `|q|` solutions of `z ^ q = -1`, for every integer `q`. -/
theorem encard_zpow_eq_neg_one_le (q : ℤ) : {z : Circle | z ^ q = -1}.encard ≤ q.natAbs := by
  rcases eq_or_ne q 0 with rfl | hq
  · have : {z : Circle | z ^ (0 : ℤ) = -1} = ∅ := by
      ext z
      simp only [zpow_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => Torus.neg_one_ne_one h.symm
    rw [this]
    simp
  rcases ({z : Circle | z ^ q = -1}).eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
  · rw [h]
    simp
  have hsub : {z : Circle | z ^ q = -1} ⊆
      (fun w : Circle => z₀ * w) '' {w : Circle | w ^ q = 1} := by
    intro z hz
    refine ⟨z₀⁻¹ * z, ?_, by simp⟩
    have hz' : z ^ q = -1 := hz
    have hz₀' : z₀ ^ q = -1 := hz₀
    show (z₀⁻¹ * z) ^ q = 1
    rw [mul_zpow, inv_zpow, hz', hz₀']
    simp
  have hfin : {w : Circle | w ^ q = 1}.Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Torus.ncard_zpow_eq_one hq]; exact Int.natAbs_ne_zero.2 hq)
  calc {z : Circle | z ^ q = -1}.encard
      ≤ ((fun w : Circle => z₀ * w) '' {w : Circle | w ^ q = 1}).encard := encard_le_encard hsub
    _ ≤ {w : Circle | w ^ q = 1}.encard := encard_image_le _ _
    _ = q.natAbs := by rw [← hfin.cast_ncard_eq, Torus.ncard_zpow_eq_one hq]

/-- The link of the torus labelled by `(p, q)` has geometric intersection number at most `|q|`
with the meridian `Circle × {1}`: it meets the meridian in the points `(z, 1)` with
`z ^ q = -1`. -/
theorem geometricIntersection_torusMulticurve_meridian_le (v : ℤ × ℤ) :
    Surface.geometricIntersection (torusMulticurve v) {x : Circle × Circle | x.2 = 1} ≤
      v.2.natAbs := by
  refine (Surface.geometricIntersection_le_encard_inter_self _ _).trans ?_
  have hsub : torusMulticurve v ∩ {x : Circle × Circle | x.2 = 1} ⊆
      (fun z : Circle => (z, (1 : Circle))) '' {z : Circle | z ^ v.2 = -1} := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    have hb : b = 1 := h2
    subst hb
    have h1' : a ^ v.2 = -(1 : Circle) ^ v.1 := h1
    rw [one_zpow] at h1'
    exact ⟨a, h1', rfl⟩
  exact (encard_le_encard hsub).trans
    ((encard_image_le _ _).trans (encard_zpow_eq_neg_one_le v.2))

/-- The link of the torus labelled by `(p, q)` has geometric intersection number at most `|p|`
with the longitude `{1} × Circle`: it meets the longitude in the points `(1, z)` with
`z ^ p = -1`. -/
theorem geometricIntersection_torusMulticurve_longitude_le (v : ℤ × ℤ) :
    Surface.geometricIntersection (torusMulticurve v) {x : Circle × Circle | x.1 = 1} ≤
      v.1.natAbs := by
  refine (Surface.geometricIntersection_le_encard_inter_self _ _).trans ?_
  have hsub : torusMulticurve v ∩ {x : Circle × Circle | x.1 = 1} ⊆
      (fun z : Circle => ((1 : Circle), z)) '' {z : Circle | z ^ v.1 = -1} := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    have ha : a = 1 := h2
    subst ha
    have h1' : (1 : Circle) ^ v.2 = -b ^ v.1 := h1
    rw [one_zpow] at h1'
    refine ⟨b, ?_, rfl⟩
    show b ^ v.1 = -1
    rw [h1', neg_neg]
  exact (encard_le_encard hsub).trans
    ((encard_image_le _ _).trans (encard_zpow_eq_neg_one_le v.1))

/-- The link of the torus labelled by `(p, q)` has geometric intersection number at most
`|p - q|` with the diagonal: it meets the diagonal in the points `(z, z)` with
`z ^ (q - p) = -1`. -/
theorem geometricIntersection_torusMulticurve_diagonal_le (v : ℤ × ℤ) :
    Surface.geometricIntersection (torusMulticurve v) {x : Circle × Circle | x.1 = x.2} ≤
      (v.1 - v.2).natAbs := by
  refine (Surface.geometricIntersection_le_encard_inter_self _ _).trans ?_
  have hsub : torusMulticurve v ∩ {x : Circle × Circle | x.1 = x.2} ⊆
      (fun z : Circle => (z, z)) '' {z : Circle | z ^ (v.2 - v.1) = -1} := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    have hab : a = b := h2
    subst hab
    have h1' : a ^ v.2 = -a ^ v.1 := h1
    refine ⟨a, ?_, rfl⟩
    show a ^ (v.2 - v.1) = -1
    rw [zpow_sub, h1', neg_mul, mul_inv_cancel]
  have habs : (v.2 - v.1).natAbs = (v.1 - v.2).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [← habs]
  exact (encard_le_encard hsub).trans
    ((encard_image_le _ _).trans (encard_zpow_eq_neg_one_le (v.2 - v.1)))

end Skein

namespace Surface.GenusTwo

/-! ### The standard surface of genus two -/

/-- The section of the standard surface of genus two by the plane `x = 0` is a simple diagram:
a single simple closed curve which is not contractible. -/
theorem isMulticurve_range_sepLoop : IsMulticurve (range sepLoop) :=
  IsSimpleClosedCurve.isMulticurve_of_not_isContractibleCurve isSimpleClosedCurve_range_sepLoop
    not_isContractibleCurve_range_sepLoop

/-- The section by the plane `x = 0` meets the outer seam of the standard surface of genus two
in at most two points, the points `(0, 1, 0)` and `(0, -1, 0)`. -/
theorem encard_range_sepLoop_inter_range_outerLoop_le :
    (range sepLoop ∩ range outerLoop).encard ≤ 2 := by
  have hsub : range sepLoop ∩ range outerLoop ⊆ {sepLoop 1, sepLoop (-1)} := by
    rintro _ ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    have h' : outerParam w = sepParam z := congrArg Subtype.val hw
    have h2 : (0 : ℝ) = (z : ℂ).im * ((z : ℂ).re ^ 2 + 2 / 9) :=
      congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 2
    have hpos : (0 : ℝ) < (z : ℂ).re ^ 2 + 2 / 9 := by positivity
    have him : (z : ℂ).im = 0 := by
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact h
      · exact absurd h hpos.ne'
    have hz := re_sq_add_im_sq z
    rw [him] at hz
    have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
      have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hre with h | h
    · left
      congr 1
      exact Circle.ext (Complex.ext (by simpa using h) (by simpa using him))
    · right
      congr 1
      exact Circle.ext (Complex.ext (by simpa using h) (by simpa using him))
  refine (encard_le_encard hsub).trans ?_
  exact (encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num)

/-- The section by the plane `x = 0` has geometric intersection number at most `2` with the
outer seam of the standard surface of genus two. -/
theorem geometricIntersection_range_sepLoop_range_outerLoop_le :
    geometricIntersection (range sepLoop) (range outerLoop) ≤ 2 :=
  (geometricIntersection_le_encard_inter_self _ _).trans
    encard_range_sepLoop_inter_range_outerLoop_le

/-- The section by the plane `x = 0` has geometric intersection number `0` with the boundary
circle of each hole of the standard surface of genus two, which it does not meet. -/
theorem geometricIntersection_range_sepLoop_range_holeLoop (i : Fin 2) :
    geometricIntersection (range sepLoop) (range (holeLoop 2 i)) = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self (disjoint_range_sepLoop_holeLoop i)

end Surface.GenusTwo
