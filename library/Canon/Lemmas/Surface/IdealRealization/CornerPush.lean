/-
Pushing the corners of the triangles of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Truncated

/-!
# Pushing the corners of a glued space of ideal triangles

A function `θ : ℝ → ℝ` which is the identity on `[0, 1 / 2]` changes the height of a point of the
ideal triangle over the side opposite to a vertex near that vertex: the point `x` with
`1 / 2 ≤ x i` goes to the point with the coordinate `θ (x i)` at the vertex `i` on the same ray
from that vertex, and the points all of whose coordinates are at most `1 / 2` do not move
(`Surface.IdealRealization.cornerPush`).  The formula is symmetric in the three vertices, so it
is compatible with the gluing of the sides and acts on the glued space
(`Surface.IdealRealization.cornerPushMap`).

With `θ t = min t (t / 2 + 1 / 4)` the glued space is carried homeomorphically onto the open part
of its truncated surface (`Surface.IdealRealization.truncatedInteriorHomeomorph`); with
`θ t = min t (3 / 4)` it is retracted onto the truncated surface, which is therefore connected
when the glued space is (`Surface.IdealRealization.isConnected_truncated`).
-/

open Set Topology

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The push on a triangle -/

/-- The factor by which the two other coordinates are multiplied when a coordinate `t` is
replaced by `θ t`. -/
noncomputable def cornerFactor (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - θ t) / (1 - t)

/-- The push of the corners of the triangle by the function `θ`, in barycentric coordinates. -/
noncomputable def cornerPush (θ : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => θ (x j) * cornerFactor θ (x (j + 1)) * cornerFactor θ (x (j + 2))

/-- The factor is `1` at a coordinate that is not changed. -/
theorem cornerFactor_eq_one {θ : ℝ → ℝ} {t : ℝ} (h : θ t = t) (ht : t ≠ 1) :
    cornerFactor θ t = 1 := by
  unfold cornerFactor
  rw [h]
  exact div_self (sub_ne_zero.2 (Ne.symm ht))

/-- A point whose coordinates are fixed by `θ` does not move. -/
theorem cornerPush_eq_self {θ : ℝ → ℝ} {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h : ∀ i, θ (x i) = x i) : cornerPush θ x = x := by
  funext j
  simp only [cornerPush]
  rw [h j, cornerFactor_eq_one (h _) (idealTriangle_lt_one hx _).ne,
    cornerFactor_eq_one (h _) (idealTriangle_lt_one hx _).ne, mul_one, mul_one]

/-- The push of a point with a coordinate at least `1 / 2`. -/
theorem cornerPush_of_half_le {θ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, θ t = t) {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) {i : Fin 3} (hi : 1 / 2 ≤ x i) :
    cornerPush θ x = cycPoint i (θ (x i)) (x (i + 1) * cornerFactor θ (x i))
      (x (i + 2) * cornerFactor θ (x i)) := by
  obtain ⟨h1, h2⟩ := le_half_of_half_le hx hi
  have e1 : cornerFactor θ (x (i + 1)) = 1 :=
    cornerFactor_eq_one (h0 _ h1) (idealTriangle_lt_one hx _).ne
  have e2 : cornerFactor θ (x (i + 2)) = 1 :=
    cornerFactor_eq_one (h0 _ h2) (idealTriangle_lt_one hx _).ne
  refine fin3_ext_cyclic i ?_ ?_ ?_
  · simp [cornerPush, e1, e2]
  · simp [cornerPush, fin3_add_one_add_one, fin3_add_one_add_two, e2, h0 _ h1]
  · simp [cornerPush, fin3_add_two_add_one, fin3_add_two_add_two, e1, h0 _ h2]

/-- The two cases of the push: either no coordinate exceeds `1 / 2` and the point does not move,
or the coordinate `x i` exceeds `1 / 2`, becomes `θ (x i)`, and the two others are multiplied by
one factor and stay at most `1 / 2`. -/
theorem cornerPush_cases {θ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, θ t = t) {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) (h1 : ∀ i, 1 / 2 ≤ x i → 1 / 2 ≤ θ (x i) ∧ θ (x i) < 1) :
    ((∀ i, x i ≤ 1 / 2) ∧ cornerPush θ x = x) ∨
      ∃ i, 1 / 2 < x i ∧ cornerPush θ x i = θ (x i) ∧
        cornerPush θ x (i + 1) = x (i + 1) * cornerFactor θ (x i) ∧
        cornerPush θ x (i + 2) = x (i + 2) * cornerFactor θ (x i) ∧
        0 ≤ cornerPush θ x (i + 1) ∧ 0 ≤ cornerPush θ x (i + 2) ∧
        cornerPush θ x i + cornerPush θ x (i + 1) + cornerPush θ x (i + 2) = 1 := by
  by_cases hall : ∀ i, x i ≤ 1 / 2
  · exact Or.inl ⟨hall, cornerPush_eq_self hx fun i => h0 _ (hall i)⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨ha, hb⟩ := h1 i hi.le
    have hs := idealTriangle_sum hx i
    have hpos : 0 < 1 - x i := by linarith [idealTriangle_lt_one hx i]
    have hF0 : 0 ≤ cornerFactor θ (x i) := div_nonneg (by linarith) hpos.le
    have key : x (i + 1) * cornerFactor θ (x i) + x (i + 2) * cornerFactor θ (x i) =
        1 - θ (x i) := by
      have e : x (i + 1) + x (i + 2) = 1 - x i := by linarith
      rw [← add_mul, e]
      unfold cornerFactor
      field_simp
    have e := cornerPush_of_half_le h0 hx hi.le
    refine Or.inr ⟨i, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e, cycPoint_self]
    · rw [e, cycPoint_add_one]
    · rw [e, cycPoint_add_two]
    · rw [e, cycPoint_add_one]
      exact mul_nonneg (idealTriangle_nonneg hx _) hF0
    · rw [e, cycPoint_add_two]
      exact mul_nonneg (idealTriangle_nonneg hx _) hF0
    · rw [e, cycPoint_self, cycPoint_add_one, cycPoint_add_two]
      linarith

/-- The push of a point of the ideal triangle lies in the ideal triangle. -/
theorem cornerPush_mem {θ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, θ t = t) {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) (h1 : ∀ i, 1 / 2 ≤ x i → 1 / 2 ≤ θ (x i) ∧ θ (x i) < 1) :
    cornerPush θ x ∈ idealTriangle := by
  rcases cornerPush_cases h0 hx h1 with ⟨-, e⟩ | ⟨i, hi, e0, -, -, p1, p2, hsum⟩
  · rw [e]
    exact hx
  · obtain ⟨ha, hb⟩ := h1 i hi.le
    rw [eq_cycPoint i (cornerPush θ x)]
    rw [e0] at hsum ⊢
    exact cycPoint_mem_idealTriangle i (by linarith) p1 p2 hb (by linarith) (by linarith) hsum

/-- A bound for the coordinates of the push of a point. -/
theorem cornerPush_le {θ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, θ t = t) {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) (h1 : ∀ i, 1 / 2 ≤ x i → 1 / 2 ≤ θ (x i) ∧ θ (x i) < 1) {c : ℝ}
    (hc : 1 / 2 ≤ c) (hθ : ∀ i, 1 / 2 ≤ x i → θ (x i) ≤ c) (j : Fin 3) :
    cornerPush θ x j ≤ c := by
  rcases cornerPush_cases h0 hx h1 with ⟨hall, e⟩ | ⟨i, hi, e0, -, -, p1, p2, hsum⟩
  · rw [e]
    exact (hall j).trans hc
  · obtain ⟨ha, hb⟩ := h1 i hi.le
    rw [e0] at hsum
    rcases fin3_eq_or i j with rfl | rfl | rfl
    · rw [e0]
      exact hθ _ hi.le
    · linarith
    · linarith

/-- A strict bound for the coordinates of the push of a point. -/
theorem cornerPush_lt {θ : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, θ t = t) {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangle) (h1 : ∀ i, 1 / 2 ≤ x i → 1 / 2 ≤ θ (x i) ∧ θ (x i) < 1) {c : ℝ}
    (hc : 1 / 2 < c) (hθ : ∀ i, 1 / 2 ≤ x i → θ (x i) < c) (j : Fin 3) :
    cornerPush θ x j < c := by
  rcases cornerPush_cases h0 hx h1 with ⟨hall, e⟩ | ⟨i, hi, e0, -, -, p1, p2, hsum⟩
  · rw [e]
    exact (hall j).trans_lt hc
  · obtain ⟨ha, hb⟩ := h1 i hi.le
    rw [e0] at hsum
    rcases fin3_eq_or i j with rfl | rfl | rfl
    · rw [e0]
      exact hθ _ hi.le
    · linarith
    · linarith

/-- Two pushes, one after the other, are the push by the composite function. -/
theorem cornerPush_cornerPush {θ θ' : ℝ → ℝ} (h0 : ∀ t ≤ 1 / 2, θ t = t)
    (h0' : ∀ t ≤ 1 / 2, θ' t = t) {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h1 : ∀ i, 1 / 2 ≤ x i → 1 / 2 ≤ θ (x i) ∧ θ (x i) < 1) :
    cornerPush θ' (cornerPush θ x) = cornerPush (θ' ∘ θ) x := by
  have h0'' : ∀ t ≤ 1 / 2, (θ' ∘ θ) t = t := fun t ht => by
    rw [Function.comp_apply, h0 t ht, h0' t ht]
  have hy := cornerPush_mem h0 hx h1
  by_cases hall : ∀ i, x i ≤ 1 / 2
  · rw [cornerPush_eq_self hx fun i => h0 _ (hall i),
      cornerPush_eq_self hx fun i => h0' _ (hall i),
      cornerPush_eq_self hx fun i => h0'' _ (hall i)]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨ha, hb⟩ := h1 i hi.le
    have e := cornerPush_of_half_le h0 hx hi.le
    have ei : cornerPush θ x i = θ (x i) := by rw [e, cycPoint_self]
    have e' := cornerPush_of_half_le h0' hy (i := i) (by rw [ei]; exact ha)
    rw [e', cornerPush_of_half_le h0'' hx hi.le, ei, cycPoint_eq_iff]
    have hpos : (1 - x i) ≠ 0 := by linarith [idealTriangle_lt_one hx i]
    have hpos' : (1 - θ (x i)) ≠ 0 := by linarith
    have hF : cornerFactor θ (x i) * cornerFactor θ' (θ (x i)) = cornerFactor (θ' ∘ θ) (x i) := by
      unfold cornerFactor
      rw [Function.comp_apply]
      field_simp
    refine ⟨rfl, ?_, ?_⟩
    · rw [e, cycPoint_add_one, mul_assoc, hF]
    · rw [e, cycPoint_add_two, mul_assoc, hF]

/-- The push is compatible with the gluing of two sides. -/
theorem cornerPush_sideGlued {θ : ℝ → ℝ} (hθ : θ 0 = 0) {x y : Fin 3 → ℝ} {k l : Fin 3}
    (hx : x (k + 2) = 0) (hy : y (l + 2) = 0) (h1 : y l = x (k + 1)) (h2 : y (l + 1) = x k) :
    cornerPush θ x (k + 2) = 0 ∧ cornerPush θ y (l + 2) = 0 ∧
      cornerPush θ y l = cornerPush θ x (k + 1) ∧ cornerPush θ y (l + 1) = cornerPush θ x k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cornerPush, hx, hθ]
  · simp [cornerPush, hy, hθ]
  · simp only [cornerPush, fin3_add_one_add_one, fin3_add_one_add_two, hx, hy, h1, h2]
    ring
  · simp only [cornerPush, fin3_add_one_add_one, fin3_add_one_add_two, hx, hy, h1, h2]
    ring

/-- Membership in the ideal triangle, in cyclic form. -/
theorem mem_idealTriangle_iff_cyclic (k : Fin 3) {x : Fin 3 → ℝ} :
    x ∈ idealTriangle ↔ 0 ≤ x k ∧ 0 ≤ x (k + 1) ∧ 0 ≤ x (k + 2) ∧
      x k + x (k + 1) + x (k + 2) = 1 ∧ x k ≠ 1 ∧ x (k + 1) ≠ 1 ∧ x (k + 2) ≠ 1 := by
  constructor
  · intro hx
    exact ⟨idealTriangle_nonneg hx _, idealTriangle_nonneg hx _, idealTriangle_nonneg hx _,
      idealTriangle_sum hx k, (idealTriangle_lt_one hx _).ne, (idealTriangle_lt_one hx _).ne,
      (idealTriangle_lt_one hx _).ne⟩
  · rintro ⟨h0, h1, h2, hs, n0, n1, n2⟩
    rw [eq_cycPoint k x]
    exact cycPoint_mem_idealTriangle k h0 h1 h2 (lt_of_le_of_ne (by linarith) n0)
      (lt_of_le_of_ne (by linarith) n1) (lt_of_le_of_ne (by linarith) n2) hs

open Classical in
/-- The push of the corners, as a map of the ideal triangle into itself: a point whose push
falls outside the triangle does not move. -/
noncomputable def cornerPushPt (θ : ℝ → ℝ) (x : idealTriangle) : idealTriangle :=
  if h : cornerPush θ (x : Fin 3 → ℝ) ∈ idealTriangle then ⟨cornerPush θ x, h⟩ else x

/-- The push of a point whose push stays in the triangle. -/
theorem cornerPushPt_of_mem {θ : ℝ → ℝ} {x : idealTriangle}
    (h : cornerPush θ (x : Fin 3 → ℝ) ∈ idealTriangle) :
    cornerPushPt θ x = ⟨cornerPush θ x, h⟩ :=
  dif_pos h

/-- The pushes of two glued points are glued. -/
theorem mk_cornerPushPt_eq {θ : ℝ → ℝ} (hθ : θ 0 = 0) {p q : (_ : F) × idealTriangle}
    (h : SideGlued side p q) :
    mk side p.1 (cornerPushPt θ p.2) = mk side q.1 (cornerPushPt θ q.2) := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  obtain ⟨a, b, c, d⟩ := cornerPush_sideGlued hθ hp hq h1 h2
  have hiff : cornerPush θ (p.2 : Fin 3 → ℝ) ∈ idealTriangle ↔
      cornerPush θ (q.2 : Fin 3 → ℝ) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff_cyclic k, mem_idealTriangle_iff_cyclic l, a, b, c, d]
    constructor
    · rintro ⟨u0, u1, u2, us, n0, n1, n2⟩
      exact ⟨u1, u0, u2, by linarith, n1, n0, n2⟩
    · rintro ⟨u0, u1, u2, us, n0, n1, n2⟩
      exact ⟨u1, u0, u2, by linarith, n1, n0, n2⟩
  by_cases hm : cornerPush θ (p.2 : Fin 3 → ℝ) ∈ idealTriangle
  · rw [cornerPushPt_of_mem hm, cornerPushPt_of_mem (hiff.1 hm)]
    exact mk_eq_mk_of_glued ⟨k, l, hne, hs, a, b, c, d⟩
  · have hm' : cornerPush θ (q.2 : Fin 3 → ℝ) ∉ idealTriangle := fun h => hm (hiff.2 h)
    unfold cornerPushPt
    rw [dif_neg hm, dif_neg hm']
    exact mk_eq_mk_of_glued ⟨k, l, hne, hs, hp, hq, h1, h2⟩

/-! ### The push on the glued space -/

/-- The push of the corners of all the triangles, as a map of the glued space into itself. -/
noncomputable def cornerPushMap (θ : ℝ → ℝ) (hθ : θ 0 = 0) :
    IdealRealization side → IdealRealization side :=
  lift (fun f x => mk side f (cornerPushPt θ x)) fun _ _ h => mk_cornerPushPt_eq hθ h

/-- The push of the glued space on the point of a triangle. -/
@[simp]
theorem cornerPushMap_mk (θ : ℝ → ℝ) (hθ : θ 0 = 0) (f : F) (x : idealTriangle) :
    cornerPushMap θ hθ (mk side f x) = mk side f (cornerPushPt θ x) :=
  rfl

/-- The push is continuous in the point of the triangle. -/
theorem continuous_cornerPush_coe {θ : ℝ → ℝ} (hθ : Continuous θ) :
    Continuous fun x : idealTriangle => cornerPush θ (x : Fin 3 → ℝ) := by
  have hF : ∀ j : Fin 3, Continuous fun x : idealTriangle =>
      cornerFactor θ ((x : Fin 3 → ℝ) j) := by
    intro j
    have hj : Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) j :=
      (continuous_apply j).comp continuous_subtype_val
    exact ((continuous_const.sub (hθ.comp hj)).div (continuous_const.sub hj)) fun x =>
      sub_ne_zero.2 (idealTriangle_lt_one x.2 j).ne'
  refine continuous_pi fun j => ?_
  have hj : Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) j :=
    (continuous_apply j).comp continuous_subtype_val
  exact ((hθ.comp hj).mul (hF _)).mul (hF _)

/-- The push of the glued space is continuous on an open set on which the pushes of the points
stay in their triangles. -/
theorem continuousOn_cornerPushMap {θ : ℝ → ℝ} (hθc : Continuous θ) (hθ : θ 0 = 0)
    {V : Set (IdealRealization side)} (hV : IsOpen V)
    (hmem : ∀ (f : F) (x : idealTriangle), mk side f x ∈ V →
      cornerPush θ (x : Fin 3 → ℝ) ∈ idealTriangle) :
    ContinuousOn (cornerPushMap θ hθ : IdealRealization side → IdealRealization side) V := by
  refine continuousOn_of_isOpen hV fun f => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have e : (domRestrict {x : idealTriangle | mk side f x ∈ V} fun x =>
      cornerPushMap θ hθ (mk side f x)) = fun x =>
      mk side f ⟨cornerPush θ (x.1 : Fin 3 → ℝ), hmem f x.1 x.2⟩ := by
    funext x
    rw [domRestrict_apply, cornerPushMap_mk, cornerPushPt_of_mem (hmem f x.1 x.2)]
  rw [e]
  exact (continuous_mk side f).comp
    (((continuous_cornerPush_coe hθc).comp continuous_subtype_val).subtype_mk _)

/-! ### The three profiles -/

/-- The profile that pushes the glued space into the open part of its truncated surface. -/
noncomputable def pushProfile (t : ℝ) : ℝ :=
  min t (t / 2 + 1 / 4)

/-- The profile that pulls the open part of the truncated surface back. -/
noncomputable def pullProfile (t : ℝ) : ℝ :=
  max t (2 * t - 1 / 2)

/-- The profile that retracts the glued space onto its truncated surface. -/
noncomputable def clampProfile (t : ℝ) : ℝ :=
  min t (3 / 4)

/-- The pushing profile is the identity up to `1 / 2`. -/
theorem pushProfile_of_le {t : ℝ} (h : t ≤ 1 / 2) : pushProfile t = t :=
  min_eq_left (by linarith)

/-- The pushing profile from `1 / 2` on. -/
theorem pushProfile_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : pushProfile t = t / 2 + 1 / 4 :=
  min_eq_right (by linarith)

/-- The pulling profile is the identity up to `1 / 2`. -/
theorem pullProfile_of_le {t : ℝ} (h : t ≤ 1 / 2) : pullProfile t = t :=
  max_eq_left (by linarith)

/-- The pulling profile from `1 / 2` on. -/
theorem pullProfile_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : pullProfile t = 2 * t - 1 / 2 :=
  max_eq_right (by linarith)

/-- The retracting profile is the identity up to `3 / 4`. -/
theorem clampProfile_of_le {t : ℝ} (h : t ≤ 3 / 4) : clampProfile t = t :=
  min_eq_left h

/-- The pulling profile undoes the pushing profile. -/
theorem pullProfile_pushProfile (t : ℝ) : pullProfile (pushProfile t) = t := by
  rcases le_total t (1 / 2) with h | h
  · rw [pushProfile_of_le h, pullProfile_of_le h]
  · rw [pushProfile_of_ge h, pullProfile_of_ge (by linarith)]
    ring

/-- The pushing profile undoes the pulling profile. -/
theorem pushProfile_pullProfile (t : ℝ) : pushProfile (pullProfile t) = t := by
  rcases le_total t (1 / 2) with h | h
  · rw [pullProfile_of_le h, pushProfile_of_le h]
  · rw [pullProfile_of_ge h, pushProfile_of_ge (by linarith)]
    ring

/-- The pushing profile is continuous. -/
theorem continuous_pushProfile : Continuous pushProfile := by
  unfold pushProfile
  fun_prop

/-- The pulling profile is continuous. -/
theorem continuous_pullProfile : Continuous pullProfile := by
  unfold pullProfile
  fun_prop

/-- The retracting profile is continuous. -/
theorem continuous_clampProfile : Continuous clampProfile := by
  unfold clampProfile
  fun_prop

/-- The pushing profile fixes `0`. -/
theorem pushProfile_zero : pushProfile 0 = 0 := pushProfile_of_le (by norm_num)

/-- The pulling profile fixes `0`. -/
theorem pullProfile_zero : pullProfile 0 = 0 := pullProfile_of_le (by norm_num)

/-- The retracting profile fixes `0`. -/
theorem clampProfile_zero : clampProfile 0 = 0 := clampProfile_of_le (by norm_num)

/-- The bounds of the pushing profile on the coordinates of a point of the ideal triangle. -/
theorem pushProfile_bounds {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (i : Fin 3)
    (hi : 1 / 2 ≤ x i) : 1 / 2 ≤ pushProfile (x i) ∧ pushProfile (x i) < 3 / 4 := by
  rw [pushProfile_of_ge hi]
  have := idealTriangle_lt_one hx i
  constructor <;> linarith

/-- The bounds of the pulling profile on the coordinates less than `3 / 4`. -/
theorem pullProfile_bounds {x : Fin 3 → ℝ} (hx : ∀ i, x i < 3 / 4) (i : Fin 3)
    (hi : 1 / 2 ≤ x i) : 1 / 2 ≤ pullProfile (x i) ∧ pullProfile (x i) < 1 := by
  rw [pullProfile_of_ge hi]
  have := hx i
  constructor <;> linarith

/-- The bounds of the retracting profile on the coordinates of a point of the ideal triangle. -/
theorem clampProfile_bounds {x : Fin 3 → ℝ} (i : Fin 3)
    (hi : 1 / 2 ≤ x i) : 1 / 2 ≤ clampProfile (x i) ∧ clampProfile (x i) ≤ 3 / 4 :=
  ⟨le_min hi (by norm_num), min_le_right _ _⟩

/-! ### The glued space and the open part of its truncated surface -/

/-- The push of a point of the ideal triangle by the pushing profile lies in the ideal
triangle. -/
theorem cornerPush_pushProfile_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    cornerPush pushProfile x ∈ idealTriangle :=
  cornerPush_mem (fun _ => pushProfile_of_le) hx fun i hi =>
    ⟨(pushProfile_bounds hx i hi).1, by linarith [(pushProfile_bounds hx i hi).2]⟩

/-- The push of a point with coordinates less than `3 / 4` by the pulling profile lies in the
ideal triangle. -/
theorem cornerPush_pullProfile_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (h : ∀ i, x i < 3 / 4) : cornerPush pullProfile x ∈ idealTriangle :=
  cornerPush_mem (fun _ => pullProfile_of_le) hx (pullProfile_bounds h)

/-- The push of the glued space takes its values in the open part of the truncated surface. -/
theorem cornerPushMap_pushProfile_mem (hs : SideLeTwo side) (z : IdealRealization side) :
    cornerPushMap pushProfile pushProfile_zero z ∈ truncatedInterior side := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [cornerPushMap_mk, cornerPushPt_of_mem (cornerPush_pushProfile_mem x.2),
    mk_mem_truncatedInterior_iff hs]
  exact cornerPush_lt (fun _ => pushProfile_of_le) x.2
    (fun i hi => ⟨(pushProfile_bounds x.2 i hi).1, by linarith [(pushProfile_bounds x.2 i hi).2]⟩)
    (by norm_num) fun i hi => (pushProfile_bounds x.2 i hi).2

/-- **The glued space is the open part of its truncated surface.**  The push of the corners is a
homeomorphism from the glued space onto the set of its points all of whose barycentric
coordinates are less than `3 / 4`. -/
noncomputable def truncatedInteriorHomeomorph (hs : SideLeTwo side) :
    IdealRealization side ≃ₜ ↥(truncatedInterior side) where
  toFun z := ⟨cornerPushMap pushProfile pushProfile_zero z, cornerPushMap_pushProfile_mem hs z⟩
  invFun u := cornerPushMap pullProfile pullProfile_zero u.1
  left_inv z := by
    obtain ⟨f, x, rfl⟩ := exists_rep z
    have h1 := cornerPush_pushProfile_mem x.2
    have e : cornerPush pullProfile (cornerPush pushProfile (x : Fin 3 → ℝ)) = x := by
      rw [cornerPush_cornerPush (fun _ => pushProfile_of_le) (fun _ => pullProfile_of_le) x.2
        fun i hi => ⟨(pushProfile_bounds x.2 i hi).1,
          by linarith [(pushProfile_bounds x.2 i hi).2]⟩]
      exact cornerPush_eq_self x.2 fun i => pullProfile_pushProfile _
    simp only [cornerPushMap_mk]
    rw [cornerPushPt_of_mem h1, cornerPushPt_of_mem (by rw [e]; exact x.2)]
    exact congrArg (mk side f) (Subtype.ext e)
  right_inv u := by
    obtain ⟨z, hz⟩ := u
    obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [mk_mem_truncatedInterior_iff hs] at hz
    have h1 := cornerPush_pullProfile_mem x.2 hz
    have e : cornerPush pushProfile (cornerPush pullProfile (x : Fin 3 → ℝ)) = x := by
      rw [cornerPush_cornerPush (fun _ => pullProfile_of_le) (fun _ => pushProfile_of_le) x.2
        (pullProfile_bounds hz)]
      exact cornerPush_eq_self x.2 fun i => pushProfile_pullProfile _
    apply Subtype.ext
    simp only [cornerPushMap_mk]
    rw [cornerPushPt_of_mem h1, cornerPushPt_of_mem (by rw [e]; exact x.2)]
    exact congrArg (mk side f) (Subtype.ext e)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [← continuousOn_univ]
    exact continuousOn_cornerPushMap continuous_pushProfile _ isOpen_univ fun _ x _ =>
      cornerPush_pushProfile_mem x.2
  continuous_invFun := by
    have h := continuousOn_cornerPushMap (side := side) continuous_pullProfile pullProfile_zero
      (isOpen_truncatedInterior hs) fun f x hx =>
      cornerPush_pullProfile_mem x.2 ((mk_mem_truncatedInterior_iff hs).1 hx)
    exact continuousOn_iff_continuous_domRestrict.1 h

/-! ### The truncated surface is connected -/

/-- The truncated surface is the image of the retraction of the glued space. -/
theorem range_cornerPushMap_clampProfile (hs : SideLeTwo side) :
    range (cornerPushMap clampProfile clampProfile_zero :
      IdealRealization side → IdealRealization side) = truncated side := by
  have hb : ∀ x : idealTriangle, ∀ i, 1 / 2 ≤ (x : Fin 3 → ℝ) i →
      1 / 2 ≤ clampProfile ((x : Fin 3 → ℝ) i) ∧ clampProfile ((x : Fin 3 → ℝ) i) < 1 :=
    fun x i hi => ⟨(clampProfile_bounds i hi).1, by linarith [(clampProfile_bounds i hi).2]⟩
  have h0 : ∀ t : ℝ, t ≤ 1 / 2 → clampProfile t = t := fun t ht =>
    clampProfile_of_le (by linarith)
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [cornerPushMap_mk, cornerPushPt_of_mem (cornerPush_mem h0 x.2 (hb x)),
      mk_mem_truncated_iff hs]
    exact cornerPush_le h0 x.2 (hb x) (by norm_num) fun i hi => (clampProfile_bounds i hi).2
  · intro z hz
    obtain ⟨f, x, rfl⟩ := exists_rep z
    rw [mk_mem_truncated_iff hs] at hz
    have e : cornerPush clampProfile (x : Fin 3 → ℝ) = x :=
      cornerPush_eq_self x.2 fun i => clampProfile_of_le (hz i)
    refine ⟨mk side f x, ?_⟩
    rw [cornerPushMap_mk, cornerPushPt_of_mem (by rw [e]; exact x.2)]
    exact congrArg (mk side f) (Subtype.ext e)

/-- The truncated surface of a connected glued space is connected. -/
theorem isConnected_truncated (hs : SideLeTwo side) [ConnectedSpace (IdealRealization side)] :
    IsConnected (truncated side) := by
  rw [← range_cornerPushMap_clampProfile hs]
  refine isConnected_range ?_
  rw [← continuousOn_univ]
  exact continuousOn_cornerPushMap continuous_clampProfile _ isOpen_univ fun _ x _ =>
    cornerPush_mem (fun t ht => clampProfile_of_le (by linarith)) x.2 fun i hi =>
      ⟨(clampProfile_bounds i hi).1, by linarith [(clampProfile_bounds i hi).2]⟩

end IdealRealization

end Surface
