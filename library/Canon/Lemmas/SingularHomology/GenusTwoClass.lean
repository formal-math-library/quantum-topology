/-
A triangulation of the standard surface of genus two and its fundamental class.
-/
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.TorusCycle
import Canon.Lemmas.Surface.StandardModel
import Canon.Surface.Basic

/-!
# A triangulation of the standard surface of genus two and its fundamental class

The standard surface of genus two `z² = (1 - x² - y²) ∏ ((x ∓ 1/2)² + y² - 1/36)` is invariant
under the reflections in the three coordinate planes, and its part in the closed positive octant
is the graph of a square root over the quarter `x, y ≥ 0` of the unit disc with two holes.  That
quarter is cut into four triangles: between the axis or the hole and the unit circle over
`0 ≤ x ≤ 2/3`, three triangles with the vertices `(0, 0), (1/3, 0), (0, 1)`, then
`(1/3, 0), (2/3, 0), (0, 1)`, then `(2/3, 0), (2/3, √5/3), (0, 1)`, in coordinates that are
straight along the vertical segments; and the cap `2/3 ≤ x` of the disc, with the vertices
`(2/3, 0), (1, 0), (2/3, √5/3)`.  The eight reflected copies give `32` triangles of the surface.
With the sign of the octant on each triangle their sum is a cycle, and the surface carries the
class of this cycle.

## Main definitions and results

* `AlgebraicTopology.signFlip`: the reflections in the coordinate planes given by three signs.
* `AlgebraicTopology.signFlip_ne_of_ne`, `AlgebraicTopology.signFlip_comp_stdFace_eq_or_ne`:
  triangles of the closed positive octant that meet only in common sides and vertices, and meet
  the coordinate planes in whole sides, give with their mirror images triangles that satisfy the
  laws of a triangulation.
* `AlgebraicTopology.genusTwoTriangle s k`: the `32` triangles of the standard surface of genus
  two, indexed by the signs `s` of the octant and `k : Fin 4`.
* `AlgebraicTopology.genusTwoTriangle_vertex`, `AlgebraicTopology.genusTwoTriangle_mul_nonneg`:
  their vertices, and the octant in which each of them lies.
* `AlgebraicTopology.injective_genusTwoTriangle`,
  `AlgebraicTopology.iUnion_range_genusTwoTriangle`, `AlgebraicTopology.disjoint_genusTwoTriangle`,
  `AlgebraicTopology.genusTwoTriangle_comp_stdFace_eq_or_disjoint`: the laws of a triangulation.
* `AlgebraicTopology.d_sum_genusTwoTriangle`: the signed sum of the triangles is a cycle.
* `AlgebraicTopology.exists_isSurfaceClass_genusTwo`: the surface carries its class.
-/

open Set

namespace AlgebraicTopology

/-! ### Triangulations that are symmetric under the three coordinate reflections -/

/-- The image of a point of `ℝ³` under the reflections in the coordinate planes given by the
signs `s`: the `c`-th coordinate is multiplied by `s c`. -/
noncomputable def signFlip (s : Fin 3 → ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun c => ((s c : ℤ) : ℝ) * v c

theorem signFlip_apply (s : Fin 3 → ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) :
    signFlip s v c = ((s c : ℤ) : ℝ) * v c := rfl

theorem continuous_signFlip (s : Fin 3 → ℤˣ) : Continuous (signFlip s) := by
  unfold signFlip
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun a => ?_
  exact continuous_const.mul ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))

/-- A sign, read in the real numbers, has absolute value `1`. -/
theorem abs_unitsInt_cast (e : ℤˣ) : |((e : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

/-- Two points with non-negative coordinates that are reflected to the same point are equal, and
the coordinates at which the two reflections differ vanish. -/
theorem eq_of_signFlip_eq {s s' : Fin 3 → ℤˣ} {v v' : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ c, 0 ≤ v c) (hv' : ∀ c, 0 ≤ v' c) (h : signFlip s v = signFlip s' v') :
    v = v' ∧ ∀ c, s c ≠ s' c → v c = 0 := by
  have hc : ∀ c, ((s c : ℤ) : ℝ) * v c = ((s' c : ℤ) : ℝ) * v' c := fun c =>
    congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w : Fin 3 → ℝ)) h) c
  have hvv : ∀ c, v c = v' c := fun c => by
    have h1 := congrArg abs (hc c)
    rwa [abs_mul, abs_mul, abs_unitsInt_cast, abs_unitsInt_cast, one_mul, one_mul,
      abs_of_nonneg (hv c), abs_of_nonneg (hv' c)] at h1
  refine ⟨by ext c; exact hvv c, fun c hsc => ?_⟩
  have h1 := hc c
  rw [← hvv c] at h1
  rcases Int.units_eq_one_or (s c) with h2 | h2 <;> rcases Int.units_eq_one_or (s' c) with h3 | h3
  · exact absurd (h2.trans h3.symm) hsc
  · rw [h2, h3] at h1
    norm_num at h1
    linarith
  · rw [h2, h3] at h1
    norm_num at h1
    linarith
  · exact absurd (h2.trans h3.symm) hsc

/-- A point of a face of the standard triangle, the image of a point of the open segment, has
exactly one vanishing barycentric coordinate. -/
theorem stdFace_apply_ne_zero {a : Fin 3} {y : stdSimplex ℝ (Fin 2)} (hy : ∀ c, y.1 c ≠ 0)
    {c : Fin 3} (hc : c ≠ a) : (stdFace a y) c ≠ 0 := by
  rcases Fin.eq_self_or_eq_succAbove a c with rfl | ⟨j, rfl⟩
  · exact absurd rfl hc
  · rw [stdFace_apply_succAbove]
    exact hy j

section Mirror

variable {ι : Type*} {q : ι → stdSimplex ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {J : ι → Fin 3 → Fin 3 → Prop}

/-- The reflected copies of an injective triangle with non-negative coordinates are injective. -/
theorem injective_signFlip_comp (hq0 : ∀ k t c, 0 ≤ q k t c) (hinj : ∀ k, Function.Injective (q k))
    (s : Fin 3 → ℤˣ) (k : ι) : Function.Injective fun t => signFlip s (q k t) := fun t t' h =>
  hinj k (eq_of_signFlip_eq (hq0 k t) (hq0 k t') h).1

/-- **Open triangles of a mirror-symmetric triangulation.**  Let the triangles `q k` lie in the
closed positive octant, each injective, such that a common point of two of them has two
vanishing barycentric coordinates in the first or lies on a common edge, and such that a
coordinate of a point of a triangle vanishes only on an edge or at a vertex.  Then the image of
an open triangle under a reflection meets no other reflected triangle. -/
theorem signFlip_ne_of_ne (hq0 : ∀ k t c, 0 ≤ q k t c)
    (hmeet : ∀ k k', k ≠ k' → ∀ t t', q k t = q k' t' →
      (∃ a b, a ≠ b ∧ t a = 0 ∧ t b = 0) ∨
        ∃ a b, (∀ y, q k (stdFace a y) = q k' (stdFace b y)) ∧ t a = 0 ∧ t' b = 0)
    (hJ' : ∀ k c t, q k t c = 0 →
      (∃ a, J k c a ∧ t a = 0) ∨ ∃ a b, a ≠ b ∧ t a = 0 ∧ t b = 0)
    {s s' : Fin 3 → ℤˣ} {k k' : ι} (hne : (s, k) ≠ (s', k')) {t : stdSimplex ℝ (Fin 3)}
    (ht : ∀ a, t a ≠ 0) (t' : stdSimplex ℝ (Fin 3)) :
    signFlip s (q k t) ≠ signFlip s' (q k' t') := by
  intro h
  obtain ⟨h1, h2⟩ := eq_of_signFlip_eq (hq0 k t) (hq0 k' t') h
  by_cases hk : k = k'
  · subst hk
    have hs : s ≠ s' := fun hs => hne (by rw [hs])
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hs
    rcases hJ' k c t (h2 c hc) with ⟨a, -, ha⟩ | ⟨a, -, -, ha, -⟩
    · exact ht a ha
    · exact ht a ha
  · rcases hmeet k k' hk t t' h1 with ⟨a, -, -, ha, -⟩ | ⟨a, -, -, ha, -⟩
    · exact ht a ha
    · exact ht a ha

/-- **Edges of a mirror-symmetric triangulation.**  Under the hypotheses of
`signFlip_ne_of_ne`, and if each coordinate vanishes on the whole of the edges listed for it,
two edges of the reflected triangles are the same path, or the image of the open segment under
the first misses the second. -/
theorem signFlip_comp_stdFace_eq_or_ne (hq0 : ∀ k t c, 0 ≤ q k t c)
    (hinj : ∀ k, Function.Injective (q k))
    (hmeet : ∀ k k', k ≠ k' → ∀ t t', q k t = q k' t' →
      (∃ a b, a ≠ b ∧ t a = 0 ∧ t b = 0) ∨
        ∃ a b, (∀ y, q k (stdFace a y) = q k' (stdFace b y)) ∧ t a = 0 ∧ t' b = 0)
    (hJ : ∀ k c a, J k c a → ∀ t : stdSimplex ℝ (Fin 3), t a = 0 → q k t c = 0)
    (hJ' : ∀ k c t, q k t c = 0 →
      (∃ a, J k c a ∧ t a = 0) ∨ ∃ a b, a ≠ b ∧ t a = 0 ∧ t b = 0)
    (s s' : Fin 3 → ℤˣ) (k k' : ι) (a b : Fin 3) :
    (∀ y, signFlip s (q k (stdFace a y)) = signFlip s' (q k' (stdFace b y))) ∨
      ∀ y : stdSimplex ℝ (Fin 2), (∀ c, y.1 c ≠ 0) → ∀ y',
        signFlip s (q k (stdFace a y)) ≠ signFlip s' (q k' (stdFace b y')) := by
  rw [or_iff_not_imp_right]
  intro hex
  push Not at hex
  obtain ⟨y, hy, y', h⟩ := hex
  obtain ⟨h1, h2⟩ := eq_of_signFlip_eq (hq0 k _) (hq0 k' _) h
  have hone : ∀ c, (stdFace a y) c = 0 → c = a := fun c hc => by
    by_contra hca
    exact stdFace_apply_ne_zero hy hca hc
  have htwo : ¬ ∃ c d, c ≠ d ∧ (stdFace a y) c = 0 ∧ (stdFace a y) d = 0 := by
    rintro ⟨c, d, hcd, hc, hd⟩
    exact hcd ((hone c hc).trans (hone d hd).symm)
  -- the two edges are the same path of the unreflected triangles
  have hpath : ∀ z, q k (stdFace a z) = q k' (stdFace b z) := by
    by_cases hk : k = k'
    · subst hk
      have hb : b = a := hone b (by rw [hinj k h1]; exact stdFace_apply_self b y')
      subst hb
      exact fun z => rfl
    · rcases hmeet k k' hk _ _ h1 with h3 | ⟨a₀, b₀, h3, ha₀, hb₀⟩
      · exact absurd h3 htwo
      · have ha : a₀ = a := hone a₀ ha₀
        subst ha
        have h4 : stdFace b y' = stdFace b₀ y := hinj k' (h1.symm.trans (h3 y))
        have hb : b = b₀ := by
          by_contra hbb
          have h5 : (stdFace b₀ y) b = 0 := by rw [← h4]; exact stdFace_apply_self b y'
          exact stdFace_apply_ne_zero hy hbb h5
        subst hb
        exact h3
  -- the coordinates at which the reflections differ vanish along the edge
  intro z
  ext c
  rw [signFlip_apply, signFlip_apply, ← hpath z]
  by_cases hc : s c = s' c
  · rw [hc]
  · rcases hJ' k c _ (h2 c hc) with ⟨a', hJa, ha'⟩ | h3
    · have ha : a' = a := hone a' ha'
      subst ha
      rw [hJ k c a' hJa _ (stdFace_apply_self a' z), mul_zero, mul_zero]
    · exact absurd h3 htwo

/-- Changing the sign of a coordinate that vanishes on an edge of a triangle does not change
the reflected edge. -/
theorem signFlip_update_stdFace (hJ : ∀ k c a, J k c a → ∀ t : stdSimplex ℝ (Fin 3), t a = 0 →
      q k t c = 0) {k : ι} {c a : Fin 3} (h : J k c a) (s : Fin 3 → ℤˣ) (e : ℤˣ)
    (y : stdSimplex ℝ (Fin 2)) :
    signFlip (Function.update s c e) (q k (stdFace a y)) = signFlip s (q k (stdFace a y)) := by
  ext d
  rw [signFlip_apply, signFlip_apply]
  by_cases hd : d = c
  · subst hd
    rw [hJ k d a h _ (stdFace_apply_self a y), mul_zero, mul_zero]
  · rw [Function.update_of_ne hd]

end Mirror

namespace GenusTwo

/-- The height of the circle of radius `1/6` about `(1/2, 0)` over the point `x` of the axis,
and `0` where there is none. -/
noncomputable def holeArc (x : ℝ) : ℝ := Real.sqrt (1 / 36 - (x - 1 / 2) ^ 2)

/-- The height of the unit circle over the point `x` of the axis. -/
noncomputable def outerArc (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

/-- The point at the fraction `s` of the vertical segment over `x` from the hole to the unit
circle. -/
noncomputable def height (x s : ℝ) : ℝ := holeArc x + s * (outerArc x - holeArc x)

/-- The polynomial whose square root is the height of the standard surface of genus two over
the point `(x, y)` of the plane. -/
noncomputable def poly (x y : ℝ) : ℝ :=
  (1 - x ^ 2 - y ^ 2) * (((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36))

theorem holeArc_nonneg (x : ℝ) : 0 ≤ holeArc x := Real.sqrt_nonneg _

theorem holeArc_le (x : ℝ) : holeArc x ≤ 1 / 6 := by
  unfold holeArc
  rw [show (1 / 6 : ℝ) = Real.sqrt ((1 / 6) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - 1 / 2)])

theorem outerArc_sq {x : ℝ} (hx : x ^ 2 ≤ 1) : outerArc x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by linarith)

theorem half_le_outerArc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) : 1 / 2 ≤ outerArc x := by
  unfold outerArc
  rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- The square of the height of the hole, up to the correction `e ≥ 0` which vanishes exactly
over the hole. -/
theorem exists_holeArc_sq (x : ℝ) :
    ∃ e : ℝ, 0 ≤ e ∧ holeArc x ^ 2 = 1 / 36 - (x - 1 / 2) ^ 2 + e ∧ e * holeArc x = 0 ∧
      (e = 0 ↔ 1 / 3 ≤ x ∧ x ≤ 2 / 3) := by
  by_cases h : 0 ≤ 1 / 36 - (x - 1 / 2) ^ 2
  · refine ⟨0, le_refl _, ?_, zero_mul _, ?_⟩
    · rw [add_zero]; exact Real.sq_sqrt h
    · simp only [true_iff]
      constructor <;> nlinarith
  · push Not at h
    have h0 : holeArc x = 0 := Real.sqrt_eq_zero_of_nonpos h.le
    refine ⟨-(1 / 36 - (x - 1 / 2) ^ 2), by linarith, by rw [h0]; ring, by rw [h0, mul_zero], ?_⟩
    constructor
    · intro h1; linarith
    · rintro ⟨h1, h2⟩
      nlinarith

theorem holeArc_eq_zero {x : ℝ} (h : x ≤ 1 / 3 ∨ 2 / 3 ≤ x) : holeArc x = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by rcases h with h | h <;> nlinarith)

theorem holeArc_pos {x : ℝ} (h1 : 1 / 3 < x) (h2 : x < 2 / 3) : 0 < holeArc x :=
  Real.sqrt_pos.2 (by nlinarith)

section Strip

variable {x s : ℝ}

theorem height_mem (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    holeArc x ≤ height x s ∧ height x s ≤ outerArc x := by
  have hb := holeArc_le x
  have ho := half_le_outerArc h0 h1
  unfold height
  constructor <;> nlinarith

theorem height_nonneg (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ height x s :=
  (holeArc_nonneg x).trans (height_mem h0 h1 hs0 hs1).1

/-- On a vertical segment the height determines the fraction. -/
theorem height_injective (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) {s' : ℝ} (h : height x s = height x s') :
    s = s' := by
  have hb := holeArc_le x
  have ho := half_le_outerArc h0 h1
  unfold height at h
  have h2 : (s - s') * (outerArc x - holeArc x) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

theorem height_eq_zero_iff (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    height x s = 0 ↔ s = 0 ∧ holeArc x = 0 := by
  have hb0 := holeArc_nonneg x
  have hb := holeArc_le x
  have ho := half_le_outerArc h0 h1
  unfold height
  constructor
  · intro h
    have h2 : s * (outerArc x - holeArc x) = 0 := by nlinarith
    have h3 : s = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
    exact ⟨h3, by rw [h3] at h; linarith⟩
  · rintro ⟨rfl, h⟩
    rw [h]; ring

/-- The two factors of the polynomial over a point of a vertical segment. -/
theorem disc_factor (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) :
    1 - x ^ 2 - height x s ^ 2 =
      (1 - s) * (outerArc x - holeArc x) * (outerArc x + height x s) := by
  have ho := outerArc_sq (x := x) (by nlinarith)
  unfold height at *
  linear_combination -ho

theorem hole_factor (x s : ℝ) : ∃ e : ℝ, 0 ≤ e ∧ (e = 0 ↔ 1 / 3 ≤ x ∧ x ≤ 2 / 3) ∧
    (x - 1 / 2) ^ 2 + height x s ^ 2 - 1 / 36 =
      s * (outerArc x - holeArc x) * (height x s + holeArc x) + e := by
  obtain ⟨e, he0, he, -, hiff⟩ := exists_holeArc_sq x
  refine ⟨e, he0, hiff, ?_⟩
  unfold height at *
  linear_combination he

theorem poly_height_nonneg (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ poly x (height x s) := by
  obtain ⟨e, he0, -, he⟩ := hole_factor x s
  have hb0 := holeArc_nonneg x
  have hb := holeArc_le x
  have ho := half_le_outerArc h0 h1
  have hy := height_nonneg h0 h1 hs0 hs1
  unfold poly
  rw [disc_factor h0 h1, he]
  have h3 : 0 ≤ (x + 1 / 2) ^ 2 + height x s ^ 2 - 1 / 36 := by nlinarith
  have h4 : 0 ≤ s * (outerArc x - holeArc x) * (height x s + holeArc x) + e := by
    have : 0 ≤ s * (outerArc x - holeArc x) * (height x s + holeArc x) :=
      mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
    linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    (mul_nonneg h3 h4)

/-- Over a point of a vertical segment the polynomial vanishes exactly at the upper end, on the
unit circle, and at the lower end when it lies on the hole. -/
theorem poly_height_eq_zero_iff (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    poly x (height x s) = 0 ↔ s = 1 ∨ (s = 0 ∧ 1 / 3 ≤ x) := by
  obtain ⟨e, he0, hiff, he⟩ := hole_factor x s
  have hb0 := holeArc_nonneg x
  have hb := holeArc_le x
  have ho := half_le_outerArc h0 h1
  have hy := height_nonneg h0 h1 hs0 hs1
  have h3 : 0 < (x + 1 / 2) ^ 2 + height x s ^ 2 - 1 / 36 := by nlinarith
  have h5 : 0 ≤ s * (outerArc x - holeArc x) * (height x s + holeArc x) :=
    mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
  unfold poly
  rw [disc_factor h0 h1, he]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h6 | h6
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · rcases mul_eq_zero.1 h7 with h8 | h8
        · exact Or.inl (by linarith)
        · linarith
      · linarith
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · linarith
      · have he' : e = 0 := by linarith
        have h8 : s * (outerArc x - holeArc x) * (height x s + holeArc x) = 0 := by linarith
        refine Or.inr ⟨?_, (hiff.1 he').1⟩
        rcases mul_eq_zero.1 h8 with h9 | h9
        · rcases mul_eq_zero.1 h9 with h10 | h10
          · exact h10
          · linarith
        · exact ((height_eq_zero_iff h0 h1 hs0 hs1).1 (by linarith)).1
  · rintro (rfl | ⟨rfl, hx⟩)
    · simp
    · have he' : e = 0 := hiff.2 ⟨hx, h1⟩
      rw [he']
      simp

end Strip

theorem holeArc_eq_zero_imp {x : ℝ} (h : holeArc x = 0) : x ≤ 1 / 3 ∨ 2 / 3 ≤ x := by
  by_contra hc
  push Not at hc
  exact (holeArc_pos hc.1 hc.2).ne' h

section Cap

variable {t₀ t₂ : ℝ}

/-- The width function of the cap: `√((1 + x) / 3)` at `x = 1 - u² / 3`. -/
noncomputable def capWidth (u : ℝ) : ℝ := Real.sqrt ((2 - u ^ 2 / 3) / 3)

theorem capWidth_sq {u : ℝ} (hu : u ^ 2 ≤ 1) : capWidth u ^ 2 = (2 - u ^ 2 / 3) / 3 :=
  Real.sq_sqrt (by linarith)

theorem capWidth_pos {u : ℝ} (hu : u ^ 2 ≤ 1) : 0 < capWidth u :=
  Real.sqrt_pos.2 (by linarith)

theorem cap_disc_factor (h : (t₀ + t₂) ^ 2 ≤ 1) :
    1 - (1 - (t₀ + t₂) ^ 2 / 3) ^ 2 - (t₂ * capWidth (t₀ + t₂)) ^ 2 =
      capWidth (t₀ + t₂) ^ 2 * (t₀ * (t₀ + 2 * t₂)) := by
  rw [mul_pow, capWidth_sq h]
  ring

theorem poly_cap_nonneg (h0 : 0 ≤ t₀) (h2 : 0 ≤ t₂) (h : t₀ + t₂ ≤ 1) :
    0 ≤ poly (1 - (t₀ + t₂) ^ 2 / 3) (t₂ * capWidth (t₀ + t₂)) := by
  have hu : (t₀ + t₂) ^ 2 ≤ 1 := by nlinarith
  have hw := capWidth_pos hu
  unfold poly
  rw [cap_disc_factor hu]
  have hy : 0 ≤ (t₂ * capWidth (t₀ + t₂)) ^ 2 := sq_nonneg _
  refine mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg h0 (by linarith)))
    (mul_nonneg ?_ ?_) <;> nlinarith

theorem poly_cap_eq_zero_iff (h0 : 0 ≤ t₀) (h2 : 0 ≤ t₂) (h : t₀ + t₂ ≤ 1) :
    poly (1 - (t₀ + t₂) ^ 2 / 3) (t₂ * capWidth (t₀ + t₂)) = 0 ↔
      t₀ = 0 ∨ (t₀ + t₂ = 1 ∧ t₂ = 0) := by
  have hu : (t₀ + t₂) ^ 2 ≤ 1 := by nlinarith
  have hw := capWidth_pos hu
  have hy : 0 ≤ (t₂ * capWidth (t₀ + t₂)) ^ 2 := sq_nonneg _
  have h3 : 0 < (1 - (t₀ + t₂) ^ 2 / 3 + 1 / 2) ^ 2 + (t₂ * capWidth (t₀ + t₂)) ^ 2 - 1 / 36 := by
    nlinarith
  unfold poly
  rw [cap_disc_factor hu]
  constructor
  · intro hp
    rcases mul_eq_zero.1 hp with h6 | h6
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h7) hw.ne'
      · rcases mul_eq_zero.1 h7 with h8 | h8
        · exact Or.inl h8
        · exact Or.inl (by linarith)
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · linarith
      · have h8 : (t₂ * capWidth (t₀ + t₂)) ^ 2 = 0 := by nlinarith
        have h9 : t₂ = 0 := by
          rcases mul_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 h8) with h9 | h9
          · exact h9
          · exact absurd h9 hw.ne'
        have h10 : (1 - (t₀ + t₂) ^ 2) * (2 - (t₀ + t₂) ^ 2) = 0 := by
          linear_combination 9 * h7 - 9 * h8
        refine Or.inr ⟨?_, h9⟩
        rcases mul_eq_zero.1 h10 with h11 | h11
        · nlinarith
        · linarith
  · rintro (rfl | ⟨h1, rfl⟩)
    · simp
    · rw [add_zero] at h1
      rw [h1]
      norm_num

end Cap

/-! ### The four triangles of the quarter of the planar region -/

section Triangles

/-- The triangle with the vertices `(0, 0)`, `(1/3, 0)`, `(0, 1)`, in the coordinates `(x, s)`
of the vertical segments. -/
noncomputable def tri₀ (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  (t 1 / 3, height (t 1 / 3) (t 2))

/-- The triangle with the vertices `(1/3, 0)`, `(2/3, 0)`, `(0, 1)`, in the coordinates `(x, s)`
of the vertical segments. -/
noncomputable def tri₁ (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  ((t 0 + 2 * t 1) / 3, height ((t 0 + 2 * t 1) / 3) (t 2))

/-- The triangle with the vertices `(2/3, 0)`, `(2/3, 1)`, `(0, 1)`, in the coordinates `(x, s)`
of the vertical segments. -/
noncomputable def tri₂ (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  (2 * (t 0 + t 1) / 3, height (2 * (t 0 + t 1) / 3) (t 1 + t 2))

/-- The cap: the part of the unit disc with `2/3 ≤ x` and `0 ≤ y`, a triangle with the vertices
`(2/3, 0)`, `(1, 0)`, `(2/3, √5/3)` and one side on the unit circle. -/
noncomputable def cap (t : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  (1 - (t 0 + t 2) ^ 2 / 3, t 2 * capWidth (t 0 + t 2))

variable (t t' : stdSimplex ℝ (Fin 3))

theorem tri₀_bounds : 0 ≤ t 1 / 3 ∧ t 1 / 3 ≤ 1 / 3 ∧ 0 ≤ t 2 ∧ t 2 ≤ 1 := by
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  refine ⟨?_, ?_, h0 2, ?_⟩ <;> linarith [h0 0, h0 1, h0 2]

theorem tri₁_bounds :
    0 ≤ (t 0 + 2 * t 1) / 3 ∧ (t 0 + 2 * t 1) / 3 ≤ 2 / 3 ∧ 0 ≤ t 2 ∧ t 2 ≤ 1 := by
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  refine ⟨?_, ?_, h0 2, ?_⟩ <;> linarith [h0 0, h0 1, h0 2]

theorem tri₂_bounds :
    0 ≤ 2 * (t 0 + t 1) / 3 ∧ 2 * (t 0 + t 1) / 3 ≤ 2 / 3 ∧ 0 ≤ t 1 + t 2 ∧ t 1 + t 2 ≤ 1 := by
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h0 0, h0 1, h0 2]

theorem cap_bounds : 0 ≤ t 0 ∧ 0 ≤ t 2 ∧ t 0 + t 2 ≤ 1 ∧ (t 0 + t 2) ^ 2 ≤ 1 := by
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  refine ⟨h0 0, h0 2, by linarith [h0 1], by nlinarith [h0 0, h0 1, h0 2]⟩

/-- The points of the four triangles have non-negative coordinates, and the polynomial is
non-negative at them. -/
theorem tri₀_nonneg : 0 ≤ (tri₀ t).1 ∧ 0 ≤ (tri₀ t).2 ∧ 0 ≤ poly (tri₀ t).1 (tri₀ t).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₀_bounds t
  have h5 : t 1 / 3 ≤ 2 / 3 := by linarith
  exact ⟨h1, height_nonneg h1 h5 h3 h4, poly_height_nonneg h1 h5 h3 h4⟩

theorem tri₁_nonneg : 0 ≤ (tri₁ t).1 ∧ 0 ≤ (tri₁ t).2 ∧ 0 ≤ poly (tri₁ t).1 (tri₁ t).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₁_bounds t
  exact ⟨h1, height_nonneg h1 h2 h3 h4, poly_height_nonneg h1 h2 h3 h4⟩

theorem tri₂_nonneg : 0 ≤ (tri₂ t).1 ∧ 0 ≤ (tri₂ t).2 ∧ 0 ≤ poly (tri₂ t).1 (tri₂ t).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₂_bounds t
  exact ⟨h1, height_nonneg h1 h2 h3 h4, poly_height_nonneg h1 h2 h3 h4⟩

theorem cap_nonneg : 0 ≤ (cap t).1 ∧ 0 ≤ (cap t).2 ∧ 0 ≤ poly (cap t).1 (cap t).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := cap_bounds t
  exact ⟨by show 0 ≤ 1 - (t 0 + t 2) ^ 2 / 3; linarith,
    mul_nonneg h2 (capWidth_pos h4).le, poly_cap_nonneg h1 h2 h3⟩

theorem two_thirds_le_cap : 2 / 3 ≤ (cap t).1 := by
  obtain ⟨-, -, -, h4⟩ := cap_bounds t
  show 2 / 3 ≤ 1 - (t 0 + t 2) ^ 2 / 3
  linarith

/-! Injectivity. -/

theorem injective_tri₀ : Function.Injective tri₀ := by
  intro t t' h
  obtain ⟨h1, h2, -, -⟩ := tri₀_bounds t
  have hx : t 1 / 3 = t' 1 / 3 := congrArg Prod.fst h
  have hy : height (t 1 / 3) (t 2) = height (t' 1 / 3) (t' 2) := congrArg Prod.snd h
  rw [← hx] at hy
  exact stdSimplex_three_ext (by linarith) (height_injective h1 (by linarith) hy)

theorem injective_tri₁ : Function.Injective tri₁ := by
  intro t t' h
  obtain ⟨h1, h2, -, -⟩ := tri₁_bounds t
  have hx : (t 0 + 2 * t 1) / 3 = (t' 0 + 2 * t' 1) / 3 := congrArg Prod.fst h
  have hy : height ((t 0 + 2 * t 1) / 3) (t 2) = height ((t' 0 + 2 * t' 1) / 3) (t' 2) :=
    congrArg Prod.snd h
  rw [← hx] at hy
  have h3 := height_injective h1 h2 hy
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  exact stdSimplex_three_ext (by linarith) h3

theorem injective_tri₂ : Function.Injective tri₂ := by
  intro t t' h
  obtain ⟨h1, h2, -, -⟩ := tri₂_bounds t
  have hx : 2 * (t 0 + t 1) / 3 = 2 * (t' 0 + t' 1) / 3 := congrArg Prod.fst h
  have hy : height (2 * (t 0 + t 1) / 3) (t 1 + t 2) =
      height (2 * (t' 0 + t' 1) / 3) (t' 1 + t' 2) := congrArg Prod.snd h
  rw [← hx] at hy
  have h3 := height_injective h1 h2 hy
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  exact stdSimplex_three_ext (by linarith) (by linarith)

theorem injective_cap : Function.Injective cap := by
  intro t t' h
  obtain ⟨h1, h2, h3, h4⟩ := cap_bounds t
  obtain ⟨h1', h2', h3', h4'⟩ := cap_bounds t'
  have hx : 1 - (t 0 + t 2) ^ 2 / 3 = 1 - (t' 0 + t' 2) ^ 2 / 3 := congrArg Prod.fst h
  have hy : t 2 * capWidth (t 0 + t 2) = t' 2 * capWidth (t' 0 + t' 2) := congrArg Prod.snd h
  have hu : t 0 + t 2 = t' 0 + t' 2 := by
    have h5 : (t 0 + t 2 - (t' 0 + t' 2)) * (t 0 + t 2 + (t' 0 + t' 2)) = 0 := by nlinarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · nlinarith
  rw [← hu] at hy
  have h7 : t 2 = t' 2 := mul_right_cancel₀ (capWidth_pos h4).ne' hy
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  exact stdSimplex_three_ext (by linarith) h7

/-! Where the coordinates and the polynomial vanish. -/

theorem tri₀_fst_eq_zero_iff : (tri₀ t).1 = 0 ↔ t 1 = 0 := by
  show t 1 / 3 = 0 ↔ t 1 = 0
  constructor <;> intro h <;> linarith

theorem tri₀_snd_eq_zero_iff : (tri₀ t).2 = 0 ↔ t 2 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₀_bounds t
  show height (t 1 / 3) (t 2) = 0 ↔ t 2 = 0
  rw [height_eq_zero_iff h1 (by linarith) h3 h4]
  exact ⟨fun h => h.1, fun h => ⟨h, holeArc_eq_zero (Or.inl h2)⟩⟩

theorem tri₀_poly_eq_zero (h : poly (tri₀ t).1 (tri₀ t).2 = 0) :
    ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₀_bounds t
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  rcases (poly_height_eq_zero_iff h1 (by linarith) h3 h4).1 h with h5 | ⟨h5, h6⟩
  · exact ⟨0, 1, by decide, by linarith [h0 0, h0 1], by linarith [h0 0, h0 1]⟩
  · exact ⟨0, 2, by decide, by linarith [h0 0, h0 1], h5⟩

theorem tri₁_fst_eq_zero (h : (tri₁ t).1 = 0) : ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  have h0 := stdSimplex.zero_le t
  have h' : (t 0 + 2 * t 1) / 3 = 0 := h
  exact ⟨0, 1, by decide, by linarith [h0 0, h0 1], by linarith [h0 0, h0 1]⟩

theorem tri₁_snd_eq_zero (h : (tri₁ t).2 = 0) : ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₁_bounds t
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  obtain ⟨h5, h6⟩ := (height_eq_zero_iff h1 h2 h3 h4).1 h
  rcases holeArc_eq_zero_imp h6 with h7 | h7
  · exact ⟨1, 2, by decide, by linarith [h0 0, h0 1], h5⟩
  · exact ⟨0, 2, by decide, by linarith [h0 0, h0 1], h5⟩

theorem tri₁_poly_eq_zero_of (h : t 2 = 0) : poly (tri₁ t).1 (tri₁ t).2 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₁_bounds t
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  exact (poly_height_eq_zero_iff h1 h2 h3 h4).2 (Or.inr ⟨h, by linarith [h0 0, h0 1]⟩)

theorem tri₁_poly_eq_zero (h : poly (tri₁ t).1 (tri₁ t).2 = 0) :
    t 2 = 0 ∨ ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₁_bounds t
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  rcases (poly_height_eq_zero_iff h1 h2 h3 h4).1 h with h5 | ⟨h5, -⟩
  · exact Or.inr ⟨0, 1, by decide, by linarith [h0 0, h0 1], by linarith [h0 0, h0 1]⟩
  · exact Or.inl h5

theorem tri₂_fst_eq_zero (h : (tri₂ t).1 = 0) : ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  have h0 := stdSimplex.zero_le t
  have h' : 2 * (t 0 + t 1) / 3 = 0 := h
  exact ⟨0, 1, by decide, by linarith [h0 0, h0 1], by linarith [h0 0, h0 1]⟩

theorem tri₂_snd_eq_zero (h : (tri₂ t).2 = 0) : ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₂_bounds t
  have h0 := stdSimplex.zero_le t
  obtain ⟨h5, -⟩ := (height_eq_zero_iff h1 h2 h3 h4).1 h
  exact ⟨1, 2, by decide, by linarith [h0 1, h0 2], by linarith [h0 1, h0 2]⟩

theorem tri₂_poly_eq_zero_of (h : t 0 = 0) : poly (tri₂ t).1 (tri₂ t).2 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₂_bounds t
  have hs := stdSimplex_three_sum t
  exact (poly_height_eq_zero_iff h1 h2 h3 h4).2 (Or.inl (by linarith))

theorem tri₂_poly_eq_zero (h : poly (tri₂ t).1 (tri₂ t).2 = 0) :
    t 0 = 0 ∨ ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₂_bounds t
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  rcases (poly_height_eq_zero_iff h1 h2 h3 h4).1 h with h5 | ⟨h5, -⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨1, 2, by decide, by linarith [h0 1, h0 2], by linarith [h0 1, h0 2]⟩

theorem cap_snd_eq_zero_iff : (cap t).2 = 0 ↔ t 2 = 0 := by
  obtain ⟨-, -, -, h4⟩ := cap_bounds t
  show t 2 * capWidth (t 0 + t 2) = 0 ↔ t 2 = 0
  rw [mul_eq_zero]
  exact ⟨fun h => h.resolve_right (capWidth_pos h4).ne', Or.inl⟩

theorem cap_poly_eq_zero_of (h : t 0 = 0) : poly (cap t).1 (cap t).2 = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := cap_bounds t
  exact (poly_cap_eq_zero_iff h1 h2 h3).2 (Or.inl h)

theorem cap_poly_eq_zero (h : poly (cap t).1 (cap t).2 = 0) :
    t 0 = 0 ∨ ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := cap_bounds t
  have hs := stdSimplex_three_sum t
  rcases (poly_cap_eq_zero_iff h1 h2 h3).1 h with h5 | ⟨h5, h6⟩
  · exact Or.inl h5
  · exact Or.inr ⟨1, 2, by decide, by linarith, h6⟩

/-! Common points of two triangles. -/

variable {t t'}

theorem tri₀_eq_tri₁ (h : tri₀ t = tri₁ t') : t 0 = 0 ∧ t' 1 = 0 := by
  obtain ⟨h1, h2, -, -⟩ := tri₀_bounds t
  have hx : t 1 / 3 = (t' 0 + 2 * t' 1) / 3 := congrArg Prod.fst h
  have hy : height (t 1 / 3) (t 2) = height ((t' 0 + 2 * t' 1) / 3) (t' 2) := congrArg Prod.snd h
  rw [← hx] at hy
  have h3 := height_injective h1 (by linarith) hy
  have h0 := stdSimplex.zero_le t
  have h0' := stdSimplex.zero_le t'
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  constructor <;> linarith [h0 0, h0' 1]

theorem tri₁_eq_tri₂ (h : tri₁ t = tri₂ t') : t 0 = 0 ∧ t' 1 = 0 := by
  obtain ⟨h1, h2, -, -⟩ := tri₁_bounds t
  have hx : (t 0 + 2 * t 1) / 3 = 2 * (t' 0 + t' 1) / 3 := congrArg Prod.fst h
  have hy : height ((t 0 + 2 * t 1) / 3) (t 2) = height (2 * (t' 0 + t' 1) / 3) (t' 1 + t' 2) :=
    congrArg Prod.snd h
  rw [← hx] at hy
  have h3 := height_injective h1 h2 hy
  have h0 := stdSimplex.zero_le t
  have h0' := stdSimplex.zero_le t'
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  constructor <;> linarith [h0 0, h0' 1]

theorem tri₀_eq_tri₂ (h : tri₀ t = tri₂ t') :
    (t 0 = 0 ∧ t 1 = 0) ∧ (t' 0 = 0 ∧ t' 1 = 0) := by
  obtain ⟨h1, h2, -, -⟩ := tri₀_bounds t
  have hx : t 1 / 3 = 2 * (t' 0 + t' 1) / 3 := congrArg Prod.fst h
  have hy : height (t 1 / 3) (t 2) = height (2 * (t' 0 + t' 1) / 3) (t' 1 + t' 2) :=
    congrArg Prod.snd h
  rw [← hx] at hy
  have h3 := height_injective h1 (by linarith) hy
  have h0 := stdSimplex.zero_le t
  have h0' := stdSimplex.zero_le t'
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h0 0, h0 1, h0 2, h0' 0, h0' 1, h0' 2]

theorem tri₀_ne_cap : tri₀ t ≠ cap t' := by
  intro h
  obtain ⟨-, h2, -, -⟩ := tri₀_bounds t
  have h3 := two_thirds_le_cap t'
  rw [← h] at h3
  have h4 : (tri₀ t).1 = t 1 / 3 := rfl
  linarith

theorem tri₁_eq_cap (h : tri₁ t = cap t') :
    (t 0 = 0 ∧ t 2 = 0) ∧ (t' 1 = 0 ∧ t' 2 = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₁_bounds t
  obtain ⟨h1', h2', h3', h4'⟩ := cap_bounds t'
  have h5 := two_thirds_le_cap t'
  rw [← h] at h5
  have h6 : (tri₁ t).1 = (t 0 + 2 * t 1) / 3 := rfl
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  have ht0 : t 0 = 0 := by linarith [h0 0, h0 1, h0 2]
  have ht2 : t 2 = 0 := by linarith [h0 0, h0 1, h0 2]
  have hx : (t 0 + 2 * t 1) / 3 = 1 - (t' 0 + t' 2) ^ 2 / 3 := congrArg Prod.fst h
  have hy : height ((t 0 + 2 * t 1) / 3) (t 2) = t' 2 * capWidth (t' 0 + t' 2) :=
    congrArg Prod.snd h
  have hx2 : (t 0 + 2 * t 1) / 3 = 2 / 3 := by linarith
  have hu : t' 0 + t' 2 = 1 := by nlinarith
  rw [hx2, ht2] at hy
  have hy0 : height (2 / 3) 0 = 0 := by
    unfold height
    rw [holeArc_eq_zero (Or.inr (le_refl _))]
    ring
  rw [hy0] at hy
  have ht2' : t' 2 = 0 := (mul_eq_zero.1 hy.symm).resolve_right (capWidth_pos h4').ne'
  exact ⟨⟨ht0, ht2⟩, by linarith, ht2'⟩

theorem tri₂_eq_cap (h : tri₂ t = cap t') : t 2 = 0 ∧ t' 1 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := tri₂_bounds t
  obtain ⟨h1', h2', h3', h4'⟩ := cap_bounds t'
  have h5 := two_thirds_le_cap t'
  rw [← h] at h5
  have h6 : (tri₂ t).1 = 2 * (t 0 + t 1) / 3 := rfl
  have h0 := stdSimplex.zero_le t
  have hs := stdSimplex_three_sum t
  have hs' := stdSimplex_three_sum t'
  have ht2 : t 2 = 0 := by linarith [h0 0, h0 1, h0 2]
  have hx : 2 * (t 0 + t 1) / 3 = 1 - (t' 0 + t' 2) ^ 2 / 3 := congrArg Prod.fst h
  have hu : t' 0 + t' 2 = 1 := by nlinarith
  exact ⟨ht2, by linarith⟩

/-! Common edges. -/

theorem tri₀_stdFace_zero (y : stdSimplex ℝ (Fin 2)) :
    tri₀ (stdFace 0 y) = tri₁ (stdFace 1 y) := by
  obtain ⟨-, h1, h2⟩ := stdFace_zero_coords y
  obtain ⟨h3, h4, h5⟩ := stdFace_one_coords y
  unfold tri₀ tri₁
  rw [h1, h2, h3, h4, h5, mul_zero, add_zero]

theorem tri₁_stdFace_zero (y : stdSimplex ℝ (Fin 2)) :
    tri₁ (stdFace 0 y) = tri₂ (stdFace 1 y) := by
  obtain ⟨h0, h1, h2⟩ := stdFace_zero_coords y
  obtain ⟨h3, h4, h5⟩ := stdFace_one_coords y
  unfold tri₁ tri₂
  rw [h0, h1, h2, h3, h4, h5, zero_add, zero_add, add_zero]

theorem tri₂_stdFace_two (y : stdSimplex ℝ (Fin 2)) :
    tri₂ (stdFace 2 y) = cap (stdFace 1 y) := by
  obtain ⟨h0, h1, h2⟩ := stdFace_two_coords y
  obtain ⟨h3, h4, h5⟩ := stdFace_one_coords y
  have hy := stdSimplex.add_eq_one y
  unfold tri₂ cap
  rw [h0, h1, h2, h3, h5, hy, add_zero]
  have e1 : (2 * 1 / 3 : ℝ) = 2 / 3 := by norm_num
  have e2 : (1 - 1 ^ 2 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [e1, e2]
  congr 1
  unfold height capWidth outerArc
  rw [holeArc_eq_zero (Or.inr (le_refl _))]
  norm_num

/-! The triangles cover the quarter of the planar region. -/

/-- A point of the closed first quadrant at which the polynomial is non-negative lies in the
unit disc and outside the open hole. -/
theorem disc_nonneg_of_poly_nonneg {x y : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ poly x y) :
    0 ≤ 1 - x ^ 2 - y ^ 2 ∧ 0 ≤ (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by
  have h0 : 0 < (x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by nlinarith [sq_nonneg y]
  have key : (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 < 0 → 0 < 1 - x ^ 2 - y ^ 2 := by
    intro h
    nlinarith [sq_nonneg y, sq_nonneg (x - 1 / 2)]
  unfold poly at hp
  by_contra hc
  rw [not_and_or, not_le, not_le] at hc
  rcases hc with hc | hc
  · have h1 : 0 ≤ (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by
      by_contra h2
      linarith [key (not_le.1 h2)]
    have h3 : 0 ≤ ((x + 1 / 2) ^ 2 + y ^ 2 - 1 / 36) * ((x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36) :=
      mul_nonneg h0.le h1
    have h4 : 0 < (x - 1 / 2) ^ 2 + y ^ 2 - 1 / 36 := by
      rcases h1.eq_or_lt with h5 | h5
      · rw [← h5, mul_zero, mul_zero] at hp
        nlinarith [sq_nonneg y, sq_nonneg (x - 1 / 2)]
      · exact h5
    nlinarith [mul_pos h0 h4]
  · have h1 := key hc
    nlinarith [mul_pos h1 h0]

theorem exists_triangle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ poly x y) :
    (∃ t, tri₀ t = (x, y)) ∨ (∃ t, tri₁ t = (x, y)) ∨ (∃ t, tri₂ t = (x, y)) ∨
      ∃ t, cap t = (x, y) := by
  obtain ⟨hd, hh⟩ := disc_nonneg_of_poly_nonneg hx hp
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hyo : y ≤ outerArc x :=
    (Real.le_sqrt hy (by nlinarith [sq_nonneg y])).2 (by linarith)
  have hby : holeArc x ≤ y := Real.sqrt_le_iff.2 ⟨hy, by linarith⟩
  by_cases hx2 : x ≤ 2 / 3
  · -- the strip
    have hb := holeArc_le x
    have ho := half_le_outerArc hx hx2
    have hob : 0 < outerArc x - holeArc x := by linarith
    set s := (y - holeArc x) / (outerArc x - holeArc x) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hob.le
    have hs1 : s ≤ 1 := (div_le_one hob).2 (by linarith)
    have hys : height x s = y := by
      unfold height
      rw [hs]
      field_simp
      ring
    by_cases h1 : 3 * x + s ≤ 1
    · obtain ⟨t, ht1, ht2⟩ := exists_stdSimplex_three (p := 3 * x) (q := s) (by linarith) hs0 h1
      refine Or.inl ⟨t, ?_⟩
      unfold tri₀
      rw [ht1, ht2, mul_div_cancel_left₀ x (by norm_num : (3 : ℝ) ≠ 0), hys]
    · by_cases h2 : 3 / 2 * x + s ≤ 1
      · obtain ⟨t, ht1, ht2⟩ := exists_stdSimplex_three (p := 3 * x + s - 1) (q := s)
          (by linarith) hs0 (by linarith)
        have hsum := stdSimplex_three_sum t
        have hxe : (t 0 + 2 * t 1) / 3 = x := by rw [ht1] at hsum ⊢; linarith
        refine Or.inr (Or.inl ⟨t, ?_⟩)
        unfold tri₁
        rw [hxe, ht2, hys]
      · obtain ⟨t, ht1, ht2⟩ := exists_stdSimplex_three (p := s - 1 + 3 / 2 * x)
          (q := 1 - 3 / 2 * x) (by linarith) (by linarith) (by linarith)
        have hsum := stdSimplex_three_sum t
        have hxe : 2 * (t 0 + t 1) / 3 = x := by linarith
        have hse : t 1 + t 2 = s := by linarith
        refine Or.inr (Or.inr (Or.inl ⟨t, ?_⟩))
        unfold tri₂
        rw [hxe, hse, hys]
  · -- the cap
    push Not at hx2
    set u := Real.sqrt (3 * (1 - x)) with hu
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = 3 * (1 - x) := Real.sq_sqrt (by linarith)
    have hu1 : u ≤ 1 := by nlinarith
    have hule : u ^ 2 ≤ 1 := by nlinarith
    have hw := capWidth_pos hule
    have hw2 := capWidth_sq hule
    have hyw : y / capWidth u ≤ u := by
      rw [div_le_iff₀ hw]
      have h3 : y ^ 2 ≤ (u * capWidth u) ^ 2 := by
        rw [mul_pow, hw2, hu2]
        nlinarith
      exact abs_le_of_sq_le_sq' h3 (mul_nonneg hu0 hw.le) |>.2
    obtain ⟨t, ht1, ht2⟩ := exists_stdSimplex_three (p := 1 - u) (q := y / capWidth u)
      (by linarith) (div_nonneg hy hw.le) (by linarith)
    have hsum := stdSimplex_three_sum t
    have hue : t 0 + t 2 = u := by linarith
    refine Or.inr (Or.inr (Or.inr ⟨t, ?_⟩))
    unfold cap
    rw [hue, ht2, hu2, div_mul_cancel₀ y hw.ne']
    congr 1
    ring

end Triangles

/-! ### The triangles of the standard surface of genus two -/

/-- The point of the upper sheet of the standard surface of genus two over a point of the
plane. -/
noncomputable def lift (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2, Real.sqrt (poly p.1 p.2)]

theorem lift_injective : Function.Injective lift := fun _ _ h =>
  Prod.ext (congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w : Fin 3 → ℝ)) h) 0)
    (congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w : Fin 3 → ℝ)) h) 1)

theorem continuous_height : Continuous fun p : ℝ × ℝ => height p.1 p.2 := by
  unfold height holeArc outerArc
  fun_prop

theorem continuous_lift : Continuous lift := by
  unfold lift
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  fin_cases c
  · exact continuous_fst
  · exact continuous_snd
  · show Continuous fun p : ℝ × ℝ => Real.sqrt (poly p.1 p.2)
    unfold poly
    fun_prop

/-- The four triangles of the quarter of the planar region. -/
noncomputable def planar (k : Fin 4) : stdSimplex ℝ (Fin 3) → ℝ × ℝ :=
  ![tri₀, tri₁, tri₂, cap] k

theorem continuous_planar (k : Fin 4) : Continuous (planar k) := by
  have hc : ∀ a : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  fin_cases k
  · exact ((hc 1).div_const 3).prodMk
      (continuous_height.comp (((hc 1).div_const 3).prodMk (hc 2)))
  · exact ((((hc 0).add (continuous_const.mul (hc 1))).div_const 3)).prodMk
      (continuous_height.comp
        ((((hc 0).add (continuous_const.mul (hc 1))).div_const 3).prodMk (hc 2)))
  · exact ((continuous_const.mul ((hc 0).add (hc 1))).div_const 3).prodMk
      (continuous_height.comp
        (((continuous_const.mul ((hc 0).add (hc 1))).div_const 3).prodMk ((hc 1).add (hc 2))))
  · refine (continuous_const.sub ((((hc 0).add (hc 2)).pow 2).div_const 3)).prodMk ?_
    refine (hc 2).mul ?_
    show Continuous fun t : stdSimplex ℝ (Fin 3) => capWidth (t 0 + t 2)
    unfold capWidth
    exact Real.continuous_sqrt.comp (((continuous_const.sub
      ((((hc 0).add (hc 2)).pow 2).div_const 3))).div_const 3)

theorem planar_nonneg (k : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    0 ≤ (planar k t).1 ∧ 0 ≤ (planar k t).2 ∧ 0 ≤ poly (planar k t).1 (planar k t).2 := by
  fin_cases k
  · exact tri₀_nonneg t
  · exact tri₁_nonneg t
  · exact tri₂_nonneg t
  · exact cap_nonneg t

theorem injective_planar (k : Fin 4) : Function.Injective (planar k) := by
  fin_cases k
  · exact injective_tri₀
  · exact injective_tri₁
  · exact injective_tri₂
  · exact injective_cap

/-- The coordinate `c` vanishes on the side `a` of the `k`-th triangle: the side lies in a
coordinate plane. -/
def MirrorSide (k : Fin 4) (c a : Fin 3) : Prop :=
  (k = 0 ∧ c = 0 ∧ a = 1) ∨ (k = 0 ∧ c = 1 ∧ a = 2) ∨ (k = 1 ∧ c = 2 ∧ a = 2) ∨
    (k = 2 ∧ c = 2 ∧ a = 0) ∨ (k = 3 ∧ c = 1 ∧ a = 2) ∨ (k = 3 ∧ c = 2 ∧ a = 0)

theorem lift_nonneg (k : Fin 4) (t : stdSimplex ℝ (Fin 3)) (c : Fin 3) :
    0 ≤ lift (planar k t) c := by
  obtain ⟨h1, h2, -⟩ := planar_nonneg k t
  fin_cases c
  · exact h1
  · exact h2
  · exact Real.sqrt_nonneg _

theorem lift_eq_zero_of_mirrorSide {k : Fin 4} {c a : Fin 3} (h : MirrorSide k c a)
    (t : stdSimplex ℝ (Fin 3)) (ht : t a = 0) : lift (planar k t) c = 0 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact (tri₀_fst_eq_zero_iff t).2 ht
  · exact (tri₀_snd_eq_zero_iff t).2 ht
  · show Real.sqrt (poly (tri₁ t).1 (tri₁ t).2) = 0
    rw [tri₁_poly_eq_zero_of t ht, Real.sqrt_zero]
  · show Real.sqrt (poly (tri₂ t).1 (tri₂ t).2) = 0
    rw [tri₂_poly_eq_zero_of t ht, Real.sqrt_zero]
  · exact (cap_snd_eq_zero_iff t).2 ht
  · show Real.sqrt (poly (cap t).1 (cap t).2) = 0
    rw [cap_poly_eq_zero_of t ht, Real.sqrt_zero]

theorem mirrorSide_of_lift_eq_zero (k : Fin 4) (c : Fin 3) (t : stdSimplex ℝ (Fin 3))
    (h : lift (planar k t) c = 0) :
    (∃ a, MirrorSide k c a ∧ t a = 0) ∨ ∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  have hp : c = 2 → poly (planar k t).1 (planar k t).2 = 0 := by
    rintro rfl
    exact (Real.sqrt_eq_zero (planar_nonneg k t).2.2).1 h
  fin_cases k <;> fin_cases c
  · exact Or.inl ⟨1, Or.inl ⟨rfl, rfl, rfl⟩, (tri₀_fst_eq_zero_iff t).1 h⟩
  · exact Or.inl ⟨2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), (tri₀_snd_eq_zero_iff t).1 h⟩
  · exact Or.inr (tri₀_poly_eq_zero t (hp rfl))
  · exact Or.inr (tri₁_fst_eq_zero t h)
  · exact Or.inr (tri₁_snd_eq_zero t h)
  · exact (tri₁_poly_eq_zero t (hp rfl)).imp
      (fun h2 => ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), h2⟩) id
  · exact Or.inr (tri₂_fst_eq_zero t h)
  · exact Or.inr (tri₂_snd_eq_zero t h)
  · exact (tri₂_poly_eq_zero t (hp rfl)).imp
      (fun h2 => ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))), h2⟩) id
  · have h1 := two_thirds_le_cap t
    have h2 : (cap t).1 = 0 := h
    linarith
  · exact Or.inl ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))),
      (cap_snd_eq_zero_iff t).1 h⟩
  · exact (cap_poly_eq_zero t (hp rfl)).imp
      (fun h2 => ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))), h2⟩) id

/-- A common point of two different triangles is a vertex of the first, or lies on a common
side. -/
theorem planar_meet (k k' : Fin 4) (hk : k ≠ k') (t t' : stdSimplex ℝ (Fin 3))
    (h : lift (planar k t) = lift (planar k' t')) :
    (∃ a b : Fin 3, a ≠ b ∧ t a = 0 ∧ t b = 0) ∨
      ∃ a b, (∀ y, lift (planar k (stdFace a y)) = lift (planar k' (stdFace b y))) ∧
        t a = 0 ∧ t' b = 0 := by
  have h' := lift_injective h
  fin_cases k <;> fin_cases k'
  · exact absurd rfl hk
  · obtain ⟨h1, h2⟩ := tri₀_eq_tri₁ h'
    exact Or.inr ⟨0, 1, fun y => congrArg lift (tri₀_stdFace_zero y), h1, h2⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := tri₀_eq_tri₂ h'
    exact Or.inl ⟨0, 1, by decide, h1, h2⟩
  · exact absurd h' tri₀_ne_cap
  · obtain ⟨h1, h2⟩ := tri₀_eq_tri₁ h'.symm
    exact Or.inr ⟨1, 0, fun y => (congrArg lift (tri₀_stdFace_zero y)).symm, h2, h1⟩
  · exact absurd rfl hk
  · obtain ⟨h1, h2⟩ := tri₁_eq_tri₂ h'
    exact Or.inr ⟨0, 1, fun y => congrArg lift (tri₁_stdFace_zero y), h1, h2⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := tri₁_eq_cap h'
    exact Or.inl ⟨0, 2, by decide, h1, h2⟩
  · obtain ⟨-, h1, h2⟩ := tri₀_eq_tri₂ h'.symm
    exact Or.inl ⟨0, 1, by decide, h1, h2⟩
  · obtain ⟨h1, h2⟩ := tri₁_eq_tri₂ h'.symm
    exact Or.inr ⟨1, 0, fun y => (congrArg lift (tri₁_stdFace_zero y)).symm, h2, h1⟩
  · exact absurd rfl hk
  · obtain ⟨h1, h2⟩ := tri₂_eq_cap h'
    exact Or.inr ⟨2, 1, fun y => congrArg lift (tri₂_stdFace_two y), h1, h2⟩
  · exact absurd h'.symm tri₀_ne_cap
  · obtain ⟨-, h1, h2⟩ := tri₁_eq_cap h'.symm
    exact Or.inl ⟨1, 2, by decide, h1, h2⟩
  · obtain ⟨h1, h2⟩ := tri₂_eq_cap h'.symm
    exact Or.inr ⟨1, 2, fun y => (congrArg lift (tri₂_stdFace_two y)).symm, h2, h1⟩
  · exact absurd rfl hk

/-- Membership in the standard surface of genus two, in terms of the polynomial. -/
theorem mem_standard_two_iff_poly (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ Surface.standard 2 ↔ v 2 ^ 2 = poly (v 0) (v 1) := by
  unfold Surface.standard poly
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_two]
  norm_num

theorem poly_signed (e e' : ℤˣ) (x y : ℝ) :
    poly (((e : ℤ) : ℝ) * x) (((e' : ℤ) : ℝ) * y) = poly x y := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    (unfold poly; push_cast; ring)

/-! ### The vertices -/

/-- The vertices of the four triangles of the quarter of the standard surface of genus two in
the closed positive octant: in the plane `z = 0` they are `(1/3, 0)`, `(2/3, 0)`, `(1, 0)`,
`(2/3, √5/3)` and `(0, 1)`, and the point `(0, 0, 2/9)` lies over the origin. -/
noncomputable def vertexPoint (k : Fin 4) (a : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  ![![!₂[0, 0, 2 / 9], !₂[1 / 3, 0, 0], !₂[0, 1, 0]],
    ![!₂[1 / 3, 0, 0], !₂[2 / 3, 0, 0], !₂[0, 1, 0]],
    ![!₂[2 / 3, 0, 0], !₂[2 / 3, Real.sqrt 5 / 3, 0], !₂[0, 1, 0]],
    ![!₂[2 / 3, 0, 0], !₂[1, 0, 0], !₂[2 / 3, Real.sqrt 5 / 3, 0]]] k a

theorem sqrt_five_ninths : Real.sqrt (5 / 9) = Real.sqrt 5 / 3 := by
  rw [show (5 / 9 : ℝ) = 5 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

theorem outerArc_zero : outerArc 0 = 1 := by
  unfold outerArc; norm_num

theorem outerArc_two_thirds : outerArc (2 / 3) = Real.sqrt 5 / 3 := by
  unfold outerArc
  rw [← sqrt_five_ninths]
  norm_num

theorem capWidth_one : capWidth 1 = Real.sqrt 5 / 3 := by
  unfold capWidth
  rw [← sqrt_five_ninths]
  norm_num

theorem sqrt_poly_zero_zero : Real.sqrt (poly 0 0) = 2 / 9 := by
  rw [show poly 0 0 = (2 / 9) ^ 2 by unfold poly; norm_num, Real.sqrt_sq (by norm_num)]

theorem lift_of_poly_eq_zero {x y : ℝ} (h : poly x y = 0) : lift (x, y) = !₂[x, y, 0] := by
  unfold lift
  rw [h, Real.sqrt_zero]

theorem vertex_apply (a b : Fin 3) :
    (stdSimplex.vertex a : stdSimplex ℝ (Fin 3)) b = if b = a then 1 else 0 := by
  show (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b = _
  rw [Pi.single_apply]

/-- The planar vertices of the four triangles. -/
theorem planar_vertex (k : Fin 4) (a : Fin 3) :
    planar k (stdSimplex.vertex a) =
      ![![((0 : ℝ), (0 : ℝ)), (1 / 3, 0), (0, 1)], ![(1 / 3, 0), (2 / 3, 0), (0, 1)],
        ![(2 / 3, 0), (2 / 3, Real.sqrt 5 / 3), (0, 1)],
        ![(2 / 3, 0), (1, 0), (2 / 3, Real.sqrt 5 / 3)]] k a := by
  have hO : holeArc 0 = 0 := holeArc_eq_zero (Or.inl (by norm_num))
  have hM : holeArc 3⁻¹ = 0 := holeArc_eq_zero (Or.inl (by norm_num))
  have hB : holeArc (2 / 3) = 0 := holeArc_eq_zero (Or.inr le_rfl)
  fin_cases k <;> fin_cases a
  · show tri₀ _ = ((0 : ℝ), (0 : ℝ))
    simp [tri₀, height, vertex_apply, hO]
  · show tri₀ _ = ((1 / 3 : ℝ), (0 : ℝ))
    simp [tri₀, height, vertex_apply, hM]
  · show tri₀ _ = ((0 : ℝ), (1 : ℝ))
    simp [tri₀, height, vertex_apply, hO, outerArc_zero]
  · show tri₁ _ = ((1 / 3 : ℝ), (0 : ℝ))
    simp [tri₁, height, vertex_apply, hM]
  · show tri₁ _ = ((2 / 3 : ℝ), (0 : ℝ))
    simp [tri₁, height, vertex_apply, hB]
  · show tri₁ _ = ((0 : ℝ), (1 : ℝ))
    simp [tri₁, height, vertex_apply, hO, outerArc_zero]
  · show tri₂ _ = ((2 / 3 : ℝ), (0 : ℝ))
    simp [tri₂, height, vertex_apply, hB]
  · show tri₂ _ = ((2 / 3 : ℝ), Real.sqrt 5 / 3)
    simp [tri₂, height, vertex_apply, hB, outerArc_two_thirds]
  · show tri₂ _ = ((0 : ℝ), (1 : ℝ))
    simp [tri₂, height, vertex_apply, hO, outerArc_zero]
  · show cap _ = ((2 / 3 : ℝ), (0 : ℝ))
    simp [cap, vertex_apply]
    norm_num
  · show cap _ = ((1 : ℝ), (0 : ℝ))
    simp [cap, vertex_apply]
  · show cap _ = ((2 / 3 : ℝ), Real.sqrt 5 / 3)
    simp [cap, vertex_apply, capWidth_one]
    norm_num

/-- The vertices of the four triangles of the quarter of the surface. -/
theorem lift_planar_vertex (k : Fin 4) (a : Fin 3) :
    lift (planar k (stdSimplex.vertex a)) = vertexPoint k a := by
  have h5 : (Real.sqrt 5 / 3) ^ 2 = 5 / 9 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [planar_vertex]
  fin_cases k <;> fin_cases a
  · show lift (0, 0) = !₂[0, 0, 2 / 9]
    unfold lift
    rw [sqrt_poly_zero_zero]
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; rw [h5]; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; norm_num)
  · exact lift_of_poly_eq_zero (by unfold poly; rw [h5]; norm_num)

theorem signFlip_lift_mem (s : Fin 3 → ℤˣ) (k : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    signFlip s (lift (planar k t)) ∈ Surface.standard 2 := by
  rw [mem_standard_two_iff_poly]
  show (((s 2 : ℤ) : ℝ) * Real.sqrt (poly (planar k t).1 (planar k t).2)) ^ 2 =
    poly (((s 0 : ℤ) : ℝ) * (planar k t).1) (((s 1 : ℤ) : ℝ) * (planar k t).2)
  rw [poly_signed, mul_pow, Real.sq_sqrt (planar_nonneg k t).2.2]
  rcases Int.units_eq_one_or (s 2) with h | h <;> rw [h] <;> norm_num

end GenusTwo

open GenusTwo

/-- The `32` triangles of the standard surface of genus two: the four triangles of the quarter
of the planar region, lifted to the upper sheet and reflected in the coordinate planes by the
signs `s`. -/
noncomputable def genusTwoTriangle (s : Fin 3 → ℤˣ) (k : Fin 4) :
    C(stdSimplex ℝ (Fin 3), Surface.standard 2) where
  toFun t := ⟨signFlip s (lift (planar k t)), signFlip_lift_mem s k t⟩
  continuous_toFun := ((continuous_signFlip s).comp
    (continuous_lift.comp (continuous_planar k))).subtype_mk _

theorem genusTwoTriangle_coe (s : Fin 3 → ℤˣ) (k : Fin 4) (t : stdSimplex ℝ (Fin 3)) :
    (genusTwoTriangle s k t : EuclideanSpace ℝ (Fin 3)) = signFlip s (lift (planar k t)) := rfl

/-- The coordinates of the points of the triangles of the standard surface of genus two. -/
theorem genusTwoTriangle_apply (s : Fin 3 → ℤˣ) (k : Fin 4) (t : stdSimplex ℝ (Fin 3))
    (c : Fin 3) : (genusTwoTriangle s k t : EuclideanSpace ℝ (Fin 3)) c =
      ((s c : ℤ) : ℝ) * lift (planar k t) c := rfl

/-- The vertices of the triangles of the standard surface of genus two. -/
theorem genusTwoTriangle_vertex (s : Fin 3 → ℤˣ) (k : Fin 4) (a : Fin 3) :
    (genusTwoTriangle s k (stdSimplex.vertex a) : EuclideanSpace ℝ (Fin 3)) =
      signFlip s (vertexPoint k a) := by
  rw [genusTwoTriangle_coe, lift_planar_vertex]

/-- Each triangle of the standard surface of genus two lies in the closed octant of its
signs. -/
theorem genusTwoTriangle_mul_nonneg (s : Fin 3 → ℤˣ) (k : Fin 4) (t : stdSimplex ℝ (Fin 3))
    (c : Fin 3) : 0 ≤ ((s c : ℤ) : ℝ) * (genusTwoTriangle s k t : EuclideanSpace ℝ (Fin 3)) c := by
  rw [genusTwoTriangle_apply, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (lift_nonneg k t c)

/-- Each of the triangles of the standard surface of genus two is injective. -/
theorem injective_genusTwoTriangle (s : Fin 3 → ℤˣ) (k : Fin 4) :
    Function.Injective (genusTwoTriangle s k) := fun _ _ h =>
  injective_signFlip_comp (q := fun k t => lift (planar k t)) lift_nonneg
    (fun k => lift_injective.comp (injective_planar k)) s k (congrArg Subtype.val h)

/-- A real number is its absolute value times its sign. -/
theorem unitsInt_sign_mul_abs (a : ℝ) :
    (((if 0 ≤ a then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) * |a| = a := by
  split_ifs with h
  · rw [abs_of_nonneg h]; simp
  · rw [abs_of_neg (not_le.1 h)]; simp

/-- The triangles cover the standard surface of genus two. -/
theorem iUnion_range_genusTwoTriangle :
    (⋃ i : (Fin 3 → ℤˣ) × Fin 4, Set.range (genusTwoTriangle i.1 i.2)) = Set.univ := by
  refine Set.eq_univ_of_forall fun v => ?_
  have hv := (mem_standard_two_iff_poly _).1 v.2
  have hpa : poly |(v : EuclideanSpace ℝ (Fin 3)) 0| |(v : EuclideanSpace ℝ (Fin 3)) 1| =
      poly ((v : EuclideanSpace ℝ (Fin 3)) 0) ((v : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← unitsInt_sign_mul_abs ((v : EuclideanSpace ℝ (Fin 3)) 0),
      ← unitsInt_sign_mul_abs ((v : EuclideanSpace ℝ (Fin 3)) 1), poly_signed, abs_mul, abs_mul,
      abs_unitsInt_cast, abs_unitsInt_cast, one_mul, one_mul, abs_abs, abs_abs]
  have hp : 0 ≤ poly |(v : EuclideanSpace ℝ (Fin 3)) 0| |(v : EuclideanSpace ℝ (Fin 3)) 1| := by
    rw [hpa, ← hv]
    exact sq_nonneg _
  have hex : ∃ k t, planar k t =
      (|(v : EuclideanSpace ℝ (Fin 3)) 0|, |(v : EuclideanSpace ℝ (Fin 3)) 1|) := by
    rcases exists_triangle (abs_nonneg _) (abs_nonneg _) hp with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ |
      ⟨t, ht⟩
    · exact ⟨0, t, ht⟩
    · exact ⟨1, t, ht⟩
    · exact ⟨2, t, ht⟩
    · exact ⟨3, t, ht⟩
  obtain ⟨k, t, ht⟩ := hex
  refine Set.mem_iUnion.2 ⟨(fun c => if 0 ≤ (v : EuclideanSpace ℝ (Fin 3)) c then 1 else -1, k),
    t, Subtype.ext ?_⟩
  rw [genusTwoTriangle_coe, ht]
  ext c
  rw [signFlip_apply]
  fin_cases c
  · exact unitsInt_sign_mul_abs _
  · exact unitsInt_sign_mul_abs _
  · show _ * Real.sqrt (poly _ _) = _
    rw [hpa, ← hv, Real.sqrt_sq_eq_abs]
    exact unitsInt_sign_mul_abs _

/-- The image of the open triangle under one of the triangles of the standard surface of genus
two meets no other triangle. -/
theorem disjoint_genusTwoTriangle (i j : (Fin 3 → ℤˣ) × Fin 4) (hij : i ≠ j) :
    Disjoint (genusTwoTriangle i.1 i.2 '' {x | ∀ a, x.1 a ≠ 0})
      (Set.range (genusTwoTriangle j.1 j.2)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', h⟩
  exact signFlip_ne_of_ne (q := fun k t => lift (planar k t)) (J := MirrorSide) lift_nonneg
    planar_meet mirrorSide_of_lift_eq_zero (s := i.1) (s' := j.1) (k := i.2) (k' := j.2) hij ht t'
    (congrArg Subtype.val h).symm

/-- Two edges of the triangles of the standard surface of genus two are the same path, or the
image of the open segment under the first misses the second. -/
theorem genusTwoTriangle_comp_stdFace_eq_or_disjoint (i j : (Fin 3 → ℤˣ) × Fin 4)
    (a b : Fin 3) :
    (genusTwoTriangle i.1 i.2).comp (stdFace a) = (genusTwoTriangle j.1 j.2).comp (stdFace b) ∨
      Disjoint ((genusTwoTriangle i.1 i.2).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (Set.range ((genusTwoTriangle j.1 j.2).comp (stdFace b))) := by
  rcases signFlip_comp_stdFace_eq_or_ne (q := fun k t => lift (planar k t)) (J := MirrorSide)
    lift_nonneg (fun k => lift_injective.comp (injective_planar k)) planar_meet
    (fun k c a h t ht => lift_eq_zero_of_mirrorSide h t ht) mirrorSide_of_lift_eq_zero
    i.1 j.1 i.2 j.2 a b with h | h
  · exact Or.inl (ContinuousMap.ext fun y => Subtype.ext (h y))
  · refine Or.inr (Set.disjoint_left.2 ?_)
    rintro _ ⟨y, hy, rfl⟩ ⟨y', h'⟩
    exact h y hy y' (congrArg Subtype.val h').symm

/-! ### The fundamental cycle -/

theorem genusTwoTriangle_zero_comp_stdFace_zero (s : Fin 3 → ℤˣ) :
    (genusTwoTriangle s 0).comp (stdFace 0) = (genusTwoTriangle s 1).comp (stdFace 1) :=
  ContinuousMap.ext fun y =>
    Subtype.ext (congrArg (signFlip s) (congrArg lift (tri₀_stdFace_zero y)))

theorem genusTwoTriangle_one_comp_stdFace_zero (s : Fin 3 → ℤˣ) :
    (genusTwoTriangle s 1).comp (stdFace 0) = (genusTwoTriangle s 2).comp (stdFace 1) :=
  ContinuousMap.ext fun y =>
    Subtype.ext (congrArg (signFlip s) (congrArg lift (tri₁_stdFace_zero y)))

theorem genusTwoTriangle_two_comp_stdFace_two (s : Fin 3 → ℤˣ) :
    (genusTwoTriangle s 2).comp (stdFace 2) = (genusTwoTriangle s 3).comp (stdFace 1) :=
  ContinuousMap.ext fun y =>
    Subtype.ext (congrArg (signFlip s) (congrArg lift (tri₂_stdFace_two y)))

/-- Changing the sign of a coordinate that vanishes on a side of a triangle does not change the
side of the reflected triangle. -/
theorem genusTwoTriangle_update_comp_stdFace {k : Fin 4} {c a : Fin 3} (h : MirrorSide k c a)
    (s : Fin 3 → ℤˣ) (e : ℤˣ) :
    (genusTwoTriangle (Function.update s c e) k).comp (stdFace a) =
      (genusTwoTriangle s k).comp (stdFace a) :=
  ContinuousMap.ext fun y => Subtype.ext
    (signFlip_update_stdFace (q := fun k t => lift (planar k t)) (J := MirrorSide)
      (fun _ _ _ h t ht => lift_eq_zero_of_mirrorSide h t ht) h s e y)

/-- A sum over all sign vectors of a function that does not depend on one of the signs, weighted
by the product of the signs, vanishes. -/
theorem sum_prod_unitsInt_smul_eq_zero {M : Type*} [AddCommGroup M] (f : (Fin 3 → ℤˣ) → M)
    (c : Fin 3) (hf : ∀ s e, f (Function.update s c e) = f s) :
    ∑ s : Fin 3 → ℤˣ, (((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) • f s = 0 := by
  refine Finset.sum_involution (fun s _ => Function.update s c (-s c)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro s _
    rw [hf, ← add_zsmul]
    have h : (∏ a, Function.update s c (-s c) a) = -∏ a, s a := by
      fin_cases c <;> simp [Fin.prod_univ_three, Function.update]
    rw [h, Units.val_neg, add_neg_cancel, zero_zsmul]
  · intro s _ _ h
    have h1 : Function.update s c (-s c) c = s c := congrFun h c
    rw [Function.update_self] at h1
    rcases Int.units_eq_one_or (s c) with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)
  · intro s _
    simp

/-- The bookkeeping identity behind `d_sum_genusTwoTriangle`: in the sum of the boundaries of
the four triangles of an octant the three inner sides cancel. -/
theorem sum_faces_aux {M : Type*} [AddCommGroup M] (n : ℤ)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : M) :
    n • (a₃ + (-1 : ℤ) • a₁ + a₂) + n • (a₆ + (-1 : ℤ) • a₃ + a₄) +
        n • (a₅ + (-1 : ℤ) • a₆ + a₈) + n • (a₇ + (-1 : ℤ) • a₈ + a₉) =
      n • (-a₁ + a₂ + a₄ + a₅ + a₇ + a₉) := by
  rw [← smul_add, ← smul_add, ← smul_add]
  congr 1
  simp only [neg_smul, one_smul]
  abel

/-- The second bookkeeping identity behind `d_sum_genusTwoTriangle`: the sides in the coordinate
planes cancel in the sum over the octants. -/
theorem sum_sides_aux {M : Type*} [AddCommGroup M] (f₁ f₂ f₃ f₄ f₅ f₆ : (Fin 3 → ℤˣ) → M)
    (c₁ c₂ c₃ c₄ c₅ c₆ : Fin 3)
    (h₁ : ∀ s e, f₁ (Function.update s c₁ e) = f₁ s)
    (h₂ : ∀ s e, f₂ (Function.update s c₂ e) = f₂ s)
    (h₃ : ∀ s e, f₃ (Function.update s c₃ e) = f₃ s)
    (h₄ : ∀ s e, f₄ (Function.update s c₄ e) = f₄ s)
    (h₅ : ∀ s e, f₅ (Function.update s c₅ e) = f₅ s)
    (h₆ : ∀ s e, f₆ (Function.update s c₆ e) = f₆ s) :
    ∑ s : Fin 3 → ℤˣ, (((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) •
      (-f₁ s + f₂ s + f₃ s + f₄ s + f₅ s + f₆ s) = 0 := by
  simp only [smul_add, smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [sum_prod_unitsInt_smul_eq_zero f₁ c₁ h₁, sum_prod_unitsInt_smul_eq_zero f₂ c₂ h₂,
    sum_prod_unitsInt_smul_eq_zero f₃ c₃ h₃, sum_prod_unitsInt_smul_eq_zero f₄ c₄ h₄,
    sum_prod_unitsInt_smul_eq_zero f₅ c₅ h₅, sum_prod_unitsInt_smul_eq_zero f₆ c₆ h₆]
  simp

/-- The triangles of the standard surface of genus two, the triangle in the octant of the signs
`s` taken with the sign `s₀ s₁ s₂`, add up to a chain without boundary: the sides inside an
octant lie on two triangles of that octant with opposite orientations, and the sides in a
coordinate plane lie on the two triangles that are mirror images of each other. -/
theorem d_sum_genusTwoTriangle :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).d 2 1).hom
      (∑ i : (Fin 3 → ℤˣ) × Fin 4,
        (((∏ a, i.1 a : ℤˣ) : ℤˣ) : ℤ) • simplexChain (genusTwoTriangle i.1 i.2)) = 0 := by
  have key : ∀ s : Fin 3 → ℤˣ, ∑ k : Fin 4,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).d 2 1).hom
          ((((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) • simplexChain (genusTwoTriangle s k)) =
      (((∏ a, s a : ℤˣ) : ℤˣ) : ℤ) •
        (-simplexChain ((genusTwoTriangle s 0).comp (stdFace 1)) +
          simplexChain ((genusTwoTriangle s 0).comp (stdFace 2)) +
          simplexChain ((genusTwoTriangle s 1).comp (stdFace 2)) +
          simplexChain ((genusTwoTriangle s 2).comp (stdFace 0)) +
          simplexChain ((genusTwoTriangle s 3).comp (stdFace 0)) +
          simplexChain ((genusTwoTriangle s 3).comp (stdFace 2))) := by
    intro s
    simp only [map_zsmul, d_simplexChain, Fin.sum_univ_four]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      genusTwoTriangle_zero_comp_stdFace_zero, genusTwoTriangle_one_comp_stdFace_zero,
      genusTwoTriangle_two_comp_stdFace_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      neg_one_sq]
    exact sum_faces_aux _ _ _ _ _ _ _ _ _ _
  rw [map_sum, Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun s _ => key s).trans (sum_sides_aux _ _ _ _ _ _ 0 1 2 2 2 1
    (fun s e => congrArg simplexChain
      (genusTwoTriangle_update_comp_stdFace (Or.inl ⟨rfl, rfl, rfl⟩) s e))
    (fun s e => congrArg simplexChain
      (genusTwoTriangle_update_comp_stdFace (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) s e))
    (fun s e => congrArg simplexChain
      (genusTwoTriangle_update_comp_stdFace (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) s e))
    (fun s e => congrArg simplexChain (genusTwoTriangle_update_comp_stdFace
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) s e))
    (fun s e => congrArg simplexChain (genusTwoTriangle_update_comp_stdFace
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))) s e))
    (fun s e => congrArg simplexChain (genusTwoTriangle_update_comp_stdFace
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) s e)))

/-- **The standard surface of genus two carries a class.**  The signed sum of its `32`
triangles is the chain of a cycle, and the surface carries the homology class of this cycle. -/
theorem exists_isSurfaceClass_genusTwo :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).cycles 2,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).iCycles 2).hom z =
          ∑ i : (Fin 3 → ℤˣ) × Fin 4,
            (((∏ a, i.1 a : ℤˣ) : ℤˣ) : ℤ) • simplexChain (genusTwoTriangle i.1 i.2) ∧
      IsSurfaceClass (Set.univ : Set (Surface.standard 2))
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).homologyπ 2).hom
            z) := by
  obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero _ d_sum_genusTwoTriangle
  exact ⟨z, hz, IsSurfaceClass.of_fintype inferInstance
    (exists_planeChart_of_homeomorph (Homeomorph.Set.univ (Surface.standard 2)).symm
      (Surface.StandardModel.exists_chart 2))
    (fun i : (Fin 3 → ℤˣ) × Fin 4 => genusTwoTriangle i.1 i.2) (fun i => ∏ a, i.1 a)
    (fun i => ((genusTwoTriangle i.1 i.2).continuous.isClosedEmbedding
      (injective_genusTwoTriangle i.1 i.2)).isEmbedding)
    iUnion_range_genusTwoTriangle disjoint_genusTwoTriangle
    genusTwoTriangle_comp_stdFace_eq_or_disjoint z hz rfl⟩

end AlgebraicTopology

