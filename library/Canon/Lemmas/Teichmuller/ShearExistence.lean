/-
Existence of hyperbolic structures with prescribed shear parameters.
-/
import Canon.Lemmas.Surface.IdealRealization.GroupCover
import Canon.Lemmas.Teichmuller.DevelopedFaces

/-!
# Hyperbolic structures with prescribed shear parameters

Thurston's shear parameters are coordinates: every family of positive numbers on the edges of an
ideal triangulation of a surface comes from a hyperbolic structure.  This file constructs one.

Every face is developed onto the standard ideal triangle, with vertices `-1`, `0`, `∞`, by a
parametrisation such as `Teichmuller.shearFace`, whose three sides are parametrised in the same way
up to prescribed shifts.  The covering space is glued from copies `(g, f)` of the faces `f`, one for
every Möbius transformation `g` with matrix in `SL(2, ℝ)`, the copy `(g, f)` being developed
onto the image of the standard ideal triangle under `g`; the copies that are glued along a side
are those whose developments are exchanged by the transformation `z ↦ - x e / z`, read in the
normal position of the side (`Teichmuller.shearCocycle`).  The Möbius transformations act on the
covering space by covering transformations, and the development is equivariant.

## Main statements

* `Teichmuller.isStandardFace_triRot_smul_shearFace`: the shifted parametrisation of the standard
  ideal triangle, in normal form at each of its sides.
* `Teichmuller.isDevelopedFamily_smul`: the developed copies of the faces fit together.
* `Teichmuller.exists_developedFaces_of_faces`: the covering space, its developing map, and the
  relative positions of the developed faces, for given parametrisations of the faces.
* `Teichmuller.exists_developedFaces`: the same for the shifted parametrisations.
-/

open UpperHalfPlane Topology Surface Surface.IdealRealization
open scoped MatrixGroups

namespace Teichmuller

/-! ### The shifted parametrisations of the standard triangle, in normal form -/

variable {κ : Fin 3 → ℝ}

/-- Every point of the standard ideal triangle is a value of the shifted parametrisation. -/
theorem exists_shearPoint_eq (hκ : ∀ i, 0 < κ i) {z : ℍ} (hz : z ∈ standardTriangle) :
    ∃ y ∈ idealTriangle, shearPoint κ y = (z : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := hz
  have him : 0 < z.im := z.im_pos
  have hk0 := hκ 0
  have hk1 := hκ 1
  have hk2 := hκ 2
  -- the abscissa `-u` and the two square roots
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = -z.re := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = Real.sqrt u := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt (1 - u) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := hadef ▸ Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := hbdef ▸ Real.sqrt_nonneg _
  have ha2 : a ^ 2 = u := hadef ▸ Real.sq_sqrt hu0
  have hb2 : b ^ 2 = 1 - u := hbdef ▸ Real.sq_sqrt (by linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  have hn : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    change z.re * z.re + z.im * z.im = _
    ring
  -- the height above the half-circle
  have hh : a * b ≤ z.im := by
    by_contra hlt
    have hlt' : z.im < a * b := not_le.1 hlt
    have : z.im ^ 2 < (a * b) ^ 2 := by nlinarith
    have e : (a * b) ^ 2 = u * (1 - u) := by rw [mul_pow, ha2, hb2]
    rw [hn] at h3
    nlinarith
  -- the position along the side opposite to the vertex `0`
  have hs : 0 < b + κ 1 * a := by
    rcases ha0.lt_or_eq with h | h
    · have : 0 < κ 1 * a := mul_pos hk1 h
      linarith
    · have hb1 : b ^ 2 = 1 := by rw [← hab, ← h]; ring
      have : 0 < b := by
        rcases hb0.lt_or_eq with h' | h'
        · exact h'
        · rw [← h'] at hb1
          norm_num at hb1
      rw [← h]
      linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = κ 1 * a / (b + κ 1 * a) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = b / (b + κ 1 * a) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := hp ▸ div_nonneg (mul_nonneg hk1.le ha0) hs.le
  have hq0 : 0 ≤ q := hq ▸ div_nonneg hb0 hs.le
  have hpq : p + q = 1 := by
    rw [hp, hq, ← add_div, add_comm, div_self hs.ne']
  have hw : 0 < p / κ 0 + κ 2 * q := by
    rcases hp0.lt_or_eq with h | h
    · have : 0 < p / κ 0 := div_pos h hk0
      have : 0 ≤ κ 2 * q := mul_nonneg hk2.le hq0
      linarith
    · have : q = 1 := by linarith
      rw [← h, this]
      simpa using hk2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (z.im - a * b) / (p / κ 0 + κ 2 * q) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ div_nonneg (by linarith) hw.le
  have hmw : m * (p / κ 0 + κ 2 * q) = z.im - a * b := by
    rw [hm, div_mul_cancel₀ _ hw.ne']
  have h1m : 0 < 1 + m := by linarith
  -- if the point is on a side through the vertex `0`, it is not the other end of this side
  have hm_pos : a * b = 0 → 0 < m := fun h0 => by
    rw [hm, h0, sub_zero]
    exact div_pos him hw
  have hpa : p = 1 → a * b = 0 := fun h => by
    have hq' : q = 0 := by linarith
    rw [hq, div_eq_zero_iff] at hq'
    rcases hq' with h' | h'
    · rw [h', mul_zero]
    · exact absurd h' hs.ne'
  have hqa : q = 1 → a * b = 0 := fun h => by
    have hp' : p = 0 := by linarith
    rw [hp, div_eq_zero_iff] at hp'
    rcases hp' with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hk1.ne'
      · rw [h'', zero_mul]
    · exact absurd h' hs.ne'
  refine ⟨![m / (1 + m), p / (1 + m), q / (1 + m)], ?_, ?_⟩
  · rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i
      · exact div_nonneg hm0 h1m.le
      · exact div_nonneg hp0 h1m.le
      · exact div_nonneg hq0 h1m.le
    · change m / (1 + m) + p / (1 + m) + q / (1 + m) = 1
      rw [← add_div, ← add_div, add_assoc, hpq, add_comm, div_self h1m.ne']
    · fin_cases i
      · change m / (1 + m) ≠ 1
        rw [Ne, div_eq_one_iff_eq h1m.ne']
        linarith
      · change p / (1 + m) ≠ 1
        rw [Ne, div_eq_one_iff_eq h1m.ne']
        intro h
        have hp1 : p = 1 := by linarith
        have := hm_pos (hpa hp1)
        linarith
      · change q / (1 + m) ≠ 1
        rw [Ne, div_eq_one_iff_eq h1m.ne']
        intro h
        have hq1 : q = 1 := by linarith
        have := hm_pos (hqa hq1)
        linarith
  · -- the value of the parametrisation
    have hden : (p / (1 + m)) ^ 2 + κ 1 ^ 2 * (q / (1 + m)) ^ 2 =
        κ 1 ^ 2 / ((b + κ 1 * a) ^ 2 * (1 + m) ^ 2) := by
      rw [hp, hq]
      field_simp
      linear_combination hab
    have hre : (p / (1 + m)) ^ 2 / ((p / (1 + m)) ^ 2 + κ 1 ^ 2 * (q / (1 + m)) ^ 2) = a ^ 2 := by
      rw [hden, hp]
      field_simp
    have him1 : κ 1 * (p / (1 + m)) * (q / (1 + m)) /
        ((p / (1 + m)) ^ 2 + κ 1 ^ 2 * (q / (1 + m)) ^ 2) = a * b := by
      rw [hden, hp, hq]
      field_simp
    have him2 : m / (1 + m) * (p / (1 + m) / κ 0 + κ 2 * (q / (1 + m))) /
        (p / (1 + m) + q / (1 + m)) ^ 2 = m * (p / κ 0 + κ 2 * q) := by
      rw [← add_div, hpq]
      field_simp
    apply Complex.ext
    · change -((p / (1 + m)) ^ 2 / ((p / (1 + m)) ^ 2 + κ 1 ^ 2 * (q / (1 + m)) ^ 2)) = z.re
      rw [hre, ha2, hu, neg_neg]
    · change κ 1 * (p / (1 + m)) * (q / (1 + m)) /
          ((p / (1 + m)) ^ 2 + κ 1 ^ 2 * (q / (1 + m)) ^ 2) +
        m / (1 + m) * (p / (1 + m) / κ 0 + κ 2 * (q / (1 + m))) /
          (p / (1 + m) + q / (1 + m)) ^ 2 = z.im
      rw [him1, him2, hmw]
      ring

/-- The image of the shifted parametrisation is the standard ideal triangle. -/
theorem range_shearFace (hκ : ∀ i, 0 < κ i) : Set.range (shearFace κ hκ) = standardTriangle := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    have s0 : 0 ≤ (shearPoint κ y).re + 1 := sideFn_shearPoint_nonneg hκ y.2 0
    have s1 : 0 ≤ Complex.normSq (shearPoint κ y) + (shearPoint κ y).re :=
      sideFn_shearPoint_nonneg hκ y.2 1
    have s2 : 0 ≤ -(shearPoint κ y).re := sideFn_shearPoint_nonneg hκ y.2 2
    refine ⟨?_, ?_, s1⟩
    · change -1 ≤ (shearPoint κ y).re
      linarith
    · change (shearPoint κ y).re ≤ 0
      linarith
  · intro hz
    obtain ⟨y, hy, e⟩ := exists_shearPoint_eq hκ hz
    exact ⟨⟨y, hy⟩, UpperHalfPlane.ext e⟩

/-- The shifted parametrisation is continuous at the points where its two denominators do not
vanish. -/
theorem continuousAt_shearPoint (κ : Fin 3 → ℝ) {y : Fin 3 → ℝ}
    (h1 : y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2 ≠ 0) (h2 : (y 1 + y 2) ^ 2 ≠ 0) :
    ContinuousAt (shearPoint κ) y := by
  have e : shearPoint κ = fun y : Fin 3 → ℝ =>
      ((-(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) : ℝ) : ℂ) +
        ((κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) +
          y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2 : ℝ) : ℂ) * Complex.I := by
    funext y
    rw [← Complex.mk_eq_add_mul_I]
    rfl
  rw [e]
  have c : ∀ i : Fin 3, ContinuousAt (fun y : Fin 3 → ℝ => y i) y :=
    fun i => (continuous_apply i).continuousAt
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  refine ContinuousAt.add (Complex.continuous_ofReal.continuousAt.comp ?_)
    ((Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const)
  · exact (ContinuousAt.div (c1.pow 2) ((c1.pow 2).add (continuousAt_const.mul (c2.pow 2))) h1).neg
  · exact (ContinuousAt.div ((continuousAt_const.mul c1).mul c2)
      ((c1.pow 2).add (continuousAt_const.mul (c2.pow 2))) h1).add
      (ContinuousAt.div (c0.mul ((c1.div_const _).add (continuousAt_const.mul c2)))
        ((c1.add c2).pow 2) h2)

/-- The shifted parametrisation tends to `0` at the missing vertex `2`. -/
theorem tendsto_shearFace_zero (hκ : ∀ i, 0 < κ i) :
    Filter.Tendsto (fun y => (shearFace κ hκ y : ℂ))
      (Filter.comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1))) (𝓝 0) := by
  have hk1 := hκ 1
  have hc : ContinuousAt (shearPoint κ) (Pi.single 2 1) :=
    continuousAt_shearPoint κ (by simp; positivity) (by simp)
  have hv : shearPoint κ (Pi.single 2 1) = 0 := by
    apply Complex.ext <;> simp [shearPoint]
  rw [← hv]
  exact hc.tendsto.comp Filter.tendsto_comap

/-- The shifted parametrisation tends to `-1` at the missing vertex `1`. -/
theorem tendsto_shearFace_neg_one (hκ : ∀ i, 0 < κ i) :
    Filter.Tendsto (fun y => (shearFace κ hκ y : ℂ))
      (Filter.comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 1 1))) (𝓝 (-1)) := by
  have hc : ContinuousAt (shearPoint κ) (Pi.single 1 1) :=
    continuousAt_shearPoint κ (by simp) (by simp)
  have hv : shearPoint κ (Pi.single 1 1) = -1 := by
    apply Complex.ext <;> simp [shearPoint]
  rw [← hv]
  exact hc.tendsto.comp Filter.tendsto_comap

/-- The height of the shifted parametrisation tends to infinity at the missing vertex `0`. -/
theorem tendsto_shearFace_im_atTop (hκ : ∀ i, 0 < κ i) :
    Filter.Tendsto (fun y => (shearFace κ hκ y).im)
      (Filter.comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 0 1)))
      Filter.atTop := by
  set l := Filter.comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 0 1)) with hl
  have hk0 := hκ 0
  have hk1 := hκ 1
  have hk2 := hκ 2
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / κ 0 ∧ c ≤ κ 2 :=
    ⟨min (1 / κ 0) (κ 2), lt_min (by positivity) hk2, min_le_left _ _, min_le_right _ _⟩
  -- the coordinate at the vertex tends to `1`
  have hb : Filter.Tendsto (fun y : idealTriangle => c * (y : Fin 3 → ℝ) 0) l (𝓝 c) := by
    have h : Filter.Tendsto (fun y : Fin 3 → ℝ => c * y 0) (𝓝 (Pi.single 0 1)) (𝓝 c) := by
      have hcont : Continuous fun y : Fin 3 → ℝ => c * y 0 :=
        continuous_const.mul (continuous_apply 0)
      simpa using hcont.tendsto (Pi.single 0 1)
    exact h.comp Filter.tendsto_comap
  -- the sum of the two other coordinates tends to `0` through positive values
  have hS0 : Filter.Tendsto (fun y : idealTriangle => (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) l
      (𝓝 0) := by
    have h : Filter.Tendsto (fun y : Fin 3 → ℝ => y 1 + y 2) (𝓝 (Pi.single 0 1)) (𝓝 0) := by
      have hcont : Continuous fun y : Fin 3 → ℝ => y 1 + y 2 :=
        (continuous_apply 1).add (continuous_apply 2)
      simpa using hcont.tendsto (Pi.single 0 1)
    exact h.comp Filter.tendsto_comap
  have hS : Filter.Tendsto (fun y : idealTriangle => (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) l
      (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hS0, Filter.Eventually.of_forall fun y => idealTriangle_add_pos y.2⟩
  have hq := Filter.Tendsto.pos_mul_atTop hc0 hb (tendsto_inv_nhdsGT_zero.comp hS)
  refine Filter.tendsto_atTop_mono (fun y => ?_) hq
  -- the comparison of the height with the quotient
  obtain ⟨h0, h1, h2, hsum, l0, l1, l2⟩ := idealTriangle_facts y
  have hD := shearPoint_den_pos hκ y.2
  have hs := idealTriangle_add_pos y.2
  have t1 : 0 ≤ κ 1 * (y : Fin 3 → ℝ) 1 * (y : Fin 3 → ℝ) 2 /
      ((y : Fin 3 → ℝ) 1 ^ 2 + κ 1 ^ 2 * (y : Fin 3 → ℝ) 2 ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hk1.le h1) h2) hD.le
  have t2 : c * ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) ≤
      (y : Fin 3 → ℝ) 1 / κ 0 + κ 2 * (y : Fin 3 → ℝ) 2 := by
    have a1 : c * (y : Fin 3 → ℝ) 1 ≤ (y : Fin 3 → ℝ) 1 / κ 0 := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left hc1 h1
    have a2 : c * (y : Fin 3 → ℝ) 2 ≤ κ 2 * (y : Fin 3 → ℝ) 2 :=
      mul_le_mul_of_nonneg_right hc2 h2
    linarith
  have t3 : c * (y : Fin 3 → ℝ) 0 * ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2)⁻¹ ≤
      (y : Fin 3 → ℝ) 0 * ((y : Fin 3 → ℝ) 1 / κ 0 + κ 2 * (y : Fin 3 → ℝ) 2) /
        ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) ^ 2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hs (pow_pos hs 2)]
    nlinarith [mul_nonneg h0 (mul_nonneg hs.le (sub_nonneg.2 t2))]
  change c * (y : Fin 3 → ℝ) 0 * ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2)⁻¹ ≤
    κ 1 * (y : Fin 3 → ℝ) 1 * (y : Fin 3 → ℝ) 2 /
        ((y : Fin 3 → ℝ) 1 ^ 2 + κ 1 ^ 2 * (y : Fin 3 → ℝ) 2 ^ 2) +
      (y : Fin 3 → ℝ) 0 * ((y : Fin 3 → ℝ) 1 / κ 0 + κ 2 * (y : Fin 3 → ℝ) 2) /
        ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) ^ 2
  linarith

/-- The shifted parametrisation is a parametrisation of the standard ideal triangle that puts the
corner `2` at `0`. -/
theorem isStandardFace_shearFace (hκ : ∀ i, 0 < κ i) : IsStandardFace (shearFace κ hκ) 2 :=
  ⟨shearFace_injective hκ, range_shearFace hκ, tendsto_shearFace_zero hκ,
    tendsto_shearFace_im_atTop hκ, tendsto_shearFace_neg_one hκ⟩

/-- The shifted parametrisation, moved by the rotation that sends the side `k` of the standard
ideal triangle to the half-line from `0` to `∞`, puts the corner `k` at `0`. -/
theorem isStandardFace_triRot_smul_shearFace (hκ : ∀ i, 0 < κ i) (k : Fin 3) :
    IsStandardFace (fun y => triRot k • shearFace κ hκ y) k := by
  have h2 := isStandardFace_shearFace hκ
  have e0 : triRot 0 = standardRotation := rfl
  have e1 : triRot 1 = standardRotation * standardRotation := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [triRot, standardRotation, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases k
  · change IsStandardFace (fun y => triRot 0 • shearFace κ hκ y) 0
    rw [e0]
    exact h2.rotate
  · change IsStandardFace (fun y => triRot 1 • shearFace κ hκ y) 1
    have h := h2.rotate.rotate
    simp only [smul_smul] at h
    rw [e1]
    exact h
  · change IsStandardFace (fun y => triRot 2 • shearFace κ hκ y) 2
    simpa [triRot_two] using h2

/-! ### The developed faces of a covering space -/

section Family

variable {F E : Type*} (side : F → Fin 3 → E) (x : E → ℝ) (prim : E → F × Fin 3)

open scoped Classical in
/-- The matrices that glue the copies of the standard ideal triangle, for the numbers `x` on the
edges and a side `prim e` chosen on every edge `e`: the matrix of the side `k` of the face `f`
is the rotation that brings the half-line from `0` to `∞` back to the side `k` of the triangle,
preceded, when the side is not the chosen side of its edge `e`, by the transformation
`z ↦ - x e / z`. -/
noncomputable def shearCocycle (f : F) (k : Fin 3) : SL(2, ℝ) :=
  (triRot k)⁻¹ * if prim (side f k) = (f, k) then 1 else shearInversion (x (side f k))

variable {x}

/-- The Möbius transformation that puts the copy `(g, f)` in normal form at its side `k`. -/
def shearDevNorm (p : SL(2, ℝ) × F) (k : Fin 3) : SL(2, ℝ) :=
  triRot k * p.1⁻¹

variable {side} {prim}

/-- The normal positions of two copies glued along a side differ by `z ↦ - x e / z`. -/
theorem shearDevNorm_transition (hs : SideLeTwo side) (hx : ∀ e, 0 < x e)
    (hprim : ∀ e, side (prim e).1 (prim e).2 = e) (p : SL(2, ℝ) × F) (k : Fin 3)
    (q : SL(2, ℝ) × F) (l : Fin 3) (hne : (p, k) ≠ (q, l))
    (hl : groupSide side (shearCocycle side x prim) p k =
      groupSide side (shearCocycle side x prim) q l) (z : ℍ) :
    ((shearDevNorm p k • z : ℍ) : ℂ) =
      -(x (side p.2 k) : ℂ) / ((shearDevNorm q l • z : ℍ) : ℂ) := by
  obtain ⟨g, f⟩ := p
  obtain ⟨h, f'⟩ := q
  simp only [groupSide, Prod.mk.injEq] at hl
  obtain ⟨h1, h2⟩ := hl
  have hne' : (f, k) ≠ (f', l) := by
    intro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact hne (by rw [mul_right_cancel h1])
  have hxe := hx (side f k)
  have hh : h = g * shearCocycle side x prim f k * (shearCocycle side x prim f' l)⁻¹ :=
    eq_mul_inv_of_mul_eq h1.symm
  rcases hs (f, k) (f', l) (prim (side f k)) h2 (by rw [hprim]; exact h2.symm) with e | e | e
  · exact absurd e hne'
  · -- the chosen side is the side of the second copy
    have c1 : shearCocycle side x prim f k = (triRot k)⁻¹ * shearInversion (x (side f k)) := by
      rw [shearCocycle, if_neg (fun e' => hne' (e'.symm.trans e.symm))]
    have c2 : shearCocycle side x prim f' l = (triRot l)⁻¹ := by
      rw [shearCocycle, if_pos (by rw [← h2]; exact e.symm), mul_one]
    have e3 : shearDevNorm (h, f') l =
        (shearInversion (x (side f k)))⁻¹ * shearDevNorm (g, f) k := by
      rw [shearDevNorm, shearDevNorm, hh, c1, c2]
      group
    have e4 := shearInversion_smul_coe hxe ((shearInversion (x (side f k)))⁻¹ •
      (shearDevNorm (g, f) k • z))
    rw [smul_inv_smul] at e4
    rw [e3, mul_smul]
    exact e4
  · -- the chosen side is the side of the first copy
    have c1 : shearCocycle side x prim f k = (triRot k)⁻¹ := by
      rw [shearCocycle, if_pos e.symm, mul_one]
    have c2 : shearCocycle side x prim f' l = (triRot l)⁻¹ * shearInversion (x (side f k)) := by
      rw [shearCocycle, if_neg (fun e' => hne' (e.trans (by rw [← h2] at e'; exact e'))), h2]
    have e3 : shearDevNorm (h, f') l = shearInversion (x (side f k)) * shearDevNorm (g, f) k := by
      rw [shearDevNorm, shearDevNorm, hh, c1, c2]
      group
    have hz := ((shearDevNorm (g, f) k • z : ℍ)).ne_zero
    have hx0 : ((x (side f k) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxe.ne'
    rw [e3, mul_smul, shearInversion_smul_coe hxe]
    field_simp

/-- Let `c f` be parametrisations of the standard ideal triangle, one for every face `f`, such that
the transformation `z ↦ - x e / z` exchanges the glued points of the two sides on an edge `e`, read
in their normal positions.  The copies `(g, f)` of the faces, developed by `c f` followed by the
Möbius transformation `g`, form a family of developed faces for the covering space whose sheets are
indexed by the Möbius transformations. -/
theorem isDevelopedFamily_smul (hs : SideLeTwo side) (hx : ∀ e, 0 < x e)
    (hprim : ∀ e, side (prim e).1 (prim e).2 = e) {c : F → idealTriangle → ℍ}
    (hc : ∀ f, Continuous (c f)) (hst : ∀ f k, IsStandardFace (fun y => triRot k • c f y) k)
    (hre : ∀ f k (y : idealTriangle), ((triRot k • c f y : ℍ) : ℂ).re = 0 →
      (y : Fin 3 → ℝ) (k + 2) = 0)
    (hglue : ∀ f k f' k' (y y' : idealTriangle), side f k = side f' k' →
      (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      (y' : Fin 3 → ℝ) k' = (y : Fin 3 → ℝ) (k + 1) →
      (y' : Fin 3 → ℝ) (k' + 1) = (y : Fin 3 → ℝ) k →
      ((triRot k • c f y : ℍ) : ℂ) * ((triRot k' • c f' y' : ℍ) : ℂ) = -(x (side f k) : ℂ)) :
    IsDevelopedFamily (groupSide side (shearCocycle side x prim)) (fun p y => p.1 • c p.2 y)
      shearDevNorm (fun e => x e.2) where
  continuous p := (continuous_const_smul p.1).comp (hc p.2)
  standard p k := by
    simpa only [shearDevNorm, mul_smul, inv_smul_smul] using hst p.2 k
  side_of_re p k y h := by
    rw [shearDevNorm, mul_smul, inv_smul_smul] at h
    exact hre p.2 k y h
  transition p k q l hne hl :=
    ⟨hx _, shearDevNorm_transition hs hx hprim p k q l hne hl⟩
  glue := by
    rintro ⟨p, y⟩ ⟨q, y'⟩ ⟨k, l, hne, hl, hy, hy', e1, e2⟩
    simp only at hy hy' e1 e2
    have htr := shearDevNorm_transition hs hx hprim p k q l hne hl (q.1 • c q.2 y')
    have h := hglue p.2 k q.2 l y y' (Prod.mk.inj hl).2 hy hy' e1 e2
    refine smul_left_cancel (shearDevNorm p k) (UpperHalfPlane.ext ?_)
    rw [htr, ← h, shearDevNorm, shearDevNorm, mul_smul, inv_smul_smul, mul_smul, inv_smul_smul,
      mul_div_cancel_right₀ _ (UpperHalfPlane.ne_zero _)]

/-- The product of the glued points of the two sides on an edge, in the shifted parametrisations
and in normal position. -/
theorem triRot_smul_shearFace_mul (hx : ∀ e, 0 < x e) {f f' : F} {k k' : Fin 3}
    {y y' : idealTriangle} (hside : side f k = side f' k') (hy : (y : Fin 3 → ℝ) (k + 2) = 0)
    (hy' : (y' : Fin 3 → ℝ) (k' + 2) = 0) (e1 : (y' : Fin 3 → ℝ) k' = (y : Fin 3 → ℝ) (k + 1))
    (e2 : (y' : Fin 3 → ℝ) (k' + 1) = (y : Fin 3 → ℝ) k) :
    ((triRot k • shearFace (fun k => Real.sqrt (x (side f k))) (fun _ => Real.sqrt_pos.2 (hx _)) y :
        ℍ) : ℂ) *
      ((triRot k' • shearFace (fun k => Real.sqrt (x (side f' k)))
        (fun _ => Real.sqrt_pos.2 (hx _)) y' : ℍ) : ℂ) = -(x (side f k) : ℂ) := by
  obtain ⟨a0, a1⟩ := idealTriangle_pos_of_side y.2 hy
  have h := Real.mul_self_sqrt (hx (side f k)).le
  rw [triRot_smul_shearFace _ k y hy, triRot_smul_shearFace _ k' y' hy', ← hside, e1, e2,
    mul_mul_mul_comm, Complex.I_mul_I, ← Complex.ofReal_mul, mul_neg_one]
  congr 2
  field_simp
  rw [sq, h]

end Family

/-! ### Existence -/

universe u

/-- A surface with an ideal triangulation and positive numbers `x` on the edges has a covering
space with a developing map which develops every face by a given parametrisation `c f` of the
standard ideal triangle, when `z ↦ - x e / z` exchanges the glued points of the two sides on an
edge `e`, read in their normal positions.  It sends every lifted face onto an ideal triangle and two
lifted faces that meet along an edge `e` onto two ideal triangles in the relative position given by
`x e`.

The covering space is made of copies of the faces indexed by the Möbius transformations, the
copy `(g, f)` being developed onto the image under `g` of the standard ideal triangle; the
copies are glued in the way the numbers `x` prescribe (`Teichmuller.shearCocycle`). -/
theorem exists_developedFaces_of_faces {S : Type*} {F : Type u} {E : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) {x : E → ℝ} (hx : ∀ e, 0 < x e) {c : F → idealTriangle → ℍ}
    (hc : ∀ f, Continuous (c f)) (hst : ∀ f k, IsStandardFace (fun y => triRot k • c f y) k)
    (hre : ∀ f k (y : idealTriangle), ((triRot k • c f y : ℍ) : ℂ).re = 0 →
      (y : Fin 3 → ℝ) (k + 2) = 0)
    (hglue : ∀ f k f' k' (y y' : idealTriangle), T.side f k = T.side f' k' →
      (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
      (y' : Fin 3 → ℝ) k' = (y : Fin 3 → ℝ) (k + 1) →
      (y' : Fin 3 → ℝ) (k' + 1) = (y : Fin 3 → ℝ) k →
      ((triRot k • c f y : ℍ) : ℂ) * ((triRot k' • c f' y' : ℍ) : ℂ) = -(x (T.side f k) : ℂ)) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ),
      IsDevelopment π dev ∧ Function.Surjective π ∧
      (∀ f, ∃ J : idealTriangle → X, IsFaceLift T π f J ∧ ∀ y, dev (J y) = c f y) ∧
      (∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) 0) ∧
      ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
        ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
          (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
            T.faceMap f y = T.faceMap f' y' → J y = J' y') →
          ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
            Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k)) := by
  obtain ⟨prim, hprim⟩ : ∃ prim : E → F × Fin 3, ∀ e, T.side (prim e).1 (prim e).2 = e := by
    choose f k h using T.side_surjective
    exact ⟨fun e => (f e, k e), h⟩
  have hs := T.sideLeTwo
  have hfam := isDevelopedFamily_smul hs hx hprim hc hst hre hglue
  have hdev : IsDevelopment (T.toHomeomorph ∘ groupProj T.side (shearCocycle T.side x prim))
      hfam.dev := by
    refine ⟨(isCoveringMap_groupProj _ hs).homeomorph_comp T.toHomeomorph, hfam.continuous_dev,
      fun a => hfam.exists_injOn_dev (sideLeTwo_groupSide _ hs) a, fun a b hab => ?_⟩
    obtain ⟨h, rfl⟩ := (groupProj_eq_iff _ hs).1 (T.toHomeomorph.injective hab).symm
    refine ⟨Homeomorph.smul h, h, rfl,
      fun z => congrArg T.toHomeomorph (groupProj_smul _ _ h z), fun z => ?_⟩
    obtain ⟨p, y, rfl⟩ := exists_rep z
    change (h * p.1) • c _ y = h • (p.1 • c _ y)
    rw [mul_smul]
  refine ⟨_, inferInstance, _, hfam.dev, hdev,
    T.toHomeomorph.surjective.comp (isQuotientCoveringMap_groupProj _ hs).surjective, fun f =>
      ⟨IdealRealization.mk _ (1, f), ⟨continuous_mk _ _, fun y => rfl⟩, fun y => one_smul _ _⟩, ?_⟩
  refine hfam.developedFaces (φ := Prod.snd) hdev (fun p y => rfl) (fun f => (1, f))
    (fun f => rfl) fun f f' k k' hne hside => ?_
  refine ⟨(1 * shearCocycle T.side x prim f k * (shearCocycle T.side x prim f' k')⁻¹, f'), rfl,
    fun e => hne ?_, ?_, rfl⟩
  · rw [Prod.mk.injEq, Prod.mk.injEq] at e
    exact Prod.ext e.1.2 e.2
  · exact Prod.ext (by simp [groupSide]) hside

/-- **Every family of positive numbers on the edges is a family of shear parameters.**  Let `T`
be an ideal triangulation of a surface `S` and let `x` attach a positive number to every edge.
Then `S` has a covering space `X` with a developing map of a hyperbolic structure
(`Teichmuller.IsDevelopment`) which sends every lifted face of `T` onto an ideal triangle and two
lifted faces that meet along an edge `e` onto two ideal triangles in the relative position given
by `x e`: the two conditions on the lifted faces in the definition of the shear parameters.

The covering space is made of copies of the faces indexed by the Möbius transformations, the
copy `(g, f)` being developed onto the image under `g` of the standard ideal triangle; the
copies are glued in the way the numbers `x` prescribe (`Teichmuller.shearCocycle`). -/
theorem exists_developedFaces {S : Type*} {F : Type u} {E : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) {x : E → ℝ} (hx : ∀ e, 0 < x e) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ),
      IsDevelopment π dev ∧ Function.Surjective π ∧
      (∀ (f : F) (J : idealTriangle → X), IsFaceLift T π f J →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) 0) ∧
      ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
        ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
          (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
            T.faceMap f y = T.faceMap f' y' → J y = J' y') →
          ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
            Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k)) := by
  have hκ : ∀ f k, 0 < Real.sqrt (x (T.side f k)) := fun _ _ => Real.sqrt_pos.2 (hx _)
  obtain ⟨X, i, π, dev, hdev, hπ, -, h⟩ := exists_developedFaces_of_faces T hx
    (c := fun f => shearFace (fun k => Real.sqrt (x (T.side f k))) (hκ f))
    (fun f => continuous_shearFace (hκ f)) (fun f => isStandardFace_triRot_smul_shearFace (hκ f))
    (fun f k y hre => (sideFn_shearPoint_eq_zero_iff (hκ f) y.2 k).1
      ((triRot_smul_re_eq_zero_iff k _).1 hre))
    fun f k f' k' y y' h1 h2 h3 h4 h5 => triRot_smul_shearFace_mul hx h1 h2 h3 h4 h5
  exact ⟨X, i, π, dev, hdev, hπ, h⟩

end Teichmuller
