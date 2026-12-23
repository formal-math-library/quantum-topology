/-
Collars of the identity cobordism.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity

/-!
# Collars of the product `F_g × [-1, 1]`

The handles of `F_g` stand on an inner square, so that the product can be shrunk towards it: the
coordinates outside the inner square and the heights are scaled. This gives a collar of the boundary
in which the points of the handles move vertically, from both ends.

A homeomorphism that fixes the boundary pushes the points of the handles down. So there is a second
collar in which the copies of the handles near the top are the copies near the bottom of the first.

## Main definitions and results

* `Supplements.ProductCollar.productCollar g`: the first collar.
* `Supplements.ProductCollar.exists_collar_top_eq_bottom`: the second.
-/

open Set Topology
open FiniteTypeFoundations

noncomputable section

namespace Supplements.ProductCollar

/-! ### Scaling outside an interval -/

/-- How far a number sticks out of the interval `[-b, b]`. -/
def overhang (b a : ℝ) : ℝ :=
  a - max (-b) (min b a)

/-- The part of a number outside `[-b, b]` scaled by `r`. -/
def scaleOut (b r a : ℝ) : ℝ :=
  a + (r - 1) * overhang b a

theorem continuous_overhang (b : ℝ) : Continuous (overhang b) := by
  unfold overhang
  fun_prop

variable {b r s a : ℝ}

theorem overhang_cases (hb : 0 ≤ b) (a : ℝ) :
    (|a| ≤ b ∧ overhang b a = 0) ∨ (b < a ∧ overhang b a = a - b) ∨
      (a < -b ∧ overhang b a = a + b) := by
  rcases lt_or_ge b a with h | h
  · exact .inr (.inl ⟨h, by rw [overhang, min_eq_left h.le, max_eq_right (by linarith)]⟩)
  rcases lt_or_ge a (-b) with h' | h'
  · exact .inr (.inr ⟨h', by rw [overhang, min_eq_right h, max_eq_left h'.le]; ring⟩)
  · exact .inl ⟨abs_le.2 ⟨h', h⟩, by rw [overhang, min_eq_right h, max_eq_right h', sub_self]⟩

theorem overhang_eq_zero (hb : 0 ≤ b) (h : |a| ≤ b) : overhang b a = 0 := by
  rw [abs_le] at h
  rcases overhang_cases hb a with ⟨-, e⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · exact e
  · linarith
  · linarith

theorem scaleOut_of_overhang_eq_zero (h : overhang b a = 0) : scaleOut b r a = a := by
  rw [scaleOut, h, mul_zero, add_zero]

theorem overhang_scaleOut (hb : 0 ≤ b) (hr : 0 ≤ r) (a : ℝ) :
    overhang b (scaleOut b r a) = r * overhang b a := by
  rcases overhang_cases hb a with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
  · rw [scaleOut_of_overhang_eq_zero e, e, mul_zero]
  · have h1 : scaleOut b r a = b + r * (a - b) := by rw [scaleOut, e]; ring
    have h2 : 0 ≤ r * (a - b) := mul_nonneg hr (by linarith)
    rw [h1, e, overhang, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · have h1 : scaleOut b r a = -b + r * (a + b) := by rw [scaleOut, e]; ring
    have h2 : r * (a + b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr (by linarith)
    rw [h1, e, overhang, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem scaleOut_scaleOut (hb : 0 ≤ b) (hs : 0 ≤ s) (a : ℝ) :
    scaleOut b r (scaleOut b s a) = scaleOut b (r * s) a := by
  rw [scaleOut, overhang_scaleOut hb hs, scaleOut, scaleOut]
  ring

theorem scaleOut_one (b a : ℝ) : scaleOut b 1 a = a := by
  rw [scaleOut, sub_self, zero_mul, add_zero]

/-- A number is at most one if it sticks out by at most `1 - b`. -/
theorem abs_le_one_iff (hb : 0 ≤ b) (hb' : b < 1) : |a| ≤ 1 ↔ |overhang b a| ≤ 1 - b := by
  rcases overhang_cases hb a with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · simp only [abs_zero, sub_nonneg, hb'.le, iff_true]
    linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    constructor <;> intro h <;> linarith

theorem abs_eq_one_iff (hb : 0 ≤ b) (hb' : b < 1) : |a| = 1 ↔ |overhang b a| = 1 - b := by
  rcases overhang_cases hb a with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · rw [abs_zero]
    constructor <;> intro h <;> linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    constructor <;> intro h <;> linarith

variable {g : ℕ}

/-! ### Shrinking a standard surface towards its handles -/

/-- Half the width of the inner square, on which all the handles stand. -/
def innerWidth (g : ℕ) : ℝ :=
  g / (g + 1)

theorem innerWidth_nonneg (g : ℕ) : 0 ≤ innerWidth g := by
  unfold innerWidth
  positivity

theorem one_sub_innerWidth (g : ℕ) : 1 - innerWidth g = 1 / (g + 1) := by
  have : (g : ℝ) + 1 ≠ 0 := by positivity
  unfold innerWidth
  field_simp
  ring

theorem innerWidth_lt_one (g : ℕ) : innerWidth g < 1 := by
  have : (0 : ℝ) < 1 / (g + 1) := by positivity
  linarith [one_sub_innerWidth g]

/-- A point with its horizontal coordinates outside the inner square scaled by `r`. -/
def shrinkPoint (g : ℕ) (r : ℝ) (q : Space) : Space :=
  !₂[scaleOut (innerWidth g) r (q 0), scaleOut (innerWidth g) r (q 1), q 2]

/-- The distance from the inner square, measured so that it is one at the rim. -/
def outerDist (g : ℕ) (q : Space) : ℝ :=
  (g + 1) * max |overhang (innerWidth g) (q 0)| |overhang (innerWidth g) (q 1)|

theorem continuous_outerDist (g : ℕ) : Continuous (outerDist g) := by
  have := continuous_overhang (innerWidth g)
  unfold outerDist
  fun_prop

theorem outerDist_nonneg (g : ℕ) (q : Space) : 0 ≤ outerDist g q := by
  unfold outerDist
  positivity

theorem outerDist_shrinkPoint (hr : 0 ≤ r) (q : Space) :
    outerDist g (shrinkPoint g r q) = r * outerDist g q := by
  simp only [outerDist, shrinkPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    overhang_scaleOut (innerWidth_nonneg g) hr, abs_mul, abs_of_nonneg hr,
    ← mul_max_of_nonneg _ _ hr]
  ring

theorem shrinkPoint_shrinkPoint (hs : 0 ≤ s) (q : Space) :
    shrinkPoint g r (shrinkPoint g s q) = shrinkPoint g (r * s) q := by
  simp [shrinkPoint, scaleOut_scaleOut (innerWidth_nonneg g) hs]

theorem shrinkPoint_one (q : Space) : shrinkPoint g 1 q = q := by
  ext k
  fin_cases k <;> simp [shrinkPoint, scaleOut_one]

theorem shrinkPoint_of_outerDist_eq_zero {q : Space} (h : outerDist g q = 0) :
    shrinkPoint g r q = q := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h' := (mul_eq_zero.1 h).resolve_left hg.ne'
  have h0 : overhang (innerWidth g) (q 0) = 0 := abs_eq_zero.1
    (le_antisymm (h' ▸ le_max_left _ _) (abs_nonneg _))
  have h1 : overhang (innerWidth g) (q 1) = 0 := abs_eq_zero.1
    (le_antisymm (h' ▸ le_max_right _ _) (abs_nonneg _))
  ext k
  fin_cases k <;> simp [shrinkPoint, scaleOut_of_overhang_eq_zero h0,
    scaleOut_of_overhang_eq_zero h1]

/-- The tubes of the handles stand on the inner square. -/
theorem outerDist_of_coreDistSq_le {i : Fin g} {q : Space} (h : coreDistSq g i q ≤ (1 / 12) ^ 2) :
    outerDist g q = 0 := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h0 := abs_le.1 (abs_handleCoord_le_of_coreDistSq_le h)
  have h1 := (bounds_of_coreDistSq_le h).2.2
  have hw : innerWidth g * (g + 1) = g := div_mul_cancel₀ _ hg.ne'
  have e0 : overhang (innerWidth g) (q 0) = 0 := by
    refine overhang_eq_zero (innerWidth_nonneg g) (abs_le.2 ?_)
    rw [handleCoord] at h0
    constructor <;> nlinarith
  have e1 : overhang (innerWidth g) (q 1) = 0 := by
    refine overhang_eq_zero (innerWidth_nonneg g) (h1.trans ?_)
    nlinarith
  rw [outerDist, e0, e1, abs_zero, max_self, mul_zero]

theorem outerDist_le_one_iff {q : Space} : outerDist g q ≤ 1 ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [abs_le_one_iff (innerWidth_nonneg g) (innerWidth_lt_one g),
    abs_le_one_iff (innerWidth_nonneg g) (innerWidth_lt_one g), ← max_le_iff, one_sub_innerWidth,
    le_div_iff₀ hg, mul_comm, outerDist]

theorem outerDist_eq_one_iff {q : Space} (h : outerDist g q ≤ 1) :
    outerDist g q = 1 ↔ max |q 0| |q 1| = 1 := by
  have hg : (0 : ℝ) < g + 1 := by positivity
  obtain ⟨h0, h1⟩ := outerDist_le_one_iff.1 h
  have h0' := (abs_le_one_iff (innerWidth_nonneg g) (innerWidth_lt_one g)).1 h0
  have h1' := (abs_le_one_iff (innerWidth_nonneg g) (innerWidth_lt_one g)).1 h1
  have e : outerDist g q = 1 ↔ max |overhang (innerWidth g) (q 0)|
      |overhang (innerWidth g) (q 1)| = 1 - innerWidth g := by
    rw [one_sub_innerWidth, eq_div_iff hg.ne', mul_comm, outerDist]
  have key : ∀ {x y c : ℝ}, x ≤ c → y ≤ c → (max x y = c ↔ x = c ∨ y = c) := fun hx hy =>
    ⟨fun h => (le_total _ _).elim (fun h' => .inr (by rwa [max_eq_right h'] at h))
      fun h' => .inl (by rwa [max_eq_left h'] at h),
      fun h => h.elim (fun h => by rw [h, max_eq_left hy]) fun h => by rw [h, max_eq_right hx]⟩
  rw [e, key h0' h1', key h0 h1, abs_eq_one_iff (innerWidth_nonneg g) (innerWidth_lt_one g),
    abs_eq_one_iff (innerWidth_nonneg g) (innerWidth_lt_one g)]

/-- Shrinking and stretching keep a standard surface, as long as the rim is not crossed. -/
theorem shrinkPoint_mem {q : Space} (hq : q ∈ standardSurface g) (hr : 0 < r)
    (h : r * outerDist g q ≤ 1) : shrinkPoint g r q ∈ standardSurface g := by
  rw [← outerDist_shrinkPoint hr.le] at h
  obtain ⟨h0, h1⟩ := outerDist_le_one_iff.1 h
  refine ⟨h0, h1, hq.2.2.1, ?_⟩
  rcases hq.2.2.2 with ⟨h2, hf⟩ | ⟨i, hi⟩
  · refine .inl ⟨h2, fun i => ?_⟩
    by_contra hc
    have e := outerDist_of_coreDistSq_le (not_le.1 hc).le
    rw [outerDist_shrinkPoint hr.le, mul_eq_zero, or_iff_right hr.ne'] at e
    rw [shrinkPoint_of_outerDist_eq_zero e] at hc
    exact hc (hf i)
  · rw [shrinkPoint_of_outerDist_eq_zero (outerDist_of_coreDistSq_le hi.le)]
    exact .inr ⟨i, hi⟩

/-! ### The collar of the product -/

/-- The size of a point of the product, which is one on the boundary. -/
def productSize (z : standardSurface g × Icc (-1 : ℝ) 1) : ℝ :=
  max |(z.2 : ℝ)| (outerDist g z.1)

theorem continuous_productSize : Continuous (productSize (g := g)) := by
  have := continuous_outerDist g
  unfold productSize
  fun_prop

theorem productSize_le_one (z : standardSurface g × Icc (-1 : ℝ) 1) : productSize z ≤ 1 :=
  max_le (abs_le.2 z.2.2) (outerDist_le_one_iff.2 ⟨z.1.2.1, z.1.2.2.1⟩)

theorem productSize_eq_one_iff {z : standardSurface g × Icc (-1 : ℝ) 1} :
    productSize z = 1 ↔ z ∈ range (productParam g) := by
  have h1 : outerDist g z.1 ≤ 1 := outerDist_le_one_iff.2 ⟨z.1.2.1, z.1.2.2.1⟩
  have h2 := abs_le.2 z.2.2
  rw [range_productParam]
  show _ ↔ z ∈ TopManifold.boundary 3 (standardSurface g × Icc (-1 : ℝ) 1)
  rw [boundary_product, mem_ofPred_eq, ← outerDist_eq_one_iff h1, productSize]
  rw [← abs_eq zero_le_one]
  constructor
  · intro h
    rcases le_total |(z.2 : ℝ)| (outerDist g z.1) with h' | h'
    · exact .inl (by rwa [max_eq_right h'] at h)
    · exact .inr (by rwa [max_eq_left h'] at h)
  · rintro (h | h)
    · rw [h, max_eq_right h2]
    · rw [h, max_eq_left h1]

/-- The factor at depth `s`. -/
def depthFactor (s : ℝ) : ℝ :=
  1 - projIcc 0 1 zero_le_one s / 2

theorem depthFactor_mem (s : ℝ) : depthFactor s ∈ Icc (1 / 2 : ℝ) 1 := by
  have := (projIcc (0 : ℝ) 1 zero_le_one s).2
  constructor <;> simp only [depthFactor] <;> linarith [this.1, this.2]

theorem depthFactor_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : depthFactor s = 1 - s / 2 := by
  rw [depthFactor, projIcc_of_mem _ hs]

/-- The product shrunk towards its middle by a factor. -/
def shrinkProduct (r : Icc (1 / 2 : ℝ) 1) (z : standardSurface g × Icc (-1 : ℝ) 1) :
    standardSurface g × Icc (-1 : ℝ) 1 :=
  (⟨shrinkPoint g r z.1, shrinkPoint_mem z.1.2 (by linarith [r.2.1])
      (mul_le_one₀ r.2.2 (outerDist_nonneg g _) ((le_max_right _ _).trans (productSize_le_one z)))⟩,
    ⟨r * z.2, abs_le.1 (by
      rw [abs_mul, abs_of_pos (by linarith [r.2.1])]
      exact mul_le_one₀ r.2.2 (abs_nonneg _) (abs_le.2 z.2.2))⟩)

theorem continuous_shrinkProduct :
    Continuous fun p : Icc (1 / 2 : ℝ) 1 × standardSurface g × Icc (-1 : ℝ) 1 =>
      shrinkProduct p.1 p.2 := by
  have := continuous_overhang (innerWidth g)
  refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
  · unfold shrinkPoint scaleOut
    fun_prop
  · fun_prop

theorem productSize_shrinkProduct (r : Icc (1 / 2 : ℝ) 1)
    (z : standardSurface g × Icc (-1 : ℝ) 1) :
    productSize (shrinkProduct r z) = r * productSize z := by
  have hr : (0 : ℝ) ≤ r := by linarith [r.2.1]
  rw [productSize, productSize, mul_max_of_nonneg _ _ hr]
  show max |(r : ℝ) * z.2| (outerDist g (shrinkPoint g r z.1)) = _
  rw [outerDist_shrinkPoint hr, abs_mul, abs_of_nonneg hr]

theorem shrinkProduct_injective (r : Icc (1 / 2 : ℝ) 1) :
    Function.Injective (shrinkProduct (g := g) r) := fun z w h => by
  have hr : (0 : ℝ) < r := by linarith [r.2.1]
  have h1 : shrinkPoint g r z.1 = shrinkPoint g r w.1 := congrArg (fun v => (v.1 : Space)) h
  have h2 : (r : ℝ) * z.2 = r * w.2 := congrArg (fun v => (v.2 : ℝ)) h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (mul_left_cancel₀ hr.ne' h2))
  have := congrArg (shrinkPoint g (r : ℝ)⁻¹) h1
  rwa [shrinkPoint_shrinkPoint hr.le, shrinkPoint_shrinkPoint hr.le, inv_mul_cancel₀ hr.ne',
    shrinkPoint_one, shrinkPoint_one] at this

theorem exists_shrinkProduct_eq {r : Icc (1 / 2 : ℝ) 1} {z : standardSurface g × Icc (-1 : ℝ) 1}
    (h : productSize z ≤ r) : ∃ w, shrinkProduct r w = z := by
  have hr : (0 : ℝ) < r := by linarith [r.2.1]
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  refine ⟨(⟨shrinkPoint g (r : ℝ)⁻¹ z.1, shrinkPoint_mem z.1.2 (inv_pos.2 hr) ?_⟩,
    ⟨(r : ℝ)⁻¹ * z.2, abs_le.1 ?_⟩), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · rwa [inv_mul_le_iff₀ hr, mul_one]
  · rwa [abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one]
  · show shrinkPoint g r (shrinkPoint g (r : ℝ)⁻¹ z.1) = z.1
    rw [shrinkPoint_shrinkPoint (inv_pos.2 hr).le, mul_inv_cancel₀ hr.ne', shrinkPoint_one]
  · show (r : ℝ) * ((r : ℝ)⁻¹ * z.2) = z.2
    rw [mul_inv_cancel_left₀ hr.ne']

/-- The collar of the product: the boundary at depth `s` is shrunk by the factor `1 - s / 2`. -/
def productCollar (g : ℕ) (p : modelSurface g g × ℝ) : standardSurface g × Icc (-1 : ℝ) 1 :=
  shrinkProduct ⟨depthFactor p.2, depthFactor_mem p.2⟩ (productParam g p.1)

theorem productCollar_zero (x : modelSurface g g) : productCollar g (x, 0) = productParam g x := by
  have h : depthFactor 0 = 1 := by rw [depthFactor_of_mem ⟨le_rfl, zero_le_one⟩]; norm_num
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show shrinkPoint g (depthFactor 0) _ = _
    rw [h, shrinkPoint_one]
  · show depthFactor 0 * _ = _
    rw [h, one_mul]

theorem continuous_productCollar (g : ℕ) : Continuous (productCollar g) :=
  continuous_shrinkProduct.comp ((Continuous.subtype_mk (by unfold depthFactor; fun_prop) _).prodMk
    ((productParam g).continuous.comp continuous_fst))

/-- The collar is one: it is an open embedding up to depth one. -/
theorem isOpenEmbedding_productCollar (g : ℕ) :
    IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict (productCollar g)) := by
  have : CompactSpace (modelSurface g g) :=
    isCompact_iff_compactSpace.1 (isCompact_modelSurface g g)
  have hsize : ∀ p : modelSurface g g × ℝ, productSize (productCollar g p) = depthFactor p.2 :=
    fun p => by
      rw [productCollar, productSize_shrinkProduct, productSize_eq_one_iff.2 ⟨_, rfl⟩, mul_one]
  -- the closed collar
  let k : modelSurface g g × Icc (0 : ℝ) 1 → standardSurface g × Icc (-1 : ℝ) 1 :=
    fun p => productCollar g (p.1, p.2)
  have hk : Continuous k := (continuous_productCollar g).comp (by fun_prop)
  have hki : Function.Injective k := fun p q h => by
    have h' := congrArg productSize h
    simp only [k, hsize, depthFactor_of_mem p.2.2, depthFactor_of_mem q.2.2] at h'
    have e : p.2 = q.2 := Subtype.ext (by linarith)
    refine Prod.ext ((isEmbedding_productParam g).injective ?_) e
    simp only [k, productCollar, e] at h
    exact shrinkProduct_injective _ h
  refine ⟨?_, ?_⟩
  · let i : (univ ×ˢ Ico (0 : ℝ) 1 : Set (modelSurface g g × ℝ)) →
        modelSurface g g × Icc (0 : ℝ) 1 := fun p => (p.1.1, ⟨p.1.2, p.2.2.1, p.2.2.2.le⟩)
    have hi : Continuous i := by fun_prop
    have hii : IsEmbedding (Prod.map id Subtype.val ∘ i) := IsEmbedding.subtypeVal
    have e : (univ ×ˢ Ico (0 : ℝ) 1).domRestrict (productCollar g) = k ∘ i :=
      funext fun ⟨⟨_, _⟩, _⟩ => rfl
    rw [e]
    exact (hk.isClosedEmbedding hki).isEmbedding.comp (hii.of_comp hi (by fun_prop))
  · have : range ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict (productCollar g)) =
        {z | 1 / 2 < productSize z} := by
      ext z
      constructor
      · rintro ⟨⟨p, -, hp⟩, rfl⟩
        show 1 / 2 < productSize (productCollar g p)
        rw [hsize, depthFactor_of_mem ⟨hp.1, hp.2.le⟩]
        linarith [hp.2]
      · intro hz
        have hz' : 1 / 2 < productSize z := hz
        have h1 := productSize_le_one z
        have hs : 2 * (1 - productSize z) ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have e : depthFactor (2 * (1 - productSize z)) = productSize z := by
          rw [depthFactor_of_mem ⟨hs.1, hs.2.le⟩]
          ring
        obtain ⟨w, hw⟩ := exists_shrinkProduct_eq
          (r := ⟨depthFactor (2 * (1 - productSize z)), depthFactor_mem _⟩) e.ge
        have hw1 : productSize w = 1 := by
          have := congrArg productSize hw
          rw [productSize_shrinkProduct] at this
          simp only [e] at this
          exact (mul_eq_left₀ (by linarith)).1 this
        obtain ⟨x, rfl⟩ := productSize_eq_one_iff.1 hw1
        exact ⟨⟨(x, _), mem_univ _, hs⟩, hw⟩
    rw [this]
    exact isOpen_lt continuous_const continuous_productSize

/-! ### The second collar -/

/-- The heights in `[-1, 1]` pushed down if `c` is positive, with both ends fixed. -/
def slideHeight (c h : ℝ) : ℝ :=
  (h - c) / (1 - c * h)

theorem slideHeight_denom_pos {c h : ℝ} (hc : |c| < 1) (hh : |h| ≤ 1) : 0 < 1 - c * h := by
  have : |c * h| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg h]
  linarith [le_abs_self (c * h)]

theorem abs_slideHeight_le {c h : ℝ} (hc : |c| < 1) (hh : |h| ≤ 1) : |slideHeight c h| ≤ 1 := by
  have hd := slideHeight_denom_pos hc hh
  rw [abs_lt] at hc
  rw [abs_le] at hh
  rw [slideHeight, abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith

theorem slideHeight_neg_slideHeight {c h : ℝ} (hc : |c| < 1) (hh : |h| ≤ 1) :
    slideHeight (-c) (slideHeight c h) = h := by
  have hd := (slideHeight_denom_pos hc hh).ne'
  have hc' : 1 - c ^ 2 ≠ 0 := by linarith [(sq_lt_one_iff_abs_lt_one c).2 hc]
  have e1 : slideHeight c h + c = h * (1 - c ^ 2) / (1 - c * h) := by
    rw [slideHeight, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    ring
  have e2 : 1 + c * slideHeight c h = (1 - c ^ 2) / (1 - c * h) := by
    rw [slideHeight, eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  rw [slideHeight, sub_neg_eq_add, neg_mul, sub_neg_eq_add, e1, e2, div_div_div_cancel_right₀ hd,
    mul_div_cancel_right₀ _ hc']

theorem slide_abs_lt {a : ℝ} (ha : |a| < 1) (q : standardSurface g) :
    |a * (1 - outerDist g q)| < 1 := by
  have h0 := outerDist_nonneg g q
  have h1 : outerDist g q ≤ 1 := outerDist_le_one_iff.2 ⟨q.2.1, q.2.2.1⟩
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - outerDist g q)]
  nlinarith [abs_nonneg a]

/-- The product with the heights over the inner square pushed down, and the boundary fixed. -/
def slideFun (a : ℝ) (ha : |a| < 1) (z : standardSurface g × Icc (-1 : ℝ) 1) :
    standardSurface g × Icc (-1 : ℝ) 1 :=
  (z.1, ⟨slideHeight (a * (1 - outerDist g z.1)) z.2,
    abs_le.1 (abs_slideHeight_le (slide_abs_lt ha z.1) (abs_le.2 z.2.2))⟩)

theorem continuous_slideFun (a : ℝ) (ha : |a| < 1) : Continuous (slideFun (g := g) a ha) := by
  have := continuous_outerDist g
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  refine Continuous.div (by fun_prop) (by fun_prop) fun z =>
    (slideHeight_denom_pos (slide_abs_lt ha z.1) (abs_le.2 z.2.2)).ne'

theorem slideFun_neg_slideFun {a : ℝ} (ha : |a| < 1) (ha' : |-a| < 1)
    (z : standardSurface g × Icc (-1 : ℝ) 1) : slideFun (-a) ha' (slideFun a ha z) = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show slideHeight (-a * _) (slideHeight (a * _) _) = _
  rw [neg_mul]
  exact slideHeight_neg_slideHeight (slide_abs_lt ha z.1) (abs_le.2 z.2.2)

/-- Pushing down is a homeomorphism. -/
def slide (a : ℝ) (ha : |a| < 1) :
    standardSurface g × Icc (-1 : ℝ) 1 ≃ₜ standardSurface g × Icc (-1 : ℝ) 1 where
  toFun := slideFun a ha
  invFun := slideFun (-a) (by rwa [abs_neg])
  left_inv := slideFun_neg_slideFun ha _
  right_inv z := by
    have := slideFun_neg_slideFun (a := -a) (by rwa [abs_neg]) (by rwa [neg_neg]) z
    simpa only [neg_neg] using this
  continuous_toFun := continuous_slideFun a ha
  continuous_invFun := continuous_slideFun _ _

theorem slide_productParam {a : ℝ} (ha : |a| < 1) (x : modelSurface g g) :
    slide a ha (productParam g x) = productParam g x := by
  have hx := productSize_eq_one_iff.2 ⟨x, rfl⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  show slideHeight (a * (1 - outerDist g (productParam g x).1)) (productParam g x).2 = _
  set z := productParam g x
  rcases le_total |(z.2 : ℝ)| (outerDist g z.1) with h | h
  · rw [productSize, max_eq_right h] at hx
    rw [hx, sub_self, mul_zero, slideHeight, zero_mul, sub_zero, sub_zero, div_one]
  · rw [productSize, max_eq_left h] at hx
    have hd := slideHeight_denom_pos (slide_abs_lt ha z.1) hx.le
    rw [slideHeight, div_eq_iff hd.ne']
    rcases (abs_eq zero_le_one).1 hx with e | e <;> rw [e] <;> ring

theorem exists_pos_forall_le {ι : Type*} [Finite ι] {d : ι → ℝ} (hd : ∀ l, 0 < d l) :
    ∃ ε > 0, ∀ l, ε ≤ d l := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun l => isEmptyElim l⟩
  · obtain ⟨l, hl⟩ := Finite.exists_min d
    exact ⟨d l, hd l, hl⟩

theorem productCollar_of_tube {i : Fin g} {q : standardSurface g}
    (hq : coreDistSq g i q = (1 / 12) ^ 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : modelSurface g g}
    {h : Icc (-1 : ℝ) 1} (hx : productParam g x = (q, h)) :
    (productCollar g (x, s)).1 = q ∧ ((productCollar g (x, s)).2 : ℝ) = (1 - s / 2) * h := by
  refine ⟨Subtype.ext ?_, ?_⟩
  · show shrinkPoint g (depthFactor s) (productParam g x).1 = q
    rw [hx, shrinkPoint_of_outerDist_eq_zero (outerDist_of_coreDistSq_le hq.le)]
  · show depthFactor s * (productParam g x).2 = _
    rw [hx, depthFactor_of_mem hs]

/-- **A second collar**: given finitely many depths of the collar of the product, there is another
collar in which the copies of the handles at the top, at certain depths, are the copies of the
handles at the bottom at the given depths of the first. -/
theorem exists_collar_top_eq_bottom (g : ℕ) {ι : Type*} [Finite ι] {d : ι → ℝ}
    (hdi : Function.Injective d) (hd : ∀ l, d l ∈ Ioo (0 : ℝ) 1) :
    ∃ (c : modelSurface g g × ℝ → standardSurface g × Icc (-1 : ℝ) 1) (e : ι → ℝ),
      IsOpenEmbedding ((univ ×ˢ Ico (0 : ℝ) 1).domRestrict c) ∧
      (∀ x, c (x, 0) = productParam g x) ∧ Function.Injective e ∧ (∀ l, e l ∈ Ioo (0 : ℝ) 1) ∧
      ∀ l (i : Fin g) (q : standardSurface g), coreDistSq g i q = (1 / 12) ^ 2 →
        c (modelTop g g q, e l) = productCollar g (modelBottom g g q, d l) := by
  obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le fun l => (hd l).1
  -- how far the heights are pushed down
  set a : ℝ := 1 - min ε 1 / 16 with ha'
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  have hε2 : min ε 1 ≤ 1 := min_le_right _ _
  have ha : |a| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hl : ∀ l, min ε 1 ≤ d l := fun l => (min_le_left _ _).trans (hle l)
  have hden : ∀ l, 0 < 1 - a * (1 - d l / 2) := fun l => by nlinarith [hl l, (hd l).1, (hd l).2]
  let e : ι → ℝ := fun l => 2 * (1 - slideHeight (-a) (-(1 - d l / 2)))
  have habs : ∀ l, |-(1 - d l / 2)| ≤ 1 := fun l =>
    abs_le.2 ⟨by linarith [(hd l).1], by linarith [(hd l).2]⟩
  have he : ∀ l, e l ∈ Ioo (0 : ℝ) 1 := fun l => by
    have h1 : slideHeight (-a) (-(1 - d l / 2)) = (a - (1 - d l / 2)) / (1 - a * (1 - d l / 2)) := by
      rw [slideHeight]
      congr 1 <;> ring
    have h2 : slideHeight (-a) (-(1 - d l / 2)) < 1 := by
      rw [h1, div_lt_one (hden l)]
      nlinarith [(hd l).1, (hd l).2]
    have h3 : 1 / 2 < slideHeight (-a) (-(1 - d l / 2)) := by
      rw [h1, lt_div_iff₀ (hden l)]
      nlinarith [(hd l).1, (hd l).2, hl l]
    constructor <;> simp only [e] <;> linarith
  have hback : ∀ l, slideHeight a (1 - e l / 2) = -(1 - d l / 2) := fun l => by
    have := slideHeight_neg_slideHeight (c := -a) (by rwa [abs_neg]) (habs l)
    rw [neg_neg] at this
    rw [← this]
    congr 1
    simp only [e]
    ring
  refine ⟨slide a ha ∘ productCollar g, e,
    (slide a ha).isOpenEmbedding.comp (isOpenEmbedding_productCollar g), fun x => ?_,
    fun l l' h => hdi ?_, he, fun l i q hq => ?_⟩
  · rw [Function.comp_apply, productCollar_zero, slide_productParam]
  · have := hback l
    rw [h, hback l'] at this
    linarith
  · obtain ⟨t1, t2⟩ := productCollar_of_tube hq ⟨(he l).1.le, (he l).2.le⟩ (productParam_top q)
    obtain ⟨b1, b2⟩ := productCollar_of_tube hq ⟨(hd l).1.le, (hd l).2.le⟩ (productParam_bottom q)
    refine Prod.ext (t1.trans b1.symm) (Subtype.ext ?_)
    show slideHeight (a * (1 - outerDist g (productCollar g (modelTop g g q, e l)).1))
      (productCollar g (modelTop g g q, e l)).2 = _
    rw [t1, t2, b2, outerDist_of_coreDistSq_le hq.le, sub_zero, mul_one, mul_one, hback, mul_neg_one]

end Supplements.ProductCollar

end
