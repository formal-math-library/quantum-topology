/-
The transverse Markov theorem for polygonal links: standard apexes and the contact planes.
-/
import Canon.Lemmas.PLMarkov.Transverse.Defs
import Canon.Lemmas.PLMarkov.Class
import Canon.Lemmas.PLMarkov.StabForm

/-!
# Standard apexes and contact planes

The number `Knot.contactIncrement p q` is affine in either point.  So the plane on which
`contactIncrement v ·` vanishes separates, at a vertex `v`, what leaves `v` transversely from
what arrives transversely.  A transverse edge that runs clockwise about the axis rises, a
standard apex over a point of such an edge gives a transverse tooth, and every transverse tooth
meets the axis strictly between the heights of the ends of its base.

* `PolyLink.eq_of_mem_triangle_of_contactIncrement_nonpos`,
  `PolyLink.eq_of_mem_triangle_of_contactIncrement_nonneg`: the separation at a vertex.
* `PolyLink.height_lt_of_clockwise`: a clockwise transverse edge rises.
* `PolyLink.cross2_lineMap_apexAt`, `PolyLink.pos_standardTooth`: standard teeth.
* `PolyLink.mem_segment_of_standard_teeth`: standard teeth on one line with levels at different
  heights meet only in their bases.
-/

open Set Knot

namespace PolyLink

/-- The increment from a point to itself vanishes. -/
theorem contactIncrement_self (p : R3) : contactIncrement p p = 0 := by
  simp [contactIncrement, cross2_self]

/-- The increment changes its sign with the order of the points. -/
theorem contactIncrement_swap (p q : R3) : contactIncrement q p = -contactIncrement p q := by
  simp only [contactIncrement, cross2_antisymm p q]
  ring

/-- The increment is affine in the second point. -/
theorem contactIncrement_combination (v : R3) {a b c : ℝ} (X Y Z : R3) (h : a + b + c = 1) :
    contactIncrement v (a • X + b • Y + c • Z) =
      a * contactIncrement v X + b * contactIncrement v Y + c * contactIncrement v Z := by
  simp only [contactIncrement, cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination v 2 * h

/-- The increment is affine along a segment, in the second point. -/
theorem contactIncrement_lineMap (v X Y : R3) (t : ℝ) :
    contactIncrement v (AffineMap.lineMap X Y t) =
      (1 - t) * contactIncrement v X + t * contactIncrement v Y := by
  simp only [contactIncrement, cross2, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- The increment is affine along a segment, in the first point. -/
theorem contactIncrement_lineMap_left (v X Y : R3) (t : ℝ) :
    contactIncrement (AffineMap.lineMap X Y t) v =
      (1 - t) * contactIncrement X v + t * contactIncrement Y v := by
  simp only [contactIncrement, cross2, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- The increment between two points of a segment. -/
theorem contactIncrement_lineMap_lineMap (A B : R3) (s t : ℝ) :
    contactIncrement (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) =
      (t - s) * contactIncrement A B := by
  simp only [contactIncrement, cross2, AffineMap.lineMap_apply_module, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The contact plane at a vertex, outgoing side.** In a triangle whose other corners lie on
the positive side of the contact plane at the corner `v`, only `v` is on the other side. -/
theorem eq_of_mem_triangle_of_contactIncrement_nonpos {v X Y x : R3}
    (hX : 0 < contactIncrement v X) (hY : 0 < contactIncrement v Y) (hx : x ∈ triangle v X Y)
    (h : contactIncrement v x ≤ 0) : x = v := by
  obtain ⟨a, b, c, -, hb, hc, hsum, rfl⟩ := hx
  rw [contactIncrement_combination v v X Y hsum, contactIncrement_self] at h
  have h1 := mul_nonneg hb hX.le
  have h2 := mul_nonneg hc hY.le
  have hb0 : b = 0 := by
    rcases hb.eq_or_lt with h' | h'
    · exact h'.symm
    · linarith [mul_pos h' hX]
  have hc0 : c = 0 := by
    rcases hc.eq_or_lt with h' | h'
    · exact h'.symm
    · linarith [mul_pos h' hY]
  have ha1 : a = 1 := by linarith
  simp [ha1, hb0, hc0]

/-- **The contact plane at a vertex, incoming side.** In a triangle whose other corners lie on
the negative side of the contact plane at the corner `v`, only `v` is on the other side. -/
theorem eq_of_mem_triangle_of_contactIncrement_nonneg {v X Y x : R3}
    (hX : 0 < contactIncrement X v) (hY : 0 < contactIncrement Y v) (hx : x ∈ triangle v X Y)
    (h : 0 ≤ contactIncrement v x) : x = v := by
  obtain ⟨a, b, c, -, hb, hc, hsum, rfl⟩ := hx
  rw [contactIncrement_combination v v X Y hsum, contactIncrement_self,
    contactIncrement_swap X v, contactIncrement_swap Y v] at h
  have h1 := mul_nonneg hb hX.le
  have h2 := mul_nonneg hc hY.le
  have hb0 : b = 0 := by
    rcases hb.eq_or_lt with h' | h'
    · exact h'.symm
    · linarith [mul_pos h' hX]
  have hc0 : c = 0 := by
    rcases hc.eq_or_lt with h' | h'
    · exact h'.symm
    · linarith [mul_pos h' hY]
  have ha1 : a = 1 := by linarith
  simp [ha1, hb0, hc0]

/-- The points of a segment that leaves `v` transversely are not behind the contact plane at
`v`. -/
theorem contactIncrement_nonneg_of_mem_segment {v X x : R3} (hX : 0 ≤ contactIncrement v X)
    (hx : x ∈ segment ℝ v X) : 0 ≤ contactIncrement v x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [contactIncrement_lineMap, contactIncrement_self, mul_zero, zero_add]
  exact mul_nonneg ht.1 hX

/-- The points of a segment that arrives at `v` transversely are not in front of the contact
plane at `v`. -/
theorem contactIncrement_nonpos_of_mem_segment {v X x : R3} (hX : 0 ≤ contactIncrement X v)
    (hx : x ∈ segment ℝ X v) : contactIncrement v x ≤ 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [contactIncrement_lineMap, contactIncrement_self, mul_zero, add_zero,
    contactIncrement_swap X v, mul_neg, neg_nonpos]
  exact mul_nonneg (by linarith [ht.2]) hX

/-- A transverse segment that runs clockwise about the axis rises. -/
theorem height_lt_of_clockwise {A B : R3} (hI : 0 < contactIncrement A B)
    (hAB : cross2 A B ≤ 0) : A 2 < B 2 := by
  unfold contactIncrement at hI
  linarith

/-- The height of a point of a segment. -/
theorem lineMap_height (A B : R3) (t : ℝ) :
    (AffineMap.lineMap A B t : R3) 2 = A 2 + t * (B 2 - A 2) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Standard apexes -/

@[simp] theorem apexAt_zero_apply (η : ℝ) (p : R3) : apexAt η p 0 = -η * p 0 := by
  simp [apexAt]

@[simp] theorem apexAt_one_apply (η : ℝ) (p : R3) : apexAt η p 1 = -η * p 1 := by
  simp [apexAt]

@[simp] theorem apexAt_two_apply (η : ℝ) (p : R3) : apexAt η p 2 = p 2 := by
  simp [apexAt]

/-- The area about the axis from a point of a segment to a standard apex over it. -/
theorem cross2_lineMap_apexAt (A B : R3) (η s ℓ : ℝ) :
    cross2 (AffineMap.lineMap A B s) (apexAt η (AffineMap.lineMap A B ℓ)) =
      -η * (ℓ - s) * cross2 A B := by
  simp only [cross2, apexAt_zero_apply, apexAt_one_apply, AffineMap.lineMap_apply_module,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The increment from a point of a segment to a standard apex over it. -/
theorem contactIncrement_lineMap_apexAt (A B : R3) (η s ℓ : ℝ) :
    contactIncrement (AffineMap.lineMap A B s) (apexAt η (AffineMap.lineMap A B ℓ)) =
      (ℓ - s) * (B 2 - A 2 - η * cross2 A B) := by
  rw [contactIncrement, cross2_lineMap_apexAt, apexAt_two_apply, lineMap_height, lineMap_height]
  ring

/-- **Standard teeth are teeth.** Over a clockwise transverse segment `A B`, a standard apex at
a level strictly inside the base gives two counterclockwise transverse upper edges. -/
theorem pos_standardTooth {A B : R3} (hI : 0 < contactIncrement A B) (hAB : cross2 A B < 0)
    {η s ℓ t : ℝ} (hη : 0 < η) (hs : s < ℓ) (ht : ℓ < t) :
    (0 < cross2 (AffineMap.lineMap A B s) (apexAt η (AffineMap.lineMap A B ℓ)) ∧
      0 < cross2 (apexAt η (AffineMap.lineMap A B ℓ)) (AffineMap.lineMap A B t)) ∧
    0 < contactIncrement (AffineMap.lineMap A B s) (apexAt η (AffineMap.lineMap A B ℓ)) ∧
      0 < contactIncrement (apexAt η (AffineMap.lineMap A B ℓ)) (AffineMap.lineMap A B t) := by
  have h1 : 0 < B 2 - A 2 - η * cross2 A B := by
    have := height_lt_of_clockwise hI hAB.le
    nlinarith
  have h2 : η * cross2 A B < 0 := mul_neg_of_pos_of_neg hη hAB
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [cross2_lineMap_apexAt]
    nlinarith
  · rw [cross2_antisymm (AffineMap.lineMap A B t) (apexAt η _), cross2_lineMap_apexAt]
    nlinarith
  · rw [contactIncrement_lineMap_apexAt]
    exact mul_pos (sub_pos.2 hs) h1
  · rw [contactIncrement_swap (AffineMap.lineMap A B t) (apexAt η _),
      contactIncrement_lineMap_apexAt]
    nlinarith

/-- A standard apex lies in the open half-plane of the axis point at its height. -/
theorem inHalfPlane_apexAt (A B : R3) (ℓ : ℝ) {η : ℝ} (hη : 0 < η) :
    InHalfPlane A B (axisPt ((AffineMap.lineMap A B ℓ : R3) 2))
      (apexAt η (AffineMap.lineMap A B ℓ)) :=
  inHalfPlane_apex A B _ ℓ hη

/-- Different levels on a rising segment have different heights. -/
theorem lineMap_height_ne {A B : R3} (hAB : A 2 < B 2) {ℓ ℓ' : ℝ} (h : ℓ ≠ ℓ') :
    (AffineMap.lineMap A B ℓ : R3) 2 ≠ (AffineMap.lineMap A B ℓ' : R3) 2 := by
  rw [lineMap_height, lineMap_height]
  intro heq
  apply h
  nlinarith

/-- **Standard teeth on one segment with different levels meet only in their bases.** -/
theorem mem_segment_of_standard_teeth {A B : R3} (hAB : cross2 A B ≠ 0) (hz : A 2 < B 2)
    {η η' ℓ ℓ' s t s' t' : ℝ} (hη : 0 < η) (hη' : 0 < η') (hℓ : ℓ ≠ ℓ') {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)
      (apexAt η (AffineMap.lineMap A B ℓ)))
    (hx' : x ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t')
      (apexAt η' (AffineMap.lineMap A B ℓ'))) :
    x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) ∧
      x ∈ segment ℝ (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') :=
  mem_segment_of_mem_triangle_of_mem_triangle hAB (lineMap_height_ne hz hℓ)
    (inHalfPlane_apexAt A B ℓ hη) (inHalfPlane_apexAt A B ℓ' hη') hx hx'

/-- **A transverse tooth meets the axis between the heights of its base.**  The axis point of
the triangle has positive barycentric coordinates and a height strictly between those of the
ends of the base. -/
theorem exists_axisPt_of_transverse_tooth {a b D : R3} (hab : cross2 a b < 0)
    (haD : 0 < cross2 a D) (hDb : 0 < cross2 D b) (hI : 0 < contactIncrement a b)
    (hIa : 0 < contactIncrement a D) (hIb : 0 < contactIncrement D b) :
    ∃ q α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      axisPt q = α • a + β • b + γ • D ∧ a 2 < q ∧ q < b 2 := by
  obtain ⟨q, β, γ, hβ, hγ, hsum, h⟩ := exists_axisPt_tooth hab haD hDb
  have h' : axisPt q = (1 - β - γ) • a + β • b + γ • D := by rw [h]; module
  have e0 := congrArg (fun X : R3 => X 0) h'
  have e1 := congrArg (fun X : R3 => X 1) h'
  have e2 := congrArg (fun X : R3 => X 2) h'
  simp only [axisPt_zero, axisPt_one, axisPt_two, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at e0 e1 e2
  have key₁ : β * cross2 a b + γ * cross2 a D = 0 := by
    simp only [cross2]
    linear_combination -(a 0) * e1 + a 1 * e0
  have key₂ : (1 - β - γ) * cross2 b a + γ * cross2 b D = 0 := by
    simp only [cross2]
    linear_combination -(b 0) * e1 + b 1 * e0
  refine ⟨q, 1 - β - γ, β, γ, by linarith, hβ, hγ, by ring, h', ?_, ?_⟩
  · have hb := mul_pos hβ hI
    have hD := mul_pos hγ hIa
    simp only [contactIncrement] at hb hD
    nlinarith
  · rw [cross2_antisymm a b, cross2_antisymm D b] at key₂
    have ha := mul_pos (show 0 < 1 - β - γ by linarith) hI
    have hD := mul_pos hγ hIb
    simp only [contactIncrement] at ha hD
    nlinarith

end PolyLink
