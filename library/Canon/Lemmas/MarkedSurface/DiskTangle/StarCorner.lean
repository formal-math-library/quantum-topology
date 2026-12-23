/-
The corner of a lens in the diagram from which the open lens is removed and to which the two arcs
of the lens are added: a star.
-/
import Canon.MarkedSurface.CurveDiagram

/-!
# The corner of a lens after the open lens is removed

Let a lens `B` with the sides `α`, `β` and a diagram `K₀` have a common star chart at a corner
`a` of the lens: the diagram is a star of rays none of which runs along a side, the sides are the
rays `re z = im z` and `re z = -im z` of the upper half-plane, and the lens is the closed cone
`|re z| ≤ im z` between them.  Then the set `K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)`, the diagram outside
the open lens together with the two sides, is in the same chart the star of the rays of `K₀`
outside the open cone and of the two sides.

## Main statements

* `MarkedSurface.exists_star_diff_of_star_chart`: the statement, for a planar chart and for a
  half-planar chart.
-/

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- If a chart `e`, followed by the map `c` to the plane, carries the part of `X` in its source
onto the part of `P` in its target, then a point of the source lies in `X` exactly when its
picture lies in `P`. -/
private theorem mem_iff_of_image_eq {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph S T) (c : T → ℂ) {X : Set S} {P : Set ℂ}
    (h : e '' (X ∩ e.source) = c ⁻¹' P ∩ e.target) {x : S} (hx : x ∈ e.source) :
    x ∈ X ↔ c (e x) ∈ P := by
  constructor
  · intro hxX
    have hmem : e x ∈ c ⁻¹' P ∩ e.target := h ▸ mem_image_of_mem e ⟨hxX, hx⟩
    exact hmem.1
  · intro hP
    have hmem : e x ∈ e '' (X ∩ e.source) :=
      h ▸ (⟨hP, e.map_source hx⟩ : e x ∈ c ⁻¹' P ∩ e.target)
    obtain ⟨x', ⟨hx'X, hx'⟩, hxx⟩ := hmem
    rwa [← e.injOn hx' hx hxx]

/-- The star of the directions of `dirs` outside the open cone `|re w| < im w` and of the two
directions `(s, s)` and `(-s, s)` along the sides of the cone consists of the points of the star
of `dirs` outside the closed cone and of the two sides of the cone, when no direction of `dirs`
points along a side. -/
private theorem mem_star_corner_iff {dirs D : Finset ℂ} {s : ℝ} (hs : 0 < s)
    (hd : ∀ w ∈ dirs, |w.re| ≠ w.im)
    (hD : ∀ u, u ∈ D ↔ (u ∈ dirs ∧ ¬|u.re| < u.im) ∨ u = ⟨s, s⟩ ∨ u = ⟨-s, s⟩) (z : ℂ) :
    z ∈ star D ↔ (z ∈ star dirs ∧ ¬|z.re| ≤ z.im) ∨ (z.re = z.im ∧ 0 ≤ z.im) ∨
      (z.re = -z.im ∧ 0 ≤ z.im) := by
  constructor
  · rintro ⟨u, hu, t, ht, rfl⟩
    rcases (hD u).1 hu with ⟨hud, hlt⟩ | rfl | rfl
    · rcases ht.eq_or_lt with rfl | ht'
      · exact Or.inr (Or.inl (by simp))
      · refine Or.inl ⟨⟨u, hud, t, ht, rfl⟩, ?_⟩
        rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ht', not_le]
        exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (hd u hud))) ht'
    · refine Or.inr (Or.inl ?_)
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨rfl, mul_nonneg ht hs.le⟩
    · refine Or.inr (Or.inr ?_)
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      exact ⟨mul_neg t s, mul_nonneg ht hs.le⟩
  · rintro (⟨⟨u, hud, t, ht, rfl⟩, hnot⟩ | ⟨hre, him⟩ | ⟨hre, him⟩)
    · refine ⟨u, (hD u).2 (Or.inl ⟨hud, fun hlt => hnot ?_⟩), t, ht, rfl⟩
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hlt.le ht
    · refine ⟨⟨s, s⟩, (hD _).2 (Or.inr (Or.inl rfl)), z.im / s, div_nonneg him hs.le, ?_⟩
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, hre, div_mul_cancel₀ _ hs.ne']
      · rw [Complex.im_ofReal_mul, div_mul_cancel₀ _ hs.ne']
    · refine ⟨⟨-s, s⟩, (hD _).2 (Or.inr (Or.inr rfl)), z.im / s, div_nonneg him hs.le, ?_⟩
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, hre, mul_neg, div_mul_cancel₀ _ hs.ne']
      · rw [Complex.im_ofReal_mul, div_mul_cancel₀ _ hs.ne']

/-- The common form of the planar and of the half-planar case: a chart `e` at `a`, followed by a
map `c` to the plane, in which `K₀` away from `a` is a star without `0`, the sides `α`, `β` of the
lens `B` are the sides of the cone `|re z| ≤ im z` and `B` is the cone, carries the diagram
outside the open lens together with the two sides onto the star of the directions of `K₀` outside
the open cone and of the two sides. -/
private theorem image_diff_union_eq {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph S T) (c : T → ℂ) {B K₀ α β : Set S} {a : S} {dirs D : Finset ℂ}
    {s : ℝ} (hs : 0 < s) (hd : ∀ w ∈ dirs, |w.re| ≠ w.im)
    (hD : ∀ u, u ∈ D ↔ (u ∈ dirs ∧ ¬|u.re| < u.im) ∨ u = ⟨s, s⟩ ∨ u = ⟨-s, s⟩)
    (ha : a ∈ e.source) (ha0 : c (e a) = 0)
    (hK : e '' ((K₀ \ {a}) ∩ e.source) = c ⁻¹' (star dirs \ {0}) ∩ e.target)
    (hα : e '' (α ∩ e.source) = c ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target)
    (hβ : e '' (β ∩ e.source) = c ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target)
    (hB : e '' (B ∩ e.source) = c ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target) :
    e '' ((K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) ∩ e.source) = c ⁻¹' star D ∩ e.target := by
  have key : ∀ x ∈ e.source, x ∈ K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β) ↔ c (e x) ∈ star D := by
    intro x hx
    have hxK := mem_iff_of_image_eq e c hK hx
    have hxα := mem_iff_of_image_eq e c hα hx
    have hxβ := mem_iff_of_image_eq e c hβ hx
    have hxB := mem_iff_of_image_eq e c hB hx
    simp only [mem_sdiff, mem_singleton_iff, mem_ofPred_eq] at hxK hxα hxβ hxB
    rw [mem_star_corner_iff hs hd hD, ← hxα, ← hxβ, ← hxB]
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨hxK₀, hxn⟩ | hαβ)
      · by_cases hαβ : x ∈ α ∨ x ∈ β
        · exact Or.inr hαβ
        · have hxnB : x ∉ B := fun hxB' => hxn ⟨hxB', hαβ⟩
          have hxa : x ≠ a := by
            rintro rfl
            exact hxnB (hxB.2 (by simp [ha0]))
          exact Or.inl ⟨(hxK.1 ⟨hxK₀, hxa⟩).1, hxnB⟩
      · exact Or.inr hαβ
    · rintro (⟨hst, hxnB⟩ | hαβ)
      · have h0 : c (e x) ≠ 0 := fun h0 => hxnB (hxB.2 (by simp [h0]))
        exact Or.inl ⟨(hxK.2 ⟨hst, h0⟩).1, fun hxB' => hxnB hxB'.1⟩
      · exact Or.inr hαβ
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hxK', hx⟩, rfl⟩
    exact ⟨(key x hx).1 hxK', e.map_source hx⟩
  · rintro y ⟨hyD, hy⟩
    refine ⟨e.symm y, ⟨(key _ (e.map_target hy)).2 ?_, e.map_target hy⟩, e.right_inv hy⟩
    rwa [e.right_inv hy]

/-- **The corner of the intermediate diagram.**  From the common star chart at a corner `a` of a
lens `B` with the sides `α`, `β`: the rest of the diagram `K₀` outside the open lens, together
with the two sides, is a star at `a` - the rays of `K₀` outside the open cone and the two rays
`α`, `β`. -/
theorem exists_star_diff_of_star_chart {B K₀ α β : Set S} {a : S}
    (hstar : ∃ dirs : Finset ℂ, (∀ w ∈ dirs, ‖w‖ = 1 ∧ |w.re| ≠ w.im) ∧
      ((∃ e : OpenPartialHomeomorph S ℂ, a ∈ e.source ∧ e a = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) = (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) = {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) = {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) = {z | |z.re| ≤ z.im} ∩ e.target) ∨
        ((∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane, a ∈ e.source ∧
          (e a : ℂ) = 0 ∧
          e '' ((K₀ \ {a}) ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' (star dirs \ {0}) ∩ e.target ∧
          e '' (α ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (β ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | z.re = -z.im ∧ 0 ≤ z.im} ∩ e.target ∧
          e '' (B ∩ e.source) =
            (fun z : halfPlane => (z : ℂ)) ⁻¹' {z | |z.re| ≤ z.im} ∩ e.target))) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (PlanarAt (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) a (star dirs) ∨
        ((∀ u ∈ dirs, 0 < u.im) ∧
          HalfPlanarAt (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) a (star dirs))) := by
  classical
  obtain ⟨dirs, hdirs, hchart⟩ := hstar
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs_def
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  have hss : s * s + s * s = 1 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    rw [hs_def]
    field_simp
    linarith
  set D : Finset ℂ := dirs.filter (fun w => ¬|w.re| < w.im) ∪ {⟨s, s⟩, ⟨-s, s⟩} with hD_def
  have hD : ∀ u, u ∈ D ↔ (u ∈ dirs ∧ ¬|u.re| < u.im) ∨ u = ⟨s, s⟩ ∨ u = ⟨-s, s⟩ := by
    intro u
    rw [hD_def, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  have hd : ∀ w ∈ dirs, |w.re| ≠ w.im := fun w hw => (hdirs w hw).2
  have hnorm : ∀ u ∈ D, ‖u‖ = 1 := by
    intro u hu
    rcases (hD u).1 hu with ⟨hud, -⟩ | rfl | rfl
    · exact (hdirs u hud).1
    · rw [Complex.norm_def, Complex.normSq_mk, hss, Real.sqrt_one]
    · rw [Complex.norm_def, Complex.normSq_mk, neg_mul_neg, hss, Real.sqrt_one]
  refine ⟨D, ⟨⟨s, s⟩, (hD _).2 (Or.inr (Or.inl rfl))⟩, hnorm, ?_⟩
  rcases hchart with ⟨e, ha, ha0, hK, hα, hβ, hB⟩ | ⟨hpos, e, ha, ha0, hK, hα, hβ, hB⟩
  · exact Or.inl ⟨e, ha, ha0, image_diff_union_eq e id hs hd hD ha ha0 hK hα hβ hB⟩
  · refine Or.inr ⟨fun u hu => ?_, e, ha, ha0,
      image_diff_union_eq e (fun z : halfPlane => (z : ℂ)) hs hd hD ha ha0 hK hα hβ hB⟩
    rcases (hD u).1 hu with ⟨hud, -⟩ | rfl | rfl
    · exact hpos u hud
    · exact hs
    · exact hs

end MarkedSurface
