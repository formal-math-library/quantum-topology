/-
Every sphere with at least four punctures is locally planar.
-/
import Canon.Lemmas.Surface.LocallyPlanar

/-!
# Spheres with at least four punctures are locally planar

The double cone over a regular `m`-gon, projected to the unit sphere, triangulates the sphere
with the two poles and `m` points of the equator as vertices.  For `3 ≤ m` the two ends of each
edge are different vertices and no two edges have the same ends.  So the spheres with at least five
punctures are locally planar; with four punctures there is the tetrahedron.

## Main results

* `Surface.IsPuncturedSurface.isLocallyPlanar_sphere`.
-/

open Set Topology Filter FurtherNotions.LocallyPlanar

noncomputable section

namespace Surface

namespace BipyramidSphere

/-- The unit sphere. -/
abbrev Space : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point of the unit sphere in the direction of `(w, t)`; zero for `(0, 0)`. -/
def direction (w : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖(!₂[w.re, w.im, t] : EuclideanSpace ℝ (Fin 3))‖⁻¹ • !₂[w.re, w.im, t]

theorem vector_ne_zero {w : ℂ} {t : ℝ} (h : ‖w‖ + |t| = 1) :
    (!₂[w.re, w.im, t] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 => by
  have h1 : w.re = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have h2 : w.im = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  have h3 : t = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
  rw [Complex.ext (z := w) (w := 0) h1 h2, h3] at h
  simp at h

/-- The double cone, the unit sphere of `‖w‖ + |t|`. -/
abbrev Cone : Type :=
  {p : ℂ × ℝ // ‖p.1‖ + |p.2| = 1}

/-- The projection of the double cone to the sphere. -/
def radial (p : Cone) : Space :=
  ⟨direction p.1.1 p.1.2, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (vector_ne_zero p.2))⟩

theorem continuous_radial : Continuous radial := by
  have hv : Continuous fun p : Cone =>
      (!₂[p.1.1.re, p.1.1.im, p.1.2] : EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact ((hv.norm.inv₀ fun p => norm_ne_zero_iff.2 (vector_ne_zero p.2)).smul hv).subtype_mk _

theorem radial_injective : Function.Injective radial := by
  rintro ⟨⟨w, t⟩, hp⟩ ⟨⟨w', t'⟩, hp'⟩ h
  dsimp only at hp hp'
  obtain ⟨c, hc, e⟩ : ∃ c : ℝ, 0 < c ∧
      (!₂[w'.re, w'.im, t'] : EuclideanSpace ℝ (Fin 3)) = c • !₂[w.re, w.im, t] := by
    refine ⟨‖(!₂[w'.re, w'.im, t'] : EuclideanSpace ℝ (Fin 3))‖ *
      ‖(!₂[w.re, w.im, t] : EuclideanSpace ℝ (Fin 3))‖⁻¹, ?_, ?_⟩
    · exact mul_pos (norm_pos_iff.2 (vector_ne_zero hp'))
        (inv_pos.2 (norm_pos_iff.2 (vector_ne_zero hp)))
    · have h' : direction w t = direction w' t' := congrArg Subtype.val h
      rw [direction, direction] at h'
      rw [mul_smul, h', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (vector_ne_zero hp')),
        one_smul]
  have e0 : w'.re = c * w.re := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  have e1 : w'.im = c * w.im := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have e2 : t' = c * t := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  have ew : w' = c • w := Complex.ext (by simp [e0]) (by simp [e1])
  rw [ew, e2, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc, ← mul_add, hp, mul_one] at hp'
  subst hp'
  exact Subtype.ext (Prod.ext (by simp [ew]) (by simp [e2]))

theorem radial_surjective : Function.Surjective radial := by
  rintro ⟨v, hv⟩
  set w : ℂ := ⟨v 0, v 1⟩ with hw
  set t : ℝ := v 2 with ht
  have hv0 : (!₂[w.re, w.im, t] : EuclideanSpace ℝ (Fin 3)) = v := by
    ext i
    fin_cases i <;> simp [hw, ht]
  have hd : 0 < ‖w‖ + |t| := by
    refine lt_of_le_of_ne (by positivity) fun h0 => ?_
    have h1 : w = 0 := norm_eq_zero.1 (by linarith [norm_nonneg w, abs_nonneg t])
    have h2 : t = 0 := abs_eq_zero.1 (by linarith [norm_nonneg w, abs_nonneg t])
    rw [h1, h2] at hv0
    rw [mem_sphere_zero_iff_norm, ← hv0] at hv
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] at hv
  refine ⟨⟨((‖w‖ + |t|)⁻¹ • w, (‖w‖ + |t|)⁻¹ * t), ?_⟩, Subtype.ext ?_⟩
  · show ‖(‖w‖ + |t|)⁻¹ • w‖ + |(‖w‖ + |t|)⁻¹ * t| = 1
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hd), ← mul_add,
      inv_mul_cancel₀ hd.ne']
  · have e : (!₂[((‖w‖ + |t|)⁻¹ • w).re, ((‖w‖ + |t|)⁻¹ • w).im, (‖w‖ + |t|)⁻¹ * t] :
        EuclideanSpace ℝ (Fin 3)) = (‖w‖ + |t|)⁻¹ • v := by
      rw [← hv0]
      ext i
      fin_cases i <;> simp [Complex.smul_re, Complex.smul_im, -Complex.real_smul]
    show direction _ _ = v
    rw [direction, e, norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hd), inv_inv, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

variable (m : ℕ) [NeZero m]

/-- The point of the circle at the parameter `a`, which has the period `m`. -/
def circlePoint (a : ℝ) : ℂ :=
  (AddCircle.toCircle (T := (m : ℝ)) (a : AddCircle (m : ℝ)) : ℂ)

omit [NeZero m] in
theorem continuous_circlePoint : Continuous (circlePoint m) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (AddCircle.continuous_mk' _))

omit [NeZero m] in
theorem norm_circlePoint (a : ℝ) : ‖circlePoint m a‖ = 1 :=
  Circle.norm_coe _

theorem circlePoint_eq_iff {a b : ℝ} :
    circlePoint m a = circlePoint m b ↔ ∃ k : ℤ, b - a = k * m := by
  rw [circlePoint, circlePoint, Circle.coe_inj,
    (AddCircle.injective_toCircle (Nat.cast_ne_zero.2 (NeZero.ne m))).eq_iff,
    QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  simp [neg_add_eq_sub, eq_comm, zsmul_eq_mul]

/-- The successor corner has the parameter of the corner plus one. -/
theorem circlePoint_succ (i : Fin m) :
    circlePoint m ((i + 1 : Fin m) : ℕ) = circlePoint m ((i : ℕ) + 1) := by
  refine (circlePoint_eq_iff m).2 ⟨((((i : ℕ) + 1) / m : ℕ) : ℤ), ?_⟩
  have h : ((i + 1 : Fin m) : ℕ) = ((i : ℕ) + 1) % m := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have := Nat.mod_add_div ((i : ℕ) + 1) m
  rw [h, Int.cast_natCast]
  have h' : ((((i : ℕ) + 1) % m : ℕ) : ℝ) + (m : ℝ) * ((((i : ℕ) + 1) / m : ℕ) : ℝ) =
      (i : ℕ) + 1 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  linarith

/-- Two points of the sides of the polygon are equal only if they are one point of one side or
the common end of two neighbouring sides. -/
theorem circlePoint_side_eq {i j : Fin m} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (h : circlePoint m ((i : ℕ) + u) = circlePoint m ((j : ℕ) + v)) :
    i = j ∧ u = v ∨ u = 1 ∧ v = 0 ∧ j = i + 1 ∨ u = 0 ∧ v = 1 ∧ i = j + 1 := by
  obtain ⟨k, hk⟩ := (circlePoint_eq_iff m).1 h
  set d : ℤ := (j : ℕ) - (i : ℕ) - k * m with hd
  have hd' : (d : ℝ) = u - v := by
    rw [hd]
    push_cast
    linarith
  obtain ⟨hu0, hu1⟩ := hu
  obtain ⟨hv0, hv1⟩ := hv
  have h1 : -1 ≤ d := by exact_mod_cast (by rw [hd']; linarith : (-1 : ℝ) ≤ (d : ℝ))
  have h2 : d ≤ 1 := by exact_mod_cast (by rw [hd']; linarith : (d : ℝ) ≤ 1)
  have hmod : ∀ (a b : Fin m) (z : ℤ), ((b : ℕ) : ℤ) - (a : ℕ) - 1 = z * m → b = a + 1 := by
    intro a b z hz
    refine Fin.ext ?_
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    have e : ((((a : ℕ) + 1 : ℕ) : ℤ) % (m : ℤ)) = ((b : ℕ) : ℤ) := by
      rw [show (((a : ℕ) + 1 : ℕ) : ℤ) = (b : ℕ) + (-z) * m by push_cast; linarith,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.isLt)]
    omega
  rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with h0 | h0 | h0 <;> rw [h0] at hd'
  · refine .inl ⟨Fin.ext ?_, by push_cast at hd'; linarith⟩
    have e : ((i : ℕ) : ℤ) % m = ((j : ℕ) : ℤ) % m := by
      rw [show ((j : ℕ) : ℤ) = (i : ℕ) + k * m by omega, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)] at e
    omega
  · refine .inr (.inl ⟨by push_cast at hd'; linarith, by push_cast at hd'; linarith,
      hmod i j k (by omega)⟩)
  · refine .inr (.inr ⟨by push_cast at hd'; linarith, by push_cast at hd'; linarith,
      hmod j i (-k) (by linarith [hd, h0])⟩)

/-- The faces: for each side of the polygon one over it and one under it. -/
abbrev Face : Type :=
  Fin m × Bool

/-- The edges: the sides of the polygon and the edges from its corners to the two poles. -/
abbrev Edge : Type :=
  Fin m ⊕ Fin m × Bool

/-- The weight of a point at the first corner of the side of its face. -/
def first (s : Bool) (x : Fin 3 → ℝ) : ℝ := x (cond s 1 2)

/-- The weight of a point at the second corner of the side of its face. -/
def second (s : Bool) (x : Fin 3 → ℝ) : ℝ := x (cond s 2 1)

/-- The side labels: the apex is the vertex `0` of both faces. -/
def side (f : Face m) : Fin 3 → Edge m :=
  cond f.2 ![.inr (f.1, true), .inl f.1, .inr (f.1 + 1, true)]
    ![.inr (f.1 + 1, false), .inl f.1, .inr (f.1, false)]

/-- The planar part of a point of a face. -/
def planar (i : Fin m) (a b : ℝ) : ℂ :=
  (a + b) • circlePoint m ((i : ℕ) + b / (a + b))

omit [NeZero m] in
theorem norm_planar (i : Fin m) {a b : ℝ} (h : 0 ≤ a + b) : ‖planar m i a b‖ = a + b := by
  rw [planar, norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_nonneg h]

omit [NeZero m] in
theorem continuous_planar (i : Fin m) : Continuous fun p : ℝ × ℝ => planar m i p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne (p.1 + p.2) 0 with h | h
  · show Tendsto (fun p : ℝ × ℝ => planar m i p.1 p.2) (𝓝 p) (𝓝 (planar m i p.1 p.2))
    rw [show planar m i p.1 p.2 = 0 by rw [planar, h, zero_smul]]
    refine squeeze_zero_norm (a := fun q : ℝ × ℝ => |q.1 + q.2|) (fun q => ?_) ?_
    · rw [planar, norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs]
    · have hc : Continuous fun q : ℝ × ℝ => |q.1 + q.2| :=
        (continuous_fst.add continuous_snd).abs
      have := hc.tendsto p
      rwa [h, abs_zero] at this
  · exact (continuous_fst.add continuous_snd).continuousAt.smul
      ((continuous_circlePoint m).continuousAt.comp
        (continuousAt_const.add (continuous_snd.continuousAt.div
          (continuous_fst.add continuous_snd).continuousAt h)))

/-- The point of the double cone given by a point of a face. -/
def conePoint (f : Face m) (x : stdSimplex ℝ (Fin 3)) : Cone :=
  ⟨(planar m f.1 (first f.2 x.1) (second f.2 x.1), cond f.2 (x.1 0) (-x.1 0)), by
    obtain ⟨i, s⟩ := f
    have h := x.2.1
    have hs := x.2.2
    rw [Fin.sum_univ_three] at hs
    have ha : 0 ≤ first s x.1 := h _
    have hb : 0 ≤ second s x.1 := h _
    show ‖planar m i (first s x.1) (second s x.1)‖ + |cond s (x.1 0) (-x.1 0)| = 1
    rw [norm_planar m i (add_nonneg ha hb)]
    cases s <;> simp [first, second, abs_of_nonneg (h 0)] <;> linarith⟩

/-- The map of a face into the sphere. -/
def map (f : Face m) (x : stdSimplex ℝ (Fin 3)) : Space :=
  radial (conePoint m f x)

omit [NeZero m] in
theorem continuous_map (f : Face m) : Continuous (map m f) := by
  obtain ⟨i, s⟩ := f
  refine continuous_radial.comp (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
  · have hq : Continuous fun x : stdSimplex ℝ (Fin 3) => (first s x.1, second s x.1) :=
      ((continuous_apply (cond s 1 2)).comp continuous_subtype_val).prodMk
        ((continuous_apply (cond s 2 1)).comp continuous_subtype_val)
    exact (continuous_planar m i).comp hq
  · cases s
    · exact ((continuous_apply _).comp continuous_subtype_val).neg
    · exact (continuous_apply _).comp continuous_subtype_val

/-- A pole as a point of the double cone. -/
def pole (s : Bool) : Cone :=
  ⟨(0, cond s 1 (-1)), by cases s <;> simp⟩

/-- A corner of the polygon as a point of the double cone. -/
def corner (i : Fin m) : Cone :=
  ⟨(circlePoint m (i : ℕ), 0), by simp [norm_circlePoint]⟩

/-- The two poles and the corners of the polygon, as one family. -/
def vertex : Bool ⊕ Fin m → Space :=
  radial ∘ Sum.elim pole (corner m)

theorem vertex_injective : Function.Injective (vertex m) := by
  refine radial_injective.comp ?_
  rintro (s | i) (t | j) h
  · have := congrArg (fun p : Cone => p.1.2) h
    cases s <;> cases t <;> simp [pole] at this ⊢ <;> norm_num at this
  · have := congrArg (fun p : Cone => p.1.2) h
    cases s <;> simp [pole, corner] at this
  · have := congrArg (fun p : Cone => p.1.2) h
    cases t <;> simp [pole, corner] at this
  · have := congrArg (fun p : Cone => p.1.1) h
    rcases circlePoint_side_eq m (u := 0) (v := 0) (i := i) (j := j) (by simp) (by simp)
      (by simpa [corner] using this) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
    · rw [e]
    · norm_num at e
    · norm_num at e

/-- The vertices of the triangulation. -/
def vertices : Set Space :=
  range (vertex m)

omit [NeZero m] in
theorem finite_vertices : (vertices m).Finite :=
  finite_range _

theorem ncard_vertices : (vertices m).ncard = m + 2 := by
  rw [vertices, ncard_range_of_injective (vertex_injective m)]
  simp [add_comm]

theorem eq_single_of_eq_one {x : stdSimplex ℝ (Fin 3)} {i : Fin 3} (hi : x.1 i = 1) :
    x.1 = Pi.single i 1 := by
  obtain ⟨x, h, hs⟩ := x
  dsimp only at hi ⊢
  rw [Fin.sum_univ_three] at hs
  funext j
  have := h 0
  have := h 1
  have := h 2
  fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith

/-- Where the three vertices of a face go. -/
def vertexOf (f : Face m) : Fin 3 → Bool ⊕ Fin m :=
  cond f.2 ![.inl true, .inr f.1, .inr (f.1 + 1)] ![.inl false, .inr (f.1 + 1), .inr f.1]

theorem map_of_eq_one (f : Face m) {x : stdSimplex ℝ (Fin 3)} {k : Fin 3} (hk : x.1 k = 1) :
    map m f x = vertex m (vertexOf m f k) := by
  obtain ⟨i, s⟩ := f
  refine congrArg radial (Subtype.ext ?_)
  have e := eq_single_of_eq_one hk
  cases s <;> fin_cases k <;>
    simp [conePoint, pole, corner, vertexOf, first, second, planar, e, circlePoint_succ]

theorem map_mem_vertices_iff (f : Face m) (x : stdSimplex ℝ (Fin 3)) :
    map m f x ∈ vertices m ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  refine ⟨?_, fun ⟨k, hk⟩ => ⟨_, (map_of_eq_one m f hk).symm⟩⟩
  rintro ⟨v, hv⟩
  obtain ⟨i, s⟩ := f
  have hp := radial_injective hv
  have h := x.2.1
  have hs := x.2.2
  rw [Fin.sum_univ_three] at hs
  have hw : planar m i (first s x.1) (second s x.1) = (Sum.elim pole (corner m) v).1.1 :=
    (congrArg (fun p : Cone => p.1.1) hp).symm
  have ht : cond s (x.1 0) (-x.1 0) = (Sum.elim pole (corner m) v).1.2 :=
    (congrArg (fun p : Cone => p.1.2) hp).symm
  rcases v with t | j
  · refine ⟨0, ?_⟩
    show x.1 0 = 1
    have hr := congrArg norm hw
    have hn : 0 ≤ first s x.1 + second s x.1 := add_nonneg (h _) (h _)
    rw [norm_planar m i hn] at hr
    cases s <;> simp [pole, first, second] at hr <;> linarith
  · have h0 : x.1 0 = 0 := by cases s <;> simpa [corner] using ht
    have hab : first s x.1 + second s x.1 = 1 := by
      cases s <;> simp [first, second] <;> linarith
    simp only [planar, hab, one_smul, div_one, corner, Sum.elim_inr] at hw
    rcases circlePoint_side_eq m (u := second s x.1) (v := 0) (i := i) (j := j)
      ⟨h _, by linarith [show 0 ≤ first s x.1 from h _]⟩ (by simp) (by simpa using hw) with
        ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · refine ⟨cond s 1 2, ?_⟩
      show first s x.1 = 1
      linarith
    · exact ⟨cond s 2 1, e⟩
    · refine ⟨cond s 1 2, ?_⟩
      show first s x.1 = 1
      linarith

/-- The side of a face at its first corner which runs to the pole. -/
def lowSide (s : Bool) : Fin 3 := cond s 0 2

/-- The side of a face at its second corner which runs to the pole. -/
def highSide (s : Bool) : Fin 3 := cond s 2 0

theorem map_eq_iff (p q : (_ : Face m) × idealTriangle) :
    map m p.1 (toSimplex p.2) = map m q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued (side m) p q := by
  obtain ⟨⟨i, s⟩, ⟨x, hx⟩⟩ := p
  obtain ⟨⟨j, t⟩, ⟨y, hy⟩⟩ := q
  obtain ⟨hx0, hxs, hx1⟩ := mem_idealTriangle_iff.1 hx
  obtain ⟨hy0, hys, hy1⟩ := mem_idealTriangle_iff.1 hy
  have hxp : 0 < x 1 + x 2 := by
    rcases lt_or_eq_of_le (add_nonneg (hx0 1) (hx0 2)) with h | h
    · exact h
    · exact absurd (show x 0 = 1 by linarith) (hx1 0)
  have hyp : 0 < y 1 + y 2 := by
    rcases lt_or_eq_of_le (add_nonneg (hy0 1) (hy0 2)) with h | h
    · exact h
    · exact absurd (show y 0 = 1 by linarith) (hy1 0)
  have hax : first s x + second s x = x 1 + x 2 := by cases s <;> simp [first, second, add_comm]
  have hay : first t y + second t y = y 1 + y 2 := by cases t <;> simp [first, second, add_comm]
  constructor
  · intro h
    have hp := radial_injective h
    have ht : cond s (x 0) (-x 0) = cond t (y 0) (-y 0) := congrArg (fun p : Cone => p.1.2) hp
    have hw : planar m i (first s x) (second s x) = planar m j (first t y) (second t y) :=
      congrArg (fun p : Cone => p.1.1) hp
    have hr : x 1 + x 2 = y 1 + y 2 := by
      have := congrArg norm hw
      rwa [norm_planar m i (hax ▸ hxp.le), norm_planar m j (hay ▸ hyp.le), hax, hay] at this
    simp only [planar, hax, hay, ← hr] at hw
    have hu : second s x / (x 1 + x 2) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (hx0 _) hxp.le, (div_le_one hxp).2 ?_⟩
      linarith [show 0 ≤ first s x from hx0 _]
    have hv : second t y / (x 1 + x 2) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (hy0 _) hxp.le, (div_le_one hxp).2 ?_⟩
      linarith [show 0 ≤ first t y from hy0 _]
    have key := circlePoint_side_eq m hu hv (smul_right_injective ℂ hxp.ne' hw)
    have hxy : x 0 = y 0 := by linarith
    by_cases h0 : x 0 = 0
    · have hux : second s x / (x 1 + x 2) ≠ 0 ∧ second s x / (x 1 + x 2) ≠ 1 := by
        have e : x 1 + x 2 = 1 := by linarith
        rw [e, div_one]
        refine ⟨fun e' => ?_, fun e' => ?_⟩
        · exact hx1 (cond s 1 2) (by show first s x = 1; linarith)
        · exact hx1 (cond s 2 1) e'
      rcases key with ⟨rfl, huv⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · have hb : second s x = second t y := (div_left_inj' hxp.ne').1 huv
        have ha : first s x = first t y := by linarith
        rcases eq_or_ne s t with rfl | hne
        · refine .inl ?_
          have : x = y := by
            funext k
            cases s <;> simp [first, second] at ha hb <;> fin_cases k <;> simp <;> linarith
          subst this
          rfl
        · refine .inr ⟨1, 1, fun e => hne (congrArg Prod.snd (congrArg Prod.fst e)), ?_, ?_, ?_, ?_,
            ?_⟩
          · cases s <;> cases t <;> simp [side]
          all_goals
            cases s <;> cases t <;> simp [first, second] at ha hb hne ⊢ <;> linarith
      · exact absurd e hux.2
      · exact absurd e hux.1
    · have hst : s = t := by
        cases s <;> cases t <;> simp at ht ⊢ <;>
          exact h0 (by linarith [hx0 0, hy0 0])
      subst hst
      rcases key with ⟨rfl, huv⟩ | ⟨e1, e2, rfl⟩ | ⟨e1, e2, rfl⟩
      · have hb : second s x = second s y := (div_left_inj' hxp.ne').1 huv
        refine .inl ?_
        have : x = y := by
          funext k
          cases s <;> simp [second] at hb <;> fin_cases k <;> simp <;> linarith
        subst this
        rfl
      · rw [div_eq_one_iff_eq hxp.ne'] at e1
        rw [div_eq_zero_iff, or_iff_left hxp.ne'] at e2
        refine .inr ⟨highSide s, lowSide s, fun e => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have := congrArg Prod.snd e
          cases s <;> simp [highSide, lowSide] at this
        · cases s <;> simp [side, highSide, lowSide]
        all_goals
          cases s <;> simp [highSide, lowSide, second] at e1 e2 ⊢ <;> linarith
      · rw [div_eq_one_iff_eq hxp.ne'] at e2
        rw [div_eq_zero_iff, or_iff_left hxp.ne'] at e1
        refine .inr ⟨lowSide s, highSide s, fun e => ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have := congrArg Prod.snd e
          cases s <;> simp [highSide, lowSide] at this
        · cases s <;> simp [side, highSide, lowSide]
        all_goals
          cases s <;> simp [highSide, lowSide, second] at e1 e2 ⊢ <;> linarith
  · rintro (h | ⟨k, l, hne, hs, hk, hl, h1, h2⟩)
    · rw [h]
    · refine congrArg radial (Subtype.ext (Prod.ext ?_ ?_))
      · show planar m i (first s x) (second s x) = planar m j (first t y) (second t y)
        cases s <;> cases t <;> fin_cases k <;> fin_cases l <;>
          simp [side] at hs hne hk hl h1 h2 <;> subst_vars <;>
          simp [planar, first, second, hk, hl, h1, h2, circlePoint_succ, add_comm]
            at hxp hyp ⊢ <;> first
            | exact absurd rfl hne
            | simp [div_self hxp.ne']
      · show cond s (x 0) (-x 0) = cond t (y 0) (-y 0)
        cases s <;> cases t <;> fin_cases k <;> fin_cases l <;>
          simp [side] at hs hne hk hl h1 h2 <;> simp <;> first
            | exact absurd hs hne
            | linarith

theorem cover (v : Space) : ∃ f x, map m f x = v := by
  obtain ⟨⟨⟨w, t⟩, hp⟩, rfl⟩ := radial_surjective v
  dsimp only at hp
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have : Fact ((0 : ℝ) < m) := ⟨hm⟩
  obtain ⟨α, ⟨hα0, hα1⟩, hα⟩ : ∃ α ∈ Ico (0 : ℝ) m, w = ‖w‖ • circlePoint m α := by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, ⟨le_rfl, hm⟩, by simp⟩
    · set z : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)⟩
      obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle hm.ne').surjective z
      refine ⟨(AddCircle.equivIco (m : ℝ) 0 θ : ℝ), by simpa using
        (AddCircle.equivIco (m : ℝ) 0 θ).2, ?_⟩
      rw [circlePoint, AddCircle.coe_equivIco, ← AddCircle.homeomorphCircle_apply hm.ne', hθ]
      show w = ‖w‖ • (‖w‖⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul]
  set i : Fin m := ⟨⌊α⌋₊, (Nat.floor_lt hα0).2 hα1⟩
  set u : ℝ := α - ⌊α⌋₊ with hu
  have hu0 : 0 ≤ u := sub_nonneg.2 (Nat.floor_le hα0)
  have hu1 : u ≤ 1 := by linarith [Nat.lt_floor_add_one α]
  have hr : 0 ≤ ‖w‖ := norm_nonneg w
  let s : Bool := decide (0 ≤ t)
  let a : ℝ := ‖w‖ * (1 - u)
  let b : ℝ := ‖w‖ * u
  have ha : 0 ≤ a := mul_nonneg hr (sub_nonneg.2 hu1)
  have hb : 0 ≤ b := mul_nonneg hr hu0
  refine ⟨(i, s), ⟨cond s ![|t|, a, b] ![|t|, b, a], fun k => ?_, ?_⟩, ?_⟩
  · cases s <;> fin_cases k <;> simp [ha, hb]
  · cases s <;> simp [Fin.sum_univ_three, a, b] <;> linarith
  · refine congrArg radial (Subtype.ext (Prod.ext ?_ ?_))
    · show planar m i (first s _) (second s _) = w
      rw [show first s (cond s ![|t|, a, b] ![|t|, b, a]) = a by cases s <;> simp [first],
        show second s (cond s ![|t|, a, b] ![|t|, b, a]) = b by cases s <;> simp [second],
        planar, show a + b = ‖w‖ by ring]
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · rw [show b / ‖w‖ = u by simp [b, norm_ne_zero_iff.2 hw], hu, add_sub_cancel]
        exact hα.symm
    · by_cases ht : 0 ≤ t
      · simp [conePoint, s, ht, abs_of_nonneg ht]
      · simp [conePoint, s, ht, abs_of_neg (not_le.1 ht)]

theorem side_surjective (e : Edge m) : ∃ f k, side m f k = e := by
  rcases e with i | ⟨i, s⟩
  · exact ⟨(i, true), 1, by simp [side]⟩
  · cases s
    · exact ⟨(i, false), 2, by simp [side]⟩
    · exact ⟨(i, true), 0, by simp [side]⟩

theorem side_le_two : SideLeTwo (side m) := by
  rintro ⟨⟨i, s⟩, k⟩ ⟨⟨j, t⟩, l⟩ ⟨⟨o, r⟩, n⟩ h1 h2
  cases s <;> cases t <;> cases r <;> fin_cases k <;> fin_cases l <;> fin_cases n <;>
    simp [side] at h1 h2 ⊢ <;> subst_vars <;> simp_all

/-- The ideal triangulation of the sphere less the vertices. -/
def triangulation : IdealTriangulation ↥(vertices m)ᶜ (Face m) (Edge m) :=
  IdealTriangulation.ofClosed (vertices m) (side m) (side_surjective m) (side_le_two m) (map m)
    (continuous_map m) (fun v _ => cover m v) (map_mem_vertices_iff m) (map_eq_iff m)

theorem ne_add_one (hm : 2 ≤ m) (i : Fin m) : i ≠ i + 1 := fun h => by
  have : Fact (1 < m) := ⟨hm⟩
  have h1 : (1 : Fin m) = 0 := by simpa using h.symm
  have := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt hm] at this
  simp at this

/-- The two ends of an edge. -/
def ends : Edge m → Sym2 (Bool ⊕ Fin m) :=
  Sum.elim (fun i => s(.inr i, .inr (i + 1))) fun p => s(.inl p.2, .inr p.1)

theorem ends_side (f : Face m) (k : Fin 3) :
    ends m (side m f k) = s(vertexOf m f k, vertexOf m f (k + 1)) := by
  obtain ⟨i, s⟩ := f
  cases s <;> fin_cases k <;> simp [ends, side, vertexOf]

theorem not_isDiag_ends (hm : 2 ≤ m) (e : Edge m) : ¬ (ends m e).IsDiag := by
  rcases e with i | ⟨i, s⟩ <;> simp [ends, ne_add_one m hm]

theorem ends_injective (hm : 3 ≤ m) : Function.Injective (ends m) := by
  rintro (i | ⟨i, s⟩) (j | ⟨j, t⟩) h <;> simp [ends] at h ⊢
  · refine h.resolve_right fun ⟨hi, hj⟩ => ?_
    rw [hi, add_assoc, add_eq_left] at hj
    have := congrArg Fin.val hj
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  · exact h.symm

/-- The sphere without the vertices. -/
theorem isPuncturedSurface_val :
    IsPuncturedSurface (Subtype.val : ↥(vertices m)ᶜ → Space) 0 (m + 2) := by
  have hV := finite_vertices m
  refine ⟨isOfType_of_homeomorph_standard (Homeomorph.setCongr standard_zero_eq_sphere.symm),
    hV.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal, ?_, ?_⟩ <;>
    rw [Subtype.range_coe, compl_compl]
  exacts [hV, ncard_vertices m]

/-- **The double cone over a triangle, a square, ...** shows that the sphere without its vertices is
locally planar. -/
theorem isLocallyPlanar_val (hm : 3 ≤ m) :
    IsLocallyPlanar (Subtype.val : ↥(vertices m)ᶜ → Space) := by
  have hc : ∀ f k, map m f (triangleCorner k) = vertex m (vertexOf m f k) := fun f k =>
    map_of_eq_one m f (Pi.single_eq_same (M := fun _ => ℝ) k 1)
  refine isLocallyPlanar_of_corners (isPuncturedSurface_val m) (by omega) (triangulation m)
    (closure_edgeSet_inter _ (continuous_map m) (fun _ _ => rfl) fun f k => ?_)
    (fun f k h => ?_) fun _ _ _ _ h => ends_injective m hm ?_
  · rw [Subtype.range_coe, notMem_compl_iff, hc]
    exact mem_range_self _
  · rw [hc, hc, (vertex_injective m).eq_iff] at h
    exact not_isDiag_ends m (by omega) (side m f k) (ends_side m f k ▸ h)
  · simp only [hc, pair_eq_pair_iff, (vertex_injective m).eq_iff] at h
    exact (ends_side m _ _).trans ((Sym2.eq_iff.2 h).trans (ends_side m _ _).symm)

end BipyramidSphere

open BipyramidSphere in
/-- **Every sphere with at least four punctures is locally planar.** -/
theorem IsPuncturedSurface.isLocallyPlanar_sphere {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {n : ℕ} (h : IsPuncturedSurface ι 0 n) (hn : 4 ≤ n) :
    IsLocallyPlanar ι := by
  obtain rfl | hn := hn.eq_or_lt
  · exact TetrahedralSphere.isLocallyPlanar_val.of_isPuncturedSurface
      TetrahedralSphere.isPuncturedSurface_val h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : NeZero m := ⟨by omega⟩
    exact (isLocallyPlanar_val m (by omega)).of_isPuncturedSurface (isPuncturedSurface_val m) h

end Surface
