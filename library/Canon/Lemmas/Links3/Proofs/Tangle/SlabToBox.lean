import Canon.Other.Proofs.Knot.Tangle.Projection
import Canon.Tangle.Presents

/-!
# Tangles in the slab as tangles in a box

The tangles `Canon.Tangle n m` lie in the slab `ℝ² × [0, 1]` and have the standard end points
`(i, 0, 0)` and `(j, 0, 1)`. The official tangles `TangleB a c` lie in a box
`[0, w] × [-1, 1] × [0, h]`. A tangle is compact, so moving it in the direction of `x` and shrinking
it in the direction of `y` puts it into a box. The plane diagram does not change.

## Main definitions

* `Published3.Links.Slab.IsBound T R`: the coordinates `x` and `y` of the points of `T` are smaller
  than `R`.
* `Published3.Links.Slab.toBox h`: the tangle in the box of width `2 R` and height `1`.

## Main results

* `Published3.Links.Slab.exists_isBound`: every tangle in the slab has a bound.
* `Published3.Links.Slab.isDoublePoint_iff`: the double points of the projection are the official
  crossings.
* `Published3.Links.Slab.isGeneric_iff`: the two notions of a generic projection agree.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Published3.Links.Slab

/-- The affine map `(x, y, z) ↦ (x + R, y / R, z)`. -/
def boxMap (R : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (p 0 + R, p 1 / R, p 2)

variable {R : ℝ}

/-- Different points go to different points. -/
theorem boxMap_injective (hR : 0 < R) : Function.Injective (boxMap R) := by
  intro p q h
  simp only [boxMap, Prod.mk.injEq, add_left_inj, div_left_inj' hR.ne'] at h
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- The map is smooth. -/
theorem contDiff_boxMap : ContDiff ℝ ∞ (boxMap R) := by
  unfold boxMap
  fun_prop

/-- The velocity of a curve after the map. -/
theorem hasDerivAt_boxMap {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => boxMap R (γ s)) (v 0, v 1 / R, v 2) t := by
  have hi : ∀ i : Fin 3, HasDerivAt (fun s => γ s i) (v i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  exact ((hi 0).add_const R).prodMk (((hi 1).div_const R).prodMk (hi 2))

/-- The map takes regular curves to regular curves. -/
theorem deriv_boxMap_ne_zero (hR : 0 < R) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) (h0 : deriv γ t ≠ 0) : deriv (fun s => boxMap R (γ s)) t ≠ 0 := by
  rw [(hasDerivAt_boxMap h.hasDerivAt).deriv]
  intro e
  simp only [Prod.mk_eq_zero, div_eq_zero_iff, hR.ne', or_false] at e
  refine h0 ?_
  ext i
  fin_cases i
  exacts [e.1, e.2.1, e.2.2]

variable {n m : ℕ} (T : Canon.Tangle n m)

/-- The points of the tangle `T` have coordinates `x` and `y` of absolute value less than `R`. -/
def IsBound (R : ℝ) : Prop :=
  0 < R ∧ ∀ p ∈ T.image, |p 0| < R ∧ |p 1| < R

/-- A parameter of a circle can be moved into `[0, 1)`. -/
theorem circle_fract (j : Fin T.numCircles) (t : ℝ) : T.circle j (Int.fract t) = T.circle j t := by
  have h := (T.periodic_circle j).sub_zsmul_eq ⌊t⌋ (x := t)
  rwa [zsmul_one, Int.self_sub_floor] at h

/-- The points of a circle belong to the tangle, whatever the parameter. -/
theorem circle_mem_image (j : Fin T.numCircles) (t : ℝ) : T.circle j t ∈ T.image := by
  exact mem_iUnion.2 ⟨Sum.inr j, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    circle_fract T j t⟩

/-- The points of an arc belong to the tangle. -/
theorem arc_mem_image (i : Fin T.numArcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arc i t ∈ T.image :=
  mem_iUnion.2 ⟨Sum.inl i, t, ht, rfl⟩

/-- Every tangle in the slab has a bound. -/
theorem exists_isBound : ∃ R, IsBound T R := by
  have hb : Bornology.IsBounded T.image := by
    refine (Bornology.isBounded_iUnion).2 fun c => ?_
    have hc : Continuous (T.curve c) := by
      rcases c with i | j
      exacts [(T.contDiff_arc i).continuous, (T.contDiff_circle j).continuous]
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hc).isBounded.subset (image_mono ?_)
    rcases c with i | j
    exacts [subset_rfl, Ico_subset_Icc_self]
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨max R 0 + 1, by positivity, fun p hp => ?_⟩
  have h : ∀ i, |p i| < max R 0 + 1 := fun i =>
    ((PiLp.norm_apply_le p i).trans (hR p hp)).trans_lt ((le_max_left R 0).trans_lt (lt_add_one _))
  exact ⟨h 0, h 1⟩

variable {T}

/-- A larger number is a bound as well, so that several tangles fit into one box. -/
theorem IsBound.mono {R' : ℝ} (h : IsBound T R) (hR : R ≤ R') : IsBound T R' :=
  ⟨h.1.trans_le hR, fun p hp => ⟨(h.2 p hp).1.trans_le hR, (h.2 p hp).2.trans_le hR⟩⟩

/-- A point of the tangle in the open slab goes to the open box. -/
theorem boxMap_mem_openBox (h : IsBound T R) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ T.image)
    (hp2 : p 2 ∈ Ioo (0 : ℝ) 1) : boxMap R p ∈ TangleB.openBox (2 * R) 1 := by
  obtain ⟨h0, h1⟩ := h.2 p hp
  rw [abs_lt] at h0 h1
  have hR := h.1
  refine ⟨?_, ?_, ?_, ?_, hp2.1, hp2.2⟩ <;> simp only [boxMap]
  · linarith
  · linarith
  · rw [lt_div_iff₀ hR]
    linarith
  · rw [div_lt_one hR]
    exact h1.2

/-- A standard end point of the tangle goes to an end line of the box. -/
theorem boxMap_mem_endLines (h : IsBound T R) (i : Fin T.numArcs) (b : Fin 2) :
    boxMap R (T.arc i ((b : ℕ) : ℝ)) ∈ TangleB.endLines (2 * R) 1 := by
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  obtain ⟨h0, -⟩ := h.2 _ (arc_mem_image T i hb)
  rw [abs_lt] at h0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [boxMap]
  · linarith
  · linarith
  · rw [T.arc_endpoint]
    rcases T.endpoint (i, b) with k | k <;> simp [Canon.tangleBoundaryPoint]
  · rw [T.arc_endpoint]
    rcases T.endpoint (i, b) with k | k <;> simp [Canon.tangleBoundaryPoint]

/-- The tangle in the box `[0, 2 R] × [-1, 1] × [0, 1]` that a tangle in the slab with bound `R`
becomes when it is moved by `R` in the direction of `x` and shrunk by the factor `R` in the
direction of `y`. -/
def toBox (h : IsBound T R) : TangleB T.numArcs T.numCircles where
  width := 2 * R
  height := 1
  width_pos := by linarith [h.1]
  height_pos := one_pos
  arc i t := boxMap R (T.arc i t)
  circle j t := boxMap R (T.circle j t)
  arc_contDiff i := contDiff_boxMap.comp (T.contDiff_arc i)
  circle_contDiff j := contDiff_boxMap.comp (T.contDiff_circle j)
  circle_periodic j t := congrArg (boxMap R) (T.periodic_circle j t)
  arc_deriv_ne_zero i t ht :=
    deriv_boxMap_ne_zero h.1 ((T.contDiff_arc i).differentiable (by simp) t)
      (T.deriv_arc_ne_zero i t ht)
  circle_deriv_ne_zero j t :=
    deriv_boxMap_ne_zero h.1 ((T.contDiff_circle j).differentiable (by simp) t)
      (T.deriv_circle_ne_zero j t)
  arc_injective i i' t ht t' ht' e := by
    have := T.injOn (x₁ := (Sum.inl i, t)) (x₂ := (Sum.inl i', t')) ht ht' (boxMap_injective h.1 e)
    simpa using this
  circle_injective j j' t ht t' ht' e := by
    have := T.injOn (x₁ := (Sum.inr j, t)) (x₂ := (Sum.inr j', t')) ht ht' (boxMap_injective h.1 e)
    simpa using this
  arc_ne_circle i j t ht t' e := by
    have := T.injOn (x₁ := (Sum.inl i, t)) (x₂ := (Sum.inr j, Int.fract t')) ht
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩
      ((boxMap_injective h.1 e).trans (circle_fract T j t').symm)
    simp at this
  arc_mem_openBox i t ht :=
    boxMap_mem_openBox h (arc_mem_image T i (Ioo_subset_Icc_self ht)) (T.arc_mem_slab i t ht)
  circle_mem_openBox j t := boxMap_mem_openBox h (circle_mem_image T j t) (T.circle_mem_slab j t)
  arc_zero_mem i := by simpa using boxMap_mem_endLines h i 0
  arc_one_mem i := by simpa using boxMap_mem_endLines h i 1

/-- A parameter that a component admits: a number of `[0, 1]` on an arc, any number on a circle. -/
def IsParam (p : T.Component × ℝ) : Prop :=
  ∀ i, p.1 = Sum.inl i → p.2 ∈ Icc (0 : ℝ) 1

/-- The parameters in the domain of a component are admitted. -/
theorem isParam_of_mem_domain {p : T.Component × ℝ} (hp : p.2 ∈ T.domain p.1) : IsParam p := by
  rintro i hi
  rwa [hi] at hp

/-- The parameter of a component moved into its domain, by whole periods of a circle. -/
def reduce (c : T.Component) (t : ℝ) : ℝ :=
  Sum.elim (fun _ => t) (fun _ => Int.fract t) c

/-- The moved parameter lies in the domain. -/
theorem reduce_mem_domain {p : T.Component × ℝ} (hp : IsParam p) :
    reduce p.1 p.2 ∈ T.domain p.1 := by
  obtain ⟨i | j, u⟩ := p
  exacts [hp i rfl, ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩]

/-- A parameter and the moved one differ by a whole number, which is zero on an arc. -/
theorem exists_reduce_add (c : T.Component) (t : ℝ) :
    ∃ k : ℤ, t = reduce c t + k ∧ ∀ i, c = Sum.inl i → k = 0 := by
  rcases c with i | j
  · exact ⟨0, by simp [reduce], fun _ _ => rfl⟩
  · exact ⟨⌊t⌋, (Int.fract_add_floor t).symm, by simp⟩

/-- A circle has period one. -/
theorem curve_add_int (c : T.Component) (t : ℝ) {k : ℤ} (hk : ∀ i, c = Sum.inl i → k = 0) :
    T.curve c (t + k) = T.curve c t := by
  rcases c with i | j
  · rw [hk i rfl, Int.cast_zero, add_zero]
  · have h := (T.periodic_circle j).sub_zsmul_eq k (x := t + k)
    rw [zsmul_one, add_sub_cancel_right] at h
    exact h.symm

/-- The moved parameter belongs to the same point. -/
theorem curve_reduce (c : T.Component) (t : ℝ) : T.curve c (reduce c t) = T.curve c t := by
  rcases c with i | j
  exacts [rfl, circle_fract T j t]

/-- The moved parameter belongs to the same velocity. -/
theorem deriv_reduce (c : T.Component) (t : ℝ) :
    deriv (T.curve c) (reduce c t) = deriv (T.curve c) t := by
  rcases c with i | j
  · rfl
  · have h : (fun u => T.circle j (u - ⌊t⌋)) = T.circle j := funext fun u => by
      simpa only [zsmul_one] using (T.periodic_circle j).sub_zsmul_eq ⌊t⌋ (x := u)
    have h' := deriv_comp_sub_const (T.circle j) (⌊t⌋ : ℝ) t
    rw [h] at h'
    exact h'.symm

/-- Two parameters of one point belong to one component and differ by a whole number. -/
theorem eq_of_curve_eq {p q : T.Component × ℝ} (hp : IsParam p) (hq : IsParam q)
    (h : T.curve q.1 q.2 = T.curve p.1 p.2) : q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k := by
  obtain ⟨k, hk, -⟩ := exists_reduce_add p.1 p.2
  obtain ⟨l, hl, -⟩ := exists_reduce_add q.1 q.2
  have e := T.injOn (x₁ := (q.1, reduce q.1 q.2)) (x₂ := (p.1, reduce p.1 p.2))
    (reduce_mem_domain hq) (reduce_mem_domain hp)
    ((curve_reduce _ _).trans (h.trans (curve_reduce _ _).symm))
  simp only [Prod.mk.injEq] at e
  exact ⟨e.1, k - l, by rw [hk, hl, e.2]; push_cast; ring⟩

/-- Two points go over the same point of the plane exactly when their coordinates `x` and `z`
agree. -/
theorem proj_boxMap_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    TangleB.proj (boxMap R p) = TangleB.proj (boxMap R q) ↔ p 0 = q 0 ∧ p 2 = q 2 := by
  simp [TangleB.proj, boxMap]

/-- Two parameters meet in the projection of the slab exactly when their points in the box go over
one point of the plane. -/
theorem meets_iff {p q : T.Component × ℝ} : T.Meets p q ↔
    TangleB.proj (boxMap R (T.curve p.1 p.2)) = TangleB.proj (boxMap R (T.curve q.1 q.2)) := by
  rw [proj_boxMap_eq_iff, Canon.Tangle.Meets, Canon.Tangle.shadow, Canon.Tangle.shadow,
    Prod.mk.injEq]

/-- The two ends of an arc do not lie over the same point of the plane. -/
theorem not_meets_ends (i : Fin T.numArcs) : ¬ T.Meets (Sum.inl i, 0) (Sum.inl i, 1) := by
  intro h
  have h0 := T.arc_endpoint i 0
  have h1 := T.arc_endpoint i 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h0 h1
  have h' : (T.arc i 0) 0 = (T.arc i 1) 0 ∧ (T.arc i 0) 2 = (T.arc i 1) 2 := by
    simpa [Canon.Tangle.Meets, Canon.Tangle.shadow, Canon.Tangle.curve] using h
  have e : T.arc i 0 = T.arc i 1 := by
    ext k
    fin_cases k
    · exact h'.1
    · show (T.arc i 0) 1 = (T.arc i 1) 1
      rw [h0, h1]
      rcases T.endpoint (i, 0) with k | k <;> rcases T.endpoint (i, 1) with l | l <;>
        simp [Canon.tangleBoundaryPoint]
    · exact h'.2
  have := T.injOn (x₁ := (Sum.inl i, 0)) (x₂ := (Sum.inl i, 1)) (by simp) (by simp) e
  simp at this

/-- The components of the tangle in the box. -/
theorem toBox_curve (h : IsBound T R) (c : T.Component) (t : ℝ) :
    (toBox h).curve c t = boxMap R (T.curve c t) := by
  rcases c with i | j <;> rfl

/-- The points of the tangle in the box are the images of the points of the tangle in the slab. -/
theorem toBox_carrier (h : IsBound T R) : (toBox h).carrier = boxMap R '' T.image := by
  ext x
  constructor
  · rintro (hx | hx)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, arc_mem_image T i ht, rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, circle_mem_image T j t, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i | j, t, ht, rfl⟩ := mem_iUnion.1 hx
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- **Double points.** A parameter of a tangle in the slab is a double point of the projection
exactly when its point lies over a crossing of the plane diagram of the tangle in the box. -/
theorem isDoublePoint_iff (h : IsBound T R) {p : T.Component × ℝ} (hp : IsParam p) :
    T.IsDoublePoint p ↔ TangleB.proj ((toBox h).curve p.1 p.2) ∈ (toBox h).crossings := by
  have hmem : ∀ {q : T.Component × ℝ}, IsParam q → T.curve q.1 q.2 ∈ T.image := fun {q} hq =>
    mem_iUnion.2 ⟨q.1, reduce q.1 q.2, reduce_mem_domain hq, curve_reduce _ _⟩
  rw [toBox_curve]
  constructor
  · rintro ⟨q, hq, hne, hm⟩
    have hq' := isParam_of_mem_domain hq
    refine ⟨_, toBox_carrier h ▸ mem_image_of_mem _ (hmem hp), _,
      toBox_carrier h ▸ mem_image_of_mem _ (hmem hq'), fun e => hne ?_, rfl, meets_iff.1 hm⟩
    exact eq_of_curve_eq hp hq' (boxMap_injective h.1 e).symm
  · rintro ⟨a, ha, b, hb, hab, hpa, hpb⟩
    rw [toBox_carrier] at ha hb
    obtain ⟨c, hc, hne, hpc⟩ : ∃ c ∈ T.image, c ≠ T.curve p.1 p.2 ∧
        TangleB.proj (boxMap R c) = TangleB.proj (boxMap R (T.curve p.1 p.2)) := by
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      by_cases he : a = T.curve p.1 p.2
      · exact ⟨b, hb, fun e => hab (by rw [he, e]), hpb⟩
      · exact ⟨a, ha, he, hpa⟩
    obtain ⟨q, t, ht, rfl⟩ := mem_iUnion.1 hc
    refine ⟨(q, t), ht, ?_, meets_iff.2 hpc⟩
    rintro ⟨rfl : q = p.1, k, hk : p.2 = t + k⟩
    obtain ⟨i | j, u⟩ := p
    · have hu := hp i rfl
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      simp only at hk
      have h1 : (k : ℝ) ≤ 1 := by linarith [hu.2, ht'.1]
      have h2 : (-1 : ℝ) ≤ k := by linarith [hu.1, ht'.2]
      have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by
        have h1' : k ≤ 1 := by exact_mod_cast h1
        have h2' : -1 ≤ k := by exact_mod_cast h2
        omega
      rcases hk' with rfl | rfl | rfl
      · exact hne (by simp [hk])
      · obtain rfl : t = 0 := by push_cast at hk; linarith [hu.2, ht'.1]
        obtain rfl : u = 1 := by push_cast at hk; linarith
        exact not_meets_ends i (meets_iff.2 hpc)
      · obtain rfl : t = 1 := by push_cast at hk; linarith [hu.1, ht'.2]
        obtain rfl : u = 0 := by push_cast at hk; linarith
        exact not_meets_ends i (meets_iff.2 hpc.symm)
    · obtain rfl : u = t + k := hk
      exact hne (curve_add_int (Sum.inr j) t (by simp)).symm

/-- The velocity of the projection of a component. -/
theorem deriv_shadow (c : T.Component) (t : ℝ) :
    deriv (T.shadow c) t = (deriv (T.curve c) t 0, deriv (T.curve c) t 2) := by
  have hd : DifferentiableAt ℝ (T.curve c) t := by
    rcases c with i | j
    exacts [(T.contDiff_arc i).differentiable (by simp) t,
      (T.contDiff_circle j).differentiable (by simp) t]
  have hi : ∀ i : Fin 3, HasDerivAt (fun s => T.curve c s i) (deriv (T.curve c) t i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  exact ((hi 0).prodMk (hi 2)).deriv

/-- The velocities of the tangle in the box. -/
theorem toBox_deriv (h : IsBound T R) (c : T.Component) (t : ℝ) :
    deriv ((toBox h).curve c) t =
      (deriv (T.curve c) t 0, deriv (T.curve c) t 1 / R, deriv (T.curve c) t 2) := by
  have hd : DifferentiableAt ℝ (T.curve c) t := by
    rcases c with i | j
    exacts [(T.contDiff_arc i).differentiable (by simp) t,
      (T.contDiff_circle j).differentiable (by simp) t]
  rw [funext (toBox_curve h c)]
  exact (hasDerivAt_boxMap hd.hasDerivAt).deriv

/-- The projected velocities do not change. -/
theorem proj_toBox_deriv (h : IsBound T R) (c : T.Component) (t : ℝ) :
    TangleB.proj (deriv ((toBox h).curve c) t) = deriv (T.shadow c) t := by
  rw [toBox_deriv, deriv_shadow]
  rfl

/-- The points of the tangle in the box with their velocities come from the parameters in the
domains of the components. -/
theorem mem_jets_iff (h : IsBound T R) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (toBox h).jets ↔ ∃ p : T.Component × ℝ, p.2 ∈ T.domain p.1 ∧
      j = ((toBox h).curve p.1 p.2, deriv ((toBox h).curve p.1) p.2) := by
  constructor
  · have key : ∀ p : T.Component × ℝ, IsParam p →
        ∃ q : T.Component × ℝ, q.2 ∈ T.domain q.1 ∧
          ((toBox h).curve p.1 p.2, deriv ((toBox h).curve p.1) p.2) =
            ((toBox h).curve q.1 q.2, deriv ((toBox h).curve q.1) q.2) := fun p hp =>
      ⟨(p.1, reduce p.1 p.2), reduce_mem_domain hp, by
        simp only [toBox_curve, toBox_deriv, curve_reduce, deriv_reduce]⟩
    rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact key (Sum.inl i, t) fun _ _ => ht
    · exact key (Sum.inr k, t) fun _ hi => absurd hi (by simp)
  · rintro ⟨⟨i | k, t⟩, ht, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨k, t, rfl⟩

/-- **Generic projections.** The projection of a tangle in the slab is generic exactly when that of
the tangle in the box is. -/
theorem isGeneric_iff (h : IsBound T R) : T.IsGeneric ↔ (toBox h).HasGenericProjection := by
  have hinj : ∀ {p q : T.Component × ℝ}, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
      ((toBox h).curve p.1 p.2 = (toBox h).curve q.1 q.2 ↔ p = q) := fun {p q} hp hq => by
    rw [toBox_curve, toBox_curve]
    exact ⟨fun e => T.injOn hp hq (boxMap_injective h.1 e), fun e => by rw [e]⟩
  have hmem : ∀ {x}, x ∈ (toBox h).carrier ↔ ∃ p : T.Component × ℝ, p.2 ∈ T.domain p.1 ∧
      x = (toBox h).curve p.1 p.2 := fun {x} => by
    rw [toBox_carrier]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact ⟨(c, t), ht, (toBox_curve h c t).symm⟩
    · rintro ⟨⟨c, t⟩, ht, rfl⟩
      exact ⟨_, mem_iUnion.2 ⟨c, t, ht, rfl⟩, (toBox_curve h c t).symm⟩
  have hmeets : ∀ {p q : T.Component × ℝ}, T.Meets p q ↔
      TangleB.proj ((toBox h).curve p.1 p.2) = TangleB.proj ((toBox h).curve q.1 q.2) :=
    fun {p q} => by rw [toBox_curve, toBox_curve, meets_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨p, hp, rfl⟩ := (mem_jets_iff h).1 hj
      rw [proj_toBox_deriv]
      exact h₁ _ _ hp
    · intro j hj j' hj' hne hpr
      obtain ⟨p, hp, rfl⟩ := (mem_jets_iff h).1 hj
      obtain ⟨q, hq, rfl⟩ := (mem_jets_iff h).1 hj'
      rw [proj_toBox_deriv, proj_toBox_deriv]
      exact h₃ p q hp hq (fun e => hne ((hinj hp hq).2 e)) (hmeets.2 hpr)
    · intro x hx y hy z hz hxy hyz
      obtain ⟨p, hp, rfl⟩ := hmem.1 hx
      obtain ⟨q, hq, rfl⟩ := hmem.1 hy
      obtain ⟨r, hr, rfl⟩ := hmem.1 hz
      rw [hinj hp hq, hinj hq hr, hinj hp hr]
      have := h₂ p q r hp hq hr (hmeets.2 hxy) (hmeets.2 (hxy.trans hyz))
      tauto
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun c t ht => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
    · rw [← proj_toBox_deriv h]
      exact h₁ _ ((mem_jets_iff h).2 ⟨(c, t), ht, rfl⟩)
    · have := h₃ _ (hmem.2 ⟨p, hp, rfl⟩) _ (hmem.2 ⟨q, hq, rfl⟩) _ (hmem.2 ⟨r, hr, rfl⟩)
        (hmeets.1 hpq) ((hmeets.1 hpq).symm.trans (hmeets.1 hpr))
      rw [hinj hp hq, hinj hq hr, hinj hp hr] at this
      tauto
    · have := h₂ _ ((mem_jets_iff h).2 ⟨p, hp, rfl⟩) _ ((mem_jets_iff h).2 ⟨q, hq, rfl⟩)
        (fun e => hne ((hinj hp hq).1 e)) (hmeets.1 hpq)
      rwa [proj_toBox_deriv, proj_toBox_deriv] at this

end Published3.Links.Slab
