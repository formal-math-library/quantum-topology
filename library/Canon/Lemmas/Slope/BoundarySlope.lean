/-
First properties of slope curves and of boundary slopes of surfaces.
-/
import Canon.Slope.BoundarySlope
import Canon.Lemmas.Slope.TorusCurve

/-!
# Slope curves and boundary slopes: first properties

Let `T` be a tube of a link.  This file proves the basic facts on the simple closed curves of a
given slope on a boundary torus of `T` (`Knot.Tube.IsSlopeCurve`), on the sets that meet the
boundary torus in such curves (`Knot.Tube.HasSlopeCurves`) and on the surfaces of a given boundary
slope (`Knot.Tube.HasBoundarySlope`):

* the meridian has slope `1/0`, the parallel has slope `0/1`, and the straight line
  `t ↦ T i (q t, e^{i p t})` with coprime `p`, `q` has slope `p/q`;
* the slope is a pair of coprime integers up to a common sign, and in a Hausdorff manifold a
  curve has only one slope;
* a slope curve is a compact connected subset of the boundary torus;
* a set that meets the boundary torus in one slope curve, or in two disjoint ones, meets it in
  curves of that slope;
* a surface of a given boundary slope is closed and has only one slope;
* an essential surface of a given boundary slope (`Knot.Tube.IsSlopeSurface`) is closed, has
  only one slope, and its slope is a boundary slope of the knot (`Knot.IsBoundarySlope`); being a
  boundary slope depends only on the ratio.
-/

open scoped Manifold ContDiff
open Set

namespace Knot.Tube

open Knot.SlopeCurve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Two coprime pairs of integers that are proportional are equal or opposite. -/
theorem eq_or_eq_neg_of_mul_eq_mul {p q p' q' : ℤ} (h : IsCoprime p q) (h' : IsCoprime p' q')
    (he : p * q' = q * p') : (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨u', v', huv'⟩ := h'
  have h1 : p' = (u * p' + v * q') * p := by linear_combination (-p') * huv - v * he
  have h2 : q' = (u * p' + v * q') * q := by linear_combination (-q') * huv + u * he
  have h3 : p = (u' * p + v' * q) * p' := by linear_combination (-p) * huv' + v' * he
  have h4 : q = (u' * p + v' * q) * q' := by linear_combination (-q) * huv' - u' * he
  have h5 : (u * p' + v * q') * (u' * p + v' * q) = 1 := by
    have e1 : ((u * p' + v * q') * (u' * p + v' * q) - 1) * p' = 0 := by
      linear_combination (-(u * p' + v * q')) * h3 - h1
    have e2 : ((u * p' + v * q') * (u' * p + v' * q) - 1) * q' = 0 := by
      linear_combination (-(u * p' + v * q')) * h4 - h2
    linear_combination u' * e1 + v' * e2 - ((u * p' + v * q') * (u' * p + v' * q) - 1) * huv'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h5 with hd | hd
  · left
    rw [hd] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · right
    rw [hd] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- The integers `p`, `q` of a slope curve are coprime. -/
theorem IsSlopeCurve.isCoprime {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) : IsCoprime p q := h.1

/-- A curve of slope `p/q` has slope `(-p)/(-q)` as well: run through it backwards. -/
theorem IsSlopeCurve.neg {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) : T.IsSlopeCurve i C (-p) (-q) := by
  obtain ⟨hcop, a, b, ha, hb, hqa, hpb, hinj, hC⟩ := h
  refine ⟨hcop.neg_neg, fun t => a (-t), fun t => b (-t), ha.comp continuous_neg,
    hb.comp continuous_neg, fun t => ?_, fun t => ?_, fun s t hst => ?_, ?_⟩
  · have h1 := hqa (-(t + 2 * Real.pi))
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h1
    push_cast
    linarith
  · have h1 := hpb (-(t + 2 * Real.pi))
    rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at h1
    push_cast
    linarith
  · obtain ⟨k, hk⟩ := hinj (-s) (-t) hst
    exact ⟨-k, by push_cast; linarith⟩
  · rw [hC]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩

/-- The pair `(p, q)` of a slope curve is defined up to a common sign. -/
theorem isSlopeCurve_neg_iff {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ} :
    T.IsSlopeCurve i C (-p) (-q) ↔ T.IsSlopeCurve i C p q :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- A slope curve lies on the boundary torus. -/
theorem IsSlopeCurve.subset_boundaryTorus {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) : C ⊆ T.boundaryTorus i := by
  obtain ⟨-, a, b, -, -, -, -, -, rfl⟩ := h
  rintro _ ⟨t, rfl⟩
  exact T.torus_apply_mem_boundaryTorus i _ _

/-- A slope curve is connected. -/
theorem IsSlopeCurve.isConnected {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) : IsConnected C := by
  obtain ⟨-, a, b, ha, hb, -, -, -, rfl⟩ := h
  exact isConnected_range (T.continuous_torus_curve i ha hb)

/-- A slope curve is compact. -/
theorem IsSlopeCurve.isCompact {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) : IsCompact C := by
  obtain ⟨-, a, b, ha, hb, hqa, hpb, -, rfl⟩ := h
  have hper : Function.Periodic (fun t => T i (a t, Complex.exp (b t * Complex.I)))
      (2 * Real.pi) := fun t => T.torus_curve_periodic i hqa hpb t
  rw [← hper.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image (T.continuous_torus_curve i ha hb)

/-- In a Hausdorff manifold a curve on the boundary torus has only one slope: two pairs `(p, q)`
for the same curve are equal or opposite. -/
theorem IsSlopeCurve.eq_or_eq_neg [T2Space M] {T : Tube L} {i : Fin n} {C : Set M}
    {p q p' q' : ℤ} (h : T.IsSlopeCurve i C p q) (h' : T.IsSlopeCurve i C p' q') :
    (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  obtain ⟨hcop, a, b, ha, hb, hqa, hpb, -, hC⟩ := h
  obtain ⟨hcop', a', b', ha', hb', hqa', hpb', hinj', hC'⟩ := h'
  have hsub : ∀ t, ∃ u, T i (a t, Complex.exp (b t * Complex.I)) =
      T i (a' u, Complex.exp (b' u * Complex.I)) := by
    intro t
    have h1 : T i (a t, Complex.exp (b t * Complex.I)) ∈ C := by
      rw [hC]
      exact ⟨t, rfl⟩
    rw [hC'] at h1
    obtain ⟨u, hu⟩ := h1
    exact ⟨u, hu.symm⟩
  obtain ⟨d, hp, hq⟩ :=
    T.exists_int_mul_eq_of_subset_range i ha hb ha' hb' hqa hpb hqa' hpb' hinj' hsub
  refine eq_or_eq_neg_of_mul_eq_mul hcop hcop' ?_
  rw [hp, hq]
  ring

/-- A straight line `t ↦ T i (q t + α, e^{i (p t + β)})` on the boundary torus, for coprime
integers `p` and `q`, is a simple closed curve of slope `p/q`. -/
theorem isSlopeCurve_line (T : Tube L) (i : Fin n) {p q : ℤ} (h : IsCoprime p q) (α β : ℝ) :
    T.IsSlopeCurve i (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) p q :=
  ⟨h, fun t => q * t + α, fun t => p * t + β, by fun_prop, by fun_prop, fun t => by ring,
    fun t => by ring, fun _ _ hst => T.torus_line_injective i h α β hst, rfl⟩

/-- A straight line `t ↦ T i (q t + α, e^{i (p t + β)})` with coprime `p`, `q` has the slope
`p/q` and no other: it has slope `p'/q'` exactly if `(p', q')` is `(p, q)` or `(-p, -q)`. -/
theorem isSlopeCurve_line_iff (T : Tube L) (i : Fin n) {p q : ℤ} (h : IsCoprime p q) (α β : ℝ)
    {p' q' : ℤ} :
    T.IsSlopeCurve i (range fun t : ℝ =>
      T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I))) p' q' ↔
      (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  constructor
  · rintro ⟨hcop', a, b, ha, hb, hqa, hpb, -, hC⟩
    refine eq_or_eq_neg_of_mul_eq_mul h hcop' ?_
    refine T.mul_eq_mul_of_mem_line i p q α β ha hb hqa hpb fun t => ?_
    have h1 : T i (a t, Complex.exp (b t * Complex.I)) ∈ range fun t : ℝ =>
        T i ((q : ℝ) * t + α, Complex.exp (((p : ℝ) * t + β : ℝ) * Complex.I)) := by
      rw [hC]
      exact ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := h1
    exact ⟨u, hu.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact T.isSlopeCurve_line i h α β
    · exact (T.isSlopeCurve_line i h α β).neg

/-- The meridian of a tube is a curve of slope `1/0`. -/
theorem isSlopeCurve_meridian (T : Tube L) (i : Fin n) :
    T.IsSlopeCurve i (range (T.meridian i 0)) 1 0 := by
  rw [range_meridian_eq_line]
  exact T.isSlopeCurve_line i isCoprime_one_left 0 0

/-- The parallel of a tube is a curve of slope `0/1`. -/
theorem isSlopeCurve_parallel (T : Tube L) (i : Fin n) :
    T.IsSlopeCurve i (range (T.parallel i 0)) 0 1 := by
  rw [range_parallel_eq_line]
  exact T.isSlopeCurve_line i isCoprime_one_right 0 0

/-- The slopes of the meridian are `1/0` and `(-1)/0` only. -/
theorem isSlopeCurve_meridian_iff (T : Tube L) (i : Fin n) {p q : ℤ} :
    T.IsSlopeCurve i (range (T.meridian i 0)) p q ↔ (p = 1 ∨ p = -1) ∧ q = 0 := by
  rw [range_meridian_eq_line, T.isSlopeCurve_line_iff i isCoprime_one_left 0 0]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl | rfl, rfl⟩ <;> simp

/-- The slopes of the parallel are `0/1` and `0/(-1)` only. -/
theorem isSlopeCurve_parallel_iff (T : Tube L) (i : Fin n) {p q : ℤ} :
    T.IsSlopeCurve i (range (T.parallel i 0)) p q ↔ p = 0 ∧ (q = 1 ∨ q = -1) := by
  rw [range_parallel_eq_line, T.isSlopeCurve_line_iff i isCoprime_one_right 0 0]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro ⟨rfl, rfl | rfl⟩ <;> simp

/-- In a Hausdorff manifold a slope curve is closed. -/
theorem IsSlopeCurve.isClosed [T2Space M] {T : Tube L} {i : Fin n} {C : Set M} {p q : ℤ}
    (h : T.IsSlopeCurve i C p q) : IsClosed C := h.isCompact.isClosed

/-- A single point is not a slope curve. -/
theorem not_isSlopeCurve_singleton (T : Tube L) (i : Fin n) (x : M) (p q : ℤ) :
    ¬ T.IsSlopeCurve i {x} p q := by
  rintro ⟨-, a, b, -, -, -, -, hinj, hC⟩
  have h0 : T i (a 0, Complex.exp (b 0 * Complex.I)) ∈ ({x} : Set M) := by
    rw [hC]
    exact ⟨0, rfl⟩
  have h1 : T i (a Real.pi, Complex.exp (b Real.pi * Complex.I)) ∈ ({x} : Set M) := by
    rw [hC]
    exact ⟨Real.pi, rfl⟩
  obtain ⟨k, hk⟩ := hinj 0 Real.pi (h0.trans h1.symm)
  have h3 : (-1 : ℝ) = (2 * k : ℤ) := by
    push_cast
    have := Real.pi_pos
    field_simp at hk ⊢
    nlinarith
  have h4 : (-1 : ℤ) = 2 * k := by exact_mod_cast h3
  omega

/-- The union of the meridian and the parallel of a tube, two circles that cross in one point,
is not a slope curve, whatever the slope. -/
theorem not_isSlopeCurve_meridian_union_parallel (T : Tube L) (i : Fin n) (p q : ℤ) :
    ¬ T.IsSlopeCurve i (range (T.meridian i 0) ∪ range (T.parallel i 0)) p q := by
  rintro ⟨-, a, b, ha, hb, hqa, hpb, hinj, hC⟩
  exact T.range_ne_meridian_union_parallel i ha hb (fun t => T.torus_curve_periodic i hqa hpb t)
    hinj hC.symm

section Knot

variable {K : Link (𝓡 3) M 1}

/-- Whether a set meets the boundary torus in curves of a given slope depends only on its
intersection with the boundary torus. -/
theorem hasSlopeCurves_inter_iff (T : Tube K) (S : Set M) (p q : ℤ) :
    T.HasSlopeCurves (S ∩ T.boundaryTorus 0) p q ↔ T.HasSlopeCurves S p q := by
  rw [HasSlopeCurves, HasSlopeCurves, inter_assoc, inter_self]

/-- The integers `p`, `q` of the slope of the curves in which a set meets the boundary torus are
coprime. -/
theorem HasSlopeCurves.isCoprime {T : Tube K} {S : Set M} {p q : ℤ}
    (h : T.HasSlopeCurves S p q) : IsCoprime p q := by
  obtain ⟨⟨x, hx⟩, h2⟩ := h
  exact (h2 x hx).isCoprime

/-- A set that meets the boundary torus in curves of slope `p/q` meets it in curves of slope
`(-p)/(-q)` as well. -/
theorem HasSlopeCurves.neg {T : Tube K} {S : Set M} {p q : ℤ}
    (h : T.HasSlopeCurves S p q) : T.HasSlopeCurves S (-p) (-q) :=
  ⟨h.1, fun x hx => (h.2 x hx).neg⟩

/-- The pair `(p, q)` of the slope of the curves in which a set meets the boundary torus is
defined up to a common sign. -/
theorem hasSlopeCurves_neg_iff {T : Tube K} {S : Set M} {p q : ℤ} :
    T.HasSlopeCurves S (-p) (-q) ↔ T.HasSlopeCurves S p q :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- In a Hausdorff manifold the curves in which a set meets the boundary torus have only one
slope. -/
theorem HasSlopeCurves.eq_or_eq_neg [T2Space M] {T : Tube K} {S : Set M} {p q p' q' : ℤ}
    (h : T.HasSlopeCurves S p q) (h' : T.HasSlopeCurves S p' q') :
    (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  obtain ⟨x, hx⟩ := h.1
  exact (h.2 x hx).eq_or_eq_neg (h'.2 x hx)

/-- A set that meets the boundary torus in a single curve of slope `p/q` meets it in curves of
slope `p/q`. -/
theorem hasSlopeCurves_of_inter_eq {T : Tube K} {S C : Set M} {p q : ℤ}
    (hS : S ∩ T.boundaryTorus 0 = C) (hC : T.IsSlopeCurve 0 C p q) :
    T.HasSlopeCurves S p q := by
  rw [HasSlopeCurves, hS]
  refine ⟨hC.isConnected.nonempty, fun x hx => ?_⟩
  rwa [hC.isConnected.isPreconnected.connectedComponentIn hx]

/-- A set that meets the boundary torus in two disjoint closed curves of slope `p/q` meets it in
curves of slope `p/q`. -/
theorem hasSlopeCurves_of_inter_eq_union {T : Tube K} {S C C' : Set M} {p q : ℤ}
    (hS : S ∩ T.boundaryTorus 0 = C ∪ C') (hC : T.IsSlopeCurve 0 C p q)
    (hC' : T.IsSlopeCurve 0 C' p q) (hcl : IsClosed C) (hcl' : IsClosed C')
    (hdisj : Disjoint C C') : T.HasSlopeCurves S p q := by
  rw [HasSlopeCurves, hS]
  refine ⟨hC.isConnected.nonempty.mono subset_union_left, ?_⟩
  rintro x (hx | hx)
  · rwa [connectedComponentIn_union_of_disjoint hcl hcl' hdisj hC.isConnected.isPreconnected hx]
  · rw [union_comm]
    rwa [connectedComponentIn_union_of_disjoint hcl' hcl hdisj.symm
      hC'.isConnected.isPreconnected hx]

end Knot

section Surface

variable [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1} {o : Manifold.Orientation (𝓡 3) M}
  {T : Tube K} {S : Set ↥T.exterior} {p q : ℤ}

/-- The tube of a surface of a given boundary slope is zero-framed. -/
theorem HasBoundarySlope.isZeroFramed (h : T.HasBoundarySlope o S p q) : T.IsZeroFramed := h.1

/-- The tube of a surface of a given boundary slope preserves orientation. -/
theorem HasBoundarySlope.preservesOrientation (h : T.HasBoundarySlope o S p q) :
    T.PreservesOrientation o := h.2.1

/-- A surface of a given boundary slope is a properly embedded surface of the exterior. -/
theorem HasBoundarySlope.isProperSubmanifold (h : T.HasBoundarySlope o S p q) :
    TopManifold.IsProperSubmanifold 3 2 S := h.2.2.1

/-- A surface of boundary slope `p/q` meets the boundary torus in curves of slope `p/q`. -/
theorem HasBoundarySlope.hasSlopeCurves (h : T.HasBoundarySlope o S p q) :
    T.HasSlopeCurves (Subtype.val '' S) p q := h.2.2.2

/-- The integers `p`, `q` of a boundary slope are coprime. -/
theorem HasBoundarySlope.isCoprime (h : T.HasBoundarySlope o S p q) : IsCoprime p q :=
  h.hasSlopeCurves.isCoprime

/-- A surface of boundary slope `p/q` has boundary slope `(-p)/(-q)` as well. -/
theorem HasBoundarySlope.neg (h : T.HasBoundarySlope o S p q) :
    T.HasBoundarySlope o S (-p) (-q) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.neg⟩

/-- The pair `(p, q)` of a boundary slope is defined up to a common sign. -/
theorem hasBoundarySlope_neg_iff : T.HasBoundarySlope o S (-p) (-q) ↔ T.HasBoundarySlope o S p q :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- In a Hausdorff manifold a surface has only one boundary slope. -/
theorem HasBoundarySlope.eq_or_eq_neg [T2Space M] {p' q' : ℤ} (h : T.HasBoundarySlope o S p q)
    (h' : T.HasBoundarySlope o S p' q') : (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) :=
  h.hasSlopeCurves.eq_or_eq_neg h'.hasSlopeCurves

/-- A surface of a given boundary slope is a closed subset of the exterior. -/
theorem HasBoundarySlope.isClosed (h : T.HasBoundarySlope o S p q) : IsClosed S :=
  h.isProperSubmanifold.2.1

/-- In a compact manifold a surface of a given boundary slope is compact. -/
theorem HasBoundarySlope.isCompact [CompactSpace M] (h : T.HasBoundarySlope o S p q) :
    IsCompact S :=
  haveI : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  h.isClosed.isCompact

/-- A surface of a given boundary slope meets the boundary torus of the tube. -/
theorem HasBoundarySlope.nonempty_inter (h : T.HasBoundarySlope o S p q) :
    (S ∩ Subtype.val ⁻¹' T.boundaryTorus 0).Nonempty := by
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := h.hasSlopeCurves.1
  exact ⟨y, hy, hx⟩

/-- An essential surface of boundary slope `p/q` in the exterior of a tube: the tube is
zero-framed and preserves orientation, the surface is essential in the exterior, and it meets
the boundary torus in curves of slope `p/q`. -/
theorem isSlopeSurface_iff :
    T.IsSlopeSurface o S p q ↔ T.IsZeroFramed ∧ T.PreservesOrientation o ∧
      Manifold3.IsEssentialSurface S ∧ T.HasSlopeCurves (Subtype.val '' S) p q :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2⟩, fun h => ⟨h.2.2.1, h.1, h.2.1, h.2.2.1.1, h.2.2.2⟩⟩

/-- An essential surface of a given boundary slope is an essential surface of the exterior. -/
theorem IsSlopeSurface.isEssentialSurface (h : T.IsSlopeSurface o S p q) :
    Manifold3.IsEssentialSurface S := h.1

/-- An essential surface of boundary slope `p/q` has boundary slope `p/q`. -/
theorem IsSlopeSurface.hasBoundarySlope (h : T.IsSlopeSurface o S p q) :
    T.HasBoundarySlope o S p q := h.2

/-- The tube of an essential surface of a given boundary slope is zero-framed. -/
theorem IsSlopeSurface.isZeroFramed (h : T.IsSlopeSurface o S p q) : T.IsZeroFramed :=
  h.hasBoundarySlope.isZeroFramed

/-- The tube of an essential surface of a given boundary slope preserves orientation. -/
theorem IsSlopeSurface.preservesOrientation (h : T.IsSlopeSurface o S p q) :
    T.PreservesOrientation o := h.hasBoundarySlope.preservesOrientation

/-- An essential surface of boundary slope `p/q` meets the boundary torus in curves of slope
`p/q`. -/
theorem IsSlopeSurface.hasSlopeCurves (h : T.IsSlopeSurface o S p q) :
    T.HasSlopeCurves (Subtype.val '' S) p q := h.hasBoundarySlope.hasSlopeCurves

/-- The integers `p`, `q` of the slope of an essential surface are coprime. -/
theorem IsSlopeSurface.isCoprime (h : T.IsSlopeSurface o S p q) : IsCoprime p q :=
  h.hasBoundarySlope.isCoprime

/-- An essential surface of boundary slope `p/q` has boundary slope `(-p)/(-q)` as well. -/
theorem IsSlopeSurface.neg (h : T.IsSlopeSurface o S p q) : T.IsSlopeSurface o S (-p) (-q) :=
  ⟨h.1, h.2.neg⟩

/-- The pair `(p, q)` of the slope of an essential surface is defined up to a common sign. -/
theorem isSlopeSurface_neg_iff : T.IsSlopeSurface o S (-p) (-q) ↔ T.IsSlopeSurface o S p q :=
  ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

/-- In a Hausdorff manifold an essential surface has only one boundary slope. -/
theorem IsSlopeSurface.eq_or_eq_neg [T2Space M] {p' q' : ℤ} (h : T.IsSlopeSurface o S p q)
    (h' : T.IsSlopeSurface o S p' q') : (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) :=
  h.hasBoundarySlope.eq_or_eq_neg h'.hasBoundarySlope

/-- An essential surface of a given boundary slope is a closed subset of the exterior. -/
theorem IsSlopeSurface.isClosed (h : T.IsSlopeSurface o S p q) : IsClosed S :=
  h.hasBoundarySlope.isClosed

/-- In a compact manifold an essential surface of a given boundary slope is compact. -/
theorem IsSlopeSurface.isCompact [CompactSpace M] (h : T.IsSlopeSurface o S p q) :
    IsCompact S :=
  h.hasBoundarySlope.isCompact

/-- An essential surface of a given boundary slope meets the boundary torus of the tube. -/
theorem IsSlopeSurface.nonempty_inter (h : T.IsSlopeSurface o S p q) :
    (S ∩ Subtype.val ⁻¹' T.boundaryTorus 0).Nonempty :=
  h.hasBoundarySlope.nonempty_inter

end Surface

end Knot.Tube

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {a b : ℤ}

/-- The slope of an essential surface in the exterior of a knot is a boundary slope of the knot,
in every way of writing it as a ratio of integers. -/
theorem Tube.IsSlopeSurface.isBoundarySlope_of_mul_eq {T : Tube K} {S : Set ↥T.exterior}
    {p q : ℤ} (h : T.IsSlopeSurface o S p q) (hab : a ≠ 0 ∨ b ≠ 0) (he : a * q = b * p) :
    IsBoundarySlope o K a b :=
  ⟨hab, p, q, h.isCoprime, he, T, S, h⟩

/-- The slope of an essential surface in the exterior of a knot is a boundary slope of the
knot. -/
theorem Tube.IsSlopeSurface.isBoundarySlope {T : Tube K} {S : Set ↥T.exterior} {p q : ℤ}
    (h : T.IsSlopeSurface o S p q) : IsBoundarySlope o K p q := by
  refine h.isBoundarySlope_of_mul_eq ?_ (mul_comm p q)
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  have h0 := h.isCoprime
  rw [hc.1, hc.2] at h0
  exact not_isCoprime_zero_zero h0

/-- The pair `(0, 0)`, which has no ratio, is not a boundary slope. -/
theorem not_isBoundarySlope_zero_zero : ¬ IsBoundarySlope o K 0 0 := fun h => by
  simpa using h.1

/-- Whether `a/b` is a boundary slope of a knot depends only on the ratio: a pair `(a', b')`,
not both zero, that is proportional to `(a, b)` gives a boundary slope as well. -/
theorem IsBoundarySlope.of_mul_eq {a' b' : ℤ} (h : IsBoundarySlope o K a b)
    (he : a * b' = b * a') (hab : a' ≠ 0 ∨ b' ≠ 0) : IsBoundarySlope o K a' b' := by
  obtain ⟨h0, p, q, hcop, hpq, T, S, hS⟩ := h
  refine ⟨hab, p, q, hcop, ?_, T, S, hS⟩
  rcases h0 with ha | hb
  · refine mul_left_cancel₀ ha ?_
    linear_combination a' * hpq - p * he
  · refine mul_left_cancel₀ hb ?_
    linear_combination b' * hpq - q * he

/-- Multiplying numerator and denominator by a non-zero integer does not change a boundary
slope. -/
theorem isBoundarySlope_mul_left_iff {c : ℤ} (hc : c ≠ 0) :
    IsBoundarySlope o K (c * a) (c * b) ↔ IsBoundarySlope o K a b := by
  constructor
  · intro h
    refine h.of_mul_eq (by ring) ?_
    rcases h.1 with h1 | h1
    · exact Or.inl (right_ne_zero_of_mul h1)
    · exact Or.inr (right_ne_zero_of_mul h1)
  · intro h
    refine h.of_mul_eq (by ring) ?_
    rcases h.1 with h1 | h1
    · exact Or.inl (mul_ne_zero hc h1)
    · exact Or.inr (mul_ne_zero hc h1)

/-- Changing the signs of numerator and denominator does not change a boundary slope. -/
theorem isBoundarySlope_neg_iff : IsBoundarySlope o K (-a) (-b) ↔ IsBoundarySlope o K a b := by
  simpa using isBoundarySlope_mul_left_iff (o := o) (K := K) (a := a) (b := b)
    (c := -1) (by norm_num)

/-- For coprime integers `a`, `b`, the ratio `a/b` is a boundary slope of a knot exactly when the
exterior of the knot contains an essential surface of boundary slope `a/b`. -/
theorem isBoundarySlope_iff_of_isCoprime (hab : IsCoprime a b) :
    IsBoundarySlope o K a b ↔
      ∃ (T : Tube K) (S : Set ↥T.exterior), T.IsSlopeSurface o S a b := by
  constructor
  · rintro ⟨-, p, q, hcop, hpq, T, S, hS⟩
    refine ⟨T, S, ?_⟩
    rcases Tube.eq_or_eq_neg_of_mul_eq_mul hcop hab (by linear_combination -hpq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hS
    · exact hS.neg
  · rintro ⟨T, S, hS⟩
    exact hS.isBoundarySlope

end Knot
