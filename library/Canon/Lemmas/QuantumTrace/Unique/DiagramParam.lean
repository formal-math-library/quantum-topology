/-
Admissible heights over a diagram of a triangulated surface: heights which are separated at the
crossings and at the ends on every edge make the vertical bands a tangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces

/-!
# Admissible heights over a diagram

Let `lam` be a smooth ideal triangulation of a surface all of whose edges are boundary edges, and
let the closed curves `y i` of the faces `g i` and the arcs `x j` of the faces `f j` form a
diagram (`Skein.IsTangleDiagram`).  This file shows when the vertical annuli over the closed
curves and the vertical bands over the arcs, with heights `ηc i`, `ηa j` and half-width `r`,
parametrise a stated tangle, that is when `Skein.IsDiagramParam lam g y f x ηc ηa r` holds: the
only conditions are on the heights at the two times of every crossing and on the heights of the
ends, edge by edge.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.mfderivWithin_arcCurve_ne_zero_of_mem`: the curve of a
  smooth triangulated surface along a regular curve of a face is regular.
* `Skein.IsTangleDiagram.isDiagramParam`: smooth heights which differ by more than `2 * r` at
  the two times of every crossing and at two different ends on one edge are admissible.
* `Skein.IsDiagramParam.two_mul_lt_abs_diagramHeight_sub`,
  `Skein.IsDiagramParam.two_mul_lt_abs_arcEndHeight_sub`: conversely, admissible heights differ
  by more than `2 * r` at the two times of a crossing and at two different ends on one edge.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The point of the curve of the surface along a curve of barycentric coordinates depends only
on the face and on the coordinates. -/
theorem arcCurve_congr (lam : IdealTriangulation S F E) {f f' : F} {x x' : ℝ → Fin 3 → ℝ}
    {τ τ' : ℝ} (hf : f = f') (hx : x τ = x' τ') : lam.arcCurve f x τ = lam.arcCurve f' x' τ' := by
  change lam.toHomeomorph (IdealRealization.mkOfPlane lam.side f (x τ)) =
    lam.toHomeomorph (IdealRealization.mkOfPlane lam.side f' (x' τ'))
  rw [hf, hx]

/-- When no two sides carry the same label, two points of the curves of the surface along
curves of barycentric coordinates, at times when these are in the ideal triangle, coincide
exactly when they have the same face and the same coordinates. -/
theorem arcCurve_eq_arcCurve_iff_of_injective (lam : IdealTriangulation S F E)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f f' : F}
    {x x' : ℝ → Fin 3 → ℝ} {τ τ' : ℝ} (h : x τ ∈ idealTriangle) (h' : x' τ' ∈ idealTriangle) :
    lam.arcCurve f x τ = lam.arcCurve f' x' τ' ↔ f = f' ∧ x τ = x' τ' := by
  rw [lam.arcCurve_of_mem f h, lam.arcCurve_of_mem f' h',
    faceMap_eq_faceMap_iff_of_injective hside, Subtype.mk.injEq]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The curve along a regular curve of a face is regular.**  In a smooth triangulated surface
the curve along a smooth curve of barycentric coordinates is smooth within a set `D` of times at
which the curve stays in the ideal triangle, with a nonzero velocity within `D` where one of the
coordinates has a nonzero derivative. -/
theorem IsSmooth.mfderivWithin_arcCurve_ne_zero_of_mem {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ fun τ => x τ i) (hsum : ∀ τ, x τ 0 + x τ 1 + x τ 2 = 1) {D : Set ℝ}
    (hmem : ∀ τ ∈ D, x τ ∈ idealTriangle) {τ : ℝ} (hτ : τ ∈ D)
    (hD : UniqueDiffWithinAt ℝ D τ) (hx' : ∃ i, deriv (fun s => x s i) τ ≠ 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (lam.arcCurve f x) D τ ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (lam.arcCurve f x) D τ ≠ 0 := by
  obtain ⟨_, hsm⟩ := h
  obtain ⟨g, hg, hgs, hgb⟩ := hsm f
  -- the curve in the plane coordinates of the face
  have hc : ContDiff ℝ ∞ fun s => triangleToPlane (x s) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact hx 1
    · exact hx 2
  have hmem' : ∀ s ∈ D, triangleToPlane (x s) ∈ planeToTriangle ⁻¹' idealTriangle := fun s hs => by
    rw [mem_preimage, planeToTriangle_triangleToPlane (hmem s hs)]
    exact hmem s hs
  have heq : ∀ s ∈ D, lam.arcCurve f x s = g (triangleToPlane (x s)) := fun s hs => by
    rw [lam.arcCurve_of_mem f (hmem s hs), hg _ (hmem' s hs)]
    exact congrArg (lam.faceMap f)
      (Subtype.ext (planeToTriangle_triangleToPlane (hmem s hs)).symm)
  -- its velocity does not vanish: the three coordinates add up to one
  have hd : ∀ i, DifferentiableAt ℝ (fun s => x s i) τ := fun i =>
    (hx i).differentiable (by simp) τ
  have hc' : deriv (fun s => triangleToPlane (x s)) τ ≠ 0 := by
    refine deriv_ne_zero_of_apply (hc.differentiable (by simp) τ) ?_
    by_contra hcon
    push Not at hcon
    have h1 : deriv (fun s => x s 1) τ = 0 := hcon 0
    have h2 : deriv (fun s => x s 2) τ = 0 := hcon 1
    have h0 : deriv (fun s => x s 0) τ = 0 := by
      have he : (fun s => x s 0) = fun s => 1 - x s 1 - x s 2 := by
        funext s
        linarith [hsum s]
      have hh : HasDerivAt (fun s => 1 - x s 1 - x s 2)
          (0 - deriv (fun s => x s 1) τ - deriv (fun s => x s 2) τ) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).sub (hd 1).hasDerivAt).sub (hd 2).hasDerivAt
      rw [he, hh.deriv, h1, h2]
      simp
    obtain ⟨i, hi⟩ := hx'
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
  obtain ⟨hsmooth, hne⟩ := mfderivWithin_comp_curve_ne_zero_at hgs
    (fun p hp => by
      obtain ⟨b, hb, -⟩ := hgb p hp
      exact injective_of_single_eq_basis
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g
          (planeToTriangle ⁻¹' idealTriangle) p : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap
        b hb)
    hc hmem' hτ hD hc'
  refine ⟨hsmooth.congr heq (heq τ hτ), ?_⟩
  rw [mfderivWithin_congr heq (heq τ hτ)]
  exact hne

end Surface.IdealTriangulation

namespace Skein

open Surface Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- The points of a regular closed curve of the open ideal triangle are points of the ideal
triangle. -/
theorem IsFaceLoop.mem {y : ℝ → Fin 3 → ℝ} (hy : IsFaceLoop y) (τ : ℝ) : y τ ∈ idealTriangle := by
  have h0 := hy.pos τ 0
  have h1 := hy.pos τ 1
  have h2 := hy.pos τ 2
  have hs := hy.sum_eq τ
  refine ⟨⟨fun i => (hy.pos τ i).le, ?_⟩, fun i => ?_⟩
  · rw [Fin.sum_univ_three]
    exact hs
  · fin_cases i
    · exact (show y τ 0 < 1 by linarith).ne
    · exact (show y τ 1 < 1 by linarith).ne
    · exact (show y τ 2 < 1 by linarith).ne

/-- A regular closed curve of the open ideal triangle takes the same value at a time and at its
fractional part. -/
theorem IsFaceLoop.apply_fract {y : ℝ → Fin 3 → ℝ} (hy : IsFaceLoop y) (τ : ℝ) :
    y (Int.fract τ) = y τ := by
  have hper : Function.Periodic y 1 := hy.periodic
  have h := hper.sub_int_mul_eq (x := τ) ⌊τ⌋
  rwa [mul_one] at h

namespace IsTangleDiagram

/-- The points of the curves of a diagram, at the times of their intervals, are points of the
ideal triangle. -/
theorem curve_mem (hd : IsTangleDiagram lam g y f x) (k : Fin n ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ diagramDom n m k) : diagramCurve y x k τ ∈ idealTriangle := by
  rcases k with i | j
  · exact (hd.isFaceLoop i).mem τ
  · exact (hd.isFaceStrand j).mem τ hτ

/-- The end point of an arc of a diagram is a point of the ideal triangle. -/
theorem end_mem (hd : IsTangleDiagram lam g y f x) (p : Fin m × Bool) :
    x p.1 (endParam p.2) ∈ idealTriangle :=
  (hd.isFaceStrand p.1).mem _ (by cases p.2 <;> simp [endParam])

/-- Every end of an arc of a diagram lies on exactly one edge. -/
theorem existsUnique_endOn (hd : IsTangleDiagram lam g y f x) (p : Fin m × Bool) :
    ∃! e : E, EndOn lam f x p e := by
  have hmem : endParam p.2 ∈ Icc (0 : ℝ) 1 := by cases p.2 <;> simp [endParam]
  have h01 : endParam p.2 = 0 ∨ endParam p.2 = 1 := by cases p.2 <;> simp [endParam]
  obtain ⟨i, hi⟩ := ((hd.isFaceStrand p.1).eq_zero_iff _ hmem).2 h01
  obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi
  refine ⟨lam.side (f p.1) k, ⟨k, hk, rfl⟩, ?_⟩
  rintro e ⟨k', hk', rfl⟩
  rw [side_unique (hd.end_mem p) hk' hk]

/-- An end of an arc of a diagram which lies on the edge `e` is a point of that edge. -/
theorem arcCurve_mem_edgeSet (hd : IsTangleDiagram lam g y f x) {p : Fin m × Bool} {e : E}
    (hp : EndOn lam f x p e) :
    lam.arcCurve (f p.1) (x p.1) (endParam p.2) ∈ lam.edgeSet e := by
  obtain ⟨k, hk, rfl⟩ := hp
  rw [lam.arcCurve_of_mem _ (hd.end_mem p)]
  exact lam.faceMap_mem_edgeSet hk

/-- An end of an arc of a diagram is a point of the edge `e` only if it lies on `e`. -/
theorem endOn_of_arcCurve_mem_edgeSet (hd : IsTangleDiagram lam g y f x) {p : Fin m × Bool}
    {e : E} (hp : lam.arcCurve (f p.1) (x p.1) (endParam p.2) ∈ lam.edgeSet e) :
    EndOn lam f x p e := by
  obtain ⟨e₀, he₀, -⟩ := hd.existsUnique_endOn p
  by_contra hne
  have hee : e₀ ≠ e := fun h => hne (h ▸ he₀)
  exact Set.disjoint_left.1 (lam.edgeSet_disjoint hee) (hd.arcCurve_mem_edgeSet he₀) hp

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The closed curves of a diagram do not meet the boundary of the surface. -/
theorem loop_notMem_boundary (hd : IsTangleDiagram lam g y f x) (i : Fin n) (τ : ℝ) :
    lam.arcCurve (g i) (y i) τ ∉ (𝓡∂ 2).boundary S := by
  rw [lam.arcCurve_of_mem _ ((hd.isFaceLoop i).mem τ), mem_boundary_iff (T := lam)]
  rintro ⟨e, -, he⟩
  exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨y i τ, (hd.isFaceLoop i).mem τ⟩)
    (fun i' => (hd.isFaceLoop i).pos τ i') e he

/-- The arcs of a diagram meet the boundary of the surface exactly at their two ends. -/
theorem arcCurve_mem_boundary_iff (hd : IsTangleDiagram lam g y f x) (j : Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    lam.arcCurve (f j) (x j) τ ∈ (𝓡∂ 2).boundary S ↔ τ = 0 ∨ τ = 1 := by
  have hj := hd.isFaceStrand j
  rw [lam.arcCurve_of_mem _ (hj.mem τ hτ), mem_boundary_iff (T := lam)]
  constructor
  · rintro ⟨e, hb, he⟩
    obtain ⟨g', k, rfl⟩ := lam.side_surjective e
    exact (hj.eq_zero_iff τ hτ).1 ⟨_, ((faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb).1 he).2⟩
  · intro h
    obtain ⟨i, hi⟩ := (hj.eq_zero_iff τ hτ).2 h
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi
    have hbs : IdealRealization.IsBoundarySide lam.side (f j) k := by
      rcases h with rfl | rfl
      · exact hj.boundary₀ k hk
      · exact hj.boundary₁ k hk
    exact ⟨lam.side (f j) k, ⟨(f j, k), rfl, fun q hq => hbs q hq⟩, lam.faceMap_mem_edgeSet hk⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ηc : Fin n → ℝ → ℝ}
  {ηa : Fin m → ℝ → ℝ} {r : ℝ}

/-- **Heights separated at the crossings and at the ends are admissible.**  Let `lam` be a
smooth ideal triangulation all of whose edges are boundary edges.  Smooth heights over a
diagram, of period `1` on the closed curves, whose values at the two times of every crossing
and at two different ends on one edge differ by more than `2 * r` are admissible with the
half-width `r`: the vertical annuli over the closed curves and the vertical bands over the arcs
parametrise a stated tangle. -/
theorem isDiagramParam (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) (hηc : ∀ i, ContDiff ℝ ∞ (ηc i))
    (hper : ∀ i τ, ηc i (τ + 1) = ηc i τ) (hηa : ∀ j, ContDiff ℝ ∞ (ηa j)) (hr : 0 < r)
    (hcross : ∀ (k k' : Fin n ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom n m k →
      τ' ∈ diagramDom n m k' → (k, τ) ≠ (k', τ') → diagramFace g f k = diagramFace g f k' →
      diagramCurve y x k τ = diagramCurve y x k' τ' →
      2 * r < |diagramHeight ηc ηa k τ - diagramHeight ηc ηa k' τ'|)
    (hsep : ∀ (p q : Fin m × Bool) (e : E), p ≠ q → EndOn lam f x p e → EndOn lam f x q e →
      2 * r < |arcEndHeight ηa p - arcEndHeight ηa q|) :
    IsDiagramParam lam g y f x ηc ηa r := by
  have hend : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∃ b : Bool, t = endParam b := by
    rintro t (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hfr : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hηfr : ∀ i (t : ℝ), ηc i (Int.fract t) = ηc i t := fun i t => by
    have hp : Function.Periodic (ηc i) 1 := hper i
    have h1 := hp.sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1
  -- the closed curves are regular curves of the interior of the surface
  have hloop : ∀ i (t : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (lam.arcCurve (g i) (y i)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (lam.arcCurve (g i) (y i)) t ≠ 0 := fun i t => by
    have hi := hd.isFaceLoop i
    have h1 := h.mfderivWithin_arcCurve_ne_zero_of_mem (g i) hi.contDiff hi.sum_eq
      (D := univ) (fun τ _ => hi.mem τ) (mem_univ t) uniqueDiffWithinAt_univ (hi.deriv_ne t)
    rw [contMDiffWithinAt_univ, mfderivWithin_univ] at h1
    exact h1
  -- two closed curves meet at a crossing only
  have hLL : ∀ i i' (t t' : ℝ), lam.arcCurve (g i) (y i) t = lam.arcCurve (g i') (y i') t' →
      (i = i' ∧ ∃ k : ℤ, t' = t + k) ∨ r + r < |ηc i t - ηc i' t'| := by
    intro i i' t t' he
    obtain ⟨hf, hxy⟩ := (lam.arcCurve_eq_arcCurve_iff_of_injective hside
      ((hd.isFaceLoop i).mem t) ((hd.isFaceLoop i').mem t')).1 he
    by_cases hk : ((Sum.inl i : Fin n ⊕ Fin m), Int.fract t) = (Sum.inl i', Int.fract t')
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hk
      refine Or.inl ⟨Sum.inl_injective h1, ⌊t'⌋ - ⌊t⌋, ?_⟩
      have h3 : t - ⌊t⌋ = t' - ⌊t'⌋ := h2
      push_cast
      linarith
    · right
      have h1 := hcross (Sum.inl i) (Sum.inl i') (Int.fract t) (Int.fract t') (hfr t) (hfr t')
        hk hf (by
          change y i (Int.fract t) = y i' (Int.fract t')
          rw [(hd.isFaceLoop i).apply_fract, (hd.isFaceLoop i').apply_fract]
          exact hxy)
      have h2 : diagramHeight ηc ηa (Sum.inl i) (Int.fract t) -
          diagramHeight ηc ηa (Sum.inl i') (Int.fract t') = ηc i t - ηc i' t' := by
        change ηc i (Int.fract t) - ηc i' (Int.fract t') = _
        rw [hηfr, hηfr]
      rw [h2] at h1
      linarith
  have hband : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (loopBands lam g y ηc r) :=
    isBandFamily_verticalBand (r := fun _ => r) (fun _ => hr)
      (fun i t => (hloop i t).1) hηc
      (fun i t => lam.arcCurve_congr rfl ((hd.isFaceLoop i).periodic t)) hper
      (fun i t => (hloop i t).2) hLL
      (fun i t => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2
        (hd.loop_notMem_boundary i t))
  refine ⟨hηc, hper, hηa, hr, ?_⟩
  refine isTangleParam_verticalArcs (γ := fun j => lam.arcCurve (f j) (x j)) (η := ηa)
    (r := fun _ => r) hband ?_
    (fun j τ hτ => ((h.mfderivWithin_arcCurve_ne_zero_of_mem (f j) (hd.isFaceStrand j).contDiff
      (hd.isFaceStrand j).sum_eq (hd.isFaceStrand j).mem hτ (uniqueDiffOn_Icc_zero_one τ hτ)
      ((hd.isFaceStrand j).deriv_ne τ hτ)).1))
    (fun j τ hτ => ((h.mfderivWithin_arcCurve_ne_zero_of_mem (f j) (hd.isFaceStrand j).contDiff
      (hd.isFaceStrand j).sum_eq (hd.isFaceStrand j).mem hτ (uniqueDiffOn_Icc_zero_one τ hτ)
      ((hd.isFaceStrand j).deriv_ne τ hτ)).2))
    (fun j => (hηa j).contDiffOn) (fun _ => hr) ?_
    (fun j τ hτ => hd.arcCurve_mem_boundary_iff j hτ) (fun j => ⟨?_, ?_⟩) ?_
  · -- a closed curve and an arc meet at a crossing only
    rw [Set.disjoint_left]
    rintro p ⟨i, s, t, ht, rfl⟩ hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, he⟩ := hj
    have he1 : lam.arcCurve (f j) (x j) q.1 = lam.arcCurve (g i) (y i) s := congrArg Prod.fst he
    have he2 : ηa j q.1 + r * q.2 = ηc i s + r * t := congrArg Prod.snd he
    obtain ⟨hf, hxy⟩ := (lam.arcCurve_eq_arcCurve_iff_of_injective hside
      ((hd.isFaceStrand j).mem q.1 hq.1) ((hd.isFaceLoop i).mem s)).1 he1
    have h1 := hcross (Sum.inr j) (Sum.inl i) q.1 (Int.fract s) hq.1 (hfr s)
      (fun hk => by cases (Prod.mk.inj hk).1) hf (by
        change x j q.1 = y i (Int.fract s)
        rw [(hd.isFaceLoop i).apply_fract]
        exact hxy)
    have h2 : diagramHeight ηc ηa (Sum.inr j) q.1 -
        diagramHeight ηc ηa (Sum.inl i) (Int.fract s) = ηa j q.1 - ηc i s := by
      change ηa j q.1 - ηc i (Int.fract s) = _
      rw [hηfr]
    rw [h2] at h1
    have h3 := abs_sub_le_of_verticalArc_eq hr.le hr.le hq.2 (abs_le.1 ht) he2
    linarith
  · -- two arcs meet at a crossing only
    intro j j' t ht t' ht' he
    obtain ⟨hf, hxy⟩ := (lam.arcCurve_eq_arcCurve_iff_of_injective hside
      ((hd.isFaceStrand j).mem t ht) ((hd.isFaceStrand j').mem t' ht')).1 he
    by_cases hk : ((Sum.inr j : Fin n ⊕ Fin m), t) = (Sum.inr j', t')
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hk
      exact Or.inl ⟨Sum.inr_injective h1, h2⟩
    · right
      have h1 := hcross (Sum.inr j) (Sum.inr j') t t' ht ht' hk hf hxy
      change 2 * r < |ηa j t - ηa j' t'| at h1
      linarith
  · exact (hd.arcCurve_mem_boundary_iff j (by simp)).2 (Or.inl rfl)
  · exact (hd.arcCurve_mem_boundary_iff j (by simp)).2 (Or.inr rfl)
  · -- two ends over one component of the boundary lie on one edge
    intro j j' t ht t' ht' hcomp
    obtain ⟨b, rfl⟩ := hend ht
    obtain ⟨b', rfl⟩ := hend ht'
    by_cases hpq : (j, b) = (j', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
      exact Or.inl ⟨rfl, rfl⟩
    · right
      obtain ⟨e, he, -⟩ := hd.existsUnique_endOn (j, b)
      have hb := Surface.IdealTriangulation.isBoundaryEdge_of_injective hside e
      have hp := hd.arcCurve_mem_edgeSet he
      have hq : lam.arcCurve (f j') (x j') (endParam b') ∈ lam.edgeSet e := by
        rw [← connectedComponentIn_boundary_eq hb hp, hcomp]
        exact mem_connectedComponentIn
          ((hd.arcCurve_mem_boundary_iff j' (by cases b' <;> simp [endParam])).2
            (by cases b' <;> simp [endParam]))
      have := hsep (j, b) (j', b') e hpq he (hd.endOn_of_arcCurve_mem_edgeSet hq)
      rw [arcEndHeight, arcEndHeight] at this
      linarith

end IsTangleDiagram

variable [ChartedSpace (EuclideanHalfSpace 2) S] {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
  {r : ℝ}

/-- Two heights which differ by at most `2 * r` are the heights of two points of the segments of
half-width `r` around them at the same height: the two positions in `[-1, 1]`. -/
theorem exists_mem_Icc_add_mul_eq {a b r : ℝ} (hr : 0 < r) (h : ¬ 2 * r < |a - b|) :
    ∃ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1, a + r * s = b + r * s' := by
  rw [not_lt, abs_le] at h
  have hr2 : 0 < 2 * r := mul_pos two_pos hr
  have hs : (a - b) / (2 * r) ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hr2, div_le_iff₀ hr2]
    constructor <;> linarith [h.1, h.2]
  refine ⟨-((a - b) / (2 * r)), ⟨by linarith [hs.2], by linarith [hs.1]⟩, (a - b) / (2 * r), hs,
    ?_⟩
  have h1 : r * ((a - b) / (2 * r)) = (a - b) / 2 := by
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
  rw [mul_neg, h1]
  ring

/-- **Admissible heights are separated at the crossings.**  For heights over a diagram which
are admissible with the half-width `r`, the heights at the two times of a crossing differ by
more than `2 * r`: otherwise the two vertical segments over the crossing would meet. -/
theorem IsDiagramParam.two_mul_lt_abs_diagramHeight_sub
    (hp : IsDiagramParam lam g y f x ηc ηa r) {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ}
    (hτ : τ ∈ diagramDom n m k) (hτ' : τ' ∈ diagramDom n m k') (hne : (k, τ) ≠ (k', τ'))
    (hf : diagramFace g f k = diagramFace g f k')
    (hx : diagramCurve y x k τ = diagramCurve y x k' τ') :
    2 * r < |diagramHeight ηc ηa k τ - diagramHeight ηc ηa k' τ'| := by
  by_contra hle
  obtain ⟨s, hs, s', hs', hss⟩ := exists_mem_Icc_add_mul_eq hp.2.2.2.1 hle
  obtain ⟨⟨hc, -, -, hinj, -, hdisj⟩, -, -, -⟩ := hp.2.2.2.2
  have hpt : lam.arcCurve (diagramFace g f k) (diagramCurve y x k) τ =
      lam.arcCurve (diagramFace g f k') (diagramCurve y x k') τ' := lam.arcCurve_congr hf hx
  rcases k with i | j <;> rcases k' with i' | j'
  · -- two points of the annuli
    have he : loopBands lam g y ηc r i (τ, s) = loopBands lam g y ηc r i' (τ', s') :=
      Prod.ext hpt hss
    obtain ⟨rfl, -, c, hc'⟩ := hc.2.2.2.1 i i' τ s τ' s' (abs_le.2 hs) (abs_le.2 hs') he
    refine hne (Prod.ext rfl ?_)
    have h1 : (c : ℝ) < 1 := by linarith [hτ.1, hτ'.2]
    have h2 : (-1 : ℝ) < c := by linarith [hτ.2, hτ'.1]
    have h3 : c = 0 := by
      have h1' : c < 1 := by exact_mod_cast h1
      have h2' : -1 < c := by exact_mod_cast h2
      omega
    rw [h3] at hc'
    simpa using hc'.symm
  · -- a point of an annulus and a point of a rectangle
    have he : loopBands lam g y ηc r i (τ, s) = arcBands lam f x ηa r j' (τ', s') :=
      Prod.ext hpt hss
    exact Set.disjoint_left.1 hdisj ⟨i, τ, s, abs_le.2 hs, rfl⟩
      (mem_iUnion.2 ⟨j', (τ', s'), ⟨hτ', hs'⟩, he.symm⟩)
  · have he : arcBands lam f x ηa r j (τ, s) = loopBands lam g y ηc r i' (τ', s') :=
      Prod.ext hpt hss
    exact Set.disjoint_left.1 hdisj ⟨i', τ', s', abs_le.2 hs', rfl⟩
      (mem_iUnion.2 ⟨j, (τ, s), ⟨hτ, hs⟩, he⟩)
  · -- two points of the rectangles
    have he : arcBands lam f x ηa r j (τ, s) = arcBands lam f x ηa r j' (τ', s') :=
      Prod.ext hpt hss
    obtain ⟨rfl, h2⟩ := hinj j j' (τ, s) ⟨hτ, hs⟩ (τ', s') ⟨hτ', hs'⟩ he
    exact hne (Prod.ext rfl (congrArg Prod.fst h2))

/-- **Admissible heights are separated at the ends.**  For heights over a diagram which are
admissible with the half-width `r`, the heights of two different ends on one edge differ by more
than `2 * r`, when all edges of the triangulation are boundary edges: otherwise the vertical
segments at the two ends would have points at the same height over one component of the
boundary. -/
theorem IsDiagramParam.two_mul_lt_abs_arcEndHeight_sub
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hd : IsTangleDiagram lam g y f x) (hp : IsDiagramParam lam g y f x ηc ηa r)
    {p q : Fin m × Bool} {e : E} (hpq : p ≠ q) (hpe : EndOn lam f x p e)
    (hqe : EndOn lam f x q e) : 2 * r < |arcEndHeight ηa p - arcEndHeight ηa q| := by
  by_contra hle
  obtain ⟨s, hs, s', hs', hss⟩ := exists_mem_Icc_add_mul_eq hp.2.2.2.1 hle
  obtain ⟨⟨-, -, -, hinj, hbd, -⟩, -, -, hht⟩ := hp.2.2.2.2
  have hrect : ∀ (b : Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → (endParam b, s) ∈ bandRect :=
    fun b s hs => ⟨by cases b <;> simp [endParam], hs⟩
  have hmem : ∀ (a : Fin m × Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      arcBands lam f x ηa r a.1 (endParam a.2, s) ∈
        bandSystemSet (loopBands lam g y ηc r) (arcBands lam f x ηa r) := fun a s hs =>
    Or.inr (mem_iUnion.2 ⟨a.1, _, hrect a.2 hs, rfl⟩)
  have hbdy : ∀ (a : Fin m × Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      arcBands lam f x ηa r a.1 (endParam a.2, s) ∈
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun a s hs =>
    (hbd a.1 _ (hrect a.2 hs)).2 (by cases a.2 <;> simp [endParam])
  have hb := Surface.IdealTriangulation.isBoundaryEdge_of_injective hside e
  have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S)
        (arcBands lam f x ηa r p.1 (endParam p.2, s)).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S)
        (arcBands lam f x ηa r q.1 (endParam q.2, s')).1 :=
    (connectedComponentIn_boundary_eq hb (hd.arcCurve_mem_edgeSet hpe)).trans
      (connectedComponentIn_boundary_eq hb (hd.arcCurve_mem_edgeSet hqe)).symm
  obtain ⟨h1, h2⟩ := hinj p.1 q.1 _ (hrect p.2 hs) _ (hrect q.2 hs')
    (hht _ (hmem p hs) _ (hmem q hs') (hbdy p hs) (hbdy q hs') hcomp hss)
  exact hpq (Prod.ext h1 (endParam_injective (congrArg Prod.fst h2)))

end Skein
