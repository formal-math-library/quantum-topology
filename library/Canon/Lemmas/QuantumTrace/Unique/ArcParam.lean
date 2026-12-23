/-
Admissible heights of an arc system of a triangulated surface: heights which are separated at
the ends on every edge make the vertical bands a tangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse

/-!
# Admissible heights of an arc system

Let `lam` be a smooth ideal triangulation of a surface all of whose edges are boundary edges, and
let the curves `x j` of the faces `f j` be an arc system (`Skein.IsArcSystem`).  This file shows
when the vertical bands over the arcs, with heights `η j` and half-width `r`, parametrise a stated
tangle, that is when `Skein.IsArcParam lam f x η r` holds: the only condition is on the heights
of the ends, edge by edge.

## Main statements

* `Skein.IsArcSystem.existsUnique_endOn`: every end of an arc system lies on exactly one edge.
* `Surface.IdealTriangulation.IsSmooth.mfderivWithin_arcCurve_ne_zero`: the curve of a smooth
  triangulated surface along a regular arc of a face is regular on `[0, 1]`.
* `Skein.IsArcSystem.arcCurve_mem_boundary_iff`, `Skein.IsArcSystem.arcCurve_eq_iff`: the curves
  of an arc system meet the boundary exactly at their ends, and do not meet each other.
* `Skein.IsArcSystem.isArcParam`: smooth heights whose values at two different ends on one edge
  differ by more than `2 * r` are admissible.
* `Skein.IsArcParam.two_mul_lt_abs_arcEndHeight_sub`, `Skein.IsArcParam.arcEndHeight_ne`:
  conversely, the values of admissible heights at two different ends on one edge differ by more
  than `2 * r`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- At a time when the curve `x` of barycentric coordinates is in the ideal triangle, the curve
of the surface along `x` in the face `f` is at the image of `x` under the characteristic map of
that face. -/
theorem arcCurve_of_mem (lam : IdealTriangulation S F E) (f : F) {x : ℝ → Fin 3 → ℝ} {τ : ℝ}
    (h : x τ ∈ idealTriangle) : lam.arcCurve f x τ = lam.faceMap f ⟨x τ, h⟩ := by
  rw [arcCurve, IdealRealization.faceCurve_of_mem f h, faceMap]

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The curve along a regular arc of a face is regular.**  In a smooth triangulated surface the
curve along a regular arc of a face, given in barycentric coordinates, is smooth on `[0, 1]` with
a nonzero velocity there. -/
theorem IsSmooth.mfderivWithin_arcCurve_ne_zero {o : Manifold.Orientation (𝓡∂ 2) S}
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o) {f : F} {x : ℝ → Fin 3 → ℝ}
    (hx : IdealRealization.IsFaceArc lam.side f x) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (lam.arcCurve f x) (Icc 0 1) τ ∧
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (lam.arcCurve f x) (Icc 0 1) τ ≠ 0 := by
  obtain ⟨_, hsm⟩ := h
  obtain ⟨g, hg, hgs, hgb⟩ := hsm f
  -- the arc in the plane coordinates of the face
  have hc : ContDiff ℝ ∞ fun s => triangleToPlane (x s) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact hx.contDiff 1
    · exact hx.contDiff 2
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1,
      triangleToPlane (x s) ∈ planeToTriangle ⁻¹' idealTriangle := fun s hs => by
    rw [mem_preimage, planeToTriangle_triangleToPlane (hx.mem s hs)]
    exact hx.mem s hs
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, lam.arcCurve f x s = g (triangleToPlane (x s)) := fun s hs => by
    rw [lam.arcCurve_of_mem f (hx.mem s hs), hg _ (hmem s hs)]
    exact congrArg (lam.faceMap f)
      (Subtype.ext (planeToTriangle_triangleToPlane (hx.mem s hs)).symm)
  -- its velocity does not vanish: the three coordinates add up to one
  have hd : ∀ i, DifferentiableAt ℝ (fun s => x s i) τ := fun i =>
    (hx.contDiff i).differentiable (by simp) τ
  have hc' : deriv (fun s => triangleToPlane (x s)) τ ≠ 0 := by
    refine deriv_ne_zero_of_apply (hc.differentiable (by simp) τ) ?_
    by_contra hcon
    push Not at hcon
    have h1 : deriv (fun s => x s 1) τ = 0 := hcon 0
    have h2 : deriv (fun s => x s 2) τ = 0 := hcon 1
    have h0 : deriv (fun s => x s 0) τ = 0 := by
      have he : (fun s => x s 0) = fun s => 1 - x s 1 - x s 2 := by
        funext s
        linarith [hx.sum_eq s]
      have hh : HasDerivAt (fun s => 1 - x s 1 - x s 2)
          (0 - deriv (fun s => x s 1) τ - deriv (fun s => x s 2) τ) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).sub (hd 1).hasDerivAt).sub (hd 2).hasDerivAt
      rw [he, hh.deriv, h1, h2]
      simp
    obtain ⟨i, hi⟩ := hx.deriv_ne τ hτ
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
    hc hmem hτ (uniqueDiffOn_Icc_zero_one τ hτ) hc'
  refine ⟨hsmooth.congr heq (heq τ hτ), ?_⟩
  rw [mfderivWithin_congr heq (heq τ hτ)]
  exact hne

end Surface.IdealTriangulation

namespace Skein

open Surface Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

namespace IsArcSystem

/-- The end point of an arc of an arc system is a point of the ideal triangle. -/
theorem end_mem (hx : IsArcSystem lam f x) (p : Fin m × Bool) :
    x p.1 (endParam p.2) ∈ idealTriangle :=
  (hx.isFaceArc p.1).mem _ (by cases p.2 <;> simp [endParam])

/-- Every end of an arc system lies on exactly one edge. -/
theorem existsUnique_endOn (hx : IsArcSystem lam f x) (p : Fin m × Bool) :
    ∃! e : E, EndOn lam f x p e := by
  have hmem : endParam p.2 ∈ Icc (0 : ℝ) 1 := by cases p.2 <;> simp [endParam]
  have h01 : endParam p.2 = 0 ∨ endParam p.2 = 1 := by cases p.2 <;> simp [endParam]
  obtain ⟨i, hi⟩ := ((hx.isFaceArc p.1).eq_zero_iff _ hmem).2 h01
  obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi
  refine ⟨lam.side (f p.1) k, ⟨k, hk, rfl⟩, ?_⟩
  rintro e ⟨k', hk', rfl⟩
  rw [side_unique (hx.end_mem p) hk' hk]

/-- An end of an arc system which lies on the edge `e` is a point of that edge. -/
theorem arcCurve_mem_edgeSet (hx : IsArcSystem lam f x) {p : Fin m × Bool} {e : E}
    (hp : EndOn lam f x p e) :
    lam.arcCurve (f p.1) (x p.1) (endParam p.2) ∈ lam.edgeSet e := by
  obtain ⟨k, hk, rfl⟩ := hp
  rw [lam.arcCurve_of_mem _ (hx.end_mem p)]
  exact lam.faceMap_mem_edgeSet hk

/-- An end of an arc system is a point of the edge `e` only if it lies on `e`. -/
theorem endOn_of_arcCurve_mem_edgeSet (hx : IsArcSystem lam f x) {p : Fin m × Bool} {e : E}
    (hp : lam.arcCurve (f p.1) (x p.1) (endParam p.2) ∈ lam.edgeSet e) : EndOn lam f x p e := by
  obtain ⟨e₀, he₀, -⟩ := hx.existsUnique_endOn p
  by_contra hne
  have hee : e₀ ≠ e := fun h => hne (h ▸ he₀)
  exact Set.disjoint_left.1 (lam.edgeSet_disjoint hee) (hx.arcCurve_mem_edgeSet he₀) hp

/-- Two points of the curves of an arc system coincide only if they are the same point of the
same arc. -/
theorem arcCurve_eq_iff (hx : IsArcSystem lam f x) {j j' : Fin m} {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1) :
    lam.arcCurve (f j) (x j) τ = lam.arcCurve (f j') (x j') τ' ↔ j = j' ∧ τ = τ' := by
  constructor
  · intro h
    have h' := lam.toHomeomorph.injective h
    rw [IdealRealization.faceCurve_of_mem (f j) ((hx.isFaceArc j).mem τ hτ),
      (hx.isFaceArc j').mk_eq_faceCurve_iff lam.sideLeTwo hτ'] at h'
    obtain rfl := hx.disjoint j j' h'.1 τ hτ τ' hτ' h'.2
    exact ⟨rfl, (hx.isFaceArc j).injOn hτ hτ' h'.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The curves of an arc system meet the boundary of the surface exactly at their two ends. -/
theorem arcCurve_mem_boundary_iff (hx : IsArcSystem lam f x) (j : Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    lam.arcCurve (f j) (x j) τ ∈ (𝓡∂ 2).boundary S ↔ τ = 0 ∨ τ = 1 := by
  have hj := hx.isFaceArc j
  rw [lam.arcCurve_of_mem _ (hj.mem τ hτ), mem_boundary_iff (T := lam)]
  constructor
  · rintro ⟨e, hb, he⟩
    obtain ⟨g, k, rfl⟩ := lam.side_surjective e
    exact (hj.eq_zero_iff τ hτ).1 ⟨_, ((faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb).1 he).2⟩
  · intro h
    obtain ⟨i, hi⟩ := (hj.eq_zero_iff τ hτ).2 h
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero hi
    have hbs := hj.isBoundarySide hτ hk
    exact ⟨lam.side (f j) k, ⟨(f j, k), rfl, fun q hq => hbs q hq⟩, lam.faceMap_mem_edgeSet hk⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {η : Fin m → ℝ → ℝ} {r : ℝ}

/-- **Heights separated at the ends are admissible.**  Let `lam` be a smooth ideal triangulation
all of whose edges are boundary edges.  Smooth heights on the arcs of an arc system whose values
at two different ends on one edge differ by more than `2 * r` are admissible with the half-width
`r`: the vertical bands over the arcs parametrise a stated tangle. -/
theorem isArcParam (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem lam f x) (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hr : 0 < r)
    (hsep : ∀ (p q : Fin m × Bool) (e : E), p ≠ q → EndOn lam f x p e → EndOn lam f x q e →
      2 * r < |arcEndHeight η p - arcEndHeight η q|) : IsArcParam lam f x η r := by
  have hend : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∃ b : Bool, t = endParam b := by
    rintro t (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  refine ⟨hη, hr, ?_⟩
  refine isTangleParam_verticalArcs (γ := fun j => lam.arcCurve (f j) (x j)) (η := η)
    (r := fun _ => r) (isBandFamily_fin_zero _ _) ?_
    (fun j τ hτ => (h.mfderivWithin_arcCurve_ne_zero (hx.isFaceArc j) hτ).1)
    (fun j τ hτ => (h.mfderivWithin_arcCurve_ne_zero (hx.isFaceArc j) hτ).2)
    (fun j => (hη j).contDiffOn) (fun _ => hr) ?_ (fun j τ hτ => hx.arcCurve_mem_boundary_iff j hτ)
    (fun j => ⟨?_, ?_⟩) ?_
  · rw [bandSet_fin_zero]
    exact empty_disjoint _
  · intro j j' t ht t' ht' he
    exact Or.inl ((hx.arcCurve_eq_iff ht ht').1 he)
  · exact (hx.arcCurve_mem_boundary_iff j (by simp)).2 (Or.inl rfl)
  · exact (hx.arcCurve_mem_boundary_iff j (by simp)).2 (Or.inr rfl)
  · intro j j' t ht t' ht' hcomp
    obtain ⟨b, rfl⟩ := hend ht
    obtain ⟨b', rfl⟩ := hend ht'
    by_cases hpq : (j, b) = (j', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
      exact Or.inl ⟨rfl, rfl⟩
    · right
      obtain ⟨e, he, -⟩ := hx.existsUnique_endOn (j, b)
      have hb := Surface.IdealTriangulation.isBoundaryEdge_of_injective hside e
      have hp := hx.arcCurve_mem_edgeSet he
      have hq : lam.arcCurve (f j') (x j') (endParam b') ∈ lam.edgeSet e := by
        rw [← connectedComponentIn_boundary_eq hb hp, hcomp]
        exact mem_connectedComponentIn
          ((hx.arcCurve_mem_boundary_iff j' (by cases b' <;> simp [endParam])).2
            (by cases b' <;> simp [endParam]))
      have := hsep (j, b) (j', b') e hpq he (hx.endOn_of_arcCurve_mem_edgeSet hq)
      rw [arcEndHeight, arcEndHeight] at this
      linarith

end IsArcSystem

variable [ChartedSpace (EuclideanHalfSpace 2) S] {η : Fin m → ℝ → ℝ} {r : ℝ}

/-- **Admissible heights are separated at the ends.**  For heights which are admissible with the
half-width `r`, the heights of two different ends of an arc system on one edge differ by more
than `2 * r`, when all edges of the triangulation are boundary edges: the converse of
`Skein.IsArcSystem.isArcParam`.  Otherwise the vertical segments at the two ends would have
points at the same height over one component of the boundary. -/
theorem IsArcParam.two_mul_lt_abs_arcEndHeight_sub
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem lam f x) (hη : IsArcParam lam f x η r) {p q : Fin m × Bool} {e : E}
    (hpq : p ≠ q) (hp : EndOn lam f x p e) (hq : EndOn lam f x q e) :
    2 * r < |arcEndHeight η p - arcEndHeight η q| := by
  by_contra hle
  rw [not_lt, abs_le] at hle
  obtain ⟨⟨-, -, -, hinj, hbd, -⟩, -, -, hht⟩ := hη.2.2
  have hr : 0 < 2 * r := mul_pos two_pos hη.2.1
  set d : ℝ := arcEndHeight η p - arcEndHeight η q with hd
  -- the points of the two end segments at the mean of the two heights
  have hs : d / (2 * r) ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> linarith [hle.1, hle.2]
  have hs' : -(d / (2 * r)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrect : ∀ (b : Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → (endParam b, s) ∈ bandRect :=
    fun b s hs => ⟨by cases b <;> simp [endParam], hs⟩
  have hmem : ∀ (a : Fin m × Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      arcBands lam f x η r a.1 (endParam a.2, s) ∈
        bandSystemSet (fun i : Fin 0 => i.elim0) (arcBands lam f x η r) := fun a s hs =>
    Or.inr (mem_iUnion.2 ⟨a.1, _, hrect a.2 hs, rfl⟩)
  have hbdy : ∀ (a : Fin m × Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 →
      arcBands lam f x η r a.1 (endParam a.2, s) ∈
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun a s hs =>
    (hbd a.1 _ (hrect a.2 hs)).2 (by cases a.2 <;> simp [endParam])
  have hb := Surface.IdealTriangulation.isBoundaryEdge_of_injective hside e
  have hcomp : connectedComponentIn ((𝓡∂ 2).boundary S)
        (arcBands lam f x η r p.1 (endParam p.2, -(d / (2 * r)))).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S)
        (arcBands lam f x η r q.1 (endParam q.2, d / (2 * r))).1 :=
    (connectedComponentIn_boundary_eq hb (hx.arcCurve_mem_edgeSet hp)).trans
      (connectedComponentIn_boundary_eq hb (hx.arcCurve_mem_edgeSet hq)).symm
  have hheight : (arcBands lam f x η r p.1 (endParam p.2, -(d / (2 * r)))).2 =
      (arcBands lam f x η r q.1 (endParam q.2, d / (2 * r))).2 := by
    have h1 : r * (d / (2 * r)) = d / 2 := by
      have hr0 : r ≠ 0 := hη.2.1.ne'
      field_simp
    change η p.1 (endParam p.2) + r * -(d / (2 * r)) = η q.1 (endParam q.2) + r * (d / (2 * r))
    rw [mul_neg, h1, hd, arcEndHeight, arcEndHeight]
    ring
  obtain ⟨h1, h2⟩ := hinj p.1 q.1 _ (hrect p.2 hs') _ (hrect q.2 hs)
    (hht _ (hmem p hs') _ (hmem q hs) (hbdy p hs') (hbdy q hs) hcomp hheight)
  exact hpq (Prod.ext h1 (endParam_injective (congrArg Prod.fst h2)))

/-- Two different ends of an arc system on one edge have different heights for admissible
heights, when all edges of the triangulation are boundary edges. -/
theorem IsArcParam.arcEndHeight_ne
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem lam f x) (hη : IsArcParam lam f x η r) {p q : Fin m × Bool} {e : E}
    (hpq : p ≠ q) (hp : EndOn lam f x p e) (hq : EndOn lam f x q e) :
    arcEndHeight η p ≠ arcEndHeight η q := by
  intro heq
  have h := hη.two_mul_lt_abs_arcEndHeight_sub hside hx hpq hp hq
  rw [heq, sub_self, abs_zero] at h
  linarith [hη.2.1]

end Skein
