/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.SideExchange
import Canon.Lemmas.Skein.Closure.Cut
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The order of the ends on a boundary side of a surface, read in its closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S` and closure `S^`.  Every edge of the closure carries a
coordinate, the parameter of the edge seen as a side of one of the triangles which it bounds;
on the old boundary sides it is the parameter seen from the old triangle.  If the heights of the
points of a tangle of the closure increase with this coordinate along every edge, two ends of
its part in `S` which are neighbours in height on a boundary side are neighbours on that side,
in the order in which the state exchange relation of the stated skein module applies.

## Main definitions

* `Surface.IdealRealization.sideParam`: the parameter along a side of a triangle of a point of
  the glued space.
* `Surface.ClosurePattern.sidePos`: the coordinate along the edges of the closure.

## Main statements

* `Surface.IdealRealization.injOn_sideParam`: the parameter along a side is injective on its
  edge.
* `Surface.ClosurePattern.injOn_sidePos`, `Surface.ClosurePattern.sidePos_incl_mk`: the
  coordinate is injective on every edge of the closure, and on a boundary side of the surface
  it is the parameter of the side.
* `Surface.ClosurePattern.exists_mk_ofParam_stateExchange_of_mem_sideSet`: the state exchange
  relation for two ends, neighbours in height on a boundary side, of the part in the surface of
  a tangle of the closure whose heights increase along the edges.
-/

universe u t

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Surface

namespace IdealRealization

open IdealTriangulation DiagonalExchange

variable {F E : Type*} {side : F → Fin 3 → E}

open Classical in
/-- The parameter along the side `k` of the triangle `f` of a point of the glued space: the
barycentric coordinate at the vertex `k + 1` of a point of that side which represents it, and
`0` for the points off the side. -/
def sideParam (side : F → Fin 3 → E) (f : F) (k : Fin 3) (z : IdealRealization side) : ℝ :=
  if h : ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ mk side f x = z then
    (h.choose : Fin 3 → ℝ) (k + 1)
  else 0

/-- The parameter along the side `k` of the triangle `f` of the point of that side with the
coordinates `x`. -/
theorem sideParam_mk (hs : SideLeTwo side) (f : F) {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    sideParam side f k (mk side f x) = (x : Fin 3 → ℝ) (k + 1) := by
  have h : ∃ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 ∧ mk side f y = mk side f x :=
    ⟨x, hx, rfl⟩
  rw [sideParam, dif_pos h]
  obtain ⟨hy, he⟩ := h.choose_spec
  rcases (mk_eq_mk_iff hs).1 he with ⟨-, e⟩ | ⟨k', l', hne, -, hy', hx', -, -⟩
  · rw [e]
  · have e1 : k' = k := side_unique h.choose.2 hy' hy
    have e2 : l' = k := side_unique x.2 hx' hx
    exact absurd (by rw [e1, e2]) hne

/-- A point of a side with the label of the side `k` of the triangle `f` is represented by a
point of that side. -/
theorem exists_mk_eq_of_side_eq {f g : F} {k l : Fin 3} (h : side g l = side f k)
    {y : idealTriangle} (hy : (y : Fin 3 → ℝ) (l + 2) = 0) :
    ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ mk side f x = mk side g y := by
  by_cases hne : (g, l) = (f, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    exact ⟨y, hy, rfl⟩
  · exact ⟨sideSwap k l y, (tri_add_two k _ _ _).trans hy,
      (mk_eq_mk_of_glued ⟨l, k, hne, h, hy, (tri_add_two k _ _ _).trans hy, tri_self k _ _ _,
        tri_add_one k _ _ _⟩).symm⟩

/-- **The parameter along a side is injective on its edge.** -/
theorem injOn_sideParam [Finite F] (hsurj : ∀ e, ∃ f k, side f k = e) (hs : SideLeTwo side)
    (f : F) (k : Fin 3) :
    InjOn (sideParam side f k) ((IdealTriangulation.ofSide side hsurj hs).edgeSet (side f k)) := by
  have key : ∀ s ∈ (IdealTriangulation.ofSide side hsurj hs).edgeSet (side f k),
      ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ mk side f x = s := by
    rintro s ⟨g, l, y, hgl, hy, rfl⟩
    exact exists_mk_eq_of_side_eq hgl hy
  intro s hs' s' hs'' hss
  obtain ⟨x, hx, rfl⟩ := key s hs'
  obtain ⟨x', hx', rfl⟩ := key s' hs''
  rw [sideParam_mk hs f hx, sideParam_mk hs f hx'] at hss
  have h1 := idealTriangle_sum x.2 k
  have h2 := idealTriangle_sum x'.2 k
  rw [ext_at k (by linarith) hss (hx.trans hx'.symm)]

end IdealRealization

namespace ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

open Classical in
/-- A side of the closure with the label `l`: a side of an old triangle if there is one. -/
def labelSide (hsurj : ∀ e, ∃ f k, side₀ f k = e) (l : P.Label) : P.Face × Fin 3 :=
  if h : ∃ f k, P.side (Sum.inl f) k = l then (Sum.inl h.choose, h.choose_spec.choose)
  else ((P.side_surjective hsurj l).choose, (P.side_surjective hsurj l).choose_spec.choose)

/-- The chosen side with the label `l` carries the label `l`. -/
theorem side_labelSide (hsurj : ∀ e, ∃ f k, side₀ f k = e) (l : P.Label) :
    P.side (P.labelSide hsurj l).1 (P.labelSide hsurj l).2 = l := by
  unfold labelSide
  split_ifs with h
  · exact h.choose_spec.choose_spec
  · exact (P.side_surjective hsurj l).choose_spec.choose_spec

/-- The coordinate along the edges of the closure: on the edge with the label `l`, the parameter
along the chosen side with this label; on a boundary side of the surface this is the parameter
of the side in its old triangle (`Surface.ClosurePattern.sidePos_incl_mk`). -/
def sidePos (hsurj : ∀ e, ∃ f k, side₀ f k = e) (l : P.Label) : IdealRealization P.side → ℝ :=
  sideParam P.side (P.labelSide hsurj l).1 (P.labelSide hsurj l).2

variable [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- **The coordinate along the edges of the closure is injective on every edge.** -/
theorem injOn_sidePos (hsurj : ∀ e, ∃ f k, side₀ f k = e) (l : P.Label) :
    InjOn (P.sidePos hsurj l) ((P.triangulation hsurj).edgeSet l) := by
  have h := injOn_sideParam (P.side_surjective hsurj) (P.sideLeTwo_side hs₀.out)
    (P.labelSide hsurj l).1 (P.labelSide hsurj l).2
  rw [P.side_labelSide hsurj l] at h
  exact h

omit [Finite F] in
/-- On a boundary side of the surface, the coordinate of the closure is the parameter of the
side: the barycentric coordinate at its second vertex. -/
theorem sidePos_incl_mk (hsurj : ∀ e, ∃ f k, side₀ f k = e) (b : BoundarySide side₀)
    {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (b.1.2 + 2) = 0) :
    P.sidePos hsurj (Label.old (side₀ b.1.1 b.1.2))
        (P.incl (IdealRealization.mk side₀ b.1.1 x)) =
      (x : Fin 3 → ℝ) (b.1.2 + 1) := by
  have hex : ∃ f k, P.side (Sum.inl f) k = Label.old (side₀ b.1.1 b.1.2) :=
    ⟨b.1.1, b.1.2, rfl⟩
  have hl : P.labelSide hsurj (Label.old (side₀ b.1.1 b.1.2)) = (Sum.inl b.1.1, b.1.2) := by
    rw [labelSide, dif_pos hex]
    have h1 : side₀ hex.choose hex.choose_spec.choose = side₀ b.1.1 b.1.2 :=
      Label.old.inj hex.choose_spec.choose_spec
    have h2 := b.2 (hex.choose, hex.choose_spec.choose) h1
    have h3 : hex.choose = b.1.1 := congrArg Prod.fst h2
    have h4 : hex.choose_spec.choose = b.1.2 := congrArg Prod.snd h2
    exact Prod.ext (congrArg Sum.inl h3) h4
  rw [sidePos, hl, incl_mk]
  exact sideParam_mk (P.sideLeTwo_side hs₀.out) _ hx

open Skein in
/-- **The exchange of the states of two ends which are neighbours in height on a boundary side,
for the part in the surface of a tangle of the closure.**  Let `C` be a set of points of the
closure and `g` a function whose values on the points of `C` on the edge of the boundary side
`b` increase by more than `2` from a point to the next one in the order of the coordinate of the
closure, and let a boundary tangle of the surface have the bands over `C` at the heights within
`1` of `g`.  Let its ends `qa` and `qb` lie on the side `b`, `qa` higher than `qb`, with no end
on `b` at a height between theirs, and let `qa` have the state `-` and `qb` the state `+`.
Then the class of the stated tangle in the stated skein module is `r⁴` times the class of the
tangle with the states of `qa` and `qb` exchanged, plus `r⁻¹` times the class of a stated tangle
with one arc less, which has the same state sums over the unions of boundary components. -/
theorem exists_mk_ofParam_stateExchange_of_mem_sideSet (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (R : Type*) [CommRing R] (r : Rˣ) {C : Set (IdealRealization P.side)}
    {g : IdealRealization P.side → ℝ} (b : BoundarySide side₀)
    (hg : ∀ p ∈ C ∩ (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2)),
      ∀ q ∈ C ∩ (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2)),
        P.sidePos hsurj (Label.old (side₀ b.1.1 b.1.2)) p <
          P.sidePos hsurj (Label.old (side₀ b.1.1 b.1.2)) q → g p + 2 < g q)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    {a : Fin m → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a)
    (hB : bandSystemSet c a =
      Prod.map P.incl (id : ℝ → ℝ) ⁻¹' {p | p.1 ∈ C ∧ |p.2 - g p.1| ≤ 1})
    (σ : Fin m → Bool → ℤˣ) {qa qb : Fin m × Bool}
    (hqa : (a qa.1 (endParam qa.2, 0)).1 ∈ sideSet b)
    (hqb : (a qb.1 (endParam qb.2, 0)).1 ∈ sideSet b)
    (hlt : (a qb.1 (endParam qb.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)
    (hcons : ∀ q : Fin m × Bool, (a q.1 (endParam q.2, 0)).1 ∈ sideSet b →
      ¬ ((a qb.1 (endParam qb.2, 0)).2 < (a q.1 (endParam q.2, 0)).2 ∧
        (a q.1 (endParam q.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2))
    (hσa : σ qa.1 qa.2 = -1) (hσb : σ qb.1 qb.2 = 1) :
    ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → IdealRealization side₀ × ℝ)
      (a₃ : Fin m₃ → ℝ × ℝ → IdealRealization side₀ × ℝ)
      (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c₃ a₃)
      (σ₃ : Fin m₃ → Bool → ℤˣ),
      m₃ + 1 = m ∧
      (∀ D : Set (IdealRealization side₀),
        (∀ x ∈ (𝓡∂ 2).boundary (IdealRealization side₀), x ∈ D →
          connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀)) x ⊆ D) →
        (StatedTangle.ofParam h₃ σ₃).stateSum D = (StatedTangle.ofParam hp σ).stateSum D) ∧
      StatedSkein.mk (orientation (side := side₀)) R r (StatedTangle.ofParam hp σ) =
        ((r ^ 4 : Rˣ) : R) • StatedSkein.mk orientation R r (StatedTangle.ofParam hp fun j e =>
          σ (Equiv.swap qa qb (j, e)).1 (Equiv.swap qa qb (j, e)).2) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r (StatedTangle.ofParam h₃ σ₃) := by
  set lam₀ := IdealTriangulation.ofSide side₀ hsurj hs₀.out with hlam₀
  have : T2Space (IdealRealization side₀) := lam₀.t2Space
  have hsm : lam₀.IsSmooth (𝓡∂ 2) orientation := IdealTriangulation.isSmooth_ofSide hsurj
  have hbe : lam₀.IsBoundaryEdge (lam₀.side b.1.1 b.1.2) := ⟨b.1, rfl, fun p hp' => b.2 p hp'⟩
  -- the edge of the boundary side is the side
  have hedge : lam₀.edgeSet (lam₀.side b.1.1 b.1.2) = sideSet b := by
    ext z
    constructor
    · rintro ⟨f, k, x, hfk, hx, rfl⟩
      obtain ⟨rfl, rfl⟩ : f = b.1.1 ∧ k = b.1.2 := Prod.mk.inj (b.2 (f, k) hfk)
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨b.1.1, b.1.2, x, rfl, hx, rfl⟩
  -- the middle points of the ends lie in the bands
  have hmem : ∀ q : Fin m × Bool, P.incl (a q.1 (endParam q.2, 0)).1 ∈ C ∧
      |(a q.1 (endParam q.2, 0)).2 - g (P.incl (a q.1 (endParam q.2, 0)).1)| ≤ 1 := by
    intro q
    have h1 := (hp.endSegment_subset q (endMid_mem a q)).1
    rw [hB] at h1
    exact h1
  obtain ⟨xa, hxa2, hxa⟩ := hqa
  obtain ⟨xb, hxb2, hxb⟩ := hqb
  -- the images in the closure of the points of the side
  have hE : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (b.1.2 + 2) = 0 →
      P.incl (IdealRealization.mk side₀ b.1.1 x) ∈
        (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2)) :=
    fun x hx => ⟨Sum.inl b.1.1, b.1.2, x, rfl, hx, rfl⟩
  have hma := hmem qa
  have hmb := hmem qb
  rw [← hxa] at hma
  rw [← hxb] at hmb
  -- the end `qb` comes before the end `qa` on the side
  have htab : (xb : Fin 3 → ℝ) (b.1.2 + 1) < (xa : Fin 3 → ℝ) (b.1.2 + 1) := by
    rcases lt_trichotomy ((xa : Fin 3 → ℝ) (b.1.2 + 1)) ((xb : Fin 3 → ℝ) (b.1.2 + 1))
      with hlt' | heq | hgt
    · exfalso
      have h1 := hg _ ⟨hma.1, hE xa hxa2⟩ _ ⟨hmb.1, hE xb hxb2⟩
        (by rw [P.sidePos_incl_mk hsurj b hxa2, P.sidePos_incl_mk hsurj b hxb2]; exact hlt')
      have h2 := abs_le.1 hma.2
      have h3 := abs_le.1 hmb.2
      linarith
    · exfalso
      have hx : xa = xb := by
        have h1 := idealTriangle_sum xa.2 b.1.2
        have h2 := idealTriangle_sum xb.2 b.1.2
        exact DiagonalExchange.ext_at b.1.2 (by linarith) heq (hxa2.trans hxb2.symm)
      have hbase : (a qa.1 (endParam qa.2, 0)).1 = (a qb.1 (endParam qb.2, 0)).1 := by
        rw [← hxa, ← hxb, hx]
      -- the vertical segment of the bands over the common point lies in one end
      set s := (a qa.1 (endParam qa.2, 0)).1 with hs
      set V : Set (IdealRealization side₀ × ℝ) :=
        (fun y : ℝ => (s, y)) '' Icc (g (P.incl s) - 1) (g (P.incl s) + 1) with hV
      have hVpre : IsPreconnected V :=
        isPreconnected_Icc.image _ (by fun_prop : Continuous fun y : ℝ => (s, y)).continuousOn
      have hsC : P.incl s ∈ C := (hmem qa).1
      have hsub : V ⊆ bandSystemSet c a ∩
          ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (IdealRealization side₀ × ℝ) := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨?_, TangleStack.mem_boundary_prod_real_iff.2 (hp.end_mem qa)⟩
        rw [hB]
        change P.incl s ∈ C ∧ |y - g (P.incl s)| ≤ 1
        exact ⟨hsC, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hpa : a qa.1 (endParam qa.2, 0) ∈ V := by
        have h2 := abs_le.1 (hmem qa).2
        exact ⟨(a qa.1 (endParam qa.2, 0)).2, ⟨by linarith, by linarith⟩, rfl⟩
      have hpb : a qb.1 (endParam qb.2, 0) ∈ V := by
        have h2 := abs_le.1 (hmem qb).2
        rw [← hbase] at h2
        exact ⟨(a qb.1 (endParam qb.2, 0)).2, ⟨by linarith, by linarith⟩,
          Prod.ext hbase rfl⟩
      have h1 := hp.subset_endSegment_of_isPreconnected hVpre hsub hpa (endMid_mem a qa) hpb
      have h2 : qa = qb := hp.eq_of_mem_endSegment h1 (endMid_mem a qb)
      rw [h2] at hlt
      exact lt_irrefl _ hlt
    · exact hgt
  refine Skein.StatedSkein.exists_mk_ofParam_stateExchange_of_isSidePoint R r hsm hp σ hbe
    (ta := (xa : Fin 3 → ℝ) (b.1.2 + 1)) (tb := (xb : Fin 3 → ℝ) (b.1.2 + 1))
    ⟨xa, hxa2, rfl, hxa⟩ ⟨xb, hxb2, rfl, hxb⟩ htab hlt (fun q hq => ?_) hσa hσb
  rw [hedge] at hq
  exact hcons q hq

end ClosurePattern

end Surface
