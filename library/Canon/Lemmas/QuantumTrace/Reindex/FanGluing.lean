/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.FanHeights
import Canon.Lemmas.QuantumTrace.Unique.FlexFan
import Canon.Lemmas.QuantumTrace.Unique.SeamStateSum

/-!
# A fan glued to the ends of a tangle over an edge

Let a triangulated surface be glued from a smooth triangulated surface `(S, lam)` and a
triangle, along a boundary edge of `lam` and the side `0` of the triangle.  A tangle of `S`
whose ends over the glued edge lie at pairwise different points is continued across the edge by
a fan of corner arcs of the triangle: the arc from the last end along the side `0` runs to a
prescribed point of the side `1`, which it reaches at a prescribed height, and all the other
arcs go round the first vertex of the side `0`, to the side `2`, at the heights of their ends.
The glued tangle has as many arcs as the given one, its ends are the ends of the given tangle
off the glued edge and the far ends of the fan, and its state sum for isotopy invariant
functions of the stated tangles of the two pieces is the sum, over the states on the glued
edge, of the values on the given tangle and on the fan; every quantum trace takes the value
`Skein.IsQuantumTrace.fanValue` at the fan.

This is the geometric step of the induction on the number of arcs for the naturality of the
quantum trace: the tangle is not moved, so the step can be repeated at another edge, and the
ends of the glued tangle are known with their heights.

## Main statements

* `Surface.IdealTriangulation.Gluing.map₁_faceMap_eq_map₂_faceMap`: the two inclusions of a
  gluing agree on the glued sides.
* `Skein.IsTangleParam.middle_height_ne`: two ends of a tangle over one boundary edge have
  different heights.
* `Skein.IsArcParam.exists_isTangleParam_stateSum`: a tangle continued across a glued edge by
  an arc system whose starts are glued to its ends there, and its state sum.
* `Surface.IdealTriangulation.Gluing.exists_isTangleParam_fan`: the fan glued to the ends of a
  tangle over an edge.
-/

open scoped Manifold ContDiff Topology TensorProduct
open MulOpposite Set Function Surface

universe u v t u₁ u₂ u₃

noncomputable section

namespace Surface.IdealTriangulation

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} {lam₁ : IdealTriangulation S₁ F₁ E₁}
  {lam₂ : IdealTriangulation S₂ F₂ E₂} {lam : IdealTriangulation S F E}

/-- The two inclusions of a gluing agree on the glued sides: a point of the side `k₁` of a face
of the first surface and a point of the side `k₂` of a face of the second, on the glued edges,
have the same image when their barycentric coordinates correspond with the directions of the
sides opposed. -/
theorem Gluing.map₁_faceMap_eq_map₂_faceMap (G : Gluing lam₁ lam₂ lam) {f₁ : F₁} {k₁ : Fin 3}
    {f₂ : F₂} {k₂ : Fin 3} (h₁ : lam₁.side f₁ k₁ = G.edge₁) (h₂ : lam₂.side f₂ k₂ = G.edge₂)
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k₁ + 2) = 0) (hy : (y : Fin 3 → ℝ) (k₂ + 2) = 0)
    (h : (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1))
    (h' : (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁) :
    G.map₁ (lam₁.faceMap f₁ x) = G.map₂ (lam₂.faceMap f₂ y) := by
  rw [G.map₁_faceMap, G.map₂_faceMap]
  refine congrArg lam.toHomeomorph (Quot.sound ⟨k₁, k₂, ?_, ?_, hx, hy, h, h'⟩)
  · intro hh
    have h3 : Sum.elim G.faceMap₁ G.faceMap₂ (Sum.inl f₁) =
        Sum.elim G.faceMap₁ G.faceMap₂ (Sum.inr f₂) := congrArg Prod.fst hh
    exact Sum.inl_ne_inr (G.faceMap_bijective.1 h3)
  · rw [G.side_faceMap₁, G.side_faceMap₂]
    exact (G.edgeMap_eq_iff _ _).2 ⟨h₁, h₂⟩

end Surface.IdealTriangulation

namespace Skein

open Surface.IdealTriangulation

/-- The states `s i` at both ends of the `i`-th of `N` arcs, changed to `t i` at its start. -/
theorem restate_prodMk_false {N : ℕ} (s t : Fin N → ℤˣ) :
    restate (fun i _ => s i) (fun i : Fin N => (i, false)) t =
      fun i b => if b then s i else t i := by
  have hinj : Injective fun i : Fin N => (i, false) := fun i i' h => (Prod.mk.inj h).1
  funext i b
  cases b
  · exact hinj.extend_apply t _ i
  · refine (Function.extend_apply' _ _ _ ?_).trans ?_
    · rintro ⟨i', hi'⟩
      simpa using congrArg Prod.snd hi'
    · simp

variable {S T Q : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 2) ∞ Q] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₂ : Manifold.Orientation (𝓡∂ 2) T} {oQ : Manifold.Orientation (𝓡∂ 2) Q}
  {F F₂ FQ : Type v} {E E₂ EQ : Type t} {lam : IdealTriangulation S F E}
  {lam₂ : IdealTriangulation T F₂ E₂} {lamQ : IdealTriangulation Q FQ EQ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two different ends of a boundary tangle of a triangulated surface over one boundary edge
have different middle heights. -/
theorem IsTangleParam.middle_height_ne {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {e : E} (hb : lam.IsBoundaryEdge e) {q q' : Fin m × Bool}
    (hq : (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet e)
    (hq' : (a q'.1 (endParam q'.2, 0)).1 ∈ lam.edgeSet e) (hne : q ≠ q') :
    (a q.1 (endParam q.2, 0)).2 ≠ (a q'.1 (endParam q'.2, 0)).2 := by
  intro hh
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ q : Fin m × Bool, a q.1 (endParam q.2, 0) ∈ bandSystemSet c a := fun q =>
    Or.inr (mem_iUnion.2 ⟨q.1, _, endParam_mem_bandRect q.2 h0, rfl⟩)
  have hbd : ∀ q : Fin m × Bool,
      a q.1 (endParam q.2, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun q =>
    hp.1.end_mem_boundary q.1 (by cases q.2 <;> simp [endParam]) h0
  exact hne (hp.end_eq_of_middle_eq (hp.2.2.2 _ (hmem q) _ (hmem q') (hbd q) (hbd q')
    ((lam.connectedComponentIn_boundary_eq hb hq).trans
      (lam.connectedComponentIn_boundary_eq hb hq').symm) hh))

/-- **A tangle continued by an arc system across a glued edge.**  Let `(Q, lamQ)` be glued from
`(S, lam)` and `(T, lam₂)` by smooth orientation preserving maps, let `ends i`, `i : Fin N`, be
the ends of the tangle `(c, a)` of `S` over the glued edge, and let `y` be a system of `N` arcs
of `lam₂` with admissible heights `ζ`, whose starts, and no far ends, lie over the glued edge:
the start of the arc `i` is glued to the middle point of the end `ends i`, at the same height.
Then there are a tangle `(cQ, aQ)` of `Q` with as many arcs as `a` and a bijection `fQ` of its
ends to the ends of `a` off the glued edge and the far ends of the arcs of `y`, the middle point
of every end being the image of the middle point of the end it comes from, such that for all
states `σ` of the ends of `a` and `s` of the far ends, the stated tangle `(cQ, aQ)` with these
states is cut into stated tangles of `S` and `T`, and its state sum for isotopy invariant
functions `g₁`, `g₂` is the sum over `t : Fin N → ℤˣ` of the tensors of the value of `g₁` on
`(c, a)` with the states `t` at the ends `ends i` and the value of `g₂` on the arc system with
the states `t` at the starts and `s` at the far ends. -/
theorem IsArcParam.exists_isTangleParam_stateSum (G : Gluing lam lam₂ lamQ)
    (hQ : lamQ.IsSmooth (𝓡∂ 2) oQ)
    (hsm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hsm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (hG₁ : o.Preserves oQ G.map₁) (hG₂ : o₂.Preserves oQ G.map₂)
    {n m N : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {ends : Fin N → Fin m × Bool} (hends : Injective ends)
    (hrange : ∀ q : Fin m × Bool,
      (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet G.edge₁ ↔ q ∈ range ends)
    {fa : Fin N → F₂} {y : Fin N → ℝ → Fin 3 → ℝ} {ζ : Fin N → ℝ → ℝ} {r : ℝ}
    (hζ : IsArcParam lam₂ fa y ζ r)
    (hstart : ∀ i, lam₂.arcCurve (fa i) (y i) 0 ∈ lam₂.edgeSet G.edge₂)
    (hfar : ∀ i, lam₂.arcCurve (fa i) (y i) 1 ∉ lam₂.edgeSet G.edge₂)
    (hjoin : ∀ i, G.map₁ (a (ends i).1 (endParam (ends i).2, 0)).1 =
      G.map₂ (lam₂.arcCurve (fa i) (y i) 0))
    (hheight : ∀ i, (a (ends i).1 (endParam (ends i).2, 0)).2 = ζ i 0) :
    ∃ (nQ : ℕ) (cQ : Fin nQ → ℝ × ℝ → Q × ℝ) (aQ : Fin m → ℝ × ℝ → Q × ℝ)
      (hpQ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Q) cQ aQ)
      (fQ : Fin m × Bool → (Fin m × Bool) ⊕ Fin N),
      Injective fQ ∧ (∀ q, Sum.inl q ∈ range fQ ↔ q ∉ range ends) ∧
      (∀ i, Sum.inr i ∈ range fQ) ∧
      (∀ e' q, fQ e' = Sum.inl q →
        aQ e'.1 (endParam e'.2, 0) = Prod.map G.map₁ id (a q.1 (endParam q.2, 0))) ∧
      (∀ e' i, fQ e' = Sum.inr i →
        aQ e'.1 (endParam e'.2, 0) = (G.map₂ (lam₂.arcCurve (fa i) (y i) 1), ζ i 1)) ∧
      ∀ (σ : Fin m → Bool → ℤˣ) (s : Fin N → ℤˣ),
        (∃ K₁ K₂, (StatedTangle.ofParam hpQ fun k e =>
          Sum.elim (fun q => σ q.1 q.2) s (fQ (k, e))).IsGluing G.map₁ G.map₂ K₁ K₂) ∧
        ∀ {R : Type u₁} [CommRing R] {M₁ : Type u₂} {M₂ : Type u₃} [AddCommMonoid M₁]
          [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
          (g₁ : StatedSurfaceTangle (𝓡∂ 2) S → M₁) (g₂ : StatedSurfaceTangle (𝓡∂ 2) T → M₂),
          (∀ K K' : StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' → g₁ K = g₁ K') →
          (∀ K K' : StatedSurfaceTangle (𝓡∂ 2) T, K.IsotopicB K' → g₂ K = g₂ K') →
          IsQuantumTrace.stateSum (R := R) G.map₁ G.map₂ g₁ g₂
              (StatedTangle.ofParam hpQ fun k e =>
                Sum.elim (fun q => σ q.1 q.2) s (fQ (k, e))) =
            ∑ t : Fin N → ℤˣ, g₁ (StatedTangle.ofParam hp (restate σ ends t)) ⊗ₜ[R]
              g₂ (arcSystemTangle hζ fun i b => if b then s i else t i) := by
  classical
  have hinj₂ : Injective fun i : Fin N => (i, false) := fun i i' h => (Prod.mk.inj h).1
  have hr₂ : ∀ q : Fin N × Bool,
      (arcBands lam₂ fa y ζ r q.1 (endParam q.2, 0)).1 ∈ lam₂.edgeSet G.edge₂ ↔
        q ∈ range fun i : Fin N => (i, false) := by
    rintro ⟨i, b⟩
    cases b
    · exact ⟨fun _ => ⟨i, rfl⟩, fun _ => by simpa [arcBands, verticalBand, endParam] using hstart i⟩
    · refine ⟨fun h => absurd (by simpa [arcBands, verticalBand, endParam] using h) (hfar i), ?_⟩
      rintro ⟨i', hi'⟩
      simpa using congrArg Prod.snd hi'
  have hmatch : ∀ i, G.map₁ (a (ends i).1 (endParam (ends i).2, 0)).1 =
        G.map₂ (arcBands lam₂ fa y ζ r i (endParam false, 0)).1 ∧
      (a (ends i).1 (endParam (ends i).2, 0)).2 =
        (arcBands lam₂ fa y ζ r i (endParam false, 0)).2 := fun i =>
    ⟨by simpa [arcBands, verticalBand, endParam] using hjoin i,
      by simpa [arcBands, verticalBand, endParam] using hheight i⟩
  obtain ⟨nQ, m', cQ, aQ, hpQ, f, hcount, hfinj, hfL, hfR, hbL, hbR, hhL, hhR, hsum⟩ :=
    G.exists_isTangleParam_stateSum hQ hsm₁ hsm₂ hG₁ hG₂ hp hζ.2.2 hends hinj₂ hrange hr₂ hmatch
  obtain rfl : m = m' := by omega
  -- the far ends among the ends of the glued tangle
  have htrue : ∀ e' i b, f e' = Sum.inr (i, b) → b = true := by
    intro e' i b he
    cases b
    · exact absurd ⟨i, rfl⟩ ((hfR (i, false)).1 ⟨e', he⟩)
    · rfl
  refine ⟨nQ, cQ, aQ, hpQ, fun e' => Sum.map id Prod.fst (f e'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ e₂ he
    refine hfinj ?_
    rcases h₁ : f e₁ with q₁ | ⟨i₁, b₁⟩ <;> rcases h₂ : f e₂ with q₂ | ⟨i₂, b₂⟩ <;>
      simp only [h₁, h₂, Sum.map_inl, Sum.map_inr, id, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at he ⊢
    · exact he
    · rw [he, htrue e₁ i₁ b₁ (he ▸ h₁), htrue e₂ i₂ b₂ h₂]
  · intro q
    rw [← hfL q]
    constructor
    · rintro ⟨e', he'⟩
      rcases h₁ : f e' with q₁ | ⟨i₁, b₁⟩ <;> simp only [h₁, Sum.map_inl, Sum.map_inr, id,
        Sum.inl.injEq, reduceCtorEq] at he'
      exact ⟨e', by rw [h₁, he']⟩
    · rintro ⟨e', he'⟩
      exact ⟨e', by simp [he']⟩
  · intro i
    obtain ⟨e', he'⟩ := (hfR (i, true)).2 (by rintro ⟨i', hi'⟩; simpa using congrArg Prod.snd hi')
    exact ⟨e', by simp [he']⟩
  · intro e' q he'
    rcases h₁ : f e' with q₁ | ⟨i₁, b₁⟩ <;> simp only [h₁, Sum.map_inl, Sum.map_inr, id,
      Sum.inl.injEq, reduceCtorEq] at he'
    subst he'
    exact Prod.ext (hbL e' q₁ h₁) (hhL e' q₁ h₁)
  · intro e' i he'
    rcases h₁ : f e' with q₁ | ⟨i₁, b₁⟩ <;> simp only [h₁, Sum.map_inl, Sum.map_inr, id,
      Sum.inr.injEq, reduceCtorEq] at he'
    subst he'
    obtain rfl := htrue e' i₁ b₁ h₁
    refine Prod.ext ?_ ?_
    · simpa [arcBands, verticalBand, endParam] using hbR e' (i₁, true) h₁
    · simpa [arcBands, verticalBand, endParam] using hhR e' (i₁, true) h₁
  · intro σ s
    have hst : (fun (k : Fin m) (e : Bool) =>
        Sum.elim (fun q : Fin m × Bool => σ q.1 q.2) s (Sum.map id Prod.fst (f (k, e)))) =
        fun k e => Sum.elim (fun q : Fin m × Bool => σ q.1 q.2)
          (fun q : Fin N × Bool => (fun (i : Fin N) (_ : Bool) => s i) q.1 q.2) (f (k, e)) := by
      funext k e
      rcases f (k, e) with q | q <;> rfl
    obtain ⟨hglue, hval⟩ := hsum σ fun i _ => s i
    rw [hst]
    refine ⟨hglue, fun g₁ g₂ hg₁ hg₂ => ?_⟩
    rw [hval g₁ g₂ hg₁ hg₂]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [restate_prodMk_false]
    rfl

end Skein

namespace Surface.IdealTriangulation

open Skein

variable {S T₂ Sp : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T₂] [ChartedSpace (EuclideanHalfSpace 2) T₂]
  [IsManifold (𝓡∂ 2) ∞ T₂] [TopologicalSpace Sp] [ChartedSpace (EuclideanHalfSpace 2) Sp]
  [IsManifold (𝓡∂ 2) ∞ Sp] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₂ : Manifold.Orientation (𝓡∂ 2) T₂} {o' : Manifold.Orientation (𝓡∂ 2) Sp}
  {F F₂ Fp : Type v} {E E₂ Ep : Type t} [Fintype F₂] [Subsingleton F₂]
  {lam : IdealTriangulation S F E} {tri : IdealTriangulation T₂ F₂ E₂}
  {lamp : IdealTriangulation Sp Fp Ep}

/-- **A fan glued to the ends of a tangle over an edge.**  Let `(Sp, lamp)` be glued
from `(S, lam)` and a triangle `(T₂, tri)`, the triangle along its side `0`, by smooth
orientation preserving maps, and let the ends of the tangle `(c, a)` of `S` over the glued edge
be the ends `ends i`, `i : Fin N`, `N > 0`, with pairwise different base points.  Then there are
one of these ends, `i₀`, and a list `ord` of all of them such that for every point `q` of the
side `1` of the triangle and every height `hstar` there are

* a tangle `(c', a')` of `Sp` with as many arcs, and a bijection `f` of its ends to the ends of
  `a` off the glued edge and to `Fin N`: the end of `a'` for an end of `a` lies at the image of
  its middle point, at the same height; the end of `a'` for `i₀` lies at the point `q` of the
  side `1` of the triangle, at the height `hstar`; the end for `i ≠ i₀` lies over the side `2`
  of the triangle, at the height of the end `ends i` of `a`;
* for all states `σ` of `a` and `s : Fin N → ℤˣ`, stated tangles `Φ t` of the triangle,
  `t : Fin N → ℤˣ`, such that the stated tangle `(c', a')` with the states `σ` and `s` is glued
  from stated tangles of the pieces, its state sum for isotopy invariant functions `g₁`, `g₂`
  is `∑ t, g₁ (the tangle (c, a) with the states t i at the ends ends i) ⊗ g₂ (Φ t)`, and every
  quantum trace takes at `Φ t` the fan value
  `fanValue w tri.side f₂ 0 (fun i => decide (i = i₀)) ord t s`. -/
theorem Gluing.exists_isTangleParam_fan (G : Gluing lam tri lamp)
    (htri : tri.IsSmooth (𝓡∂ 2) o₂) (hlamp : lamp.IsSmooth (𝓡∂ 2) o')
    (hs₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hs₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂)
    (ho₁ : o.Preserves o' G.map₁) (ho₂ : o₂.Preserves o' G.map₂)
    (f₂ : F₂) (hinj : Injective (tri.side f₂)) (hedge : G.edge₂ = tri.side f₂ 0)
    {n m N : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {ends : Fin N → Fin m × Bool} (hi : Injective ends)
    (hr : ∀ q : Fin m × Bool,
      (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet G.edge₁ ↔ q ∈ range ends)
    (hdist : Injective fun i => (a (ends i).1 (endParam (ends i).2, 0)).1) (hN : 0 < N) :
    ∃ (i₀ : Fin N) (ord : List (Fin N)), ord.Perm (List.finRange N) ∧
      ∀ q : ℝ, q ∈ Ioo (0 : ℝ) 1 → ∀ hstar : ℝ,
      ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sp × ℝ) (a' : Fin m' → ℝ × ℝ → Sp × ℝ)
        (hpar' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Sp) c' a')
        (f : Fin m' × Bool → (Fin m × Bool) ⊕ Fin N),
        m' = m ∧ Injective f ∧ (∀ p, Sum.inl p ∈ range f ↔ p ∉ range ends) ∧
        (∀ i, Sum.inr i ∈ range f) ∧
        (∀ e' p, f e' = Sum.inl p → a' e'.1 (endParam e'.2, 0) =
          (G.map₁ (a p.1 (endParam p.2, 0)).1, (a p.1 (endParam p.2, 0)).2)) ∧
        (∀ e', f e' = Sum.inr i₀ → ∃ x, tri.IsSidePoint f₂ 1 q x ∧
          a' e'.1 (endParam e'.2, 0) = (G.map₂ x, hstar)) ∧
        (∀ e' i, f e' = Sum.inr i → i ≠ i₀ →
          (a' e'.1 (endParam e'.2, 0)).1 ∈ lamp.edgeSet (G.edgeMap₂ (tri.side f₂ 2)) ∧
          (a' e'.1 (endParam e'.2, 0)).2 = (a (ends i).1 (endParam (ends i).2, 0)).2) ∧
        ∀ (σ : Fin m → Bool → ℤˣ) (s : Fin N → ℤˣ),
          (∃ K₁ K₂, (StatedTangle.ofParam hpar' fun k e =>
            Sum.elim (fun p => σ p.1 p.2) s (f (k, e))).IsGluing G.map₁ G.map₂ K₁ K₂) ∧
          ∃ Φ : (Fin N → ℤˣ) → StatedSurfaceTangle (𝓡∂ 2) T₂,
            (∀ {R : Type u₁} [CommRing R] {M₁ : Type u₂} {M₂ : Type u₃} [AddCommMonoid M₁]
              [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
              (g₁ : StatedSurfaceTangle (𝓡∂ 2) S → M₁)
              (g₂ : StatedSurfaceTangle (𝓡∂ 2) T₂ → M₂),
              (∀ T T' : StatedSurfaceTangle (𝓡∂ 2) S, T.IsotopicB T' → g₁ T = g₁ T') →
              (∀ T T' : StatedSurfaceTangle (𝓡∂ 2) T₂, T.IsotopicB T' → g₂ T = g₂ T') →
              IsQuantumTrace.stateSum (R := R) G.map₁ G.map₂ g₁ g₂
                  (StatedTangle.ofParam hpar' fun k e =>
                    Sum.elim (fun p => σ p.1 p.2) s (f (k, e))) =
                ∑ t : Fin N → ℤˣ, g₁ (StatedTangle.ofParam hpar (restate σ ends t)) ⊗ₜ[R]
                  g₂ (Φ t)) ∧
            ∀ {R : Type u₁} [CommRing R] {w : Rˣ}
              {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
                [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
                (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
                lam.IsSmooth (𝓡∂ 2) o →
                  ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R]
                    ↥(ChekhovFock.balanced w lam.side))},
              IsQuantumTrace w Tr → ∀ t : Fin N → ℤˣ,
              (Tr T₂ o₂ F₂ E₂ tri htri (op (CoarseStatedSkein.mk o₂ R _ (Φ t))) :
                  ChekhovFock R w tri.side) =
                IsQuantumTrace.fanValue (R := R) w tri.side f₂ 0 (fun i => decide (i = i₀))
                  ord t s := by
  classical
  have hside₂ : Injective fun q : F₂ × Fin 3 => tri.side q.1 q.2 := by
    rintro ⟨f, k⟩ ⟨f', k'⟩ h
    obtain rfl := Subsingleton.elim f f₂
    obtain rfl := Subsingleton.elim f' f
    exact Prod.ext rfl (hinj h)
  -- the side of `lam` on the glued edge, and the points of the ends on it
  obtain ⟨⟨f₀, k₀⟩, hfk, huniq⟩ := G.isBoundaryEdge₁
  have hpt : ∀ i, ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k₀ + 2) = 0 ∧
      lam.faceMap f₀ x = (a (ends i).1 (endParam (ends i).2, 0)).1 := by
    intro i
    obtain ⟨f, k, x, hside, hx, hfx⟩ := (hr (ends i)).2 ⟨i, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq (f, k) hside)
    exact ⟨x, hx, hfx⟩
  choose x hx2 hfx using hpt
  have hxsum : ∀ i, (x i : Fin 3 → ℝ) k₀ + (x i : Fin 3 → ℝ) (k₀ + 1) = 1 := by
    intro i
    have h1 : ∑ j, (x i : Fin 3 → ℝ) j = 1 := (x i).2.1.2
    have h2 := hx2 i
    rw [Fin.sum_univ_three] at h1
    fin_cases k₀ <;> simp at h2 ⊢ <;> linarith
  -- the places of the ends along the side `0` of the triangle
  set p : Fin N → ℝ := fun i => (x i : Fin 3 → ℝ) k₀ with hp
  have hp01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    have h0 : 0 ≤ (x i : Fin 3 → ℝ) k₀ := (x i).2.1.1 k₀
    have h0' : 0 ≤ (x i : Fin 3 → ℝ) (k₀ + 1) := (x i).2.1.1 (k₀ + 1)
    have hne : (x i : Fin 3 → ℝ) k₀ ≠ 1 := (x i).2.2 k₀
    have hne' : (x i : Fin 3 → ℝ) (k₀ + 1) ≠ 1 := (x i).2.2 (k₀ + 1)
    have hs := hxsum i
    exact ⟨lt_of_le_of_ne h0 fun h => hne' (by linarith), lt_of_le_of_ne (by linarith) hne⟩
  have hpinj : Injective p := by
    intro i i' hii
    have hii' : (x i : Fin 3 → ℝ) k₀ = (x i' : Fin 3 → ℝ) k₀ := hii
    have hxx : x i = x i' := by
      refine Subtype.ext (funext fun j => ?_)
      have hj : ∀ k j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
      rcases hj k₀ j with rfl | rfl | rfl
      · exact hii'
      · have := hxsum i
        have := hxsum i'
        linarith
      · rw [hx2 i, hx2 i']
    exact hdist (by simp only [← hfx, hxx])
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max p
  have hi₀ : ∀ i, i ≠ i₀ → p i < p i₀ := fun i hne =>
    lt_of_le_of_ne (hmax i) fun h => hne (hpinj h)
  -- the heights of the ends, and the ends by increasing height
  set ht₀ : Fin N → ℝ := fun i => (a (ends i).1 (endParam (ends i).2, 0)).2 with hht₀
  have hhinj : Injective ht₀ := by
    intro i i' hii
    by_contra hne
    exact hpar.middle_height_ne G.isBoundaryEdge₁ ((hr _).2 ⟨i, rfl⟩) ((hr _).2 ⟨i', rfl⟩)
      (fun h => hne (hi h)) hii
  have hstrict : StrictMono fun i => ht₀ (Tuple.sort ht₀ i) :=
    (Tuple.monotone_sort ht₀).strictMono_of_injective
      (hhinj.comp (Tuple.sort ht₀).injective)
  have hperm : ((List.finRange N).map (Tuple.sort ht₀)).Perm (List.finRange N) :=
    Equiv.Perm.map_finRange_perm _
  refine ⟨i₀, (List.finRange N).map (Tuple.sort ht₀), hperm, fun q hq hstar => ?_⟩
  -- the fan
  obtain ⟨y, hy, hy0, hyq, hy1⟩ := exists_isArcSystem_flexFan tri hside₂ f₂ 0 p hp01 hpinj i₀
    hi₀ hq
  have h0 : ∀ i, y i 0 ((0 : Fin 3) + 2) = 0 := fun i => by rw [hy0, collarPoint_add_two]
  have h1 : ∀ i, y i 1 ((if decide (i = i₀) then (0 : Fin 3) + 1 else 0 + 2) + 2) = 0 := by
    intro i
    by_cases hii : i = i₀
    · rw [hii, decide_eq_true rfl, if_pos rfl, hyq, collarPoint_add_two]
    · rw [decide_eq_false hii, if_neg (by simp)]
      exact hy1 i hii
  -- its heights: the flexible arc ends at the height `hstar`
  set d : Fin N → ℝ := fun i => if i = i₀ then hstar else ht₀ i with hd
  have hdne : ∀ i i', i ≠ i' → decide (i = i₀) = decide (i' = i₀) → d i ≠ d i' := by
    intro i i' hne hκ
    by_cases hii : i = i₀
    · have hii' : i' = i₀ := by simpa [hii] using hκ
      exact absurd (hii.trans hii'.symm) hne
    · have hii' : i' ≠ i₀ := by simpa [hii] using hκ
      simp only [hd, if_neg hii, if_neg hii']
      exact hhinj.ne hne
  obtain ⟨r, hζ⟩ := IsQuantumTrace.exists_isArcParam_fan_affine htri f₂ hinj 0 hy
    (fun i => decide (i = i₀)) h0 h1 hhinj hdne
  have hsorted : ((List.finRange N).map (Tuple.sort ht₀)).Pairwise fun i i' =>
      (fun (i : Fin N) (τ : ℝ) => ht₀ i + (d i - ht₀ i) * τ) i 0 <
        (fun (i : Fin N) (τ : ℝ) => ht₀ i + (d i - ht₀ i) * τ) i' 0 :=
    List.pairwise_map.2 ((List.sortedLT_finRange N).pairwise.imp fun hlt => by
      simpa using hstrict hlt)
  have hmono : ∀ i i', decide (i = i₀) = decide (i' = i₀) →
      ((fun (i : Fin N) (τ : ℝ) => ht₀ i + (d i - ht₀ i) * τ) i 0 <
          (fun (i : Fin N) (τ : ℝ) => ht₀ i + (d i - ht₀ i) * τ) i' 0 ↔
        (fun (i : Fin N) (τ : ℝ) => ht₀ i + (d i - ht₀ i) * τ) i 1 <
          (fun (i : Fin N) (τ : ℝ) => ht₀ i + (d i - ht₀ i) * τ) i' 1) := by
    intro i i' hκ
    by_cases hii : i = i₀
    · have hii' : i' = i₀ := by simpa [hii] using hκ
      rw [hii, hii']
      simp
    · have hii' : i' ≠ i₀ := by simpa [hii] using hκ
      simp [hd, hii, hii']
  -- the fan continues the ends on the glued edge
  have hstart : ∀ i, tri.arcCurve f₂ (y i) 0 ∈ tri.edgeSet G.edge₂ := fun i => by
    simpa [endParam] using hy.arcCurve_mem_edgeSet (p := (i, false))
      ⟨0, by simpa [endParam] using h0 i, hedge.symm⟩
  have hfar : ∀ i, tri.arcCurve f₂ (y i) 1 ∉ tri.edgeSet G.edge₂ := by
    intro i hmem'
    have h3 := hy.endOn_of_arcCurve_mem_edgeSet (p := (i, true))
      (by simpa [endParam] using hmem')
    rw [IsQuantumTrace.endOn_fan_true_iff hy (h1 i)] at h3
    have key : ∀ b : Bool, (0 : Fin 3) ≠ if b then 0 + 1 else 0 + 2 := by decide
    exact key _ (hinj (hedge.symm.trans h3))
  have hjoin : ∀ i, G.map₁ (a (ends i).1 (endParam (ends i).2, 0)).1 =
      G.map₂ (tri.arcCurve f₂ (y i) 0) := by
    intro i
    have hymem : y i 0 ∈ idealTriangle := (hy.isFaceArc i).mem 0 ⟨le_rfl, zero_le_one⟩
    rw [← hfx i, tri.arcCurve_of_mem _ hymem]
    refine G.map₁_faceMap_eq_map₂_faceMap hfk hedge.symm (hx2 i) (h0 i) ?_ ?_
    · show y i 0 0 = (x i : Fin 3 → ℝ) (k₀ + 1)
      rw [hy0, collarPoint_self]
      have := hxsum i
      simp only [hp]
      linarith
    · show y i 0 (0 + 1) = (x i : Fin 3 → ℝ) k₀
      rw [hy0, collarPoint_add_one]
      simp [hp]
  obtain ⟨nQ, cQ, aQ, hpQ, fQ, hfinj, hfL, hfR, hmL, hmR, hsum⟩ :=
    IsArcParam.exists_isTangleParam_stateSum G hlamp hs₁ hs₂ ho₁ ho₂ hpar hi hr hζ hstart hfar
      hjoin fun i => by simp [hht₀]
  have hymem1 : y i₀ 1 ∈ idealTriangle := (hy.isFaceArc i₀).mem 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨nQ, m, cQ, aQ, hpQ, fQ, rfl, hfinj, hfL, hfR, fun e' p he' => hmL e' p he',
    fun e' he' => ⟨tri.arcCurve f₂ (y i₀) 1, ?_, ?_⟩, fun e' i he' hne => ?_, fun σ s => ?_⟩
  · rw [tri.arcCurve_of_mem _ hymem1]
    refine ⟨⟨y i₀ 1, hymem1⟩, ?_, ?_, rfl⟩
    · show y i₀ 1 (1 + 2) = 0
      rw [hyq]
      exact collarPoint_add_two 1 q 0
    · show y i₀ 1 (1 + 1) = q
      rw [hyq]
      exact (collarPoint_add_one 1 q 0).trans (sub_zero q)
  · rw [hmR e' i₀ he']
    exact Prod.ext rfl (by simp [hd])
  · rw [hmR e' i he']
    refine ⟨G.map₂_mem_edgeSet_iff.2 ?_, by simp [hd, hne, hht₀]⟩
    simpa [endParam] using hy.arcCurve_mem_edgeSet (p := (i, true))
      ⟨2, by simpa [endParam] using hy1 i hne, rfl⟩
  · obtain ⟨hglue, hval⟩ := hsum σ s
    exact ⟨hglue, fun t => arcSystemTangle hζ fun i b => if b then s i else t i,
      fun g₁ g₂ hg₁ hg₂ => hval g₁ g₂ hg₁ hg₂, fun hTr t =>
        IsQuantumTrace.apply_mk_arcSystemTangle_fan_of_heights hTr htri f₂ hinj 0 hy
          (fun i => decide (i = i₀)) h0 h1 hζ hmono hperm hsorted t s⟩

end Surface.IdealTriangulation
