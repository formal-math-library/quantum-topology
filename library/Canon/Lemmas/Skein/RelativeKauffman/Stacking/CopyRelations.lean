/-
The relative Kauffman skein module of the cylinder: the skein relations inside a copy of the
cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Homothety
import Canon.Lemmas.Skein.EndGluing.Window
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.Pictures

/-!
# Skein relations inside a copy of the cylinder

The stack of two relative links of the cylinder is the union of a copy of the first under
`stackUp` and of a copy of the second under `stackDown`.  A Kauffman quadruple, a twist of the
framing or a union with a trivial knot is made inside a coordinate ball in the open cylinder, and
its copy is made inside the copy of the ball, which lies in the open cylinder again and misses
the other copy.  This file carries the three relations over, for a map `J` and a set `U` which
stand for `stackUp` and the lower copy of a link, or for `stackDown` and the upper copy of a link.

What is needed of the stack is collected in `HasStackParam`: the copy of a straight link,
together with `U`, is a relative link, with a parametrisation in which the copies of the closed
bands are closed bands and the copies of the rectangles are, away from their ends, windows of
bands or of rectangles.  A piece of a band inside a ball in the open cylinder keeps away from the
ends of the rectangles, so its copy is a piece of a band of the stack.

## Main definitions and results

* `Skein.RelKauffmanCylinder.preserves_stackUp`, `Skein.RelKauffmanCylinder.preserves_stackDown`:
  the two maps onto the copies preserve every orientation of space.
* `Skein.RelKauffmanCylinder.exists_depth_crossStrip`: pieces of bands inside a ball in the open
  cylinder are carried to pieces of bands.
* `Skein.RelKauffmanCylinder.HasStackParam ξ J U D`: the map `J` and the set `U` admit stack
  parametrisations to the depth `D`.
* `Skein.RelKauffmanCylinder.HasStackParam.isRelKauffmanQuadruple`,
  `Skein.RelKauffmanCylinder.HasStackParam.isRelFramingTwist`,
  `Skein.RelKauffmanCylinder.HasStackParam.isRelTrivialUnion`: the three relations between
  straight links are carried to relations between relative links.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The two maps preserve orientation -/

/-- The common linear part of `stackUp` and `stackDown`: `(x, y, z) ↦ (x / 2, y / 2, z)`. -/
def stackLinear : E3 →L[ℝ] E3 :=
  (Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 1])).toContinuousLinearMap

/-- The coordinates of the linear part of the stacking maps. -/
theorem stackLinear_apply (p : E3) : stackLinear p = !₂[p 0 / 2, p 1 / 2, p 2] := by
  ext i
  fin_cases i <;>
    simp [stackLinear, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] <;> ring

/-- The determinant of the linear part of the stacking maps. -/
theorem det_stackLinear : LinearMap.det (stackLinear : E3 →ₗ[ℝ] E3) = 1 / 4 := by
  have h : (stackLinear : E3 →ₗ[ℝ] E3) =
      Matrix.toLpLin 2 2 (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 2, 1]) := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal,
    Fin.prod_univ_three]
  norm_num [Matrix.cons_val_two]

/-- A map with linear part `stackLinear` preserves every orientation of space. -/
theorem preserves_of_eq_stackLinear_add (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {J : E3 → E3}
    {c : E3} (h : ∀ p, J p = stackLinear p + c) : o.Preserves o J := by
  have hd : ∀ x, HasFDerivAt J stackLinear x := fun x => by
    rw [show J = fun p => stackLinear p + c from funext h]
    exact stackLinear.hasFDerivAt.add_const c
  intro x
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff J x (o.toFun x) (o.toFun (J x))).2
    (Or.inl ⟨?_, ?_⟩)
  · rw [(hd x).fderiv, det_stackLinear]
    norm_num
  · exact Manifold.eq_of_eventually_map_tangentCoordChange_modelSpace 𝓘(ℝ, E3) o.toFun
      o.locally_const _ _

/-- The map onto the upper copy preserves every orientation of space. -/
theorem preserves_stackUp (o : Manifold.Orientation 𝓘(ℝ, E3) E3) : o.Preserves o stackUp :=
  preserves_of_eq_stackLinear_add (c := !₂[0, 1 / 2, 0]) o fun p => by
    rw [stackLinear_apply]
    exact ext3 (by simp) (by simp; ring) (by simp)

/-- The map onto the lower copy preserves every orientation of space. -/
theorem preserves_stackDown (o : Manifold.Orientation 𝓘(ℝ, E3) E3) : o.Preserves o stackDown :=
  preserves_of_eq_stackLinear_add (c := !₂[0, -(1 / 2), 0]) o fun p => by
    rw [stackLinear_apply]
    exact ext3 (by simp) (by simp; ring) (by simp)

/-! ## Pieces of bands inside a ball -/

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- A lengthwise piece of a band or of a rectangle of a relative link of the cylinder which lies
in a coordinate ball inside the open cylinder keeps a positive distance, lengthwise, from the
ends of the rectangle.  Hence every map `J` carries it to a lengthwise piece of the bands `B` and
of the rectangles `A`, provided that the images of the bands are among the `B` and the images of
the rectangles are windows of `B` and `A` from a small enough depth on. -/
theorem exists_depth_crossStrip {n m : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {φ : E3 → E3}
    (hsub : φ '' standardBall ⊆ interior cyl) {σ : ℝ × ℝ → E3}
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall)
    (h : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : E3 → E3) {N M : ℕ} (B : Fin N → ℝ × ℝ → E3)
      (A : Fin M → ℝ × ℝ → E3) (d : ℝ), d ≤ δ → (∀ i, ∃ i', ∀ q, B i' q = J (b i q)) →
      (∀ j, EndGluing.IsWindow B A d fun q => J (a j q)) →
      IsCrossStrip B (J ∘ φ) σ ∨ IsArcCrossStrip A (J ∘ φ) σ := by
  rcases h with ⟨i, t₀, c, e, hc, he, hb⟩ | ⟨j, t₀, c, e, hc, he, ha⟩
  · refine ⟨1, one_pos, fun J N M B A d _ hB _ => ?_⟩
    obtain ⟨i', hi'⟩ := hB i
    exact Or.inl ⟨i', t₀, c, e, hc, he, fun t ht s hs => by rw [hi', hb t ht s hs]; rfl⟩
  · -- the points of the piece are not end points of the rectangle
    have hmem : ∀ t ∈ Icc (-3 : ℝ) 3, 0 < t₀ + c * t ∧ t₀ + c * t < 1 := by
      intro t ht
      have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨h0, h1, h2⟩ := ha t ht 0 h00
      have hint : a j (t₀ + c * t, e * 0) ∈ interior cyl := by
        rw [h2]
        exact hsub ⟨_, hσ t ht 0 h00, rfl⟩
      have hrect : ((t₀ + c * t, e * 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨h0, h1⟩, by simp⟩
      have hnb := notMem_regionBoundary_of_mem_interior hint
      have hiff := (hp.2.2.2.2.2.2.1 j _ hrect).2
      constructor
      · rcases h0.lt_or_eq with h | h
        · exact h
        · exact absurd (hiff.2 (Or.inl h.symm)) hnb
      · rcases h1.lt_or_eq with h | h
        · exact h
        · exact absurd (hiff.2 (Or.inr h)) hnb
    obtain ⟨hm0, hm1⟩ := hmem (-3) ⟨le_rfl, by norm_num⟩
    obtain ⟨hp0, hp1⟩ := hmem 3 ⟨by norm_num, le_rfl⟩
    refine ⟨min (min (t₀ + c * -3) (t₀ + c * 3)) (min (1 - (t₀ + c * -3)) (1 - (t₀ + c * 3))),
      lt_min (lt_min hm0 hp0) (lt_min (by linarith) (by linarith)), fun J N M B A d hd _ hA => ?_⟩
    refine (hA j).crossStrip (t₀ := t₀) hc he fun t ht s hs => ⟨?_, ?_, ?_⟩
    · refine hd.trans ((min_le_left _ _).trans ?_)
      rcases le_total 0 c with hc0 | hc0
      · exact (min_le_left _ _).trans (by nlinarith [ht.1])
      · exact (min_le_right _ _).trans (by nlinarith [ht.2])
    · have h1 : d ≤ min (1 - (t₀ + c * -3)) (1 - (t₀ + c * 3)) := hd.trans (min_le_right _ _)
      rcases le_total 0 c with hc0 | hc0
      · have := h1.trans (min_le_right _ _)
        nlinarith [ht.2]
      · have := h1.trans (min_le_left _ _)
        nlinarith [ht.1]
    · show J (a j (t₀ + c * t, e * s)) = J (φ (σ (t, s)))
      rw [(ha t ht s hs).2.2]

/-! ## Stack parametrisations -/

/-- The map `J` of space and the set `U` admit *stack parametrisations* to the depth `D`: for
every parametrisation `b`, `a` of a relative link of the cylinder whose rectangles are straight
to a depth `d ≤ D`, the union of the image of the link under `J` and of `U` is a relative link of
the cylinder, with a parametrisation `B`, `A` such that the images of the bands `b` are among
the bands `B` and the images of the rectangles `a` are, from the depth `d` on, windows of `B` and
`A`.  The two cases are `J = stackUp` with `U` the lower copy of a straight link, and
`J = stackDown` with `U` the upper copy of a straight link. -/
def HasStackParam (ξ : Fin k → ℝ → E3) (J : E3 → E3) (U : Set E3) (D : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ D → ∀ {n m : ℕ} (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3),
    IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a → IsStraight d a →
    ∃ (N M : ℕ) (B : Fin N → ℝ × ℝ → E3) (A : Fin M → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ B A ∧
      bandSet B ∪ arcSet A = J '' (bandSet b ∪ arcSet a) ∪ U ∧
      (∀ i, ∃ i', ∀ q, B i' q = J (b i q)) ∧
      ∀ j, EndGluing.IsWindow B A d fun q => J (a j q)

/-- The part of a copy of a set, together with a set missing the copy of `S`, inside the copy
of `S`. -/
theorem image_union_inter_image_of_notMem {J : E3 → E3} (hinj : Injective J) {L S U : Set E3}
    (hU : ∀ p ∈ S, J p ∉ U) : (J '' L ∪ U) ∩ J '' S = J '' (L ∩ S) := by
  have h : U ∩ J '' S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨hx, p, hp, rfl⟩
    exact hU p hp hx
  rw [union_inter_distrib_right, h, union_empty, image_inter hinj]

/-- The part of a copy of a set, together with another set, outside the copy of `S`. -/
theorem image_union_diff_image_eq {J : E3 → E3} (hinj : Injective J) (L S U : Set E3) :
    (J '' L ∪ U) \ J '' S = J '' (L \ S) ∪ U \ J '' S := by
  rw [union_sdiff_distrib, image_sdiff hinj]

variable {J : E3 → E3} {U : Set E3} {D : ℝ}

/-- The copy of a straight link, together with `U`, is a relative link. -/
theorem HasStackParam.isRelLink (H : HasStackParam ξ J U D) (hD : 0 < D) {d : ℝ} (hd : 0 < d)
    {L : Set E3} (hL : IsStraightLink ξ d L) : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ (J '' L ∪ U) := by
  obtain ⟨n, m, b, a, hp, hs, rfl⟩ := hL
  obtain ⟨N, M, B, A, hBA, hset, -, -⟩ := H (min d D) (lt_min hd hD) (min_le_right _ _) b a hp
    fun j s hs' t ht => hs j s ⟨hs'.1, hs'.2.trans (min_le_left _ _)⟩ t ht
  exact ⟨N, M, B, A, hBA, hset.symm⟩

/-- The parametrisation of the copy of a straight link in which two pieces of the link inside a
coordinate ball are pieces again. -/
theorem HasStackParam.exists_param (H : HasStackParam ξ J U D) (hD : 0 < D) {d : ℝ}
    (hd : 0 < d) {n m : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (hs : IsStraight d a) {φ : E3 → E3}
    (hsub : φ '' standardBall ⊆ interior cyl) {σ τ : ℝ × ℝ → E3}
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, σ (t, s) ∈ standardBall)
    (hτ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, τ (t, s) ∈ standardBall)
    (h₁ : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ)
    (h₂ : IsCrossStrip b φ τ ∨ IsArcCrossStrip a φ τ) :
    ∃ (N M : ℕ) (B : Fin N → ℝ × ℝ → E3) (A : Fin M → ℝ × ℝ → E3),
      IsRelLinkParam 𝓘(ℝ, E3) cyl ξ B A ∧
      J '' (bandSet b ∪ arcSet a) ∪ U = bandSet B ∪ arcSet A ∧
      (IsCrossStrip B (J ∘ φ) σ ∨ IsArcCrossStrip A (J ∘ φ) σ) ∧
      (IsCrossStrip B (J ∘ φ) τ ∨ IsArcCrossStrip A (J ∘ φ) τ) := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_depth_crossStrip hp hsub hσ h₁
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_depth_crossStrip hp hsub hτ h₂
  obtain ⟨N, M, B, A, hBA, hset, hcopy, hwin⟩ := H (min (min d D) (min δ₁ δ₂))
    (lt_min (lt_min hd hD) (lt_min hδ₁ hδ₂)) ((min_le_left _ _).trans (min_le_right _ _)) b a hp
    fun j s hs' t ht =>
      hs j s ⟨hs'.1, hs'.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ t ht
  exact ⟨N, M, B, A, hBA, hset.symm,
    H₁ J B A _ ((min_le_right _ _).trans (min_le_left _ _)) hcopy hwin,
    H₂ J B A _ ((min_le_right _ _).trans (min_le_right _ _)) hcopy hwin⟩

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3)

/-- **Kauffman quadruples inside a copy.**  Let `J` be a smooth injective orientation-preserving
map which sends the open cylinder into itself and off the set `U`, with stack parametrisations.
The copies under `J` of a Kauffman quadruple of straight links, each together with `U`, form a
Kauffman quadruple of relative links of the cylinder. -/
theorem HasStackParam.isRelKauffmanQuadruple (H : HasStackParam ξ J U D) (hD : 0 < D)
    (hJ : ContDiff ℝ ∞ J) (hinj : Injective J) (ho : o.Preserves o J)
    (hint : ∀ p ∈ interior cyl, J p ∈ interior cyl ∧ J p ∉ U) {d : ℝ} (hd : 0 < d)
    {Lp Lm L0 Li : Set E3} (h : IsStraightQuadruple o ξ d Lp Lm L0 Li) :
    Directed.IsRelKauffmanQuadruple o cyl ξ (J '' Lp ∪ U) (J '' Lm ∪ U)
      (J '' L0 ∪ U) (J '' Li ∪ U) := by
  obtain ⟨h0, hi, φ, hφ, hsub, ⟨n, m, b, a, hp, hs, hLp, hover, hunder⟩,
    ⟨n', m', b', a', hp', hs', hLm, hover', hunder'⟩, e1, e2, e3, e4, e5, e6, e7⟩ := h
  have hS : ∀ p ∈ φ '' standardBall, J p ∉ U := fun p hp => (hint p (hsub hp)).2
  refine ⟨H.isRelLink hD hd h0, H.isRelLink hD hd hi, J ∘ φ,
    hφ.comp hJ.contMDiff hinj ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hint _ (hsub ⟨p, hp, rfl⟩)).1
  · obtain ⟨N, M, B, A, hBA, hset, h₁, h₂⟩ := H.exists_param hD hd hp hs hsub
      (fun t ht s hs => overStrip_mem_standardBall ⟨ht, hs⟩)
      (fun t ht s hs => underStrip_mem_standardBall ⟨ht, hs⟩) hover hunder
    exact ⟨N, M, B, A, hBA, by rw [hLp, hset], h₁, h₂⟩
  · obtain ⟨N, M, B, A, hBA, hset, h₁, h₂⟩ := H.exists_param hD hd hp' hs' hsub
      (fun t ht s hs => oppositeOverStrip_mem_standardBall ht hs)
      (fun t ht s hs => oppositeUnderStrip_mem_standardBall ht hs) hover' hunder'
    exact ⟨N, M, B, A, hBA, by rw [hLm, hset], h₁, h₂⟩
  · rw [image_comp, image_comp, image_union_inter_image_of_notMem hinj hS, e1]
  · rw [image_comp, image_comp, image_union_inter_image_of_notMem hinj hS, e2]
  · rw [image_comp, image_comp, image_union_inter_image_of_notMem hinj hS, e3]
  · rw [image_comp, image_comp, image_union_inter_image_of_notMem hinj hS, e4]
  · rw [image_comp, image_union_diff_image_eq hinj, image_union_diff_image_eq hinj, e5]
  · rw [image_comp, image_union_diff_image_eq hinj, image_union_diff_image_eq hinj, e6]
  · rw [image_comp, image_union_diff_image_eq hinj, image_union_diff_image_eq hinj, e7]

/-- **Framing twists inside a copy.**  The copies under `J` of a straight link and of the link
obtained from it by a positive twist of the framing, each together with `U`, differ by a positive
twist of the framing. -/
theorem HasStackParam.isRelFramingTwist (H : HasStackParam ξ J U D) (hD : 0 < D)
    (hJ : ContDiff ℝ ∞ J) (hinj : Injective J) (ho : o.Preserves o J)
    (hint : ∀ p ∈ interior cyl, J p ∈ interior cyl ∧ J p ∉ U) {d : ℝ} (hd : 0 < d)
    {L L' : Set E3} (h : IsStraightTwist o ξ d L L') :
    Directed.IsRelFramingTwist o cyl ξ (J '' L ∪ U) (J '' L' ∪ U) := by
  obtain ⟨hL', φ, hφ, hsub, ⟨n, m, b, a, hp, hs, hL, hflat⟩, e1, e2, e3⟩ := h
  have hS : ∀ p ∈ φ '' standardBall, J p ∉ U := fun p hp => (hint p (hsub hp)).2
  refine ⟨H.isRelLink hD hd hL', J ∘ φ, hφ.comp hJ.contMDiff hinj ho, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hint _ (hsub ⟨p, hp, rfl⟩)).1
  · obtain ⟨N, M, B, A, hBA, hset, h₁, -⟩ := H.exists_param hD hd hp hs hsub
      (fun t ht s hs => flatStrip_mem_standardBall ht hs)
      (fun t ht s hs => flatStrip_mem_standardBall ht hs) hflat hflat
    exact ⟨N, M, B, A, hBA, by rw [hL, hset], h₁⟩
  · rw [image_comp, image_comp, image_union_inter_image_of_notMem hinj hS, e1]
  · rw [image_comp, image_comp, image_union_inter_image_of_notMem hinj hS, e2]
  · rw [image_comp, image_union_diff_image_eq hinj, image_union_diff_image_eq hinj, e3]

/-- **Trivial components inside a copy.**  The copies under `J` of a straight link and of its
union with a trivial framed knot, each together with `U`, differ by a trivial framed knot. -/
theorem HasStackParam.isRelTrivialUnion (H : HasStackParam ξ J U D) (hD : 0 < D)
    (hJ : ContDiff ℝ ∞ J) (hinj : Injective J) (ho : o.Preserves o J)
    (hint : ∀ p ∈ interior cyl, J p ∈ interior cyl ∧ J p ∉ U) {d : ℝ} (hd : 0 < d)
    {L L' : Set E3} (h : IsStraightTrivialUnion o ξ d L L') :
    Directed.IsRelTrivialUnion o cyl ξ (J '' L ∪ U) (J '' L' ∪ U) := by
  obtain ⟨hL, hL', φ, hφ, hsub, hdisj, rfl⟩ := h
  refine ⟨H.isRelLink hD hd hL, H.isRelLink hD hd hL', J ∘ φ, hφ.comp hJ.contMDiff hinj ho,
    ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hint _ (hsub ⟨p, hp, rfl⟩)).1
  · rw [image_comp, disjoint_union_right]
    refine ⟨(disjoint_image_iff hinj).2 hdisj, disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hx
    exact (hint p (hsub hp)).2 hx
  · rw [image_union, image_comp, union_right_comm]

end RelKauffmanCylinder

end Skein
