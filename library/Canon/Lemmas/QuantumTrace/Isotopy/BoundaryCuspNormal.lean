/-
Normalisation near a boundary cusp, and near every cusp, of a homeomorphism of a tree of
translates of finitely many ideal triangles.
-/
import Canon.Lemmas.QuantumTrace.Isotopy.BoundaryCuspChart
import Canon.Lemmas.QuantumTrace.Isotopy.CuspNormalAll
import Canon.Lemmas.Surface.IdealRealization.BoundarySideKept

/-!
# Normalisation near a boundary cusp

Let the triangles of a tree of ideal triangles be the translates `(g, f)` of finitely many
triangles by the elements of a group `G` acting on the glued space `X`, with the vertices named
by cusps, and let `p : X → S` be a quotient covering map for this action, as in
`Canon/Lemmas/QuantumTrace/Isotopy/CuspNormalAll.lean`.

This file gives the normalisation at a boundary cusp `v`, one with a corner that is followed by
no corner or follows no corner, of a homeomorphism `Θ` of `X` that commutes with the group,
keeps the neighbourhoods of `v` and maps every boundary side onto itself: a homeomorphism `Ψ`,
commuting with the group and covering a homeomorphism isotopic to the identity, which moves only
points of height more than `2 / 3` at a translate of `v` and such that `Ψ ∘ Θ` is the identity
on the points of height at least `H` at `v`, for some `H < 1`.  With the normalisation at an
interior cusp this gives a normalisation at every cusp of a homeomorphism that keeps all cusps.

## Main statements

* `Surface.IdealRealization.exists_homeomorph_of_boundary_cusp`: a normalisation at a boundary
  cusp.
* `Surface.IdealRealization.exists_homeomorph_of_cusp`: a normalisation at any cusp of a
  homeomorphism that keeps all cusps, when a side is determined by the cusps at its two ends.
-/

open Set Topology Filter

namespace Surface

namespace IdealRealization

variable {G F₀ E C : Type*} [Group G] {side' : G × F₀ → Fin 3 → E}
  {vert : G × F₀ → Fin 3 → C} [MulAction G (IdealRealization side')] [MulAction G C]
  {S : Type*} [TopologicalSpace S] {p : IdealRealization side' → S}

/-- **Normalisation at a boundary cusp.**  In the setting of
`Surface.IdealRealization.exists_halfStrip_cuspChart`, let the homeomorphism `Θ` of the glued
space commute with the group, keep the neighbourhoods of the cusp `v` and map every boundary
side onto itself.  Then there are a homeomorphism `Ψ` of the glued space commuting with the
group, the homeomorphism `ψ` of the quotient that it covers, and a height `H < 1`, such that
`ψ` is isotopic to the identity, `Ψ` fixes the points none of whose translates has height more
than `2 / 3` at `v`, and `Ψ ∘ Θ` is the identity on the points of height at least `H` at `v`. -/
theorem exists_homeomorph_of_boundary_cusp [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    {v : C}
    (hbd : ∃ p : (G × F₀) × Fin 3, vert p.1 p.2 = v ∧
      ((∀ q, ¬ CornerNext side' p q) ∨ ∀ q, ¬ CornerNext side' q p))
    (hfan : ∀ p q : (G × F₀) × Fin 3, vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q)
    (hp : IsQuotientCoveringMap p G)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    (hΘv : Tendsto Θ (hV.cusp v) (hV.cusp v))
    (hΘb : ∀ (c : G × F₀) (m : Fin 3), IsBoundarySide side' c m →
      Θ '' sideSet side' c m = sideSet side' c m) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S) (H : ℝ), H < 1 ∧
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∀ x, (∀ g : G, hV.cuspHeight v (g • x) ≤ 2 / 3) → Ψ x = x) ∧
      ∀ z, H ≤ hV.cuspHeight v z → Ψ (Θ z) = z := by
  obtain ⟨χ, a₀, k₀, a₁, k₁, hχ, hstab, hclosed, hheight, hsurj, hb0, hb1, h0, h1⟩ :=
    exists_halfStrip_cuspChart htree hV hmk hmul hvert hbd hfan hp
  obtain ⟨⟨R₀, hR₀, hk1⟩, hk2⟩ := exists_le_of_tendsto_cusp hV
    (ht := fun w : {w : ℂ // 0 < w.im ∧ 0 ≤ w.re ∧ w.re ≤ 1} => (w : ℂ).im) (fun w => w.2.1)
    hheight hsurj hΘv
  obtain ⟨Ψ, ψ, hΨG, hψ, hiso, hsupp, hnorm⟩ :=
    hp.exists_homeomorph_isotopicB_of_boundary_cusp hχ hstab hclosed Θ hΘG hR₀ hk1 hk2
      fun w w' _ e =>
        re_eq_iff_of_image_sideSet h0 h1 Θ.injective (hΘb _ _ hb0) (hΘb _ _ hb1) e
  have hH : 1 / (3 * (1 + R₀)) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hH0 : (0 : ℝ) < 1 / (3 * (1 + R₀)) := by positivity
  refine ⟨Ψ, ψ, 1 - 1 / (3 * (1 + R₀)), by linarith, hΨG, hψ, hiso, fun x hx => ?_,
    fun z hz => ?_⟩
  · refine hsupp x fun g hg => ?_
    obtain ⟨w, hw⟩ := hg
    have h1 := hx g
    rw [← hw, hheight] at h1
    have hw0 := w.2.1
    have h2 : 1 / (3 * (1 + (w : ℂ).im)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · obtain ⟨w, rfl⟩ := hsurj z (by linarith)
    have hw0 := w.2.1
    rw [hheight] at hz
    have h2 : 1 / (3 * (1 + (w : ℂ).im)) ≤ 1 / (3 * (1 + R₀)) := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    have h3 := hnorm 1 w (by linarith)
    rwa [one_smul] at h3

/-- **Normalisation at any cusp.**  Let the triangles of a tree be the translates of finitely
many triangles by the elements of a group acting on the glued space by translation of the
triangles, respecting the labels of the sides and the names of the vertices; let a side be
determined by the cusps at its two ends, and let any two corners at a cusp be joined by a chain
of adjacent corners.  Then every homeomorphism `Θ` of the glued space that commutes with the
group and keeps the neighbourhoods of all cusps has a normalisation at every cusp `v` that is a
vertex of a triangle: a homeomorphism `Ψ` commuting with the group, the homeomorphism `ψ` of
the quotient that it covers, and a height `H < 1`, such that `ψ` is isotopic to the identity,
`Ψ` fixes the points none of whose translates has height more than `2 / 3` at `v`, and `Ψ ∘ Θ`
is the identity on the points of height at least `H` at `v`. -/
theorem exists_homeomorph_of_cusp [Finite F₀] (htree : IsTreeLabelling side')
    (hV : IsVertexLabelling side' vert)
    (hmk : ∀ (g : G) (p : G × F₀) (x : idealTriangle),
      g • IdealRealization.mk side' p x = IdealRealization.mk side' (g * p.1, p.2) x)
    (hmul : ∀ (g : G) (p q : G × F₀) (k l : Fin 3), side' p k = side' q l →
      side' (g * p.1, p.2) k = side' (g * q.1, q.2) l)
    (hvert : ∀ (g : G) (p : G × F₀) (j : Fin 3), vert (g * p.1, p.2) j = g • vert p j)
    (hpair : ∀ (c c' : G × F₀) (m m' : Fin 3),
      s(vert c m, vert c (m + 1)) = s(vert c' m', vert c' (m' + 1)) → side' c m = side' c' m')
    (hfan : ∀ (v : C) (p q : (G × F₀) × Fin 3), vert p.1 p.2 = v → vert q.1 q.2 = v →
      Relation.ReflTransGen (FanAdj side') p q)
    (hp : IsQuotientCoveringMap p G) (v : C) (hv : ∃ p j, vert p j = v)
    (Θ : IdealRealization side' ≃ₜ IdealRealization side')
    (hΘG : ∀ (g : G) (x : IdealRealization side'), Θ (g • x) = g • Θ x)
    (hΘ : ∀ u : C, Tendsto Θ (hV.cusp u) (hV.cusp u)) :
    ∃ (Ψ : IdealRealization side' ≃ₜ IdealRealization side') (ψ : S ≃ₜ S) (H : ℝ), H < 1 ∧
      (∀ (g : G) (x : IdealRealization side'), Ψ (g • x) = g • Ψ x) ∧
      (∀ x, ψ (p x) = p (Ψ x)) ∧ (Homeomorph.refl S).IsotopicB ψ ∧
      (∀ x, (∀ g : G, hV.cuspHeight v (g • x) ≤ 2 / 3) → Ψ x = x) ∧
      ∀ z, H ≤ hV.cuspHeight v z → Ψ (Θ z) = z := by
  by_cases h : (∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' p q) ∧
      ∀ p : (G × F₀) × Fin 3, vert p.1 p.2 = v → ∃ q, CornerNext side' q p
  · exact exists_homeomorph_of_interior_cusp htree hV hmk hmul hvert hv h.1 h.2 (hfan v) hp Θ
      hΘG (hΘ v)
  · have hbd : ∃ p : (G × F₀) × Fin 3, vert p.1 p.2 = v ∧
        ((∀ q, ¬ CornerNext side' p q) ∨ ∀ q, ¬ CornerNext side' q p) := by
      by_contra hcon
      push Not at hcon
      exact h ⟨fun p hp => (hcon p hp).1, fun p hp => (hcon p hp).2⟩
    exact exists_homeomorph_of_boundary_cusp htree hV hmk hmul hvert hbd (hfan v) hp Θ hΘG
      (hΘ v) fun c m hb => image_sideSet_of_isBoundarySide hV hpair Θ hΘ hb

end IdealRealization

end Surface
