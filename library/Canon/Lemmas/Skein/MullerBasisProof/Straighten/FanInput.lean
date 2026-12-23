/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.Crossing
import Canon.Lemmas.Skein.Closure.Family
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange
import Canon.Lemmas.QuantumTrace.Reindex.CollarAt
import Canon.Skein.MullerBasis

/-!
# Vertical bands in positive order give an input of fans

A tangle of vertical bands over disjoint curves and arcs of a glued space of ideal triangles, in
the positive order, is isotopic to one over arcs with transverse ends.  When the ends are
numbered by decreasing height on every boundary side, the parameters along the sides decrease as
the numbers increase, and the curves and arcs are an input for closing up in the fans.

## Main statements

* `Skein.MullerSmoothing.exists_isOrientedHalfDisc_centre`: a chart centred at a boundary point.
* `Skein.MullerSmoothing.exists_isFanInput`: the isotopic tangle and the input of fans.
* `Skein.MullerSmoothing.exists_numbering_verticalBand`: the numbering of the ends.
* `Skein.MullerSmoothing.lt_of_boundaryPrecedes_of_subset`: the order of the end heights.
-/

universe u t

open scoped Manifold ContDiff Topology
open Set Skein.KRel Surface Surface.ClosurePattern Surface.IdealRealization

noncomputable section

namespace Skein.MullerSmoothing

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [Finite F]
  [hs₀ : Fact (SideLeTwo side₀)]

/-- Every boundary point of a glued space of ideal triangles is the centre of an oriented chart
at the boundary. -/
theorem exists_isOrientedHalfDisc_centre (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {p : IdealRealization side₀} (hp : p ∈ (𝓡∂ 2).boundary (IdealRealization side₀)) :
    ∃ ψ : EuclideanHalfSpace 2 → IdealRealization side₀,
      IsOrientedHalfDisc (orientation (side := side₀)) ψ ∧ ψ (halfPlanePt 0 0) = p := by
  set lam := IdealTriangulation.ofSide side₀ hsurj hs₀.out
  obtain ⟨b, x, hx, hxp⟩ := mem_iUnion.1 (boundary_eq_iUnion_sideSet (side₀ := side₀) ▸ hp)
  set t := (x : Fin 3 → ℝ) (b.1.2 + 1)
  obtain ⟨h0, h1⟩ := idealTriangle_pos_of_side x.2 hx
  have hsum := idealTriangle_sum x.2 b.1.2
  have ht : t < 1 := by linarith
  set r := min t (1 - t) / 9 with hr
  have hr0 : 0 < r := by
    have := lt_min h1 (sub_pos.2 ht)
    positivity
  have hr1 : 8 * r < t := by linarith [min_le_left t (1 - t)]
  have hr2 : t + 4 * r < 1 := by linarith [min_le_right t (1 - t)]
  obtain ⟨ψ, hψ, hψe⟩ := exists_isOrientedHalfDisc_collar_halfPlanePt
    (IdealTriangulation.isSmooth_ofSide (side := side₀) hsurj) b.1.1 b.1.2
    (isBoundaryEdge_ofSide_side hsurj b) hr0 hr1 hr2
  obtain ⟨hmem, he⟩ := hψe 0 0 le_rfl (by norm_num) (by norm_num)
  refine ⟨ψ, hψ, ?_⟩
  rw [he, ← hxp]
  refine congrArg (IdealRealization.mk side₀ b.1.1) (DiagonalExchange.ext_at b.1.2 ?_ ?_ ?_)
  · show collarPoint b.1.2 (t - r * 0) (r * 0) b.1.2 = _
    rw [collarPoint_self]
    linarith
  · show collarPoint b.1.2 (t - r * 0) (r * 0) (b.1.2 + 1) = _
    rw [collarPoint_add_one]
    simp [t]
  · show collarPoint b.1.2 (t - r * 0) (r * 0) (b.1.2 + 2) = _
    rw [collarPoint_add_two, hx]
    ring

/-- Of two points of a boundary side, the one with the greater parameter comes after the other
one along the boundary. -/
theorem boundaryPrecedes_of_param_lt (hsurj : ∀ e, ∃ f k, side₀ f k = e) (b : BoundarySide side₀)
    {xa xb : idealTriangle} (ha : (xa : Fin 3 → ℝ) (b.1.2 + 2) = 0)
    (hb : (xb : Fin 3 → ℝ) (b.1.2 + 2) = 0)
    (hlt : (xb : Fin 3 → ℝ) (b.1.2 + 1) < (xa : Fin 3 → ℝ) (b.1.2 + 1)) :
    BoundaryPrecedes (orientation (side := side₀)) (IdealRealization.mk side₀ b.1.1 xb)
      (IdealRealization.mk side₀ b.1.1 xa) := by
  obtain ⟨ψ, hψ, hqa, hqb⟩ := exists_isOrientedHalfDisc_of_isSidePoint
    (IdealTriangulation.isSmooth_ofSide (side := side₀) hsurj)
    (isBoundaryEdge_ofSide_side hsurj b) (qa := IdealRealization.mk side₀ b.1.1 xa)
    (qb := IdealRealization.mk side₀ b.1.1 xb) ⟨xa, ha, rfl, rfl⟩ ⟨xb, hb, rfl, rfl⟩ hlt
  exact ⟨ψ, hψ, halfPlanePt 0 1, halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num),
    halfPlanePt 0 (-1), halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num),
    by simp [halfPlanePt_val_zero], by simp [halfPlanePt_val_zero],
    by simp [halfPlanePt_val_one], hqb.symm, hqa.symm⟩

variable {n m : ℕ} {c : Fin n → ℝ → IdealRealization side₀}
  {γ : Fin m → ℝ → IdealRealization side₀} {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ}

/-- Arcs with transverse ends, numbered by decreasing height in the positive order, are an input
of fans. -/
theorem IsArcFamily.isFanInput (hsurj : ∀ e, ∃ f k, side₀ f k = e) (hc : IsCurveSystem c)
    (hγ : IsArcFamily (𝓡∂ 2) (⋃ i, range (c i)) γ)
    (htr : ∀ q, IsTransverseEnd (orientation (side := side₀)) γ q)
    (hpos : ∀ q q' : Fin m × Bool, BoundaryPrecedes (orientation (side := side₀))
      (γ q.1 (endParam q.2)) (γ q'.1 (endParam q'.2)) →
      η q.1 (endParam q.2) < η q'.1 (endParam q'.2))
    (P : ClosurePattern side₀) (e : Fin m × Bool ≃ P.End)
    (hside : ∀ q, γ q.1 (endParam q.2) ∈ sideSet (e q).1)
    (hord : ∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) :
    P.IsFanInput hsurj c γ e := by
  have hend : ∀ q : Fin m × Bool, IdealTriangulation.arcEnd γ q 0 = γ q.1 (endParam q.2) := by
    rintro ⟨k, b⟩
    cases b <;> simp [IdealTriangulation.arcEnd, endParam]
  refine ⟨hc, hγ.contMDiffOn, hγ.mfderivWithin_ne_zero, hγ.mem_boundary_iff, hγ.eq_imp,
    fun k i t x hx he => hγ.notMem k x hx (mem_iUnion.2 ⟨i, t, he.symm⟩),
    fun q => hend q ▸ hside q, fun q q' X X' hb hlt hX hX' e1 e2 => ?_, fun q => ?_⟩
  · rw [hend] at e1 e2
    rcases lt_trichotomy ((X' : Fin 3 → ℝ) ((e q).1.1.2 + 1))
      ((X : Fin 3 → ℝ) ((e q).1.1.2 + 1)) with h | h | h
    · exact h
    · exfalso
      have hXX : X = X' := DiagonalExchange.ext_at (e q).1.1.2
        (by linarith [idealTriangle_sum X.2 (e q).1.1.2, idealTriangle_sum X'.2 (e q).1.1.2])
        h.symm (hX.trans hX'.symm)
      rw [hXX] at e1
      obtain ⟨h1, h2⟩ := hγ.eq_imp q.1 q'.1 _ (by cases q.2 <;> simp [endParam]) _
        (by cases q'.2 <;> simp [endParam]) (e1.symm.trans e2)
      have hqq : q = q' := by
        rcases q with ⟨k, b⟩
        rcases q' with ⟨k', b'⟩
        cases b <;> cases b' <;> simp_all [endParam]
      rw [hqq] at hlt
      exact lt_irrefl _ hlt
    · exfalso
      have h1 := hpos q q' (by
        rw [← e1, ← e2]
        exact boundaryPrecedes_of_param_lt hsurj (e q).1 hX' hX h)
      linarith [hord q q' hb hlt]
  · exact (htr q).exists_crossingArc hsurj (hγ.contMDiffOn q.1) (hend q ▸ hside q)

/-- **Vertical bands in positive order give an input of fans.**  The tangle of vertical bands
over the curves `c` and the arcs `γ` is isotopic to the tangle with the same curves and heights
over arcs `γ'` with the same ends, homotopic to `γ` with fixed ends, which together with `c` are
an input of fans for every closure pattern and every numbering of the ends by decreasing height
on the boundary sides. -/
theorem exists_isFanInput (hsurj : ∀ e, ∃ f k, side₀ f k = e) (hc : IsCurveSystem c)
    (hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k) (Icc 0 1))
    (hd : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) (Icc 0 1) x ≠ 0)
    (hbd : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1,
      (γ k x ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ x = 0 ∨ x = 1))
    (hinj : ∀ k k', ∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1,
      γ k x = γ k' x' → k = k' ∧ x = x')
    (hne : ∀ k i t, ∀ x ∈ Icc (0 : ℝ) 1, γ k x ≠ c i t)
    (hρ : 0 < ρ) (hη : ∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i => verticalBand (c i) (ζ i) ρ) fun k => verticalBand (γ k) (η k) ρ)
    (hpos : ∀ q q' : Fin m × Bool, BoundaryPrecedes (orientation (side := side₀))
      (γ q.1 (endParam q.2)) (γ q'.1 (endParam q'.2)) →
      η q.1 (endParam q.2) < η q'.1 (endParam q'.2)) :
    ∃ (γ' : Fin m → ℝ → IdealRealization side₀)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
        (fun i => verticalBand (c i) (ζ i) ρ) fun k => verticalBand (γ' k) (η k) ρ),
      (∀ k, γ' k 0 = γ k 0 ∧ γ' k 1 = γ k 1) ∧ (∀ k, HomotopicRelEnds (γ k) (γ' k)) ∧
      (∀ q, IsTransverseEnd (orientation (side := side₀)) γ' q) ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h σ) =
          Quot.mk StatedTangle.IsotopicB (StatedTangle.ofParam h' σ)) ∧
      ∀ (P : ClosurePattern side₀) (e : Fin m × Bool ≃ P.End),
        (∀ q, γ' q.1 (endParam q.2) ∈ sideSet (e q).1) →
        (∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
          η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) →
        P.IsFanInput hsurj c γ' e := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  set C : Set (IdealRealization side₀) := ⋃ i, range (c i) with hCdef
  have hC : IsClosed C := by
    refine isClosed_iUnion_of_finite fun i => ?_
    rw [← (hc.periodic i).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hc.contMDiff i).continuous).isClosed
  have hcb : ∀ p ∈ bandSet (fun i => verticalBand (c i) (ζ i) ρ), p.1 ∈ C := by
    rintro _ ⟨i, s, x, -, rfl⟩
    exact mem_iUnion.2 ⟨i, s, rfl⟩
  have hγ : IsArcFamily (𝓡∂ 2) C γ := ⟨hsm, hd, hbd, hinj, fun k x hx hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact hne k i t x hx ht.symm⟩
  obtain ⟨γ', h', hγ', htr, hends, hhom, hq⟩ := hγ.exists_mk_eq_transverse
    (o := orientation (side := side₀))
    (fun p hp => exists_isOrientedHalfDisc_centre hsurj hp) hC hcb hρ hη h
  have hend : ∀ q : Fin m × Bool, γ' q.1 (endParam q.2) = γ q.1 (endParam q.2) := by
    rintro ⟨k, b⟩
    cases b
    · exact (hends k).1
    · exact (hends k).2
  exact ⟨γ', h', hends, hhom, htr, hq, fun P e hside hord => hγ'.isFanInput hsurj hc htr
    (fun q q' hpr => hpos q q' (hend q ▸ hend q' ▸ hpr)) P e hside hord⟩

/-- The ends of vertical bands over arcs are numbered by decreasing height along the boundary
sides: there are numbers `num` of ends, with an even sum, and such a numbering. -/
theorem exists_numbering_verticalBand {cb : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) cb
      fun k => verticalBand (γ k) (η k) ρ) :
    ∃ (num : BoundarySide side₀ → ℕ) (hev : Even (Nat.card (Σ b, Fin (num b))))
      (e : Fin m × Bool ≃ (ofNum num hev).End),
      (∀ q, γ q.1 (endParam q.2) ∈ sideSet (e q).1) ∧
      ∀ q q', (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
        η q'.1 (endParam q'.2) < η q.1 (endParam q.2) := by
  obtain ⟨num, e, h1, h2⟩ := exists_numbering h
  have hev : Even (Nat.card (Σ b, Fin (num b))) := by
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    exact even_two.mul_left _
  refine ⟨num, hev, e, fun q => h1 q, fun q q' hb hlt => ?_⟩
  simpa using h2 q q' hb hlt

omit [Finite F] in
/-- Vertical bands whose labelled ends lie in those of a positively ordered tangle have end
heights which increase along the boundary. -/
theorem lt_of_boundaryPrecedes_of_subset
    {cb : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) cb
      fun k => verticalBand (γ k) (η k) ρ)
    {σ : Fin m → Bool → ℤˣ} {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)}
    (hT : T.IsPositivelyOrdered (orientation (side := side₀)))
    (hsub : ∀ l, (StatedTangle.ofParam h σ).1.2 l ⊆ T.1.2 l) (q q' : Fin m × Bool)
    (hpr : BoundaryPrecedes (orientation (side := side₀))
      (γ q.1 (endParam q.2)) (γ q'.1 (endParam q'.2))) :
    η q.1 (endParam q.2) < η q'.1 (endParam q'.2) := by
  have hmem : ∀ q : Fin m × Bool,
      ((γ q.1 (endParam q.2), η q.1 (endParam q.2)) : IdealRealization side₀ × ℝ) ∈ T.1.1 := by
    rintro ⟨k, b⟩
    obtain ⟨n', m', c', a', σ', h', hB, hE⟩ := T.2
    have h1 : ((γ k (endParam b), η k (endParam b)) : IdealRealization side₀ × ℝ) ∈
        (StatedTangle.ofParam h σ).1.2 (σ k b) := by
      refine ⟨k, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
      cases b
      · exact Or.inl ⟨rfl, by simp [verticalBand, endParam]⟩
      · exact Or.inr ⟨rfl, by simp [verticalBand, endParam]⟩
    have h2 := hsub _ h1
    rw [hE] at h2
    rw [hB]
    obtain ⟨j, s, hs, h3 | h3⟩ := h2
    · exact Or.inr (mem_iUnion.2 ⟨j, (0, s), ⟨⟨le_rfl, zero_le_one⟩, hs⟩, h3.2⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, (1, s), ⟨⟨zero_le_one, le_rfl⟩, hs⟩, h3.2⟩)
  exact hT _ (hmem q) _ (hmem q') hpr

end Skein.MullerSmoothing
