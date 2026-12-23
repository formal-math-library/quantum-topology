/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CuspCornerNontrivial
import Canon.Lemmas.QuantumTrace.BadArc.FanClass
import Canon.Lemmas.QuantumTrace.BadArc.FanStateSum
import Canon.Lemmas.QuantumTrace.CornerGenerators
import Canon.Lemmas.QuantumTrace.Naturality.FlatModel
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.Surface.IdealRealization.Unglue
import Canon.QuantumTrace.ReducedTrace
import Canon.Skein.ReducedStated

/-!
# The stated quantum trace of the flat model kills the bad arcs

Let `side` label the sides of finitely many ideal triangles, every label being used once or
twice, and let `Tr₀` be a stated quantum trace of the glued space of these triangles, the flat
model of the combinatorial triangulation.  A bad arc of the flat model has the class of the band
over a small half-circle around a cusp on the boundary, with the states `-` and `+`
(`Surface.IdealRealization.exists_mk_eq_mk_halfCircle_of_isBadArc`), and the triangular
decomposition of this band is killed face by face by the traces of the triangles
(`Skein.IsTriangularDecomposition.map_apply_mk_eq_zero_of_fan`).  So `Tr₀` vanishes on the bad
arcs and on the two-sided ideal they generate.  The same vanishing on the half-circles shows
that a chart at a cusp on the boundary of the flat model cuts off no half-disc.

## Main statements

* `Skein.IsStatedQuantumTrace.apply_op_mk_arcTangle_eq_zero_of_fan`: a stated quantum trace of
  the flat model vanishes on the band over a half-circle around a cusp on the boundary with the
  states `-` and `+`.
* `Skein.IsStatedQuantumTrace.apply_op_mk_eq_zero_of_isBadArc_ofSide`: it vanishes on the bad
  arcs.
* `Skein.IsStatedQuantumTrace.apply_op_eq_zero_of_mem_badArcIdeal_ofSide`: it vanishes on the
  ideal of bad arcs.
* `Surface.IdealRealization.IsCuspCorner.isOrientedCorner`: the chart of a corner at a cusp on
  the boundary of the flat model is a corner chart of the oriented surface.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Function Set

noncomputable section

universe u v

namespace Skein

open Surface Surface.IdealTriangulation Surface.IdealRealization

variable {R : Type*} [CommRing R] {ι : Type u} [Fintype ι] {E : Type v}
    {side : ι → Fin 3 → E} [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ i k, side i k = e}

/-- **The stated quantum trace of the flat model kills the fan arcs.**  A stated quantum trace
of the flat model of a combinatorial triangulation, for the ideal triangle as the model face,
vanishes on the class of the half-circle of radius `ρ` about a mixed boundary cusp, run through
counterclockwise with increasing heights and with the states `-` at its first end and `+` at its
last end. -/
theorem IsStatedQuantumTrace.apply_op_mk_arcTangle_eq_zero_of_fan [Nonempty ι] {w : Rˣ}
    {Tr₀ : (StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
      ↥(ChekhovFock.balanced w (ofSide side hsurj hs.out).side)}
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} (ofSide side hsurj hs.out)
      ModelTriangle.triangulation.{u} Tr₀)
    {f : ι} {i : Fin 3}
    (hm : CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι) (Sum.inl f, i))
    {ρ δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hδ : 0 < δ)
    (hδ' : δ * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) < 1)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧
      bCuspMapC hs.out (γ t) = bCuspCentre hs.out (Sum.inl f, i) +
        ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) δ)) :
    Tr₀ (op (StatedSkein.mk IdealRealization.orientation R w⁻¹ (arcTangle h (-1) 1))) = 0 := by
  obtain ⟨ρ₀, trT, hρ₀, hval, hsq⟩ := hTr
  refine IsStatedQuantumTrace.faceHom_injective w (ofSide side hsurj hs.out)
    ModelTriangle.triangulation.{u} ?_
  rw [hsq, map_zero]
  refine hρ₀.map_apply_mk_eq_zero_of_fan _ (fun _ x y K p₁ p₂ k hK h1 h2 => ?_) hm hρ hρ' hδ hδ'
    hγ h
  have h3 := hval K p₁ p₂ (-1) 1 k hK h1 h2
  simp only [IsQuantumTrace.cornerValue, and_self, if_true] at h3
  change trT (op (x * StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ K * y)) = 0
  rw [op_mul, op_mul, map_mul, map_mul]
  have h4 : trT (op (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ K)) = 0 :=
    Subtype.ext h3
  rw [h4, zero_mul, mul_zero]

/-- **The stated quantum trace of the flat model kills the bad arcs.**  A stated quantum trace of
the flat model of a combinatorial triangulation, for the ideal triangle as the model face,
vanishes on the class of every bad arc: the bad arc is a fan arc about a mixed boundary cusp. -/
theorem IsStatedQuantumTrace.apply_op_mk_eq_zero_of_isBadArc_ofSide {w : Rˣ}
    {Tr₀ : (StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
      ↥(ChekhovFock.balanced w (ofSide side hsurj hs.out).side)}
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} (ofSide side hsurj hs.out)
      ModelTriangle.triangulation.{u} Tr₀)
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    (hT : T.IsBadArc IdealRealization.orientation) :
    Tr₀ (op (StatedSkein.mk IdealRealization.orientation R w⁻¹ T)) = 0 := by
  have hne : Nonempty ι := by
    obtain ⟨T₀, ⟨ψ, -, -⟩, -⟩ := hT
    obtain ⟨f, -, -⟩ := IdealRealization.exists_rep (ψ 0)
    exact ⟨f⟩
  obtain ⟨f, i, hm, hfan⟩ := exists_mk_eq_mk_halfCircle_of_isBadArc hT R w⁻¹
  have hev := (isReflection_doublePerm hs.out).even_per hm
  have h2 : (2 : ℝ) ≤ CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) := by
    have hper := CuspCycle.per_pos (doublePerm hs.out) (Sum.inl f, i)
    obtain ⟨m, hm'⟩ := hev
    exact_mod_cast (by omega : 2 ≤ CuspCycle.per (doublePerm hs.out) (Sum.inl f, i))
  have hp0 : (0 : ℝ) < CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) := by linarith
  obtain ⟨γ, hγ, h, e⟩ := hfan (1 / 8)
    (1 / (2 * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i))) (by norm_num) (by norm_num)
    (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith)
  rw [e]
  refine hTr.apply_op_mk_arcTangle_eq_zero_of_fan hm (ρ := 1 / 8)
    (δ := 1 / (2 * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i))) (by norm_num) (by norm_num)
    (by positivity) ?_ hγ h
  rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hp0.ne']
  norm_num

/-- **The stated quantum trace of the flat model kills the ideal of bad arcs.**  A stated quantum
trace of the flat model of a combinatorial triangulation vanishes on the two-sided ideal that the
classes of the bad arcs generate. -/
theorem IsStatedQuantumTrace.apply_op_eq_zero_of_mem_badArcIdeal_ofSide {w : Rˣ}
    {Tr₀ : (StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹)ᵐᵒᵖ →ₐ[R]
      ↥(ChekhovFock.balanced w (ofSide side hsurj hs.out).side)}
    (hTr : IsStatedQuantumTrace w ModelTriangle.orientation.{u} (ofSide side hsurj hs.out)
      ModelTriangle.triangulation.{u} Tr₀)
    {x : StatedSkein (IdealRealization.orientation (side := side)) R w⁻¹}
    (hx : x ∈ StatedSkein.badArcIdeal IdealRealization.orientation R w⁻¹) :
    Tr₀ (op x) = 0 := by
  have hle : StatedSkein.badArcIdeal (IdealRealization.orientation (side := side)) R w⁻¹ ≤
      TwoSidedIdeal.mk' {z | Tr₀ (op z) = 0}
        (by rw [mem_ofPred_eq, op_zero, map_zero])
        (fun {a b} ha hb => by
          rw [mem_ofPred_eq] at ha hb ⊢
          rw [op_add, map_add, ha, hb, add_zero])
        (fun {a} ha => by
          rw [mem_ofPred_eq] at ha ⊢
          rw [op_neg, map_neg, ha, neg_zero])
        (fun {a b} hb => by
          rw [mem_ofPred_eq] at hb ⊢
          rw [op_mul, map_mul, hb, zero_mul])
        (fun {a b} ha => by
          rw [mem_ofPred_eq] at ha ⊢
          rw [op_mul, map_mul, ha, mul_zero]) := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    exact hTr.apply_op_mk_eq_zero_of_isBadArc_ofSide hT
  have h1 := hle hx
  rwa [TwoSidedIdeal.mem_mk'] at h1

end Skein

namespace Surface.IdealRealization

open Skein Surface.IdealTriangulation

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {f : F} {k : Fin 3} {c : ℝ}
  {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- **The chart of a corner at a cusp on the boundary of the flat model is a corner chart.**
The chart `ψ` of the corner of the boundary side `k` of the triangle `f` at its cusp, squeezed by
`c ≤ 1 / 16`, cuts off no half-disc of the flat model: otherwise its corner arc with the states
`-` and `+` would be a unit multiple of the empty tangle, while the stated quantum trace over
the integers kills it, being the band over a half-circle around the cusp. -/
theorem IsCuspCorner.isOrientedCorner (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (h : IsCuspCorner f k c ψ) (hb : IsBoundarySide side f k) (hc : 0 < c)
    (hc' : c ≤ 1 / 16) : IsOrientedCorner (orientation (side := side)) ψ := by
  cases nonempty_fintype F
  obtain ⟨Tr₀, hTr, -⟩ := existsUnique_isStatedQuantumTrace (R := ℤ) (1 : ℤˣ)
    ModelTriangle.isSmooth_triangulation.{u}
    (IdealTriangulation.isSmooth_ofSide (side := side) hsurj)
  set n : ℕ := CuspCycle.per (doublePerm hs.out) (Sum.inl f, k) with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hδ : (0 : ℝ) < 1 / (n + 3) := by positivity
  have hδ' : 1 / ((n : ℝ) + 3) * n < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hδ2 : 1 / ((n : ℝ) + 3) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have := Skein.ChekhovFock.nontrivial (R := ℤ) (1 : ℤˣ) (ofSide side hsurj hs.out).side
  refine h.isOrientedCorner_of_linearMap hb hc hc'
    ((Subalgebra.val _).toLinearMap ∘ₗ Tr₀.toLinearMap ∘ₗ (opLinearEquiv ℤ).toLinearMap) ?_
    (ρ := 1 / 8) (by norm_num) (by norm_num) hδ hδ2 fun γ hγ hfan => ?_
  · change ((Tr₀ (op 1) : ↥(ChekhovFock.balanced (1 : ℤˣ) (ofSide side hsurj hs.out).side)) :
      ChekhovFock ℤ (1 : ℤˣ) (ofSide side hsurj hs.out).side) ≠ 0
    rw [op_one, map_one]
    exact one_ne_zero
  · change ((Tr₀ (op (StatedSkein.mk orientation ℤ (1 : ℤˣ)⁻¹ (arcTangle hfan (-1) 1))) :
      ↥(ChekhovFock.balanced (1 : ℤˣ) (ofSide side hsurj hs.out).side)) :
      ChekhovFock ℤ (1 : ℤˣ) (ofSide side hsurj hs.out).side) = 0
    rw [hTr.apply_op_mk_arcTangle_eq_zero_of_fan (isMixed_of_isBoundarySide hs.out hb)
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) hδ hδ' hγ hfan]
    rfl

end Surface.IdealRealization
