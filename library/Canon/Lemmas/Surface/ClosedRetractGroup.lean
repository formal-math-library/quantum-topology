/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.ClosedRetract
import Canon.Lemmas.Bordism.ClosedFundamentalGroup
import Canon.Lemmas.Surface.StandardGroup

/-!
# The group of a compact surface is a retract of a closed surface group

Let `F` be a compact oriented surface, over any model with corners.  The inward push
(`Manifold.exists_inward_push`) maps `F` onto a compact subset of its interior, which lies in a
compact domain `W` of the interior with smooth boundary, a bordism from the empty manifold
(`Surface.exists_bordism_of_isCompact`).  The push is homotopic to the identity and factors
through `W`, so the fundamental group of `F` is a retract of that of `W`; and `W` is a retract of
its double (`BordismB.exists_double_retraction`), a closed oriented surface, whose fundamental
group at any point is the group `⟨a₀, b₀, …, a_{g-1}, b_{g-1} | [a₀, b₀] ⋯ [a_{g-1}, b_{g-1}]⟩`
of some genus `g` (`BordismB.exists_fundamentalGroup_mulEquiv_standard`,
`Surface.nonempty_fundamentalGroup_standard_mulEquiv`).

## Main results

* `Surface.exists_retract_surfaceRelator`: the fundamental group of a compact oriented surface
  is a retract of the group of a closed oriented surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

/-- **The fundamental group of a compact oriented surface is a retract of a closed surface
group.**  For a compact Hausdorff oriented surface `F` over any model with corners and a base
point `x` there are a genus `g` and homomorphisms `i` from the fundamental group of `F` at `x`
to the group `⟨a₀, b₀, …, a_{g-1}, b_{g-1} | [a₀, b₀] ⋯ [a_{g-1}, b_{g-1}]⟩` and `r` back, with
`r ∘ i` the identity. -/
theorem Surface.exists_retract_surfaceRelator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
    [ChartedSpace H F] [IsManifold J ∞ F] [T2Space F] [CompactSpace F]
    (o : Manifold.Orientation J F) (x : F) :
    ∃ (g : ℕ) (i : FundamentalGroup F x →* PresentedGroup {Surface.surfaceRelator g})
      (r : PresentedGroup {Surface.surfaceRelator g} →* FundamentalGroup F x),
      ∀ a, r (i a) = a := by
  -- the push into the interior
  obtain ⟨φ, hφ, hφ0, -, hφint⟩ := Manifold.exists_inward_push (I := J)
    (isCompact_univ : IsCompact (univ : Set F))
  have hc : Continuous fun p : ℝ × F => φ p.1 p.2 := hφ.continuous
  let φ₁ : C(F, F) := ⟨φ 1, hc.comp (continuous_const.prodMk continuous_id)⟩
  -- the interior as a small surface, and a compact domain that holds the image of the push
  obtain ⟨M, _, _, _, _, _, _, oM, h, hh, hrange⟩ := Manifold.exists_interior_model hE o
  have hsub : range (φ 1) ⊆ range h := by
    rw [hrange]
    rintro _ ⟨z, rfl⟩
    exact hφint 1 one_pos z (mem_univ z)
  have hK : IsCompact (h ⁻¹' range (φ 1)) :=
    (hh.toIsEmbedding.isInducing.isCompact_preimage_iff hsub).2 (isCompact_range φ₁.continuous)
  obtain ⟨L, W, j, hjc, hji, hjK⟩ := Surface.exists_bordism_of_isCompact oM hK
  -- the domain lies in `F` by a closed embedding `b`, and the push factors through it
  let b : C(W.carrier, F) := ⟨h ∘ j, hh.continuous.comp hjc⟩
  have hb : Topology.IsClosedEmbedding b :=
    b.continuous.isClosedEmbedding (hh.injective.comp hji)
  have hex : ∀ z : F, ∃ w : W.carrier, b w = φ 1 z := fun z => by
    obtain ⟨m, hm⟩ := hsub (mem_range_self z)
    obtain ⟨w, rfl⟩ := hjK (show m ∈ h ⁻¹' range (φ 1) from ⟨z, hm.symm⟩)
    exact ⟨w, hm⟩
  choose a₀ ha₀ using hex
  let a : C(F, W.carrier) := ⟨a₀, hb.isInducing.continuous_iff.2 (by
    have h1 : (b : W.carrier → F) ∘ a₀ = φ 1 := funext ha₀
    rw [h1]
    exact φ₁.continuous)⟩
  have hba : b.comp a = φ₁ := ContinuousMap.ext ha₀
  -- the push is homotopic to the identity, so it induces an isomorphism
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id F) φ₁ :=
    { toFun := fun p => φ (p.1 : ℝ) p.2
      continuous_toFun := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)
      map_zero_left := fun z => by
        show φ ((0 : unitInterval) : ℝ) z = z
        rw [Set.Icc.coe_zero, hφ0]
      map_one_left := fun z => by
        show φ ((1 : unitInterval) : ℝ) z = φ 1 z
        rw [Set.Icc.coe_one] }
  let e : ContinuousMap.HomotopyEquiv F F :=
    ⟨φ₁, ContinuousMap.id F, ⟨H₁.symm⟩, ⟨H₁.symm⟩⟩
  let T := FundamentalGroup.mulEquivOfHomotopyEquiv e x
  have hT : ∀ p, T p = FundamentalGroup.map φ₁ x p := fun p => by
    induction p using Quotient.inductionOn with
    | _ γ => rfl
  have hbx : b (a x) = φ₁ x := ha₀ x
  let r₁ : FundamentalGroup W.carrier (a x) →* FundamentalGroup F x :=
    T.symm.toMonoidHom.comp (FundamentalGroup.mapOfEq b hbx)
  have h₁ : ∀ p, r₁ (FundamentalGroup.map a x p) = p := fun p => by
    show T.symm (FundamentalGroup.mapOfEq b hbx (FundamentalGroup.map a x p)) = p
    rw [FundamentalGroup.mapOfEq_map hba x hbx p, ← hT, T.symm_apply_apply]
  -- the double of the domain
  obtain ⟨D, i, r, hri⟩ := BordismB.exists_double_retraction W
  have hrw : r (i (a x)) = a x :=
    congrArg (fun f : C(W.carrier, W.carrier) => f (a x)) hri
  -- the group of the double
  obtain ⟨g, y, ⟨e₃⟩⟩ := BordismB.exists_fundamentalGroup_mulEquiv_standard D (i (a x))
  obtain ⟨e₄⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g y
  refine ⟨g, (e₃.trans e₄).toMonoidHom.comp
      ((FundamentalGroup.map i (a x)).comp (FundamentalGroup.map a x)),
    r₁.comp ((FundamentalGroup.mapOfEq r hrw).comp (e₃.trans e₄).symm.toMonoidHom), fun p => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulEquiv.symm_apply_apply]
  rw [FundamentalGroup.mapOfEq_map_of_comp_eq_id i r hri (a x) hrw]
  exact h₁ p
