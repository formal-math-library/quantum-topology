/-
The smooth locus of dependence of two fields of space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpatialLocus

/-!
# A transverse locus with a smooth second field

Two smooth fields of space, the first without zeros, which are independent off a compact set
become dependent along an oriented link only, after the second is moved inside a compact set by a
small constant and freed there of its part along the first.  The first field is left as it is and
the second stays smooth, so that it is the coordinate vector of a section in any smooth frame.

## Main results

* `SeibergWitten.TorsionSide.exists_smooth_transverseLocus`: the change of the second field.
-/

open Set Filter Function Module
open scoped Topology ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (tripleProduct)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **The smooth transverse locus.**  Of two smooth fields independent off a compact set the
second may be changed inside a compact set, smoothly, so that they are dependent only along a
link, where it vanishes with positive index across the first. -/
theorem exists_smooth_transverseLocus {U : Set E3} (hU : IsOpen U) {A B : E3 → E3}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (hA0 : ∀ x ∈ U, A x ≠ 0) {K : Set E3}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hind : ∀ x ∈ U, x ∉ K → LinearIndependent ℝ ![A x, B x]) :
    ∃ (K' : Set E3) (B' : E3 → E3) (C : Canon.Link), IsCompact K' ∧ K' ⊆ U ∧ EqOn B' B K'ᶜ ∧
      ContDiffOn ℝ ∞ B' U ∧ C.image ⊆ K' ∧
      (∀ x ∈ U, x ∉ C.image → LinearIndependent ℝ ![A x, B' x]) ∧
      ∀ j t, B' (C.curve j t) = 0 ∧
        ∀ h k, 0 < tripleProduct (deriv (C.curve j) t) h k →
          0 < tripleProduct (A (C.curve j t)) (fderiv ℝ B' (C.curve j t) h)
            (fderiv ℝ B' (C.curve j t) k) := by
  obtain ⟨K₀, hK₀, hKK₀, hK₀U⟩ := exists_compact_between hK hU hKU
  obtain ⟨K', hK', hK₀K', hK'U⟩ := exists_compact_between hK₀ hU hK₀U
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E3)
    (n := (⊤ : ℕ∞)) hK₀.isClosed hK₀K'
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hχK : ∀ x ∈ K₀, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x hx
  -- the constant is below the margin and is a regular value
  obtain ⟨δ, hδ, hδi⟩ := Canon.exists_pos_linearIndependent_near
    (hK'.diff isOpen_interior) (hA.continuousOn.mono fun x hx => hK'U hx.1)
    (hB.continuousOn.mono fun x hx => hK'U hx.1)
    fun x hx => hind x (hK'U hx.1) fun h => hx.2 (hKK₀ h)
  have hG : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => q.2 • A q.1 - B q.1) (U ×ˢ univ) :=
    (contDiff_snd.contDiffOn.smul (hA.comp contDiff_fst.contDiffOn fun q hq => hq.1)).sub
      (hB.comp contDiff_fst.contDiffOn fun q hq => hq.1)
  obtain ⟨c, hc, hreg⟩ := Canon.exists_mem_regularValue (hU.prod isOpen_univ) hG
    (Metric.ball_mem_nhds (0 : E3) hδ)
  let l : E3 → ℝ := fun x => ⟪B x + χ x • c, A x⟫ / ⟪A x, A x⟫
  let B' : E3 → E3 := fun x => B x + χ x • c - (χ x * l x) • A x
  have hB₁ : ContDiffOn ℝ ∞ (fun x => B x + χ x • c) U :=
    hB.add (hχs.contDiffOn.smul contDiffOn_const)
  have hAA : ∀ x ∈ U, ⟪A x, A x⟫ ≠ 0 := fun x hx e => hA0 x hx (inner_self_eq_zero.1 e)
  have hB' : ContDiffOn ℝ ∞ B' U :=
    hB₁.sub ((hχs.contDiffOn.mul ((hB₁.inner ℝ hA).div (hA.inner ℝ hA) hAA)).smul hA)
  -- outside the interior of the inner set the pair is independent
  have hout : ∀ x ∈ U, x ∉ interior K₀ → LinearIndependent ℝ ![A x, B x + χ x • c] := by
    intro x hx hx0
    by_cases hx1 : x ∈ K'
    · refine hδi x ⟨hx1, hx0⟩ _ _ (by simpa using hδ) ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI x).1]
      exact (mul_le_of_le_one_left (norm_nonneg c) (hχI x).2).trans_lt (mem_ball_zero_iff.1 hc)
    · rw [hχ0 x hx1, zero_smul, add_zero]
      exact hind x hx fun h => hx0 (hKK₀ h)
  have hin : ∀ x ∈ interior K₀, B' x = B x + c - (⟪B x + c, A x⟫ / ⟪A x, A x⟫) • A x :=
    fun x hx => by simp [B', l, hχK x (interior_subset hx)]
  have horth : ∀ x ∈ interior K₀, ⟪B' x, A x⟫ = 0 := fun x hx => by
    rw [hin x hx, inner_sub_left, real_inner_smul_left,
      div_mul_cancel₀ _ (hAA x (hK₀U (interior_subset hx))), sub_self]
  set S := {x ∈ interior K₀ | B' x = 0}
  have hsplit : ∀ x ∈ U, x ∉ S → LinearIndependent ℝ ![A x, B' x] := by
    intro x hx hxS
    by_cases hx0 : x ∈ interior K₀
    · refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have h1 := congrArg (fun v => ⟪v, A x⟫) hst
      simp [inner_add_left, real_inner_smul_left, horth x hx0,
        hA0 x hx] at h1
      have hne : B' x ≠ 0 := fun e => hxS ⟨hx0, e⟩
      exact ⟨h1, by simpa [h1, hne] using hst⟩
    · exact Canon.linearIndependent_pair_sub_smul (hout x hx hx0) _
  have hS : IsCompact S := by
    have hclosed : IsClosed {x ∈ K₀ | B' x = 0} :=
      (hB'.continuousOn.mono hK₀U).preimage_isClosed_of_isClosed hK₀.isClosed isClosed_singleton
    refine hK₀.of_isClosed_subset ?_ fun x hx => interior_subset hx.1
    rw [show S = {x ∈ K₀ | B' x = 0} from Subset.antisymm
      (fun x hx => ⟨interior_subset hx.1, hx.2⟩) fun x hx => ⟨by
        by_contra h0
        have h := Canon.linearIndependent_pair_sub_smul (hout x (hK₀U hx.1) h0) (χ x * l x)
        rw [show B x + χ x • c - (χ x * l x) • A x = 0 from hx.2] at h
        simpa using h.ne_zero 1, hx.2⟩]
    exact hclosed
  have hWU : interior K₀ ⊆ U := interior_subset.trans hK₀U
  have hrank : ∀ x ∈ S, ∃ h k,
      tripleProduct (A x) (fderiv ℝ B' x h) (fderiv ℝ B' x k) ≠ 0 := by
    rintro x ⟨hxW, hx0⟩
    set μ : E3 → ℝ := fun y => ⟪B y + c, A y⟫ / ⟪A y, A y⟫
    have hμ : HasFDerivAt μ (fderiv ℝ μ x) x :=
      (((((hB.add contDiffOn_const).inner ℝ hA).div (hA.inner ℝ hA) hAA).contDiffAt
        (hU.mem_nhds (hWU hxW))).differentiableAt (by simp)).hasFDerivAt
    have hda := ((hA.contDiffAt (hU.mem_nhds (hWU hxW))).differentiableAt (by simp)).hasFDerivAt
    have hdb := ((hB.contDiffAt (hU.mem_nhds (hWU hxW))).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt B' (fderiv ℝ B x -
        (μ x • fderiv ℝ A x + (fderiv ℝ μ x).smulRight (A x))) x :=
      ((hdb.add_const c).sub (hμ.smul hda)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_interior.mem_nhds hxW) hin)
    have h0 : μ x • A x - B x = c := by
      rw [hin x hxW, sub_eq_zero] at hx0
      show μ x • A x - B x = c
      rw [← hx0]
      abel
    have hs := hreg (x, μ x) ⟨hWU hxW, mem_univ _⟩ h0
    have hGd : HasFDerivAt (fun q : E3 × ℝ => q.2 • A q.1 - B q.1) _ (x, μ x) :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, μ x))).smul
        (hda.comp (x, μ x) hasFDerivAt_fst)).sub (hdb.comp (x, μ x) hasFDerivAt_fst)
    have hspan : ∀ y, ∃ h, ∃ r : ℝ, y = r • A x - fderiv ℝ B' x h := fun y => by
      obtain ⟨⟨h, ρ⟩, hy⟩ := hs y
      refine ⟨h, ρ - fderiv ℝ μ x h, ?_⟩
      rw [← hy, hGd.fderiv, hd.fderiv]
      simp
      module
    by_contra! hall
    choose H r hH using hspan
    obtain ⟨p, q, hpq⟩ := Canon.exists_tripleProduct_pos (hA0 x (hWU hxW))
    refine hpq.ne' ?_
    rw [hH p, hH q]
    have := hall (H p) (H q)
    simp [tripleProduct, Matrix.det_fin_three] at this ⊢
    linear_combination this
  obtain ⟨C, hC, hCd⟩ := Canon.exists_link_eq_zeroSet isOpen_interior (hA.mono hWU)
    (hB'.mono hWU) horth hS (fun x hx => hx.1) (fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
    hrank
  refine ⟨K', B', C, hK', hK'U, fun x hx => ?_, hB', ?_, fun x hx hxC => hsplit x hx (hC ▸ hxC),
    fun j t => ⟨?_, hCd j t⟩⟩
  · simp [B', hχ0 x hx]
  · rw [hC]
    exact fun x hx => interior_subset (hK₀K' (interior_subset hx.1))
  · exact ((hC ▸ mem_iUnion.2 ⟨j, t, rfl⟩ : C.curve j t ∈ S)).2

end SeibergWitten.TorsionSide
