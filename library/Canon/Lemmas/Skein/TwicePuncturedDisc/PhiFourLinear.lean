/-
Links over the box about the left hole pass through the shrinking for the curve `Φ₄`.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.BoxSqueeze
import Canon.Skein.TwicePuncturedDisc.PhiFour

/-!
# Links next to the left hole and the curve `Φ₄`

The pushed-in curve `Φ₄` runs over the circle of radius `39 / 16` about `(-3 / 2, 0)`, and the
shrinking that makes room for it only changes the heights of the points over the box
`[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]` about the left hole, which lies inside that circle.  So a
framed link `L₀` over the box that is stacked above a framed link `L` can be lifted out of the
shrunk copy of the stack, past the pushed-in curve, and put above everything: the union of the
shrunk stack of `L₀` on `L` with the curve is isotopic to the stack of `L₀` on the union of the
shrunk copy of `L` with the curve.

## Main results

* `Skein.TwicePuncturedDisc.mk_stack_phiFour_eq`: the two framed links have the same class in
  the skein module.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A link over the box about the left hole passes the curve `Φ₄`.**  Let `L₀` be a framed link
over the box `[-13 / 4, -3 / 4] × [-5 / 4, 5 / 4]`, let `K₁` be the union of the shrunk copy of
the stack of `L₀` on `L` with the pushed-in curve `Φ₄`, and let `K₂` be the union of the shrunk
copy of the stack of the empty link on `L` with the curve.  Then the stack of the empty link on
`K₁` and the stack of `L₀` on `K₂` have the same class: the part of the former that comes from
`L₀` is lifted along the collar `boxCollar`, whose image the curve does not meet, and stays
above the shrunk copy of `L`. -/
theorem mk_stack_phiFour_eq
    {L₀ L K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hL₀ : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)),
      (q.1 : EuclideanSpace ℝ (Fin 2)) 0 ∈ Icc (-13 / 4 : ℝ) (-3 / 4) ∧
        (q.1 : EuclideanSpace ℝ (Fin 2)) 1 ∈ Icc (-5 / 4 : ℝ) (5 / 4))
    (hK₁ : (K₁ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiFourShrink '' (L₀.stack L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiFourBand)
    (hK₂ : (K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      phiFourShrink '' ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack L :
            Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
        bandSet fun _ : Fin 1 => phiFourBand) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack K₁) =
      SkeinModule.mk (thickenedOrientation orientation) R A (L₀.stack K₂) := by
  have hs0 : heightSquash (1, 0) = 0 := by rw [heightSquash_one, arctan_zero, zero_div]
  have hsm := strictMono_heightSquash one_mem_Icc
  -- the heights of the part that moves: from inside the shrunk stack to the top
  let h₀ : ℝ → ℝ := fun z => Height.down (heightSquash (1, Height.up z))
  have hmid : ContDiff ℝ ∞ fun z : ℝ => heightSquash (1, Height.up z) :=
    contDiff_heightSquash.comp (contDiff_const.prodMk Height.contDiff_up)
  have c0 : ContDiff ℝ ∞ h₀ := Height.contDiff_down.comp hmid
  have d0 : ∀ t, 0 < deriv h₀ t :=
    Collar.deriv_comp_pos Height.differentiable_down (hmid.differentiable (by simp))
      Height.deriv_down_pos
      (Collar.deriv_comp_pos (f := fun z : ℝ => heightSquash (1, z))
        ((contDiff_heightSquash.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp))
        Height.differentiable_up (deriv_heightSquash_pos one_mem_Icc) Height.deriv_up_pos)
  have hS : ∀ u t, Height.mix h₀ Height.up u t ∈ Ioi (Height.down 0) := fun u t => by
    have l := Height.lt_mix (h₀ := h₀) (h₁ := Height.up) (a := Height.down 0)
      (b := Height.down 0) (t := t)
      (Height.strictMono_down (by rw [← hs0]; exact hsm (Height.up_pos t)))
      ((Height.down_neg 0).trans (Height.up_pos t)) u
    have e : (1 - Real.smoothTransition u) * Height.down 0 +
        Real.smoothTransition u * Height.down 0 = Height.down 0 := by ring
    rw [mem_Ioi]
    linarith
  -- over the box, the collar is the identity and the shrinking only changes the heights
  have hfix : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)), ∀ z : ℝ,
      boxCollar (q.1, z) = (q.1, z) ∧ phiFourShrink (q.1, z) = (q.1, heightSquash (1, z)) :=
    fun q hq z => by
      obtain ⟨h0, h1⟩ := hL₀ q hq
      refine ⟨boxCollar_of_mem h0 h1, Prod.ext (Subtype.ext ?_) rfl⟩
      rw [coe_phiFourShrink_fst]
      exact stripPush_phiFourProfile_of_mem 1 ⟨by linarith [h0.1], by linarith [h0.2]⟩
  -- the part that stays
  have eC : ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).stack K₂ :
        Set (Opens.interior twicePuncturedDisc × ℝ)) =
      Prod.map id Height.down '' (phiFourShrink '' (Prod.map id Height.down ''
        (L : Set (Opens.interior twicePuncturedDisc × ℝ)))) ∪
      Prod.map id Height.down '' bandSet fun _ : Fin 1 => phiFourBand := by
    rw [FramedLink.coe_stack, FramedLink.coe_empty, image_empty, empty_union, hK₂,
      FramedLink.coe_stack, FramedLink.coe_empty, image_empty, empty_union, image_union]
  have e1 : ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).stack K₁ :
        Set (Opens.interior twicePuncturedDisc × ℝ)) =
      Prod.map id Height.down '' (phiFourShrink '' (Prod.map id Height.up ''
        (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)))) ∪
      ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Opens.interior twicePuncturedDisc × ℝ)).stack K₂ :
          Set (Opens.interior twicePuncturedDisc × ℝ)) := by
    rw [eC, FramedLink.coe_stack, FramedLink.coe_empty, image_empty, empty_union, hK₁,
      FramedLink.coe_stack, image_union, image_union, image_union, union_assoc]
  have e2 : (L₀.stack K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      Prod.map id Height.up '' (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪
      ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (Opens.interior twicePuncturedDisc × ℝ)).stack K₂ :
          Set (Opens.interior twicePuncturedDisc × ℝ)) := by
    rw [FramedLink.coe_stack L₀ K₂, FramedLink.coe_stack ∅ K₂, FramedLink.coe_empty, image_empty,
      empty_union]
  refine Collar.mk_eq_of_level_family R A contMDiff_boxCollar injective_boxCollar
    preserves_boxCollar c0 Height.contDiff_up d0 Height.deriv_up_pos hS
    (C := (∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).stack K₂) ?_ L₀ ?_ ?_
  · -- the part that stays does not meet the collar above the height `down 0`
    rw [eC, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ (⟨_, ⟨_, ⟨q, -, rfl⟩, rfl⟩, heq⟩ | ⟨_, ⟨_, t, s, -, rfl⟩, heq⟩)
    · have h2 : Height.down (heightSquash (1, Height.down q.2)) = p.2 := congrArg Prod.snd heq
      have h3 : heightSquash (1, Height.down q.2) < 0 := by
        rw [← hs0]
        exact hsm (Height.down_neg _)
      have h4 := Height.strictMono_down h3
      have hp' : Height.down 0 < p.2 := hp
      linarith
    · have h2 : ((phiFourBand (t, s)).1 : EuclideanSpace ℝ (Fin 2)) = boxSqueeze p.1 := by
        rw [← coe_boxCollar_fst]
        have h := congrArg
          (fun x : Opens.interior twicePuncturedDisc × ℝ => (x.1 : EuclideanSpace ℝ (Fin 2))) heq
        exact h
      rw [coe_phiFourBand_fst] at h2
      have h3 := boxSqueeze_sq_lt p.1
      rw [← h2] at h3
      have e0 : (!₂[-3 / 2 + 39 / 16 * cos (2 * π * t), 39 / 16 * sin (2 * π * t)] :
          EuclideanSpace ℝ (Fin 2)) 0 = -3 / 2 + 39 / 16 * cos (2 * π * t) := rfl
      have e1' : (!₂[-3 / 2 + 39 / 16 * cos (2 * π * t), 39 / 16 * sin (2 * π * t)] :
          EuclideanSpace ℝ (Fin 2)) 1 = 39 / 16 * sin (2 * π * t) := rfl
      rw [e0, e1'] at h3
      have hcs := sin_sq_add_cos_sq (2 * π * t)
      nlinarith
  · rw [e1]
    congr 1
    rw [image_image, image_image]
    refine image_congr fun q hq => ?_
    change Prod.map id Height.down (phiFourShrink (q.1, Height.up q.2)) =
      boxCollar (q.1, h₀ q.2)
    rw [(hfix q hq _).1, (hfix q hq _).2]
    rfl
  · rw [e2]
    congr 1
    exact image_congr fun q hq => ((hfix q hq _).1).symm

end Skein.TwicePuncturedDisc
