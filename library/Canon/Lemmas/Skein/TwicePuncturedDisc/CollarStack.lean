/-
Raising the upper part of a stack out of a shrunk copy of the thickened twice-punctured disc.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneShrink
import Canon.Lemmas.Skein.TwicePuncturedDisc.StripPush

/-!
# Raising the upper part of a stack past a pushed-in curve

Before a curve is pushed in next to a link of the thickened twice-punctured disc, the link is
moved out of its way by a shrinking `S`, which squashes the heights into `(-1 / 4, 1 / 4)`.  When
the link is a stack of `L₀` on `L`, and `L₀` lies over a region of the disc where `S` does not
move the points of the plane, one would like to take `L₀` out of the shrunk copy again and put
it above everything.  This file proves that this does not change the class in the skein module,
provided that there is a collar `c`, a self-map of the thickened disc that keeps the heights and
fixes the points over the region, whose image the pushed-in curve does not meet over any point:
the part `L₀` is raised along `c` and never leaves its image.

## Main results

* `Skein.TwicePuncturedDisc.mk_stack_eq_of_collar`: the union of the shrunk stack of `L₀` on
  `L` with a set `B`, and the stack of `L₀` on the union of the shrunk copy of `L` with `B`,
  have the same class.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A link over a region fixed by a collar passes what the collar misses.**  Let `S` be a
self-map of the thickened twice-punctured disc that changes the heights by `heightSquash (1, ·)`,
and let `c` be a smooth, injective, orientation-preserving self-map that keeps the heights and
never takes a point over the point of the disc under a point of the set `B`.  Let `L₀` be a
framed link such that, over the points of the disc under `L₀`, the map `c` is the identity and
`S` keeps the point of the disc.  If `K₁` is the union of the image by `S` of the stack of `L₀`
on `L` with `B`, and `K₂` the union of the image of the stack of the empty link on `L` with `B`,
then the stack of the empty link on `K₁` and the stack of `L₀` on `K₂` have the same class. -/
theorem mk_stack_eq_of_collar
    {c S : Opens.interior twicePuncturedDisc × ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c) (hci : Injective c)
    (hcp : (thickenedOrientation orientation).Preserves (thickenedOrientation orientation) c)
    (hcs : ∀ q, (c q).2 = q.2) (hSs : ∀ q, (S q).2 = heightSquash (1, q.2))
    {B : Set (Opens.interior twicePuncturedDisc × ℝ)} (hB : ∀ p, ∀ b ∈ B, (c p).1 ≠ b.1)
    {L₀ L K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ)}
    (hfix : ∀ q ∈ (L₀ : Set (Opens.interior twicePuncturedDisc × ℝ)), ∀ z : ℝ,
      c (q.1, z) = (q.1, z) ∧ (S (q.1, z)).1 = q.1)
    (hK₁ : (K₁ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      S '' (L₀.stack L : Set (Opens.interior twicePuncturedDisc × ℝ)) ∪ B)
    (hK₂ : (K₂ : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      S '' ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack L :
            Set (Opens.interior twicePuncturedDisc × ℝ)) ∪ B) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (Opens.interior twicePuncturedDisc × ℝ)).stack K₁) =
      SkeinModule.mk (thickenedOrientation orientation) R A (L₀.stack K₂) := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs0 : heightSquash (1, 0) = 0 := by rw [heightSquash_one, arctan_zero, zero_div]
  have hsm := strictMono_heightSquash hone
  -- the heights of the part that is raised: first inside the shrunk stack, at the end on top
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
        Height.differentiable_up (deriv_heightSquash_pos hone) Height.deriv_up_pos)
  have hS : ∀ u t, Height.mix h₀ Height.up u t ∈ Ioi (Height.down 0) := fun u t => by
    have l := Height.lt_mix (h₀ := h₀) (h₁ := Height.up) (a := Height.down 0)
      (b := Height.down 0) (t := t)
      (Height.strictMono_down (by rw [← hs0]; exact hsm (Height.up_pos t)))
      ((Height.down_neg 0).trans (Height.up_pos t)) u
    have e : (1 - Real.smoothTransition u) * Height.down 0 +
        Real.smoothTransition u * Height.down 0 = Height.down 0 := by ring
    rw [mem_Ioi]
    linarith
  -- the part that is not moved
  have eC : ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).stack K₂ :
        Set (Opens.interior twicePuncturedDisc × ℝ)) =
      Prod.map id Height.down '' (S '' (Prod.map id Height.down ''
        (L : Set (Opens.interior twicePuncturedDisc × ℝ)))) ∪
      Prod.map id Height.down '' B := by
    rw [FramedLink.coe_stack, FramedLink.coe_empty, image_empty, empty_union, hK₂,
      FramedLink.coe_stack, FramedLink.coe_empty, image_empty, empty_union, image_union]
  have e1 : ((∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).stack K₁ :
        Set (Opens.interior twicePuncturedDisc × ℝ)) =
      Prod.map id Height.down '' (S '' (Prod.map id Height.up ''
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
  refine Collar.mk_eq_of_level_family R A hc hci hcp c0 Height.contDiff_up d0
    Height.deriv_up_pos hS
    (C := (∅ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Opens.interior twicePuncturedDisc × ℝ)).stack K₂) ?_ L₀ ?_ ?_
  · -- the part that is not moved stays off the collar above the height `down 0`
    rw [eC, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ (⟨_, ⟨_, ⟨q, -, rfl⟩, rfl⟩, heq⟩ | ⟨b, hb, heq⟩)
    · have h2 : Height.down (heightSquash (1, Height.down q.2)) = p.2 := by
        rw [← hcs p, ← heq]
        exact congrArg Height.down (hSs (Prod.map id Height.down q)).symm
      have h3 : heightSquash (1, Height.down q.2) < 0 := by
        rw [← hs0]
        exact hsm (Height.down_neg _)
      have h4 := Height.strictMono_down h3
      have hp' : Height.down 0 < p.2 := hp
      linarith
    · exact hB p b hb (congrArg Prod.fst heq).symm
  · rw [e1]
    congr 1
    rw [image_image, image_image]
    refine image_congr fun q hq => ?_
    change Prod.map id Height.down (S (q.1, Height.up q.2)) = c (q.1, h₀ q.2)
    rw [(hfix q hq _).1]
    exact Prod.ext (hfix q hq _).2 (congrArg Height.down (hSs _))
  · rw [e2]
    congr 1
    exact image_congr fun q hq => ((hfix q hq _).1).symm

end Skein.TwicePuncturedDisc
