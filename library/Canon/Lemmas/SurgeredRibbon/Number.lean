/-
The number of the surgery ribbons of an extended surgered ribbon graph.
-/
import Canon.Lemmas.SurgeredRibbon.Directions
import Canon.Lemmas.SurgeredRibbon.Round

/-!
# The number of surgery ribbons

Isotopic ribbon diagrams with surgery ribbons have equally many surgery ribbons, because these are
the components of the set of their points.

## Main results

* `RibbonGraphB.ESRG.Rep.Isotopic.ribbons_link_eq`
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

namespace Diagram

variable {W X : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The points of a diagram without coupons are those of its ribbons. -/
theorem mem_support_iff_of_coupons_eq_zero {D : Diagram A B} (hD : D.graph.coupons = 0)
    {p : ℝ × ℝ × ℝ} : p ∈ D.support ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = p := by
  have : IsEmpty (Fin D.graph.coupons) := by rw [hD]; infer_instance
  simp [support]

/-- A continuous map of the points of closed ribbons onto those of others: there are not more of
the latter. -/
theorem ribbons_le_of_image_eq (hW : W.graph.coupons = 0) (hX : X.graph.coupons = 0)
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hc : ContinuousOn h W.support)
    (hs : h '' W.support = X.support) : X.graph.ribbons ≤ W.graph.ribbons := by
  have key : ∀ r : Fin W.graph.ribbons, ∃ r' : Fin X.graph.ribbons, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ s' ∈ Icc (0 : ℝ) 1, X.strand r' s' = h (W.strand r s) := fun r => by
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, W.strand r s ∈ W.support := fun s hs' =>
      (mem_support_iff_of_coupons_eq_zero hW).2 ⟨r, s, hs', rfl⟩
    refine exists_forall_mem_of_closed_cover
      (S := fun r' => {s | ∃ s' ∈ Icc (0 : ℝ) 1, X.strand r' s' = h (W.strand r s)})
      (fun r' => ?_) (fun s hs' => ?_) fun s hs' i j ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
        (X.strand_injective i j a b ha hb (e.trans e'.symm)).1
    · have h1 : ContinuousOn (fun s => h (W.strand r s)) (Icc (0 : ℝ) 1) :=
        hc.comp (W.strand_contDiff r).continuous.continuousOn hm
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (X.strand_contDiff r').continuous).isClosed
      rw [inter_comm]
      exact h2
    · obtain ⟨r', s', hs'', e⟩ := (mem_support_iff_of_coupons_eq_zero hX).1
        (hs ▸ mem_image_of_mem h (hm s hs'))
      exact ⟨r', s', hs'', e⟩
  choose p hp using key
  have hsurj : Function.Surjective p := fun r' => by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hx : X.strand r' 0 ∈ h '' W.support :=
      hs ▸ (mem_support_iff_of_coupons_eq_zero hX).2 ⟨r', 0, h0, rfl⟩
    obtain ⟨_, hq, e⟩ := hx
    obtain ⟨r, s, hs', rfl⟩ := (mem_support_iff_of_coupons_eq_zero hW).1 hq
    obtain ⟨s', hs'', e'⟩ := hp r s hs'
    exact ⟨r, (X.strand_injective _ _ _ _ hs'' h0 (e'.trans e)).1⟩
  simpa using Fintype.card_le_of_surjective p hsurj

/-- A continuous map that is injective on the points of closed ribbons and carries them onto those
of others: there are equally many. -/
theorem ribbons_eq_of_image_eq (hW : W.graph.coupons = 0) (hX : X.graph.coupons = 0)
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hc : ContinuousOn h W.support) (hi : InjOn h W.support)
    (hs : h '' W.support = X.support) : W.graph.ribbons = X.graph.ribbons := by
  refine le_antisymm ?_ (ribbons_le_of_image_eq hW hX hc hs)
  have hg : LeftInvOn (Function.invFunOn h W.support) h W.support := hi.leftInvOn_invFunOn
  refine ribbons_le_of_image_eq hX hW (h := Function.invFunOn h W.support) ?_ ?_
  · refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨h '' (W.support ∩ t), ((W.isCompact_support.inter_right ht).image_of_continuousOn
        (hc.mono inter_subset_left)).isClosed, ?_⟩
    rw [← hs]
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      rw [mem_preimage, hg hx] at hy
      exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hg hx]; exact hxt, x, hx, rfl⟩
  · rw [← hs, hg.image_image]

end Diagram

namespace ESRG.Rep

variable {P : Set C}

/-- The families of closed ribbons that put directions and colours on given surgery ribbons have
equally many ribbons. -/
theorem ribbons_eq_of_isSurgeryLink {Γ Γ' : Diagram A B}
    {S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty} (h : Γ.IsSurgeryLink S Λ)
    (h' : Γ'.IsSurgeryLink S Λ') : Λ.graph.ribbons = Λ'.graph.ribbons :=
  Diagram.ribbons_eq_of_image_eq h.1 h'.1 continuousOn_id (injOn_id _)
    (by rw [image_id, h.support_eq, h'.support_eq])

/-- **Isotopic ribbon diagrams with surgery ribbons have equally many surgery ribbons.** -/
theorem Isotopic.ribbons_link_eq {R R' : ESRG.Rep P A B} (hR : R.Isotopic R')
    {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : R.graph.IsSurgeryLink R.ribbons Λ) (h' : R'.graph.IsSurgeryLink R'.ribbons Λ') :
    Λ.graph.ribbons = Λ'.graph.ribbons := by
  induction hR generalizing Λ Λ' with
  | rel R R' hH =>
    obtain ⟨H, hH⟩ | ⟨hr, -⟩ := hH
    swap
    · exact ribbons_eq_of_isSurgeryLink h (hr ▸ h')
    have hr := hH.ribbons_eq
    obtain ⟨Λ₁, _, E, _, hΛ₁, -, hE, -, hH, -⟩ := hH
    have hsub : Λ.support ⊆ E.support := by
      rw [h.support_eq, ← hΛ₁.support_eq, Diagram.support_eq_union_of_figure_eq_sup E R.graph Λ₁ hE]
      exact subset_union_right
    refine Diagram.ribbons_eq_of_image_eq h.1 h'.1 (h := H 1)
      (contDiff_slice hH.1 1).continuous.continuousOn
      ((hH.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩).1.mono hsub) ?_
    rw [h.support_eq, h'.support_eq, hr, image_image, image_image]
  | refl R => exact ribbons_eq_of_isSurgeryLink h h'
  | symm R R' _ ih => exact (ih h' h).symm
  | trans R R' R'' _ _ ih ih' =>
    obtain ⟨Λ₁, h₁⟩ := R'.exists_link
    exact (ih h h₁).trans (ih' h₁ h')

end ESRG.Rep

end RibbonGraphB
