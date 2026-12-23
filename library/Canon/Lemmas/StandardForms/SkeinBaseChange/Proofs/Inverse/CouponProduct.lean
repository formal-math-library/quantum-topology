/-
Products over the coupons of drawn data are intrinsic to the figure in the manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Skein.Module.RibbonCoefficients

/-!
# Products over coupons

Data drawn in a manifold with disjoint squares have one coupon for each coupon of their image, so
a product over the coupons of a weight of the colour depends on the image only. In a set it
depends only on the part of the image there, and when no coupon crosses the boundary of the set
the whole product is the product inside times the product outside.

## Main results

* `StandardForms.SkeinBaseChange.prod_coupons_eq_of_part_eq`: equal parts, equal products.
* `StandardForms.SkeinBaseChange.prod_coupons_eq_of_image_eq`: equal figures, equal products.
* `StandardForms.SkeinBaseChange.prod_coupons_mul_compl`: the product inside and outside.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ψ ψ' : ℝ × ℝ × ℝ → M} {S S' : Shape C} {K : Set M}

/-- A coupon of one drawing that meets a set is, with its colour and its points, a coupon of
every drawing with the same squares there. -/
theorem exists_coupon_of_part_eq
    (h : (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K).2 =
      (ManifoldFigure.part (Figure.image I ψ' (shapeFigure S')) K).2)
    {c : Fin S.graph.coupons} (hc : ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K) :
    ∃ c', (∃ q ∈ unitSquare, ψ' (S'.plaque c' q) ∈ K) ∧
      Arrow.mk (S.colouring.coupon c) = Arrow.mk (S'.colouring.coupon c') ∧
      (fun q => ψ' (S'.plaque c' q)) '' unitSquare =
        (fun q => ψ (S.plaque c q)) '' unitSquare := by
  obtain ⟨q, hq, hqK⟩ := hc
  have hmem : (ψ ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) ∈
      (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K).2 :=
    ⟨⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, ψ (S.plaque c q), ⟨⟨q, hq⟩, rfl⟩, hqK⟩
  rw [h] at hmem
  obtain ⟨⟨_, ⟨c', rfl⟩, hcol, hsame⟩, -⟩ := hmem
  have hrange : (fun q => ψ' (S'.plaque c' q)) '' unitSquare =
      (fun q => ψ (S.plaque c q)) '' unitSquare := by
    have h := hsame.range_eq
    simp only [range_comp, range_domRestrict, ← image_comp] at h
    exact h.symm
  obtain ⟨q', hq', he⟩ := hrange.ge ⟨q, hq, rfl⟩
  refine ⟨c', ⟨q', hq', ?_⟩, hcol, hrange⟩
  rw [show ψ' (S'.plaque c' q') = ψ (S.plaque c q) from he]
  exact hqK

omit [TopologicalSpace M] in
/-- Two coupons of data with disjoint squares in a chart which have the same image are equal. -/
theorem coupon_eq_of_image_eq (hψ : InjOn ψ (shapePoints S))
    (hS : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S.plaque c q = S.plaque c' q' → c = c' ∧ q = q') {c c' : Fin S.graph.coupons}
    (h : (fun q => ψ (S.plaque c q)) '' unitSquare =
      (fun q => ψ (S.plaque c' q)) '' unitSquare) : c = c' := by
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨q, hq, he⟩ := h.le ⟨0, h0, rfl⟩
  exact ((hS c' c q hq 0 h0 (hψ (plaque_mem_shapePoints c' hq)
    (plaque_mem_shapePoints c h0) he)).1).symm

/-- **Products over the coupons in a set are intrinsic.** Two drawings whose images have the same
squares in a set have the same product there of every weight of the colours. -/
theorem prod_coupons_eq_of_part_eq {A : Type*} [CommMonoid A] (wt : Arrow C → A)
    (hψ : InjOn ψ (shapePoints S)) (hψ' : InjOn ψ' (shapePoints S'))
    (hS : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S.plaque c q = S.plaque c' q' → c = c' ∧ q = q')
    (hS' : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S'.plaque c q = S'.plaque c' q' → c = c' ∧ q = q')
    (h : (ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) K).2 =
      (ManifoldFigure.part (Figure.image I ψ' (shapeFigure S')) K).2) :
    open Classical in
    (∏ c with ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K, wt (Arrow.mk (S.colouring.coupon c))) =
      ∏ c with ∃ q ∈ unitSquare, ψ' (S'.plaque c q) ∈ K,
        wt (Arrow.mk (S'.colouring.coupon c)) := by
  classical
  choose g hgK hgc hgr using fun c hc => exists_coupon_of_part_eq h (c := c) hc
  refine Finset.prod_bij (fun c hc => g c (Finset.mem_filter.1 hc).2) (fun c hc => ?_)
    (fun c₁ hc₁ c₂ hc₂ he => ?_) (fun c' hc' => ?_) (fun c hc => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgK _ _⟩
  · refine coupon_eq_of_image_eq hψ hS ?_
    rw [← hgr c₁ (Finset.mem_filter.1 hc₁).2, ← hgr c₂ (Finset.mem_filter.1 hc₂).2, he]
  · obtain ⟨c, hcK, -, hr⟩ := exists_coupon_of_part_eq h.symm (Finset.mem_filter.1 hc').2
    refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcK⟩, coupon_eq_of_image_eq hψ' hS' ?_⟩
    exact (hgr c hcK).trans hr
  · rw [hgc c (Finset.mem_filter.1 hc).2]

/-- **Products over all coupons are intrinsic.** Two drawings with the same coupons in the
manifold have the same product of every weight of the colours. -/
theorem prod_coupons_eq_of_image_eq {A : Type*} [CommMonoid A] (wt : Arrow C → A)
    (hψ : InjOn ψ (shapePoints S)) (hψ' : InjOn ψ' (shapePoints S'))
    (hS : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S.plaque c q = S.plaque c' q' → c = c' ∧ q = q')
    (hS' : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      S'.plaque c q = S'.plaque c' q' → c = c' ∧ q = q')
    (h : (Figure.image I ψ (shapeFigure S)).2 = (Figure.image I ψ' (shapeFigure S')).2) :
    ∏ c, wt (Arrow.mk (S.colouring.coupon c)) = ∏ c, wt (Arrow.mk (S'.colouring.coupon c)) := by
  classical
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have key := prod_coupons_eq_of_part_eq (I := I) (K := univ) wt hψ hψ' hS hS'
    (by simp only [ManifoldFigure.part, h])
  rwa [Finset.filter_true_of_mem fun c _ => ⟨0, h0, mem_univ _⟩,
    Finset.filter_true_of_mem fun c _ => ⟨0, h0, mem_univ _⟩] at key

omit [TopologicalSpace M] in
/-- **The product inside and outside.** If no coupon meets both a set and its complement, the
product over all coupons is the product over those meeting the set times that over the others,
which are those meeting the complement. -/
theorem prod_coupons_mul_compl {A : Type*} [CommMonoid A] (wt : Arrow C → A) (ψ : ℝ × ℝ × ℝ → M)
    (S : Shape C) (h : ∀ c, ∀ q ∈ unitSquare, ψ (S.plaque c q) ∈ K →
      ∀ q' ∈ unitSquare, ψ (S.plaque c q') ∈ K) :
    open Classical in
    (∏ c with ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K, wt (Arrow.mk (S.colouring.coupon c))) *
        (∏ c with ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ Kᶜ, wt (Arrow.mk (S.colouring.coupon c))) =
      ∏ c, wt (Arrow.mk (S.colouring.coupon c)) := by
  classical
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  rw [Finset.filter_congr fun c _ => show (∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ Kᶜ) ↔
      ¬∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ K from
    ⟨fun ⟨q', hq', hK'⟩ ⟨q, hq, hK⟩ => hK' (h c q hq hK q' hq'),
      fun hn => ⟨0, h0, fun hK => hn ⟨0, h0, hK⟩⟩⟩]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

end StandardForms.SkeinBaseChange
