import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.SecondDerivative
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairAlexander
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairFormula
import Canon.Other.Proofs.Lemmas.Manifold.Casson.AlexanderPolynomial

/-!
# Switching a crossing in a presentation of a knot

A switch of a crossing of a component other than the knot's with itself moves the second
derivative at one of the normalised Alexander polynomial of the presented knot by the square of
the linking number of a loop at the crossing with the knot's component.

## Main results

* `Canon.IsPairPresentation.secondDerivAtOne_sub_switch`
* `Canon.IsPairPresentation.satisfiesSurgeryFormula_of_switch`
-/

noncomputable section

open Function
open scoped LaurentPolynomial

namespace Canon

open LinkDiagram (switchVisit switchVisit_involutive)

/-- An order of a module is one up to associates. -/
theorem IsGroupAlexanderPolynomial.of_associated {G : Type*} [Group G] {t : G} {p q : ℤ[T;T⁻¹]}
    (h : IsGroupAlexanderPolynomial t p) (hpq : Associated p q) :
    IsGroupAlexanderPolynomial t q := by
  have e : Ideal.span {p} = Ideal.span {q} := Ideal.span_singleton_eq_span_singleton.2 hpq
  exact ⟨e ▸ h.1, fun r hr => e ▸ h.2 r hr⟩

namespace IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ} {D : LinkDiagram}

/-- A component of a diagram without free circles passes through a crossing. -/
theorem exists_comp_eq (V : D.Visits L) (hfree : D.numFreeCircles = 0)
    {κ : D.Component ≃ Fin L.numComponents}
    (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1) (i : Fin L.numComponents) :
    ∃ v, V.comp v = i := by
  obtain ⟨v, hv⟩ : ∃ v, D.componentAt v = κ.symm i := by
    rcases κ.symm i with c | c
    · exact D.exists_componentAt_eq c
    · exact (hfree ▸ c).elim0
  exact ⟨v, by rw [show V.comp v = (V.strand v).1 from rfl, ← hκ, hv, Equiv.apply_symm_apply]⟩

/-- The normalised Alexander polynomial of a presented knot is one of the surgered group of a
diagram of the link. -/
theorem exists_isGroupAlexanderPolynomial (h : IsPairPresentation M K L k₀ f) (V : D.Visits L)
    (hfree : D.numFreeCircles = 0) {κ : D.Component ≃ Fin L.numComponents}
    (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1) {v₀ : Fin D.numCrossings × Bool}
    (hv₀ : V.comp v₀ = k₀) {fD : D.Component → ℤ} (hfD : ∀ v, fD (D.componentAt v) = f (V.comp v))
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    ∃ (x : ↥Kᶜ) (g : Fin D.numCrossings × Fin 4 → FundamentalGroup _ x),
      D.IsSurgeredGroup (D.componentAt v₀) fD g ∧
        IsGroupAlexanderPolynomial (g (v₀.1, D.outSlot v₀.1 v₀.2)) Δ := by
  obtain ⟨x, g, hG⟩ := h.exists_isSurgeredGroup V hfree hv₀ fD hfD
  refine ⟨x, g, hG, ?_⟩
  have hk : κ.symm k₀ = D.componentAt v₀ := by
    rw [Equiv.symm_apply_eq, hκ]; exact hv₀.symm
  obtain ⟨b, hb, hbK⟩ := LinkDiagram.exists_baseVisit v₀
  have hd := h.associated_det_surgeredMatrix V hfree hκ hb hΔ
  have hD : D.IsPlanar := V.isProjectionOf.isPlanar
  have hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0 := fun i j hij => by
    rw [V.doubledLinkingMatrix_eq κ hκ, mul_eq_zero]
    exact Or.inr ((dif_neg (κ.injective.ne hij)).trans (h.linking _ _ (κ.injective.ne hij)))
  have hf : ∀ v, D.componentAt v ≠ D.componentAt v₀ → IsUnit (fD (D.componentAt v)) :=
    fun v hv => (hfD v).symm ▸ h.unit _ fun e => hv (κ.injective (by
      rw [hκ, hκ]; exact e.trans hv₀.symm))
  have hu := LinkDiagram.IsSurgeredGroup.isGroupAlexanderPolynomial_det hD hlk hG hf hb
    (congrArg D.componentAt hbK)
  rw [hbK] at hu
  refine hu.of_associated ?_
  rw [hk] at hd
  have e : f ∘ κ = fD := funext fun d => by
    rcases d with d | d
    · obtain ⟨v, hv⟩ := D.exists_componentAt_eq d
      rw [← hv, Function.comp_apply, hκ, hfD]
    · exact (hfree ▸ d).elim0
  rwa [e] at hd

variable {M₂ : OrientedHomologySphere} {K₂ : Set M₂.carrier} {L₂ : Link}

/-- A switch of a crossing of another component with itself moves the second derivative at one of
the normalised Alexander polynomial by the square of the passages of its loop under the knot's
component. -/
theorem secondDerivAtOne_sub_switch (h : IsPairPresentation M K L k₀ f)
    (hn : L₂.numComponents = L.numComponents) {x : Fin D.numCrossings} (V : D.Visits L)
    (V₂ : (D.switchCrossing x).Visits L₂)
    (h₂ : IsPairPresentation M₂ K₂ L₂ (Fin.cast hn.symm k₀) (f ∘ Fin.cast hn))
    (hfree : D.numFreeCircles = 0)
    {κ : D.Component ≃ Fin L.numComponents} (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    {κ₂ : (D.switchCrossing x).Component ≃ Fin L₂.numComponents}
    (hκ₂ : ∀ v, κ₂ ((D.switchCrossing x).componentAt v) = (V₂.strand v).1)
    (hstr : ∀ y, ((V₂.strand y).1 : ℕ) = (V.strand (switchVisit x y)).1)
    (hx : (V.strand (x, false)).1 = (V.strand (x, true)).1) {v₀ : Fin D.numCrossings × Bool}
    (hv₀ : V.comp v₀ = k₀) (hxk : (V.strand (x, true)).1 ≠ k₀)
    {n : ℕ} (hloop : D.nextVisit^[n] (x, true) = (x, false))
    (hnN : n < minimalPeriod D.nextVisit (x, true)) {Δ Δ₂ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ)
    (hΔ₂ : IsNormalizedAlexanderPolynomialIn M₂.carrier K₂ Δ₂) :
    secondDerivAtOne Δ₂ - secondDerivAtOne Δ =
      -2 * D.sign x * f (V.strand (x, true)).1 *
        D.knotLevel (D.componentAt v₀) (x, true) n ^ 2 := by
  have hcast : ∀ y : Fin D.numCrossings × Bool,
      Fin.cast hn (V₂.comp (switchVisit x y)) = V.comp y := fun y =>
    Fin.ext ((hstr (switchVisit x y)).trans
      (congrArg (fun z => ((V.strand z).1 : ℕ)) (switchVisit_involutive x y)))
  have hfree₂ : (D.switchCrossing x).numFreeCircles = 0 := hfree
  obtain ⟨p, g, hG, hg⟩ := h.exists_isGroupAlexanderPolynomial V hfree hκ hv₀
    (fD := f ∘ κ) (fun v => congrArg f (hκ v)) hΔ
  obtain ⟨p₂, g₂, hG₂, hg₂⟩ := h₂.exists_isGroupAlexanderPolynomial V₂ hfree₂ hκ₂
    (v₀ := switchVisit x v₀)
    (Fin.cast_injective hn ((hcast v₀).trans (hv₀.trans (by simp))))
    (fD := f ∘ Fin.cast hn ∘ κ₂) (fun v => congrArg (f ∘ Fin.cast hn) (hκ₂ v)) hΔ₂
  have hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0 := fun i j hij => by
    rw [V.doubledLinkingMatrix_eq κ hκ, mul_eq_zero]
    exact Or.inr ((dif_neg (κ.injective.ne hij)).trans (h.linking _ _ (κ.injective.ne hij)))
  refine (LinkDiagram.secondDerivAtOne_sub_switchCrossing V.isProjectionOf.isPlanar hlk
    (fun v hv => h.unit _ fun e => hv (κ.injective (e.trans ((hκ v₀).trans hv₀).symm)))
    (κ.injective (by rw [hκ, hκ]; exact hx))
    (fun e => hxk ((hκ _).symm.trans ((congrArg κ e).trans ((hκ v₀).trans hv₀)))) hG
      (f' := f ∘ Fin.cast hn ∘ κ₂)
    (fun v => congrArg f ?_) hG₂ hg hg₂ hΔ.2.1 hΔ.2.2 hΔ₂.2.1 hΔ₂.2.2 hloop hnN).trans ?_
  · exact (congrArg (Fin.cast hn) (hκ₂ _)).trans ((hcast v).trans (hκ v).symm)
  · rw [Function.comp_apply, hκ]

/-- The surgery formula passes along a switch of a crossing of a component with itself, if the
function changes as prescribed on other components and, where the knot's is the only one, as the
second derivative. -/
theorem satisfiesSurgeryFormula_of_switch {c : OrientedHomologySphere → ℤ}
    (h : IsPairPresentation M K L k₀ f) (hn : L₂.numComponents = L.numComponents)
    {x : Fin D.numCrossings} (V : D.Visits L) (V₂ : (D.switchCrossing x).Visits L₂)
    (h₂ : IsPairPresentation M₂ K₂ L₂ (Fin.cast hn.symm k₀) (f ∘ Fin.cast hn))
    (hfree : D.numFreeCircles = 0) (hx : (V.strand (x, false)).1 = (V.strand (x, true)).1)
    (hone : (V.strand (x, false)).1 = k₀ → L.numComponents = 1)
    (hstr : ∀ y, ((V₂.strand y).1 : ℕ) = (V.strand (switchVisit x y)).1)
    (other : ∀ (N N₂ : OrientedHomologySphere) (κ : D.Component ≃ Fin L.numComponents)
      (κ₂ : (D.switchCrossing x).Component ≃ Fin L₂.numComponents)
      (v₀ : Fin D.numCrossings × Bool) (n : ℕ),
        (∀ v, κ (D.componentAt v) = (V.strand v).1) →
        (∀ v, κ₂ ((D.switchCrossing x).componentAt v) = (V₂.strand v).1) →
        V.comp v₀ = k₀ → (V.strand (x, true)).1 ≠ k₀ →
        D.nextVisit^[n] (x, true) = (x, false) → n < minimalPeriod D.nextVisit (x, true) →
        L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation →
        L₂.IsIntegralSurgery (Function.update (f ∘ Fin.cast hn) (Fin.cast hn.symm k₀) 1)
          N₂.orientation →
        c N - c M - (c N₂ - c M₂) =
          6 * D.sign x * f (V.strand (x, true)).1 *
            D.knotLevel (D.componentAt v₀) (x, true) n ^ 2)
    (self : ∀ (N N₂ : OrientedHomologySphere) (Δ Δ₂ : ℤ[T;T⁻¹]),
        L.numComponents = 1 →
        L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation →
        L₂.IsIntegralSurgery (Function.update (f ∘ Fin.cast hn) (Fin.cast hn.symm k₀) 1)
          N₂.orientation →
        IsNormalizedAlexanderPolynomialIn M.carrier K Δ →
        IsNormalizedAlexanderPolynomialIn M₂.carrier K₂ Δ₂ →
        c N - c M - (c N₂ - c M₂) = 3 * (secondDerivAtOne Δ - secondDerivAtOne Δ₂))
    (hS : SatisfiesSurgeryFormula c 6 M₂ K₂ L₂ (Fin.cast hn.symm k₀) (f ∘ Fin.cast hn)) :
    SatisfiesSurgeryFormula c 6 M K L k₀ f := by
  intro N Δ hN hΔ
  obtain ⟨N₂, -, hN₂⟩ := h₂.exists_isReciprocalSurgery 1
  simp only [Units.val_one] at hN₂
  obtain ⟨t₂, ht₂⟩ := h₂.exists_isSeifertFramedTube
  obtain ⟨Δ₂, hΔ₂⟩ := M₂.exists_isNormalizedAlexanderPolynomialIn K₂ t₂ ht₂
  have h₂S := hS N₂ Δ₂ hN₂ hΔ₂
  by_cases hk : (V.strand (x, false)).1 = k₀
  · have := self N N₂ Δ Δ₂ (hone hk) hN hN₂ hΔ hΔ₂
    linarith
  obtain ⟨κ, hκ⟩ := V.exists_componentEquiv
  obtain ⟨κ₂, hκ₂⟩ := V₂.exists_componentEquiv
  obtain ⟨v₀, hv₀⟩ := exists_comp_eq V hfree hκ k₀
  obtain ⟨m, hm⟩ := D.exists_iterate_nextVisit
    (κ.injective ((hκ _).trans (hx.symm.trans (hκ _).symm)) :
      D.componentAt (x, true) = D.componentAt (x, false))
  rw [← iterate_mod_minimalPeriod_eq] at hm
  have hnN := Nat.mod_lt m (D.minimalPeriod_nextVisit_pos (x, true))
  have hxk : (V.strand (x, true)).1 ≠ k₀ := fun e => hk (hx.trans e)
  have hc := other N N₂ κ κ₂ v₀ _ hκ hκ₂ hv₀ hxk hm hnN hN hN₂
  have hd := h.secondDerivAtOne_sub_switch hn V V₂ h₂ hfree hκ hκ₂ hstr hx hv₀ hxk hm hnN hΔ hΔ₂
  linarith

end IsPairPresentation

end Canon

end
