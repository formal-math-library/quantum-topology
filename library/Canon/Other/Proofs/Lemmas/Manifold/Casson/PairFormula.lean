import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SelfSwitch
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Manifold.Casson.AlexanderPolynomial
import Canon.Other.Proofs.Manifold.Casson.SecondDerivative

/-!
# The surgery formula for presented knots

Self-crossing switches of a component of a presented knot lead to a presentation in which that
component is an unknot on its own. If it is another component than the knot's, it may be blown
down; if the knot's is the only one, the knot is an unknot in the sphere. So a formula for the
change under surgery with coefficient `1` holds for every presented knot as soon as it is kept by
these steps and holds for the unknot.

## Main results

* `Canon.IsPairPresentation.satisfiesSurgeryFormula`
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- The function `c` changes by `a / 2` times the second derivative of a normalised Alexander
polynomial of the knot under the surgery with coefficient `1` presented by the link. -/
def SatisfiesSurgeryFormula (c : OrientedHomologySphere → ℤ) (a : ℤ) (M : OrientedHomologySphere)
    (K : Set M.carrier) (L : Link) (k₀ : Fin L.numComponents) (f : Fin L.numComponents → ℤ) :
    Prop :=
  ∀ (N : OrientedHomologySphere) (Δ : ℤ[T;T⁻¹]),
    L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation →
      IsNormalizedAlexanderPolynomialIn M.carrier K Δ →
        2 * (c N - c M) = a * secondDerivAtOne Δ

/-- The presentation on `L'` presents every coefficient-one surgery that the one on `L` does. -/
def PresentsUnitSurgeries (L : Link) (k₀ : Fin L.numComponents) (f : Fin L.numComponents → ℤ)
    (L' : Link) (k₀' : Fin L'.numComponents) (f' : Fin L'.numComponents → ℤ) : Prop :=
  ∀ N : OrientedHomologySphere, L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation →
    L'.IsIntegralSurgery (Function.update f' k₀' 1) N.orientation

variable {c : OrientedHomologySphere → ℤ} {a : ℤ}

/-- The formula passes to a presentation of the same knot from one that presents its surgeries. -/
theorem SatisfiesSurgeryFormula.of_presentsUnitSurgeries {M : OrientedHomologySphere}
    {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents} {f : Fin L.numComponents → ℤ}
    {L' : Link} {k₀' : Fin L'.numComponents} {f' : Fin L'.numComponents → ℤ}
    (h : SatisfiesSurgeryFormula c a M K L' k₀' f')
    (hp : PresentsUnitSurgeries L k₀ f L' k₀' f') : SatisfiesSurgeryFormula c a M K L k₀ f :=
  fun N Δ hN hΔ => h N Δ (hp N hN) hΔ

/-- A surgery formula holds for all presented knots, once every presentation has a generic copy
with a double point on every component,
unknotted components other than the knot's can be blown down, it holds for the unknot and it
passes along self-crossing switches. -/
theorem IsPairPresentation.satisfiesSurgeryFormula
    (generic : ∀ (M : OrientedHomologySphere) (K : Set M.carrier) (L : Link)
      (k₀ : Fin L.numComponents) (f : Fin L.numComponents → ℤ), IsPairPresentation M K L k₀ f →
        ∃ (L' : Link) (k₀' : Fin L'.numComponents) (f' : Fin L'.numComponents → ℤ),
          L'.IsGeneric ∧ (∀ i, ∃ t ∈ Set.Ico (0 : ℝ) 1, L'.IsDoublePoint (i, t)) ∧
            L'.numComponents = L.numComponents ∧
            IsPairPresentation M K L' k₀' f' ∧ PresentsUnitSurgeries L k₀ f L' k₀' f')
    (blowDown : ∀ (M : OrientedHomologySphere) (K : Set M.carrier) (L : Link)
      (k₀ i : Fin L.numComponents) (f : Fin L.numComponents → ℤ), IsPairPresentation M K L k₀ f →
        i ≠ k₀ → (L.sublink {i}).IsUnknot →
        ∃ (L' : Link) (k₀' : Fin L'.numComponents) (f' : Fin L'.numComponents → ℤ),
          L'.numComponents + 1 = L.numComponents ∧
            IsPairPresentation M K L' k₀' f' ∧ PresentsUnitSurgeries L k₀ f L' k₀' f')
    (unknot : ∀ (M : OrientedHomologySphere) (K : Set M.carrier) (L : Link)
      (k₀ : Fin L.numComponents) (f : Fin L.numComponents → ℤ), IsPairPresentation M K L k₀ f →
        L.numComponents = 1 → (L.sublink {k₀}).IsUnknot →
        SatisfiesSurgeryFormula c a M K L k₀ f)
    (switch : ∀ (M₁ M₂ : OrientedHomologySphere) (K₁ : Set M₁.carrier) (K₂ : Set M₂.carrier)
      (L₁ L₂ : Link) (h : L₂.numComponents = L₁.numComponents) (D : LinkDiagram)
      (x : Fin D.numCrossings) (V₁ : D.Visits L₁) (V₂ : (D.switchCrossing x).Visits L₂)
      (k₀ : Fin L₁.numComponents) (f : Fin L₁.numComponents → ℤ),
        (V₁.strand (x, false)).1 = (V₁.strand (x, true)).1 →
        ((V₁.strand (x, false)).1 = k₀ → L₁.numComponents = 1) →
        D.numFreeCircles = 0 →
        (∀ y, ((V₂.strand y).1 : ℕ) = (V₁.strand (LinkDiagram.switchVisit x y)).1) →
        IsPairPresentation M₁ K₁ L₁ k₀ f →
        IsPairPresentation M₂ K₂ L₂ (Fin.cast h.symm k₀) (f ∘ Fin.cast h) →
        SatisfiesSurgeryFormula c a M₂ K₂ L₂ (Fin.cast h.symm k₀) (f ∘ Fin.cast h) →
          SatisfiesSurgeryFormula c a M₁ K₁ L₁ k₀ f)
    {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
    {f : Fin L.numComponents → ℤ} (h : IsPairPresentation M K L k₀ f) :
    SatisfiesSurgeryFormula c a M K L k₀ f := by
  induction hn : L.numComponents using Nat.strong_induction_on generalizing M K L with
  | _ n ih =>
    obtain ⟨L', k, g, hgen, hdbl, hnum, hL', hN⟩ := generic M K L k₀ f h
    refine SatisfiesSurgeryFormula.of_presentsUnitSurgeries ?_ hN
    clear hN h
    -- the component to be unknotted: not the knot's, if there is one
    obtain ⟨i, hi⟩ : ∃ i : Fin L'.numComponents, i = k → L'.numComponents = 1 := by
      by_cases hex : ∃ i, i ≠ k
      · obtain ⟨i, hik⟩ := hex
        exact ⟨i, fun e => absurd e hik⟩
      · refine ⟨k, fun _ => ?_⟩
        push Not at hex
        exact le_antisymm (by
          simpa using Finset.card_le_one.2
            fun a (_ : a ∈ (Finset.univ : Finset (Fin L'.numComponents))) b _ =>
              (hex a).trans (hex b).symm) k.pos
    let P : ∀ L₁ : Link, L₁.numComponents = L'.numComponents → Prop := fun L₁ e =>
      ∀ (M₁ : OrientedHomologySphere) (K₁ : Set M₁.carrier),
        IsPairPresentation M₁ K₁ L₁ (Fin.cast e.symm k) (g ∘ Fin.cast e) →
          SatisfiesSurgeryFormula c a M₁ K₁ L₁ (Fin.cast e.symm k) (g ∘ Fin.cast e)
    refine (show P L' rfl from L'.induction_selfSwitch hgen i ?_ ?_) M K hL'
    · intro L₁ e _ _ hu M₁ K₁ h₁
      by_cases hik : i = k
      · subst hik
        exact unknot M₁ K₁ L₁ _ _ h₁ (e.trans (hi rfl)) hu
      · obtain ⟨L₂, k₂, f₂, hnum₂, h₂, hN₂⟩ :=
          blowDown M₁ K₁ L₁ _ _ _ h₁ ((Fin.cast_injective e.symm).ne hik) hu
        exact SatisfiesSurgeryFormula.of_presentsUnitSurgeries
          (ih L₂.numComponents (by omega) h₂ rfl) hN₂
    · intro L₁ e₁ L₂ e₂ D x V₁ V₂ hx hstr _ _ hsh _ _ hP M₁ K₁ h₁
      have h₂₁ : L₂.numComponents = L₁.numComponents := e₂.trans e₁.symm
      have hxx : (V₁.strand (x, false)).1 = (V₁.strand (x, true)).1 :=
        Fin.cast_injective e₁ ((hx false).trans (hx true).symm)
      obtain ⟨M₂, K₂, h₂⟩ := L₂.exists_isPairPresentation (Fin.cast e₂.symm k)
        (g ∘ Fin.cast e₂) (by simpa using hL'.knot)
        (fun j hj => hL'.unit _ fun e => hj (Fin.ext (by simp [← e])))
        fun j l hjl => by
          refine Eq.trans ?_ (h₁.linking (Fin.cast h₂₁ j) (Fin.cast h₂₁ l)
            ((Fin.cast_injective h₂₁).ne hjl))
          exact LinkDiagram.Visits.linkingNumber_switchCrossing V₁ V₂ h₂₁ hstr hxx
            ((Fin.cast_injective h₂₁).ne hjl)
      have hfree : D.numFreeCircles = 0 := by
        rw [V₁.free, Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨j, hj⟩ => ?_⟩
        obtain ⟨t, ht, q, hq, hne, he⟩ := hdbl (Fin.cast e₁ j)
        obtain ⟨v, hv⟩ := (V₁.mem_range (j, t)).2 ⟨ht, (Fin.cast e₁.symm q.1, q.2), hq,
          fun ⟨h₁', hk⟩ => hne ⟨Fin.ext (by simpa using congrArg Fin.val h₁'), hk⟩, by
            rw [← hsh, ← hsh] at he
            simpa using he⟩
        exact hj v (congrArg Prod.fst hv)
      refine switch M₁ M₂ K₁ K₂ L₁ L₂ h₂₁ D x V₁ V₂ _ _ hxx (fun e => e₁.trans (hi ?_)) hfree hstr
        h₁ h₂ (hP M₂ K₂ h₂)
      exact (hx false).symm.trans ((congrArg (Fin.cast e₁) e).trans (Fin.ext rfl))

end Canon

end
