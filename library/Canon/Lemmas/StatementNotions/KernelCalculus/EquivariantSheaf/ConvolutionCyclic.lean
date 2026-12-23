/-
Convolutions of cyclic subquotients.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectionsFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardCyclic
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientPullback
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.SubquotientTensor

/-!
# Convolutions of cyclic subquotients

If the sheaves of two cyclic subquotients are Tor-independent on the triple product, their
convolution is the pushforward of the product of their pullbacks.  If that product is, up to a
twist, a cyclic subquotient of the outer factors restricted to a subscheme that the middle charts
cut into localisations of its support, the convolution is the latter up to the twist.

## Main results

* `GradedRingDiagram.Subquotient.nonempty_convolution_iso_pushforward`
* `GradedRingDiagram.Subquotient.nonempty_twist_convolution_iso`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram
  _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {P R : Type} [Preorder P] [Preorder R]
  {X : GradedRingDiagram P} {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {Z : GradedRingDiagram R} {σ τ : Type} [Fintype σ] [Fintype τ]
  (S : (X.prod Y).Subquotient σ) (T : (Y.prod Z).Subquotient τ)

/-- **The convolution of two Tor-independent cyclic subquotients** is the pushforward of the
product of their pullbacks. -/
theorem nonempty_convolution_iso_pushforward
    (h : ∀ U : {s : Finset ι // s.Nonempty} × P × R,
      ∃ (g φ : σ → (X.prod Y).ring ((Map.proj₁₂ X Y Z).base U)) (η : ℤ)
        (I : Ideal ((X.prod Y).ring ((Map.proj₁₂ X Y Z).base U))),
        S.IsCyclicBy _ g φ η I ∧
      ∃ (g' φ' : τ → (Y.prod Z).ring ((Map.proj₂₃ X Y Z).base U)) (η' : ℤ)
        (J : Ideal ((Y.prod Z).ring ((Map.proj₂₃ X Y Z).base U))),
        T.IsCyclicBy _ g' φ' η' J ∧
      ∃ (F : CochainComplex (ModuleCat.{0} ((Y.prod (X.prod Z)).ring U)) ℤ) (_ : F.IsStrictlyLE 0)
        (_ : ∀ p, Module.Flat ((Y.prod (X.prod Z)).ring U) (F.X p))
        (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of ((Y.prod (X.prod Z)).ring U) ((Y.prod (X.prod Z)).ring U ⧸
            I.map ((Map.proj₁₂ X Y Z).app U).toRingHom))),
        QuasiIso π ∧ ∀ n : ℤ, n ≠ 0 →
          (((tensorRight (ModuleCat.of ((Y.prod (X.prod Z)).ring U) ((Y.prod (X.prod Z)).ring U ⧸
            J.map ((Map.proj₂₃ X Y Z).app U).toRingHom))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj F).ExactAt n) :
    Nonempty (((convolution X Y Z).obj
        ((DerivedCategory.singleFunctor _ 0).obj T.toModule)).obj
          ((DerivedCategory.singleFunctor _ 0).obj S.toModule) ≅
      (derivedPushforwardSnd Y (X.prod Z)).obj ((DerivedCategory.singleFunctor _ 0).obj
        ((S.pullbackSpan (Map.proj₁₂ X Y Z)).tensorSpan
          (T.pullbackSpan (Map.proj₂₃ X Y Z))).toModule)) := by
  obtain ⟨eS⟩ := nonempty_derivedPullback_iso (Map.proj₁₂ X Y Z) S fun U => by
    obtain ⟨g, φ, η, I, hS, -⟩ := h U
    exact ⟨g, φ, η, I, hS⟩
  obtain ⟨eT⟩ := nonempty_derivedPullback_iso (Map.proj₂₃ X Y Z) T fun U => by
    obtain ⟨-, -, -, -, -, g, φ, η, J, hT, -⟩ := h U
    exact ⟨g, φ, η, J, hT⟩
  obtain ⟨e⟩ := nonempty_derivedTensor_iso (S.pullbackSpan (Map.proj₁₂ X Y Z))
    (T.pullbackSpan (Map.proj₂₃ X Y Z)) fun U => by
      obtain ⟨g, φ, η, I, hS, g', φ', η', J, hT, hF⟩ := h U
      exact ⟨_, _, η, _, hS.pullback _, _, _, η', _, hT.pullback _, hF⟩
  exact ⟨(derivedPushforwardSnd Y (X.prod Z)).mapIso
    (((derivedTensor _).obj _).mapIso eT ≪≫ ((derivedTensor _).mapIso eS).app _ ≪≫ e)⟩

variable {κ : Type} [Fintype κ] (W : (X.prod Z).Subquotient κ)
  {K : ∀ U, Ideal ((Y.prod (X.prod Z)).ring U)}
  {hK : ∀ {U V} (h : U ≤ V), ∀ x ∈ K U, (Y.prod (X.prod Z)).res h x ∈ K V}

omit [Fintype σ] [Fintype τ] in
/-- **If the product is a twist of a subquotient of the outer factors on a section**, so is the
convolution. -/
theorem nonempty_twist_convolution_iso {C : DerivedCategory (X.prod Z).Modules} {m : ℤ}
    (hC : Nonempty (C ≅ (derivedPushforwardSnd Y (X.prod Z)).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        ((S.pullbackSpan (Map.proj₁₂ X Y Z)).tensorSpan
          (T.pullbackSpan (Map.proj₂₃ X Y Z))).toModule)))
    (he : Nonempty (((Y.prod (X.prod Z)).twist m).obj
        ((S.pullbackSpan (Map.proj₁₂ X Y Z)).tensorSpan
          (T.pullbackSpan (Map.proj₂₃ X Y Z))).toModule ≅
      ((W.pullbackSpan (Map.snd Y (X.prod Z))).restrictTo K hK).toModule))
    (hc : ∀ U, HasComponents (K U))
    (hW : ∀ V : P × R, ∃ (c φ : κ → (X.prod Z).ring V) (η : ℤ) (I : Ideal ((X.prod Z).ring V)),
      W.IsCyclicBy V c φ η I ∧ ∃ g : ι → (X.prod Z).ring V, Ideal.span (Set.range g) ⊔ I = ⊤ ∧
        ∀ (s : Finset ι), s.Nonempty →
          (∀ r ∈ I, sndRing Y (X.prod Z) V (chartPos s) r ∈ K (chartPos s, V)) ∧
          IsUnit (Ideal.Quotient.mk (K (chartPos s, V))
            (sndRing Y (X.prod Z) V (chartPos s) (∏ i ∈ s, g i))) ∧
          (∀ x, ∃ (n : ℕ) (r : (X.prod Z).ring V),
            sndRing Y (X.prod Z) V (chartPos s) ((∏ i ∈ s, g i) ^ n) * x -
              sndRing Y (X.prod Z) V (chartPos s) r ∈ K (chartPos s, V)) ∧
          ∀ r, sndRing Y (X.prod Z) V (chartPos s) r ∈ K (chartPos s, V) →
            ∃ n : ℕ, (∏ i ∈ s, g i) ^ n * r ∈ I) :
    Nonempty (((X.prod Z).derivedTwist m).obj C ≅
      (DerivedCategory.singleFunctor _ 0).obj W.toModule) := by
  obtain ⟨e⟩ := hC
  obtain ⟨e'⟩ := he
  obtain ⟨e''⟩ := nonempty_derivedPushforwardSnd_restrictTo_iso W K @hK hc hW
  exact ⟨((X.prod Z).derivedTwist m).mapIso e ≪≫
    (derivedTwistPushforwardSndIso m Y (X.prod Z)).symm.app _ ≪≫
    (derivedPushforwardSnd Y (X.prod Z)).mapIso
      ((((Y.prod (X.prod Z)).twist m).mapDerivedCategorySingleFunctor 0).app _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso e') ≪≫ e''⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram.Subquotient

end
