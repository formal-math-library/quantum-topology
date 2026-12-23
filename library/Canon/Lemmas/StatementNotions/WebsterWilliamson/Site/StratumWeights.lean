import Canon.Lemmas.StatementNotions.WebsterWilliamson.Isogenies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumStalks

/-!
# The weights of complexes on the strata

## Main results

* `WebsterWilliamson.hasStalkWeights_iff_stratumPart`: the weights of the stalks of a complex
  are those of its restrictions to the strata.
* `WebsterWilliamson.hasPointwiseWeights_of_stratumPart`: a complex with one weight on every stratum
  is mixed.
* `WebsterWilliamson.hasStalkWeights_iff_of_isConstantOn`: the weights of the stalks of a constant
  sheaf on a stratum are those of its fibre.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {O : Type} [CommRing O]
  {P : GeometricPoint (braidStack w k) F} {J : Finset (Fin w.length)} {r ℓ : ℕ}

theorem _root_.WebsterWilliamson.Weil.IsConstantOn.of_iso {G G' : WeilSystem (braidStack w k) F O}
    (e : G ≅ G') {M : ModuleCat.{0} O} {φ : Aut M} (h : IsConstantOn ℓ J G φ) :
    IsConstantOn ℓ J G' φ := by
  obtain ⟨h₁, h₂, f, hf⟩ := h
  exact ⟨h₁, h₂, e.inv ≫ f, isogenies_comp ⟨e.hom, 0, by simp, by simp⟩ hf⟩

section

variable {A : Type} [Field A] [Algebra O A] {α : A} (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint)

omit [Field A] [Algebra O A] in
/-- The stalks of a constant sheaf on a stratum at the points of the stratum. -/
theorem nonempty_systemStalk_constant_iso {M : ModuleCat.{0} O} (φ : Aut M)
    (hJ : ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J) :
    Nonempty ((systemStalk f).obj ((Plus.homologyFunctor _ 0).obj (Weil.stratumPart J false
      ((Plus.singleFunctor _ 0).obj (constantSystem _ F ((Weil.adicSystem ℓ).mapIso φ))))) ≅
        (mapEndomorphism (Weil.adicSystem ℓ)).obj ⟨M, (φ ^ r).hom⟩) := by
  obtain ⟨e₁⟩ := nonempty_systemStalk_stratumPart_iso J ((Plus.singleFunctor _ 0).obj
    (constantSystem _ F ((Weil.adicSystem ℓ).mapIso φ))) 0 hJ f
  obtain ⟨e₂⟩ := nonempty_systemStalk_constantSystem_iso (ℓ := ℓ) φ f
  exact ⟨e₁ ≪≫ (systemStalk f).mapIso ((homologySingleIso _).app _) ≪≫ e₂⟩

/-- The eigenvalues on the stalks of a constant sheaf on a stratum at the points of the stratum. -/
theorem withEigenvalue_frobeniusStalk_iff_of_isConstantOn [CharZero A] (hℓ : ℓ ≠ 0)
    {G : WeilSystem (braidStack w k) F O} {M : ModuleCat.{0} O}
    [IsAdicComplete (Ideal.span {(ℓ : O)}) M] {φ : Aut M} (hG : IsConstantOn ℓ J G φ)
    (hJ : ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J) :
    withEigenvalue α ((frobeniusStalk f).obj G) ↔ withEigenvalue α ⟨M, (φ ^ r).hom⟩ := by
  obtain ⟨-, -, g, g', m, h₁, h₂⟩ := hG
  obtain ⟨e₁⟩ := nonempty_systemStalk_constant_iso (ℓ := ℓ) f φ hJ
  obtain ⟨e₂⟩ := nonempty_lim_adicSystem_iso (ℓ := ℓ) ⟨M, (φ ^ r).hom⟩
  have e := (mapEndomorphism lim).mapIso e₁ ≪≫ e₂
  refine Iff.trans ⟨?_, ?_⟩ ((withEigenvalue α).prop_iff_of_iso e)
  · exact withEigenvalue_frobeniusStalk_of_comp_eq f (pow_ne_zero m hℓ) h₁
  · exact withEigenvalue_frobeniusStalk_of_comp_eq f (pow_ne_zero m hℓ) h₂

end

variable [IsDomain O] [CharZero O] {U : Set ℤ}

/-- The weights of the stalks of a complex are those of its restrictions to the strata. -/
theorem hasStalkWeights_iff_stratumPart (K : Plus (WeilSystem (braidStack w k) F O)) (j : ℤ) :
    HasStalkWeights ((Plus.homologyFunctor _ j).obj K) U ↔ ∀ J, HasStalkWeights
      ((Plus.homologyFunctor _ j).obj (Weil.stratumPart J false K)) U := by
  refine ⟨fun h J P n f hn α hα ↦ ?_, fun h P n f hn α hα ↦ ?_⟩
  · by_cases hJ : ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J
    · obtain ⟨e⟩ := nonempty_systemStalk_stratumPart_iso J K j hJ f
      exact h P n f hn α
        (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).1 hα)
    · exact absurd hα (not_withEigenvalue_frobeniusStalk_stratumPart K j f hJ)
  · classical
    let J := Finset.univ.filter fun a ↦ P.semiValue (braidStack.letter w k a) = 0
    have hJ (a) : P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J := by simp [J]
    obtain ⟨e⟩ := nonempty_systemStalk_stratumPart_iso J K j hJ f
    exact h J P n f hn α
      (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).2 hα)

/-- The cohomology sheaves of a complex are mixed, if they have one weight on every stratum. -/
theorem hasPointwiseWeights_of_stratumPart {K : Plus (WeilSystem (braidStack w k) F O)} {j : ℤ}
    (h : ∀ J, ∃ u ∈ U,
      HasStalkWeights ((Plus.homologyFunctor _ j).obj (Weil.stratumPart J false K)) {u}) :
    HasPointwiseWeights ((Plus.homologyFunctor _ j).obj K) U := by
  classical
  refine hasPointwiseWeights_of_openParts
    ((List.finRange w.length).map fun a ↦ (braidStack.letter w k a).openPart) fun I ↦ ?_
  let J := Finset.univ.filter fun a ↦ (braidStack.letter w k a).openPart ∉ I
  obtain ⟨u, hu, h⟩ := h J
  refine ⟨u, hu, fun P n f hn hP α hα ↦ ?_⟩
  have hJ (a) : P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J := by
    rw [Finset.mem_filter_univ, ← hP _ (List.mem_map_of_mem (List.mem_finRange a)),
      mem_openPart_iff.not_left]
  obtain ⟨e⟩ := nonempty_systemStalk_stratumPart_iso J K j hJ f
  obtain ⟨_, rfl, h'⟩ := h P n f hn α
    (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).2 hα)
  exact h'

/-- The weights of the stalks of a constant sheaf on a stratum are those of its fibre. -/
theorem hasStalkWeights_iff_of_isConstantOn (hℓ : ℓ ≠ 0) {G : WeilSystem (braidStack w k) F O}
    {M : ModuleCat.{0} O} [IsAdicComplete (Ideal.span {(ℓ : O)}) M] {φ : Aut M}
    (hG : IsConstantOn ℓ J G φ) :
    HasStalkWeights G U ↔ ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) φ.hom.hom) α →
        ∃ u ∈ U, IsWeilNumber (Nat.card k) u α := by
  constructor
  · intro h α hα
    obtain ⟨P, hP, ⟨f⟩⟩ := exists_rationalPoint (k := k) F J
    have h₁ := withEigenvalue_frobeniusStalk_iff_of_isConstantOn (r := 1) (α := α) f hℓ hG hP
    rw [pow_one] at h₁
    obtain ⟨u, hu, h₂⟩ := h P 1 f one_ne_zero α (h₁.2 hα)
    exact ⟨u, hu, by rwa [pow_one] at h₂⟩
  · intro h P n f hn α hα
    have := hG.1
    by_cases hP : ∀ a, P.semiValue (braidStack.letter w k a) = 0 ↔ a ∈ J
    · exact exists_isWeilNumber_of_hasEigenvalue_pow h hn
        ((withEigenvalue_frobeniusStalk_iff_of_isConstantOn f hℓ hG hP).1 hα)
    · obtain ⟨-, -, g, g', m, h₁, -⟩ := hG
      exact absurd (withEigenvalue_frobeniusStalk_of_comp_eq f (pow_ne_zero m hℓ) h₁ hα)
        (not_withEigenvalue_frobeniusStalk_stratumPart _ 0 f hP)

end WebsterWilliamson
