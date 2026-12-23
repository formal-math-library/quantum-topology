import Canon.Lemmas.MicrolocalSheaf.Assembly.FragmentPatch

/-!
# The equivalence of classes of a composition of fragments

For a composition of chart fragments that are trivial at time zero, inverse image along the slice
at time zero is an equivalence from the class of the lift of an admissible set of covectors to
the class of the set. The induction uses, for one more fragment, the slices of a doubled time at
equal times and at time zero.

## Main statements

* `MicrolocalSheaf.isEquivalenceOn_composeFragments`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type u} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]
  {P₀ : Type u} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

/-- Inverse image along the slice at time zero is an equivalence from the class of the lift by a
composition of fragments trivial at time zero. -/
theorem isEquivalenceOn_composeFragments
    (hmodel : ∀ a : ChartFragment ℝ E₀ E₀, a.chart = OpenPartialHomeomorph.refl E₀ →
      (∀ x w, a.profile (0, x, w) = 0) → ∀ (σ : P₀ × ℝ →L[ℝ] ℝ)
        (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E₀).prod 𝓘(ℝ, P₀ × ℝ)) (E₀ × (P₀ × ℝ)))),
        IsAdmissible B →
        (derivedPullback k (timeGraph (M := E₀) (σ : C(P₀ × ℝ, ℝ)))).IsEquivalenceOn
          (microClass (𝓘(ℝ, E₀).prod (𝓘(ℝ, P₀ × ℝ).prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B))
          (microClass (𝓘(ℝ, E₀).prod 𝓘(ℝ, P₀ × ℝ)) (familySlice a.toMap σ B)))
    (hprop : ∀ (U : Opens M) (σ : C(P × ℝ, ℝ)), ContMDiff (I'.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ σ →
      ∀ B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (U × (P × ℝ))),
        (derivedPullback k (timeGraph (M := U) σ)).IsEquivalenceOn
          (microClass (𝓘(ℝ, E).prod ((I'.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
            (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) U → _) B))
          (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) B))
    (L : E₀ ≃ₗᵢ[ℝ] E) (d : P ≃ₘ⟮I', 𝓘(ℝ, P₀)⟯ P₀)
    {C : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))} (hC : IsAdmissible C)
    (hbase : (derivedPullback k (timeGraph (M := M) (0 : C(P, ℝ)))).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
        (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) C))
      (microClass (𝓘(ℝ, E).prod I') C))
    (l : List (ChartFragment ℝ E M)) (h0 : ∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0) :
    (derivedPullback k (timeGraph (M := M) (0 : C(P, ℝ)))).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift (composeFragments l) C))
      (microClass (𝓘(ℝ, E).prod I') C) := by
  induction l with
  | nil => exact hbase
  | cons a l ih =>
    have ih := ih fun f hf ↦ h0 f (List.mem_cons_of_mem _ hf)
    have ha := h0 a List.mem_cons_self
    have hl := isCotangentFamily_composeFragments (M := M) l
    have hB : IsAdmissible (familyLift (composeFragments l) C) :=
      hC.familyLift fun t ↦ hl.mapsTo t (mem_univ t)
    let e : (P₀ × ℝ) ≃ₘ⟮(𝓘(ℝ, P₀)).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, P₀ × ℝ)⟯ (P₀ × ℝ) :=
      { toEquiv := Equiv.refl _
        contMDiff_toFun := contMDiff_fst.prodMk_space contMDiff_snd
        contMDiff_invFun := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff }
    let d' : (P × ℝ) ≃ₘ⟮I'.prod 𝓘(ℝ, ℝ), 𝓘(ℝ, P₀ × ℝ)⟯ (P₀ × ℝ) :=
      (d.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans e
    -- the slice at time zero does not move the lift
    have h₀ : (derivedPullback k (timeGraph (M := M) (0 : C(P × ℝ, ℝ)))).IsEquivalenceOn
        (microClass (𝓘(ℝ, E).prod ((I'.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
          (familyLift a.toMap (familyLift (composeFragments l) C)))
        (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift (composeFragments l) C)) := by
      have h := a.isEquivalenceOn_timeGraph k hmodel hprop L d' ha 0 (0 : C(P × ℝ, ℝ))
        (fun _ ↦ rfl) hB
      rwa [familySlice_of_eq_id (σ := ⇑(0 : C(P × ℝ, ℝ))) (fun q hq ↦ a.toMap_eq_self ha (hB q hq))
        (fun q _ ↦ mfderiv_const)] at h
    -- the slice at equal times gives the composite
    have h₁ : (derivedPullback k (timeGraph (M := M)
          (⟨Prod.snd, continuous_snd⟩ : C(P × ℝ, ℝ)))).IsEquivalenceOn
        (microClass (𝓘(ℝ, E).prod ((I'.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
          (familyLift a.toMap (familyLift (composeFragments l) C)))
        (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
          (familyLift (composeFragments (a :: l)) C)) := by
      have h := a.isEquivalenceOn_timeGraph k hmodel hprop L d' ha
        (ContinuousLinearMap.snd ℝ P₀ ℝ) (⟨Prod.snd, continuous_snd⟩ : C(P × ℝ, ℝ))
        (fun _ ↦ rfl) hB
      have hfun : composeFragments (a :: l) = fun z ↦ a.toMap (z.1, composeFragments l z) := rfl
      rw [hfun, ← familySlice_familyLift a.isCotangentFamily_toMap hl hC]
      exact h
    refine h₁.of_comp_right ((h₀.comp ih).congr ?_)
    exact derivedPullbackSquareIso rfl

end MicrolocalSheaf
