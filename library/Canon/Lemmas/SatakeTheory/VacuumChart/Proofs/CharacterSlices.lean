import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CoordinateCover
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterTransition
import Canon.Lemmas.SatakeTheory.VacuumChart.ChartOrigin
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.SplitIsolation
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusSectionExists

/-!
# Charts for coefficients exist

The character of maps from the lines of the simple roots to the canonical bundle which are not zero
is a linear form on a chart of the gerbe of square roots, with a dual frame, and its split covectors
are isolated there.

## Main result

* `SatakeTheory.MainEquivalence.exists_characterSlice`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack BunUnipotent
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

attribute [local instance] BunUnipotentPoint.IsTorusSection.finitePresentation_torus

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {L : StackLine (bunStack X (hopfGroup k H))}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {f : ∀ α : P.simpleRoots,
    F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle X.hom}
  (hf : ∀ α, f α ≠ 0)
  {ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  (hψ : IsCharacterOf P f ψ)

include hG hf hψ in
/-- **Charts for coefficients exist, and isolate split covectors**: the covectors over the constants
in a class whose members with the values of the character are split. -/
theorem exists_characterSlice : ∃ S : CharacterSlice i ψ,
    ∀ {Q : ∀ ⦃y : (squareRootGerbe L).obj⦄, Covector y → Prop},
      (∀ ⦃x y : (squareRootGerbe L).obj⦄ (m : x ⟶ y) (ξ : Covector x) (ζ : Covector y), IsIso m →
        ξ.IsExtension m ζ → Q ζ → Q ξ) →
      (∀ ⦃y : (squareRootGerbe L).obj⦄ (ζ : Covector y), Q ζ →
        ∀ {z : BunUnipotentPoint P.toBorelTorus X F} (f : S.atlas ⟶ z)
          (m : (rootSection _ i).obj z ⟶ y), IsIso m →
            (∀ l, 0 < S.chart.weight l → ζ.coordinates S.chart.coordinates
              (S.chart.slice ≫ (rootSection _ i).map f ≫ m) l = algebraMap k _ (S.value l)) →
            IsSplitAt ζ i m) →
      ∀ ⦃y : (squareRootGerbe L).obj⦄,
        Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj y)) →
          ∀ ζ : Covector y, Q ζ → S.chart.Isolates S.value S.index ζ := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : IsAddTorsionFree Λ := .of_isTorsionFree ℤ Λ
  obtain ⟨D, c, hc₀, hc₁⟩ := exists_coordinateTwoCharts F
  obtain ⟨E₀, u₀, hu₀, G₀, w₀, hw₀, s₀, hs₀⟩ :=
    BunUnipotentPoint.exists_isTorusSection hG P.toBorelTorus F
  let A₀ : Restriction (H := H) D ⟨.of k k, G₀⟩ := restriction D _
  let B₀ : Restriction (H := AddMonoidAlgebra k Λ) D
    ⟨.of k k, (BunUnipotentPoint.ofField hu₀ hw₀).torusTorsor⟩ := restriction D _
  obtain ⟨r₀, hr₀⟩ := A₀.isRealisation.exists_familyAlong B₀.isRealisation hs₀.toGroup
  obtain ⟨r, b, d, hd, -⟩ := exists_adjointMatrix k H
  obtain ⟨n, N, a₀, S, A, f₀, κ, χ, deg, ha₀, hchar, h₁, hf₀, hκ, hχ, hdeg, hw, hN, hind⟩ :=
    exists_vacuumChart_origin hG i D c hc₀ hc₁ hu₀ hw₀ hs₀ A₀ B₀ hr₀ hd
  obtain ⟨l, hl, hl₀⟩ := hψ.exists_hasRootFunctionals hG c hc₀ hc₁
  obtain ⟨value, hv, hv₀, hsum⟩ := hchar ψ l hl
  have hweight (j) (hj : -χ j ∈ P.simpleRoots) : S.weight j = 1 := by
    have h₂ := hdeg _ hj
    have h₃ := hw j
    rw [map_neg] at h₂
    omega
  obtain ⟨θ, hθ, hθκ, hθ₀⟩ := exists_simpleFunctional hd hχ (fun x hx ↦ hind x fun j hj ↦
    hx j fun hs ↦ by simp [hweight j hs] at hj) (l := -value)
      fun j hj ↦ neg_eq_zero.2 (by_contra fun h ↦ hj (hv j h))
  obtain ⟨F₀⟩ := nonempty_torusFrame c hc₀ hc₁ B₀
  obtain ⟨I, v, hframe, hI₀, hcard, hI⟩ := exists_isDualFrame hG r₀ F₀
    (isSubmersive_of_squareRootGerbe A S.hasInfinitesimalLifting) (S := S) (T := A.family)
    (fun h ↦ h.isVertical) ⟨_, _, hf₀, hκ⟩ hχ hdeg hw hθ (fun α hα ↦ by
      obtain ⟨j, rfl, hj⟩ := hv₀ ⟨α, hα⟩ (mt (hl₀ _).1 (hf _))
      exact ⟨κ j, by rw [neg_neg]; exact hχ j, by rw [hθκ]; exact neg_ne_zero.2 hj⟩) hθ₀
  exact ⟨{
    dim := n
    fibreDim := N
    atlas := a₀
    exists_coproduct := ha₀
    chart := S
    value := fun j ↦ θ (κ j)
    value_eq_zero := fun j hj ↦ hθ₀ _ (fun hs ↦ hj (hweight j hs)) _ (hχ j)
    lineValue_eq := by
      simp only [hθκ, hsum, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_neg]
      rfl
    index := I
    field := v
    isDualFrame := hframe
    weight_le := hI₀
    card_index := hcard.trans hN.symm }, fun hQ hQ₁ _ hy _ hζ ↦ isolates_of_isSplitAt hG i hs₀ A₀ B₀
      hr₀ hd h₁ hf₀ hκ hχ hdeg hw hθ hθ₀ hI hQ hQ₁ hy hζ⟩

end SatakeTheory.MainEquivalence

end
