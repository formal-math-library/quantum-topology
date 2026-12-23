import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi
import Canon.Lemmas.MainEquivalence.VacuumCharacter.CharactersOfForms
import Canon.Lemmas.MainEquivalence.VacuumCharacter.LeviCoordinates
import Canon.Lemmas.MainEquivalence.VacuumCharacter.TowerTransitions

/-!
# Root characters on the bundles of a Levi subgroup

Let `l` be a dominant cocharacter of a torus of a pinned group and `M` its centraliser. The bundles
for the Borel subgroup of `M` with a given torus bundle `F` map to those for the Borel subgroup of
the group. The character of the latter given by extension classes restricts to one of the former:
the coordinates of the simple roots that are not roots of `M` are zero there.

## Main results

* `HopfAlgebra.BorelTorus.lineValue_tower`: characters that are functions of the transitions.
* `LanglandsStatement.IsRootCharacter.exists_restriction`: the restriction.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsTheory.BunPicard LanglandsStatement MainEquivalence
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Characters that are functions of the transitions** on the bundles over one of constant
type. -/
theorem HopfAlgebra.BorelTorus.lineValue_tower {k H H' Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H']
    [HopfAlgebra k H'] [Algebra.FiniteType k H'] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] [DecidableEq Λ] {P : BorelTorus k H Λ} {P' : BorelTorus k H' Λ}
    {s : H' ⧸ P'.borel →ₐc[k] H ⧸ P.borel} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] H' ⧸ P'.borel} (hinj' : Function.Injective P'.productHom)
    (hr' : ∀ f, P'.productHom (r' f) = f ⊗ₜ[k] 1) (h : groupMap s ≫ groupMap r' = groupMap r)
    {deg : Λ →+ ℤ}
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    (hs : ∀ x, P.torusRestriction (s x) = P'.torusRestriction x)
    {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P'.torusGroup X}
    {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁)
    {χ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    {χ' : (bunUnipotentStack P' X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    {φ : ∀ A, (H ⧸ P.borel →ₐ[k] (chartFunctor R).obj A) → A}
    {φ' : ∀ A, (H' ⧸ P'.borel →ₐ[k] (chartFunctor R).obj A) → A}
    (hφ : ∀ A f, φ A f = φ' A (f.comp (s : H' ⧸ P'.borel →ₐ[k] H ⧸ P.borel)))
    (hχ : ∀ (A : BunUnipotentPoint P X F) e₀ e₁ g,
      (c.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
        P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
      lineValue χ A = φ _ ((PositiveGradedBialgebra.pointHom g).comp
        (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical)))
    (hχ' : ∀ (A : BunUnipotentPoint P' X F) e₀ e₁ g,
      (c.frame A.borel.algebra).IsTransition (borelProjection r') P'.torusInclusion
        P'.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
      lineValue χ' A = φ' _ ((PositiveGradedBialgebra.pointHom g).comp
        (P'.radicalRestriction : H' ⧸ P'.borel →ₐ[k] H' ⧸ P'.radical)))
    (E : BundlesOfType X (groupMap r') (constantType F))
    (E' : BundlesOfType X (groupMap s) E.right) :
    lineValue χ ((constantTypeFunctor hinj hr F).obj ((E.tower h).obj E')) =
      E'.hom.map (lineValue χ' ((constantTypeFunctor hinj' hr' F).obj E)) := by
  obtain ⟨e₀, e₁, g, e₀', e₁', g', ht, ht', hg⟩ :=
    exists_isTransition_induced hr hinj' hr' h hA hinj hs c E E'
  have h₁ := map_lineValue χ' ((constantTypeFunctor hinj' hr' F).map (E.toInduced E'))
  have h₂ := hχ ((constantTypeFunctor hinj hr F).obj ((E.tower h).obj E')) e₀ e₁ g ht
  have h₃ := hχ' ((constantTypeFunctor hinj' hr' F).obj (E.induced E')) e₀' e₁' g' ht'
  refine h₂.trans (Eq.trans ?_ (h₃.symm.trans h₁.symm))
  exact (hφ _ _).trans (congrArg (φ' _) (AlgHom.ext fun x => (hg x).symm))

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X}

/-- **Root characters restrict to the bundles of a Levi subgroup.** -/
theorem IsRootCharacter.exists_restriction {l : Λ →+ ℤ} (hl : P.IsDominant l)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviPinning hH P hl).borel}
    (hinj' : Function.Injective (leviPinning hH P hl).toBorelTorus.productHom)
    (hr' : ∀ f, (leviPinning hH P hl).toBorelTorus.productHom (r' f) = f ⊗ₜ[k] 1)
    {s : H ⧸ P.borel →ₐc[k] _ ⧸ (leviPinning hH P hl).borel}
    (hs : ∀ x : H, s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x))
    (h' : groupMap s ≫ groupMap r = groupMap r')
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ) :
    ∃ χ', IsRootCharacter (leviPinning hH P hl) F χ' ∧
      ∀ (E : BundlesOfType X (groupMap r) (constantType F))
        (E' : BundlesOfType X (groupMap s) E.right),
        lineValue χ' ((constantTypeFunctor hinj' hr' F).obj ((E.tower h').obj E')) =
          E'.hom.map (lineValue χ ((constantTypeFunctor hinj hr F).obj E)) := by
  classical
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have hM := isReductive_levi hH P.toBorelTorus l
  obtain ⟨deg, hA, -⟩ := (leviPinning hH P hl).toBorelTorus.exists_isPositiveGrading_radical hM
  obtain ⟨U₀, U₁, -, -, -, -, -, c, -, -⟩ := exists_curveTwoCharts F
  obtain ⟨ξ, a, m, hm, hv⟩ := hχ.exists_linearForm c hH hr
  obtain ⟨κ, -⟩ := hχ
  have hα := simpleRoots_leviBorelTorus hH P.toBorelTorus hl
  let e (α : (leviPinning hH P hl).simpleRoots) : P.simpleRoots := ⟨α.1, (hα.le α.2).1⟩
  obtain ⟨χ', hχ', hv'⟩ := exists_isRootCharacter_of_linearForms hM
    (P := leviPinning hH P hl) (F := F) hr' c (fun α h => ⟨κ (e ⟨α, h⟩)⟩)
    (ξ := fun α => s (ξ (e α))) (a := fun α => s (a (e α)))
    (fun α => (hm (e α)).1.levi hs (hα.le α.2).2) (fun α => m (e α))
    (fun α => (hm (e α)).2.1) (fun α => (hm (e α)).2.2)
  refine ⟨χ', hχ', lineValue_tower (P := (leviPinning hH P hl).toBorelTorus) (P' := P.toBorelTorus)
    hinj' hr' hinj hr h' hA (IsSimpleRootCoordinate.torusRestriction_levi hs) c
    (φ := fun A f => ∑ᶠ α, TensorProduct.lid k A ((m (e α)).rTensor A (f (s (a (e α))))))
    (φ' := fun A f => ∑ᶠ α, TensorProduct.lid k A ((m α).rTensor A (f (a α))))
    (fun A f => ?_) hv' hv⟩
  have he : Function.Injective e := fun α β h => Subtype.ext congr(($h).1)
  refine (finsum_mem_range (f := fun α => TensorProduct.lid k A ((m α).rTensor A (f (s (a α)))))
    he).symm.trans ((finsum_mem_inter_support_eq' _ _ Set.univ fun α hα' => iff_of_true ?_
    trivial).trans (finsum_mem_univ _))
  by_contra h₁
  refine hα' ?_
  have h₂ : l α ≠ 0 := fun h => h₁ ⟨⟨α, hα.ge ⟨α.2, h⟩⟩, rfl⟩
  dsimp only
  rw [(hm α).1.levi_eq_zero hs h₂, map_zero, map_zero, map_zero]

end LanglandsStatement

end
