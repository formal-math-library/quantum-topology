import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.MainEquivalence.VacuumCharacter.CharactersOfForms
import Canon.Lemmas.MainEquivalence.VacuumCharacter.PushedCharts

/-!
# Characters of `Bun_N` and central pushes

A push of the bundles of type `F` for a central cocharacter of the Borel subgroup changes the torus
bundle `F` but not the transitions of the bundles for the unipotent radical. So each extension
character for the pushed torus bundle gives one for `F` with the same values.

## Main results

* `LanglandsStatement.IsRootCharacter.exists_isPullbackFunction`: root characters pull
  back along central pushes.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands Opposite
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsTheory.BunPicard MainEquivalence
open BunUnipotent BunUnipotent.Cospan
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F F₁ : SchemeTorsor P.toBorelTorus.torusGroup X}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {c : Contraction P.toBorelTorus.borelGroup}
  {c' : Contraction P.toBorelTorus.torusGroup}

/-- **Root characters pull back along central pushes.** -/
theorem IsRootCharacter.exists_isPullbackFunction (hH : IsReductive k H)
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) (hc : c.IsCompatible c' (groupMap r))
    (hc₀ : c.act = snd _ _) (t : TypePush c' (constantType F) (constantType F₁))
    {χ : (bunUnipotentStack P.toBorelTorus X F₁).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F₁ χ) :
    ∃ χ', IsRootCharacter P F χ' ∧ t.IsPullbackFunction c
      (fun E => lineValue χ' ((constantTypeFunctor hinj hr F).obj E))
      fun E => lineValue χ ((constantTypeFunctor hinj hr F₁).obj E) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hH
  have : Limits.PreservesLimitsOfSize.{0, 0} (algSpec (CommRingCat.of k)) :=
    preservesLimitsOfSize_algSpec
  let i : X ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k)) := lift (𝟙 X)
    ((CommAlgCat.isInitialSelf.op.isTerminalObj (algSpec (.of k))).from X)
  obtain ⟨R₀, R₁, R, a₀, a₁, w, l₀, l₁, hl₀, hl₁⟩ := exists_twoCharts_frames F (t.line.pullback i)
  have hi {V : Over (Spec (CommRingCat.of k))} {l : V ⟶ (t.line.pullback i).tot} {x : V ⟶ X}
      (h : l ≫ (t.line.pullback i).proj = x) :
      x = (l ≫ t.line.pullbackFst i) ≫ t.line.proj ≫ fst _ _ := by
    rw [Category.assoc, t.line.pullbackFst_proj_assoc, reassoc_of% h, lift_fst, Category.comp_id]
  obtain ⟨w₁, τ, hw₁, hτ, htr⟩ := t.exists_twoCharts hH hr hc hc₀ w (hi hl₀) (hi hl₁)
  obtain ⟨ξ, a, l, hl, hχ₁⟩ := hχ.exists_linearForm w₁ hH hr
  obtain ⟨κ, -⟩ := hχ
  have hF (α : Λ) (hα : α ∈ P.simpleRoots) : Nonempty (F.associatedBundle (FDComod.character k α) ≅
      Scheme.canonicalBundle X.hom) :=
    (t.nonempty_associatedBundle_iso hH (hl ⟨α, hα⟩).1 hr hc hc₀).map (· ≪≫ κ ⟨α, hα⟩)
  obtain ⟨χ', hχ', hval⟩ := exists_isRootCharacter_of_linearForms hH hr w hF
    (fun α => (hl α).1) l (fun α => (hl α).2.1) fun α z => by
      rw [(hl α).2.2 z, hw₁, MonoidHom.mul_apply, (hl α).1.eq_one_of_isCentralPoint hH hτ, mul_one]
  refine ⟨χ', hχ', fun E E₁ p => ?_⟩
  obtain ⟨g, e₀, e₁, ht⟩ := exists_transition_point hA hinj hr w
    (inducesTorusTorsor_toType hinj hr F E)
  obtain ⟨T, m, e₀', e₁', ht'⟩ := htr p ht
  let n : E₁.right ⟶ ⟨E.right.algebra, T⟩ := ⟨p.base, m⟩
  let E' : BundlesOfType X (groupMap r) (constantType F₁) :=
    StructuredArrow.mk (E₁.hom ≫ (LanglandsTheory.BunPicard.inducedFunctor X (groupMap r)).map n)
  let n' : E₁ ⟶ E' := StructuredArrow.homMk n rfl
  have h := map_lineValue χ ((constantTypeFunctor hinj hr F₁).map n')
  refine (hval ((constantTypeFunctor hinj hr F).obj E) e₀ e₁ g ht).trans (Eq.trans ?_ h.symm)
  refine (hχ₁ ((constantTypeFunctor hinj hr F₁).obj E') e₀' e₁' g ?_).symm
  have e : ((constantTypeFunctor hinj hr F₁).obj E').toFixed =
      m.hom ≫ E₁.toType ≫ F₁.pullbackFst _ :=
    (congrArg (· ≫ _) (BundlesOfType.hom_toType n').symm).trans (Category.assoc _ _ _)
  rw [e]
  exact ht'

end LanglandsStatement
