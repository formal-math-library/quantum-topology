import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.TotalForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Complex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.SumMaps

/-!
# Exactness of forms and arrows out of the Spencer complex

Let functions and vector fields of a Lie–Rinehart ring `L` act in a ring `D` and let `E` be a flat
connection.  For an unbounded complex `K` of modules over `D`, the forms on `L` with values in
`E ⊗ K` are exact precisely if there are no arrows from the Spencer complex of `E` to the
translates of `K` in the derived category.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.isFormExact_iff`
-/

universe w u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm DerivedCategory
open SatakeTheory.CoarseFunctor.Point SatakeTheory.CoarseFunctor.Detect
open ComplexShape (embeddingDownNat)
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Spencer

variable {A L D : Type u} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Ring D] (ρ : FieldAction A L D) (E : Type u) [AddCommGroup E] [Module A E]
  [Module.Finite A E] [Module.Projective A E] [Module.Finite A L] [Module.Projective A L]
  [LieRingModule L E] [IsFlatConnection A L E]

variable {E} in
/-- The total differentials of forms and of the corresponding maps. -/
theorem totalDiff_spencerForms {M : ModuleCat.{u} D} (s : M ⟶ M) (f : ∀ p, spencerTerm ρ E p ⟶ M) :
    totalDiff ((ρ.map s.hom).lTensor E) (fun p => spencerForms ρ E p M (f p)) =
      fun p => spencerForms ρ E p M (familyDiff (spencerComplex ρ E) s f p) := by
  funext p
  rcases p with _ | p
  · refine (spencerForms_comp ρ 0 (f 0) s).symm.trans ?_
    exact congrArg (spencerForms ρ E 0 M) (familyDiff_zero (spencerComplex ρ E) s f).symm
  · refine Eq.trans ?_ (congrArg (spencerForms ρ E (p + 1) M)
      (familyDiff_succ (spencerComplex ρ E) s f p).symm)
    refine Eq.trans ?_ (map_add (spencerForms ρ E (p + 1) M) _ _).symm
    refine congrArg₂ (· + ·) (spencerForms_d ρ p (f p)).symm ?_
    refine Eq.trans ?_ (map_zsmul (spencerForms ρ E (p + 1) M) _ _).symm
    exact congrArg ((-1 : ℤ) ^ (p + 1) • ·) (spencerForms_comp ρ (p + 1) (f (p + 1)) s).symm

/-- **Exactness of forms with values in an unbounded complex**: it says that there are no arrows
from the Spencer complex to the translates of the complex. -/
theorem isFormExact_iff [HasDerivedCategory.{w} (ModuleCat.{u} D)]
    (K : CochainComplex (ModuleCat.{u} D) ℤ) :
    IsFormExact L ((ρ.map (sumDiff K).hom).lTensor E) ↔
      ∀ (n : ℤ) (a : Q.obj ((spencerComplex ρ E).extend embeddingDownNat) ⟶ (Q.obj K)⟦n⟧),
        a = 0 := by
  obtain ⟨r, hr⟩ := exists_isZero_spencerComplex ρ E
  rw [← familyDiff_exact_iff K hr]
  let e : (∀ p, (spencerComplex ρ E).X p ⟶ sumObj K) ≃+
      ∀ p, L [⋀^Fin p]→ₗ[A] E ⊗[A] ρ.Connection (sumObj K) :=
    AddEquiv.piCongrRight fun p => spencerForms ρ E p (sumObj K)
  have h (f : ∀ p, (spencerComplex ρ E).X p ⟶ sumObj K) :
      totalDiff ((ρ.map (sumDiff K).hom).lTensor E) (e f) =
        e (familyDiff (spencerComplex ρ E) (sumDiff K) f) := totalDiff_spencerForms ρ _ f
  refine e.toEquiv.forall_congr_right.symm.trans (forall_congr' fun f => ?_)
  refine imp_congr ?_ (e.toEquiv.exists_congr_right.symm.trans (exists_congr fun g => ?_))
  · exact (h f).symm ▸ e.map_eq_zero_iff
  · exact (h g).symm ▸ e.injective.eq_iff

end SatakeTheory.CoarseFunctor.Spencer

end
