import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Scheme

/-!
# Continuous functors between lisse-étale sites

## Main results

* `WebsterWilliamson.QuotientStack.isContinuous_of_isBaseChange`: a functor between lisse-étale sites
  is continuous, if it preserves coverings and base changes.
-/

open CategoryTheory Limits

namespace WebsterWilliamson.QuotientStack

open LisseEtale

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- A functor is continuous, if it preserves coverings and base changes. -/
theorem isContinuous_of_isBaseChange {u : LisseEtale S F ⥤ LisseEtale T F}
    (hu : CoverPreserving (lisseEtaleTopology S F) (lisseEtaleTopology T F) u)
    (hu' : ∀ {p q r s : LisseEtale S F} {h' : s ⟶ p} {f' : s ⟶ q} {f : p ⟶ r} {h : q ⟶ r},
      IsBaseChange h' f' f h → IsBaseChange (u.map h') (u.map f') (u.map f) (u.map h)) :
    u.IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology T F) where
  op_comp_isSheaf_of_types G X R hR := by
    have hG := (isSheaf_iff_isSheaf_of_type _ _).1 G.2
    let E : Presieve X := fun Y g ↦ R g ∧ IsEtale g
    have : E.HasPairwisePullbacks := ⟨fun {Y Z} f hf g hg ↦ by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact H.isPullback.hasPullback⟩
    have : u.PreservesPairwisePullbacks E := ⟨fun Y Z f g _ hg ↦ by
      obtain ⟨s, h', f', hh', H⟩ := hg.2.exists_isBaseChange f
      exact preservesLimit_of_preserves_limit_cone H.isPullback.isLimit
        ((isLimitMapConePullbackConeEquiv _ H.1).symm (hu' H).isPullback.isLimit)⟩
    have hE : Sieve.generate E ∈ lisseEtaleTopology S F X := fun P ↦ by
      obtain ⟨q, f, h₁, h₂, h₃⟩ := hR P
      exact ⟨q, f, Sieve.le_generate E q f ⟨h₁, h₂⟩, h₂, h₃⟩
    refine Presieve.isSheafFor_subsieve_aux _ (S := Sieve.generate E)
      ((Sieve.generate_le_iff _ _).2 fun _ _ h ↦ h.1) ?_ fun Y f _ ↦ ?_
    · rw [← Presieve.isSheafFor_iff_generate,
        Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks,
        Presieve.isSheafFor_iff_generate, Sieve.generate_map_eq_functorPushforward]
      exact hG _ (hu.cover_preserve hE)
    · intro x y₁ y₂ hy₁ hy₂
      apply (hG.isSeparated _ (hu.cover_preserve
        ((lisseEtaleTopology S F).pullback_stable f hE))).ext
      rintro Y _ ⟨Z, g, h, hg, rfl⟩
      simpa using! congrArg _ ((hy₁ g hg).trans (hy₂ g hg).symm)

end WebsterWilliamson.QuotientStack
