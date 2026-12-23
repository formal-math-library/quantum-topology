import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ConstantSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Purity
import Canon.StatementNotions.WebsterWilliamson.Charts.Strata

/-!
# Purity with extended coefficients

The twisted extension of scalars commutes with the derived sections with support in a closed
substack. So purity for constant sheaves holds with extended coefficients.

## Main results

* `WebsterWilliamson.QuotientStack.nonempty_closedPart_twistedExtension_iso`
* `WebsterWilliamson.QuotientStack.nonempty_closedPart_insert_iso`: purity for a smooth coordinate.
* `WebsterWilliamson.nonempty_closedPart_locallyConstantSheaf_iso`: purity for the divisors of the
  letters of a braid word.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {Φ : A ⥤ A} {Φ' : B ⥤ B}
  {η : 𝟭 A ⟶ Φ} {η' : 𝟭 B ⟶ Φ'} {T : A ⥤ B} [T.Additive] [PreservesFiniteLimits T]

/-- A left exact functor commutes with the kernels of natural transformations. -/
def kernelCompIso (e : Φ ⋙ T ≅ T ⋙ Φ')
    (he : ∀ X, T.map (η.app X) ≫ e.hom.app X = η'.app (T.obj X)) :
    kernel η ⋙ T ≅ T ⋙ kernel η' :=
  PreservesKernel.iso ((Functor.whiskeringRight A A B).obj T) η ≪≫
    kernel.mapIso _ _ (Iso.refl T) e (NatTrans.ext (funext fun X ↦ (he X).trans
      (Category.id_comp _).symm)) ≪≫
        (PreservesKernel.iso ((Functor.whiskeringLeft A B B).obj T) η').symm

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (A : Type) {O : Type} [CommRing A] [CommRing O] [Algebra A O]
  (c : SemiInvariant S) (u : Oˣ)

/-- The twisted extension of scalars commutes with the sections on open parts. -/
def twistedExtensionAwayIso :
    (restriction F A c.openPart ⋙ awaySections F c A) ⋙ twistedExtension S F A u ≅
      twistedExtension S F A u ⋙ restriction F O c.openPart ⋙ awaySections F c O :=
  Functor.isoWhiskerLeft (scalarExtension S F A O) (unitTwistAwayIso S F c u)

theorem twistedExtensionAwayIso_hom_app (E : WeilSheaf S F A) :
    (twistedExtension S F A u).map ((awaySectionsAdjunction F c A).unit.app E) ≫
      (twistedExtensionAwayIso F A c u).hom.app E =
        (awaySectionsAdjunction F c O).unit.app ((twistedExtension S F A u).obj E) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
  refine Eq.trans ?_ (awaySectionsAdjunction_unit_app F c O _ p.unop).symm
  refine (Category.comp_id ((ModuleCat.coextendScalars.{0, 0, 0} (algebraMap A O)).map
    (((awaySectionsAdjunction F c A).unit.app E).hom.app p))).trans ?_
  rw [show ((awaySectionsAdjunction F c A).unit.app E).hom.app p = _ from
    awaySectionsAdjunction_unit_app F c A E p.unop]
  change _ = u ^ (p.unop.awayMap c).power •
    ((scalarExtension S F A O).obj E).obj.map (p.unop.awayMap c).op
  rw [(p.unop.isEtale_awayMap c).power_eq, zpow_zero, one_smul]
  rfl

variable [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O]

/-- The twisted extension of scalars commutes with the derived sections with support in a closed
substack. -/
theorem nonempty_closedPart_twistedExtension_iso :
    Nonempty (closedPart F A c.openPart true ⋙ (twistedExtension S F A u).mapDerivedPlus ≅
      (twistedExtension S F A u).mapDerivedPlus ⋙ closedPart F O c.openPart true) := by
  have := (closedAdjunction (extensionByZeroAdjunction F O c.openPart)
    (restrictionAdjunction F O c.openPart)).rightAdjoint_preservesLimits
  have := (twistedExtensionAdjunction S F A u).rightAdjoint_preservesLimits
  let i (R : Type) [CommRing R] :
      restriction F R c.openPart ⋙ directImage F R c.openPart ≅
        restriction F R c.openPart ⋙ awaySections F c R :=
    Functor.isoWhiskerLeft _
      ((restrictionAdjunction F R c.openPart).rightAdjointUniq (awaySectionsAdjunction F c R))
  have hi (R : Type) [CommRing R] (E : WeilSheaf S F R) :
      (restrictionAdjunction F R c.openPart).unit.app E ≫ (i R).hom.app E =
        (awaySectionsAdjunction F c R).unit.app E :=
    Adjunction.unit_rightAdjointUniq_hom_app _ _ E
  refine nonempty_rightDerived_mapDerivedPlus_iso (kernelCompIso (Functor.isoWhiskerRight (i A) _ ≪≫
    twistedExtensionAwayIso F A c u ≪≫ Functor.isoWhiskerLeft _ (i O).symm) fun E ↦ ?_)
      fun X _ ↦ (twistedRestrictionAdjunction S F A u).map_injective X ‹_›
  refine (cancel_mono ((i O).hom.app _)).1 (Eq.trans ?_ ((twistedExtensionAwayIso_hom_app F A c u
    E).trans (hi O ((twistedExtension S F A u).obj E)).symm))
  rw [← hi A E]
  simp

variable {c u} [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- **Purity** with extended coefficients, for a smooth coordinate of a closed substack. -/
theorem nonempty_closedPart_insert_iso {v : Oˣ} (h : (v : O) = Nat.card k * u)
    {Z : Set (SemiInvariant S)} (hc : ∀ p : Chart S F, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal Z) (c.value p.point))) :
    Nonempty ((closedPart F O c.openPart true).obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z)) ≅
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v)
        (insert c Z)))⟦(-2 : ℤ)⟧) := by
  let T := twistedExtension S F ℤ_[ℓ] u
  obtain ⟨e₀⟩ := nonempty_mapDerivedPlus_constantSheaf_iso F ℓ u Z 0 (v := u) (by simp)
  obtain ⟨e₁⟩ := nonempty_mapDerivedPlus_constantSheaf_iso F ℓ u (insert c Z) (0 - 1) (v := v)
    (Units.ext (by simp [h, mul_comm]))
  obtain ⟨f, -⟩ := exists_support_constantSheaf_iso F c ℓ 0
  obtain ⟨i⟩ := nonempty_closedPart_twistedExtension_iso F ℤ_[ℓ] c u
  exact ⟨(closedPart F O c.openPart true).mapIso e₀.symm ≪≫ i.symm.app _ ≪≫
    T.mapDerivedPlus.mapIso (f Z hc) ≪≫ (T.mapDerivedPlus.commShiftIso (-2 : ℤ)).app _ ≪≫
      (shiftFunctor _ (-2 : ℤ)).mapIso e₁⟩

end QuotientStack

open QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {k : Type} [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- **Purity** with extended coefficients, for the divisors of the letters of a braid word. -/
theorem nonempty_closedPart_locallyConstantSheaf_iso {u v : Oˣ} (h : (v : O) = Nat.card k * u)
    {a : Fin w.length} {Z : Finset (Fin w.length)} (ha : a ∉ Z) :
    Nonempty ((closedPart F O (braidStack.letter w k a).openPart true).obj
      ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) (braidStack.letter w k '' Z))) ≅
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ v)
        (braidStack.letter w k '' (insert a Z : Finset _))))⟦(-2 : ℤ)⟧) := by
  rw [Finset.coe_insert, Set.image_insert_eq]
  exact nonempty_closedPart_insert_iso F ℓ h fun p ↦ braidStack.isSmoothCoordinate_letter p Z ha

end WebsterWilliamson
