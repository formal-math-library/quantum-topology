import Canon.Lemmas.SatakeTheory.HeckeAssembly.FamilyClasses
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TransformExists

/-!
# Values of Hecke functors up to natural equivalence

A family of sheaves that is naturally equivalent to the values of the Hecke functors consists of
values of the Hecke functors, too: the transformation from the pairs to the pullbacks of the values
is changed by the equivalence.

## Main results

* `SatakeTheory.exists_isHeckeTransform_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement DerivedGeometry SSet InfinityCat

noncomputable section

namespace SatakeTheory

/-- Composites of invertible transformations are invertible. -/
theorem isInvertibleTransformation_composite {K E : SSet.{u}} [Quasicategory E]
    {a b c : K ⊗ Δ[1] ⟶ E} (h : ι₁ ≫ a = ι₀ ≫ b) (h₀ : ι₀ ≫ c = ι₀ ≫ a) (h₁ : ι₁ ≫ c = ι₁ ≫ b)
    (ha : IsInvertibleTransformation a) (hb : IsInvertibleTransformation b)
    (hc : IsCompositeTransformation a b c) : IsInvertibleTransformation c := by
  have := MapEdge.isIso_cls a rfl h ha
  have := MapEdge.isIso_cls b rfl rfl hb
  have e := (MapEdge.cls_comp_cls_iff a b c rfl h rfl rfl h₀ h₁).2 hc
  have : IsIso (MapEdge.cls c h₀ h₁) := e ▸ inferInstance
  exact isInvertibleTransformation_of_isIso_cls h₀ h₁

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] {L : StackLine (bunStack X G)}
  {H : ClassicalPrestack k} {ρ : StackLine H}
  {r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory} {T : ClassicalPrestack k}
  {g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι))}
  {K : SSet.{u + 1}} {M : K ⟶ halfTwisted ρ} {F N N' : K ⟶ halfTwistedProd L T}

/-- **The values of the Hecke functors may be changed by a natural equivalence.** -/
theorem exists_isHeckeTransform_of_areNaturallyEquivalent {x pr u}
    (h : IsHeckeTransform L ρ r g φ M F N x pr u) (hN : AreNaturallyEquivalent N N') :
    ∃ u', IsHeckeTransform L ρ r g φ M F N' x pr u' := by
  have := quasicategory_dgAlgebra k
  have := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (heckeGerbe L ρ r g).deRham
  have : Quasicategory (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}) :=
    Operators.quasicategory_total ⟨_, Prestack.qcohProj (heckeGerbe L ρ r g).deRham, this⟩
  obtain ⟨hC, hB, l, adj, P, t, γ, η, hT, γ₀, γ₁, hγ, hη, hu⟩ := h
  obtain ⟨δ, δ₀, δ₁, hδ⟩ := hN
  obtain ⟨γ', hγ', γ₀', γ₁'⟩ := exists_isCompositeTransformation γ δ (γ₁.trans δ₀.symm)
  obtain ⟨η', hη', η₀, -⟩ := exists_isCompositeTransformation ((P ▷ Δ[1]) ≫ adj.unit)
    (γ' ≫ heckePullback L ρ r g φ) (by
      rw [ι₁_comp_assoc, adj.ι₁_unit, ← Category.assoc, ← Category.assoc, γ₀', γ₀]
      rfl)
  obtain ⟨u', hu', -⟩ := exists_isCompositeTransformation t (η' ≫ (heckeTwisted L ρ r g).ι ≫
    (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι) (by
      rw [hT.2.1.ι₁_eq, ← Category.assoc, η₀, ι₀_comp_assoc, adj.ι₀_unit]
      exact (Category.assoc _ _ _).trans (congrArg (· ≫ _) (Category.comp_id P).symm))
  exact ⟨u', hC, hB, l, adj, P, t, γ', η', hT, γ₀'.trans γ₀, γ₁'.trans δ₁,
    isInvertibleTransformation_composite (γ₁.trans δ₀.symm) γ₀' γ₁' hγ hδ hγ', hη', hu'⟩

end SatakeTheory

end
