/-
Morita equivalence of tensor categories, with the opposite on the side of the second category.
-/
import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.Morita

/-!
# Morita equivalence with the opposite on the side of the second category

The library writes the equivalence of a categorical Morita equivalence from `D` to the dual category
with the opposite tensor product.  Etingof, Gelaki, Nikshych and Ostrik write it from `D` with the
opposite tensor product to the dual category itself.

* `TensorCat.isMoritaEquivalent_iff_exists_opposite`: the two agree.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace TensorCat

/-- A tensor functor to a monoidal opposite, as a tensor functor from the monoidal opposite. -/
@[instance_reducible]
private def monoidalFromMop {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {E : Type u₂}
    [Category.{v₂} E] [MonoidalCategory E] (F : D ⥤ Eᴹᵒᵖ) [F.Monoidal] :
    (unmopFunctor D ⋙ F ⋙ unmopFunctor E).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).unmop
      μIso X Y := (Functor.Monoidal.μIso F Y.unmop X.unmop).unmop
      μIso_hom_natural_left f X' := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_right F X'.unmop f.unmop)
      μIso_hom_natural_right X' f := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.μ_natural_left F f.unmop X'.unmop)
      associativity X Y Z := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.associativity_inv F Z.unmop Y.unmop X.unmop)
      left_unitality X := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.right_unitality F X.unmop)
      right_unitality X := congrArg Quiver.Hom.unmop
        (Functor.LaxMonoidal.left_unitality F X.unmop) }

/-- A tensor functor from a monoidal opposite, as a tensor functor to the monoidal opposite. -/
@[instance_reducible]
private def monoidalToMop {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {E : Type u₂}
    [Category.{v₂} E] [MonoidalCategory E] (F : Dᴹᵒᵖ ⥤ E) [F.Monoidal] :
    (mopFunctor D ⋙ F ⋙ mopFunctor E).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Functor.Monoidal.εIso F).mop
      μIso X Y := (Functor.Monoidal.μIso F (mop Y) (mop X)).mop
      μIso_hom_natural_left f X' := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.μ_natural_right F (mop X') f.mop)
      μIso_hom_natural_right X' f := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.μ_natural_left F f.mop (mop X'))
      associativity X Y Z := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.associativity_inv F (mop Z) (mop Y) (mop X))
      left_unitality X := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.right_unitality F (mop X))
      right_unitality X := congrArg Quiver.Hom.mop
        (Functor.LaxMonoidal.left_unitality F (mop X)) }

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- A category is tensor equivalent to a dual category with the opposite tensor product exactly when
its monoidal opposite is tensor equivalent to the dual category. -/
theorem isTensorEquivalent_mop_moduleEnd_iff {M : Type u₁} [Category.{v₁} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] :
    IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ ↔
      IsTensorEquivalent k Dᴹᵒᵖ (ModuleEnd k C M) := by
  have h1 : (unmopFunctor D).IsEquivalence := inferInstanceAs (unmopEquiv D).functor.IsEquivalence
  have h2 : (mopFunctor D).IsEquivalence := inferInstanceAs (mopEquiv D).functor.IsEquivalence
  have h3 : (unmopFunctor (ModuleEnd k C M)).IsEquivalence :=
    inferInstanceAs (unmopEquiv (ModuleEnd k C M)).functor.IsEquivalence
  have h4 : (mopFunctor (ModuleEnd k C M)).IsEquivalence :=
    inferInstanceAs (mopEquiv (ModuleEnd k C M)).functor.IsEquivalence
  have a1 : (unmopFunctor D).Additive :=
    (unmopEquiv D).fullyFaithfulFunctor.additive_ofFullyFaithful
  have l1 : (unmopFunctor D).Linear k := ⟨fun {X Y} f r =>
    (unmopEquiv D).fullyFaithfulFunctor.homEquiv.apply_symm_apply _⟩
  have a1' : (unmopEquiv D).functor.Additive := a1
  have l1' : (unmopEquiv D).functor.Linear k := l1
  have a2 : (mopFunctor D).Additive := (unmopEquiv D).inverse_additive
  have l2 : (mopFunctor D).Linear k := inferInstanceAs ((unmopEquiv D).inverse.Linear k)
  have a3 : (unmopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
  have l3 : (unmopFunctor (ModuleEnd k C M)).Linear k := ⟨fun _ _ => rfl⟩
  have a4 : (mopFunctor (ModuleEnd k C M)).Additive := ⟨rfl⟩
  have l4 : (mopFunctor (ModuleEnd k C M)).Linear k := ⟨fun _ _ => rfl⟩
  constructor
  · rintro ⟨F, _, ⟨hA, hL, -⟩, hF⟩
    let _ := monoidalFromMop F
    exact ⟨unmopFunctor D ⋙ F ⋙ unmopFunctor (ModuleEnd k C M), monoidalFromMop F,
      IsTensorFunctor.of_isEquivalence _, inferInstance⟩
  · rintro ⟨F, _, ⟨hA, hL, -⟩, hF⟩
    let _ := monoidalToMop F
    exact ⟨mopFunctor D ⋙ F ⋙ mopFunctor (ModuleEnd k C M), monoidalToMop F,
      IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- `C` and `D` are categorically Morita equivalent exactly when `D` with the opposite tensor
product is tensor equivalent to the dual category of `C` with respect to some exact module
category. -/
theorem isMoritaEquivalent_iff_exists_opposite :
    IsMoritaEquivalent k C D ↔ (IsTensor k C ∧ IsFiniteAbelian k C) ∧ IsTensor k D ∧
      ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
        (_ : MonoidalLeftAction C M) (_ : IsExactModuleCategory k C M),
        IsTensorEquivalent k Dᴹᵒᵖ (ModuleEnd k C M) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun M => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => isTensorEquivalent_mop_moduleEnd_iff

end TensorCat
