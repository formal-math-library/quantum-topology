import Canon.Bridge.Proofs.TensorCat.NegligibleQuotient

/-!
# Ribbon functors: the two definitions agree

`TensorCat.IsRibbonFunctor` is a condition on a braided monoidal functor and on ribbon structures
`θ` and `θ'` of the two categories, and `Canon.IsRibbonFunctor` one on a monoidal functor between
categories that carry ribbon structures as instances, the compatibility with the braidings being a
part of it.  For ribbon structures `θ` and `θ'` the two are the same.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- **A monoidal functor is a ribbon functor in one sense exactly when it is a braided functor that
is one in the other.** -/
theorem isRibbonFunctor_other_iff (F : C ⥤ D) [m : F.Monoidal] (h : IsRibbon θ)
    (h' : IsRibbon θ') :
    letI := toOtherRibbonCategory θ h
    letI := toOtherRibbonCategory θ' h'
    Canon.IsRibbonFunctor F ↔
      ∃ b : F.Braided, b.toMonoidal = m ∧ TensorCat.IsRibbonFunctor F θ θ' := by
  let _ := toOtherRibbonCategory θ h
  let _ := toOtherRibbonCategory θ' h'
  constructor
  · exact fun hF => ⟨{ m with braided := hF.map_braiding }, rfl, h, h', hF.map_twist⟩
  · rintro ⟨b, rfl, -, -, hF⟩
    exact ⟨b.braided, hF⟩

end SharedLemmasB
