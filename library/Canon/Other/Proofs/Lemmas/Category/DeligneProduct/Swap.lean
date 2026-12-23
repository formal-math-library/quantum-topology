import Canon.Other.Proofs.Category.Modular.DeligneProduct
import Mathlib.CategoryTheory.Products.Basic

/-!
# Exchanging the factors of a Deligne product

If a functor of pairs exhibits a Deligne product, so does the functor with the two arguments
exchanged, and likewise for ribbon categories.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {P : Type u₃} [Category.{v₃} P]

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D]

/-- The exchange of factors as a monoidal functor, with identities as structure maps. -/
@[instance_reducible]
def swapMonoidal : (CategoryTheory.Prod.swap C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left _ _ := by ext <;> simp
      μIso_hom_natural_right _ _ := by ext <;> simp
      associativity _ _ _ := by ext <;> simp
      left_unitality _ := by ext <;> simp
      right_unitality _ := by ext <;> simp }

end Monoidal

attribute [local instance] swapMonoidal

variable [Abelian C] [Linear k C] [Abelian D] [Linear k D] [Abelian P] [Linear k P]

/-- The exchanged functor of a Deligne product is a Deligne product. -/
theorem IsDeligneProduct.swap {G : C × D ⥤ P} (h : IsDeligneProduct k (Functor.curry.obj G)) :
    IsDeligneProduct k (Functor.curry.obj (CategoryTheory.Prod.swap D C ⋙ G)) where
  isRightExactBilinear :=
    ⟨fun Y => h.isRightExactBilinear.rightExactLinear_right Y,
      fun X => h.isRightExactBilinear.rightExactLinear_left X⟩
  exists_iso A _ _ _ F hF := by
    obtain ⟨G₀, hG₀, ⟨α⟩⟩ := h.exists_iso A F.flip
      ⟨fun X => hF.rightExactLinear_right X, fun Y => hF.rightExactLinear_left Y⟩
    exact ⟨G₀, hG₀, ⟨NatIso.ofComponents
      (fun Y => NatIso.ofComponents (fun X => (α.app X).app Y)
        fun f => congr_app (α.hom.naturality f) Y)
      fun {Y Y'} g => NatTrans.ext <| funext fun X => (α.hom.app X).naturality g⟩⟩
  map_bijective A _ _ _ H H' hH hH' := by
    refine ⟨fun η η' e => (h.map_bijective A H H' hH hH').1 ?_, fun t => ?_⟩
    · exact NatTrans.ext <| funext fun X => NatTrans.ext <| funext fun Y =>
        congr_app (congr_app e Y) X
    · obtain ⟨η, hη⟩ := (h.map_bijective A H H' hH hH').2
        { app := fun X =>
            { app := fun Y => (t.app Y).app X
              naturality := fun _ _ g => congr_app (t.naturality g) X }
          naturality := fun _ _ f => NatTrans.ext <| funext fun Y => (t.app Y).naturality f }
      exact ⟨η, NatTrans.ext <| funext fun Y => NatTrans.ext <| funext fun X =>
        congr_app (congr_app hη X) Y⟩

/-- The exchanged functor of a ribbon Deligne product is a ribbon Deligne product. -/
theorem IsRibbonDeligneProduct.swap [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
    [BraidedCategory D] [RibbonCategory D] [MonoidalCategory P] [MonoidalPreadditive P]
    [MonoidalLinear k P] [RigidCategory P] [BraidedCategory P] [RibbonCategory P]
    {G : C × D ⥤ P} [G.Monoidal] (h : IsRibbonDeligneProduct k G) :
    IsRibbonDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ G) where
  isDeligneProduct := h.isDeligneProduct.swap
  map_braiding X Y := by
    have e : ∀ A B : D × C, μ (CategoryTheory.Prod.swap D C ⋙ G) A B = μ G A.swap B.swap :=
        fun A B =>
      (congrArg (μ G A.swap B.swap ≫ ·) (G.map_id _)).trans (Category.comp_id _)
    rw [e, e]
    exact h.map_braiding X.swap Y.swap
  map_twist X := h.map_twist X.swap
  isTensorCategory_left := h.isTensorCategory_right
  isTensorCategory_right := h.isTensorCategory_left
  isTensorCategory_target := h.isTensorCategory_target

end Canon
