import Canon.Published5.LocalModules.RibbonCategory

/-!
# Duals in the ribbon category of local modules

In the ribbon category of local modules over a rigid algebra `A` of a ribbon category `C`, the dual
of a module `M` is the dual `M^*` of its underlying object.  The pairing `M^* ⊗_A M ⟶ A` is the only
module map that a projection of `A` onto the unit object turns into the pairing of `C`
(`Published5.LocalModules.eq_evaluation_iff`).
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj TensorCat

namespace Published5.LocalModules

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The duality of local modules extends the duality of `C`.**  Let `M` be an object of the ribbon
category of local modules over `A`, and let `e : A ⟶ 𝟙` be a map of `C` with `η ≫ e = 𝟙`.  A module
map `t : M^* ⊗_A M ⟶ A` is the pairing of `M^*` with `M` if and only if the composite
`M^* ⊗ M ⟶ M^* ⊗_A M ⟶ A ⟶ 𝟙` of the quotient map, `t` and `e` is the pairing of `C`. -/
theorem eq_evaluation_iff (h : IsRigidAlgebra k θ A) (hA : θ.hom.app A = 𝟙 A)
    (M : (ribbonCategory h hA).Obj)
    (t : (Mᘁ : (ribbonCategory h hA).Obj) ⊗ M ⟶ 𝟙_ (ribbonCategory h hA).Obj) {e : A ⟶ 𝟙_ C}
    (he : η[A] ≫ e = 𝟙 (𝟙_ C)) :
    t = ε_ M (Mᘁ : (ribbonCategory h hA).Obj) ↔
      LocalMod.tensorπ (Mᘁ : (ribbonCategory h hA).Obj) M ≫ t.1 ≫ e = ε_ M.X (M.Xᘁ : C) := by
  have h1 := (LocalMod.exists_exactPairing h hA M).choose_spec e he
  refine ⟨fun ht => ht ▸ h1, fun ht => ?_⟩
  have h2 : ∀ (N L : LocalMod A) (a b : (N ⊗ L).X ⟶ 𝟙_ C),
      LocalMod.tensorπ N L ≫ a = LocalMod.tensorπ N L ≫ b → a = b :=
    fun _ _ _ _ hab => (cancel_epi _).1 hab
  have h3 := ht.trans h1.symm
  rw [LocalMod.eq_counit h he] at h3
  exact LocalMod.eq_of_comp_counit (LocalMod.eq_zero_of_comp_counit h)
    (h2 (LocalMod.dual h hA M) M _ _ h3)

end Published5.LocalModules
