import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.TensorCat.ProdBraided

/-!
# The first variable of a functor that is braided for the product braiding

Let `T : M × K ⥤ P` be a monoidal functor that is braided for the direct product braiding, and
`ι : B ⥤ M` a braided functor.  Then `c ↦ T (ι c, 𝟙)` is a braided functor from `B` to `P`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]
  {K : Type u₃} [Category.{v₃} K] [MonoidalCategory K] [BraidedCategory K]
  {P : Type u₄} [Category.{v₄} P] [MonoidalCategory P] [BraidedCategory P]

/-- For a braided functor `ι : B ⥤ M` and a monoidal functor `T : M × K ⥤ P` that is braided
for the product braiding, the monoidal functor `c ↦ T (ι c, 𝟙)` is braided. -/
@[instance_reducible]
def prodConstCompBraided (ι : B ⥤ M) [ι.Braided] (T : M × K ⥤ P) [T.Monoidal]
    (hT : IsProdBraided T) :
    letI := Functor.constUnitMonoidalB B (D := K)
    (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).Braided :=
  letI := Functor.constUnitMonoidalB B (D := K)
  { toMonoidal := inferInstance
    braided := fun X Y => by
      have key : μ (Functor.prod' ι ((Functor.const B).obj (𝟙_ K))) X Y ≫
          (Functor.prod' ι ((Functor.const B).obj (𝟙_ K))).map (β_ X Y).hom =
          Prod.mkHom (β_ (ι.obj X) (ι.obj Y)).hom (β_ (𝟙_ K) (𝟙_ K)).hom ≫
            μ (Functor.prod' ι ((Functor.const B).obj (𝟙_ K))) Y X := by
        ext
        · simp
        · simp only [CategoryTheory.prod_comp_snd, Functor.prod'_μ_snd, Functor.prod'_map,
            Functor.const_obj_map, Prod.mkHom, braiding_tensorUnit_left]
          change (λ_ (𝟙_ K)).hom ≫ 𝟙 (𝟙_ K) =
            ((λ_ (𝟙_ K)).hom ≫ (ρ_ (𝟙_ K)).inv) ≫ (λ_ (𝟙_ K)).hom
          rw [unitors_equal, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
        ← T.map_comp, key, T.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      exact hT (ι.obj X) (ι.obj Y) (𝟙_ K) (𝟙_ K) }

end TensorCat
