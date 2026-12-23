import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.TensorCat.UnitaryTransport
import Canon.ModularExtension.Basic
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# A unitary structure on the Drinfeld centre from a centre extension

Let `(M, ι)` be a modular extension of `B` and `F : Z(B) ⥤ M` a `ℂ`-linear braided monoidal
equivalence from the Drinfeld centre of `B`, with unitary unit and tensor isomorphisms, that
carries the canonical embedding `ι₀ : B ⥤ Z(B)` to `ι`.  The dagger of `M` transported along
`F` makes `Z(B)` a unitary modular category, `ι₀` is a minimal extension, and `F` is a unitary
braided equivalence of modular extensions from `(Z(B), ι₀)` to `(M, ι)`.  So `(M, ι)` has the
class of the modular extension `(Z(B), ι₀)` of Lan, Kong and Wen (Example 4.7) in `Mext B`.

## Main results

* `TensorCat.ModularExtension.isMinimalExtension_ofBraided_of_equivalence`: the canonical
  embedding of `B` in its Drinfeld centre is a minimal extension.
* `TensorCat.ModularExtension.isUnitaryModular_drinfeldCenter_transport`: the centre with the
  transported dagger is a unitary modular category.
* `TensorCat.ModularExtension.exists_mk_eq_mk_drinfeldCenter`: the class of `(M, ι)` in
  `Mext B` is the class of `(Z(B), ι₀)`, for the transported unitary structure of the centre.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace ModularExtension

section

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] (E : ModularExtension B)
  (F : DrinfeldCenter B ⥤ E.carrier) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]

/-- If a `ℂ`-linear braided equivalence from the Drinfeld centre of `B` to a modular extension
`(M, ι)` of `B` carries the canonical embedding `ι₀` to `ι`, then `ι₀` is a minimal
extension. -/
theorem isMinimalExtension_ofBraided_of_equivalence
    (e : DrinfeldCenter.ofBraided B ⋙ F ≅ E.ι) :
    IsMinimalExtension (DrinfeldCenter.ofBraided B) := by
  let eF := F.asEquivalence
  let _ : eF.functor.Braided := ‹F.Braided›
  let _ := inverseBraided eF
  have : eF.functor.Additive := ‹F.Additive›
  have : eF.functor.Linear ℂ := ‹F.Linear ℂ›
  exact (E.isMinimalExtension.comp_equivalence eF.inverse).of_iso
    (Functor.isoWhiskerRight e.symm eF.inverse ≪≫
      Functor.associator (DrinfeldCenter.ofBraided B) eF.functor eF.inverse ≪≫
      Functor.isoWhiskerLeft (DrinfeldCenter.ofBraided B) eF.unitIso.symm ≪≫
      (DrinfeldCenter.ofBraided B).rightUnitor)

/-- If the unit and tensor isomorphisms of a `ℂ`-linear braided equivalence `F` from the
Drinfeld centre of `B` to a modular extension of `B` are unitary, the centre with the dagger
transported along `F` is a unitary modular category. -/
theorem isUnitaryModular_drinfeldCenter_transport [IsFusion ℂ (DrinfeldCenter B)]
    (hε : dagger (ε F) = η F) (hμ : ∀ X Y : DrinfeldCenter B, dagger (μ F X Y) = δ F X Y) :
    @IsUnitaryModular (DrinfeldCenter B) _ _ _ _ _ _ (DaggerCategory.transport F) :=
  IsUnitaryModular.transport F hε hμ

end

section Class

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] (E : ModularExtension B)
  (F : DrinfeldCenter B ⥤ E.carrier) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]

/-- Example 4.7 of Lan, Kong and Wen, from a unitary centre extension: if a `ℂ`-linear braided
equivalence `F` from the Drinfeld centre of `B` to a modular extension `(M, ι)` of `B` has
unitary unit and tensor isomorphisms and carries the canonical embedding `ι₀` to `ι` up to a
monoidal natural isomorphism, then for the dagger transported along `F` the centre is a
unitary modular category, `(Z(B), ι₀)` is a modular extension of `B`, and `(M, ι)` has its
class in `Mext B`. -/
theorem exists_mk_eq_mk_drinfeldCenter
    (hε : dagger (ε F) = η F) (hμ : ∀ X Y : DrinfeldCenter B, dagger (μ F X Y) = δ F X Y)
    (e : DrinfeldCenter.ofBraided B ⋙ F ≅ E.ι) (he : NatTrans.IsMonoidal e.hom) :
    ∃ (_ : IsFusion ℂ (DrinfeldCenter B)) (_ : DaggerCategory (DrinfeldCenter B))
      (_ : IsUnitaryModular (DrinfeldCenter B))
      (h : IsMinimalExtension (DrinfeldCenter.ofBraided B)),
      Mext.mk E =
        Mext.mk (ModularExtension.mk (DrinfeldCenter B) (DrinfeldCenter.ofBraided B) h) := by
  have hmin := isMinimalExtension_ofBraided_of_equivalence E F e
  have := hmin.isFusion
  refine ⟨hmin.isFusion, DaggerCategory.transport F,
    isUnitaryModular_drinfeldCenter_transport E F hε hμ, hmin, (Quot.sound ?_).symm⟩
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance,
    fun f => map_dagger_transport F f, hε, hμ, e, he⟩

end Class

end ModularExtension

end TensorCat
