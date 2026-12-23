/-
A presentation of a product of semisimple finite tensor categories is a Deligne product.
-/
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.KongZheng.ProductCentre.Diagonal
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# Presentations of products of semisimple tensor categories

* `TensorCat.FinTensorCat.isMultifusion_of_isSemisimple`: a semisimple finite tensor category is
  multifusion.
* `TensorCat.FinTensorCat.Product.isDeligneProduct`: for semisimple finite tensor categories over
  an algebraically closed field, a presentation of `E` as `C ⊠ D` exhibits `E` as their Deligne
  product.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat.FinTensorCat

variable {k : Type w} [Field k]

/-- A semisimple finite tensor category is multifusion. -/
theorem isMultifusion_of_isSemisimple (C : FinTensorCat.{w, v, u} k) [h : IsSemisimple C.carrier] :
    IsMultifusion k C.carrier :=
  { C.isFiniteAbelian, h with
    rigid := C.rigid
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance }

variable [IsAlgClosed k] {C D E : FinTensorCat.{w, v, v + 1} k}

/-- A presentation of `E` as the product of two semisimple finite tensor categories exhibits `E`
as their Deligne product. -/
theorem Product.isDeligneProduct (T : Product C D E) [IsSemisimple C.carrier]
    [IsSemisimple D.carrier] : IsDeligneProduct k T.functor := by
  have := C.isMultifusion_of_isSemisimple
  have := D.isMultifusion_of_isSemisimple
  have := T.isSemisimple
  have := E.isMultifusion_of_isSemisimple
  refine IsKaroubiDeligneProduct.isDeligneProduct ⟨?_, ?_, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · exact IsLocallyFinite.hasFiniteBiproducts k E.carrier
  · let _ := IsLocallyFinite.toAbelian k E.carrier
    infer_instance
  · obtain ⟨e, he⟩ := T.isDeligneTensorProduct.exists_linearEquiv_hom X X' Y Y'
    refine ⟨e, fun f g => ?_⟩
    rw [he]
    change T.functor.map (Prod.mkHom f (𝟙 Y)) ≫ T.functor.map (Prod.mkHom (𝟙 X') g) = _
    rw [← T.functor.map_comp]
    simp
  · obtain ⟨X, Y, π, hπ⟩ := T.isDeligneTensorProduct.exists_epi Z
    obtain ⟨⟨s, hs⟩⟩ := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k π
    exact ⟨1, fun _ => X, fun _ => Y, fun _ => s, fun _ => π, by simpa using hs⟩

end TensorCat.FinTensorCat
