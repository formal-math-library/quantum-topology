/-
The tensor ideals of the Temperley–Lieb category are those of a linear monoidal category.
-/
import Canon.Lemmas.TemperleyLieb.Monoidal
import Canon.TemperleyLieb.TensorIdeal
import Canon.TensorCat.TensorIdeal

/-!
# Tensor ideals of the Temperley–Lieb category as a linear monoidal category

Over a field the Temperley–Lieb category is a linear monoidal category, and its tensor ideals in
the sense of `TemperleyLiebB.TensorIdeal` are the tensor ideals of this linear monoidal category.
-/

namespace TemperleyLiebB

/-- Over a field, a `TemperleyLiebB.TensorIdeal` is a tensor ideal of the linear monoidal category
`TLCat k δ`: there is a bijection between the two that keeps the subspaces of morphisms. -/
theorem exists_equiv_linearMonoidal_tensorIdeal {k : Type*} [Field k] {δ : k} :
    ∃ e : TemperleyLiebB.TensorIdeal k δ ≃ CategoryTheory.TensorIdeal k (TLCat k δ),
      ∀ I a b, (e I).hom a b = I.hom a b :=
  ⟨{ toFun I := ⟨I.hom, fun h v w => I.comp_mem h v w, fun h u => I.tensor_mem h u⟩
     invFun J := ⟨J.hom, fun h v w => J.comp_mem h v w, fun h u => J.tensor_mem h u⟩ },
    fun _ _ _ => rfl⟩

end TemperleyLiebB
