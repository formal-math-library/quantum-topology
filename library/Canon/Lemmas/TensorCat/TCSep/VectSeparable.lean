/-
Finite-dimensional vector spaces over a perfect field form a separable tensor category.
-/
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Separable
import Canon.TensorCat.TC.Vect

/-!
# Vector spaces are separable

Over a perfect field `k` the finite tensor category of finite-dimensional vector spaces is a
separable tensor category: it is a multifusion category, and its Drinfeld centre is equivalent
to the category itself, because the unit object detects morphisms out of tensor products.

* `TensorCat.FinTensorCat.isSeparable_vect`: the statement.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

/-- Over a perfect field the finite tensor category of finite-dimensional vector spaces is
separable. -/
theorem FinTensorCat.isSeparable_vect [PerfectField k] :
    IsSeparable k (FinTensorCat.vect k).carrier := by
  have hm : IsMultifusion k (FGModuleCat.{w} k) := fgModuleCat_isMultifusion
  have : IsSemisimple (FGModuleCat.{w} k) := hm.toIsSemisimple
  exact ⟨‹PerfectField k›, hm, inferInstance, inferInstance, inferInstance,
    DrinfeldCenter.isInherited k _,
    @IsSemisimple.of_isEquivalence (FGModuleCat.{w} k) _ _ (DrinfeldCenter (FGModuleCat.{w} k))
      _ _ (Center.ofBraided _) (isEquivalence_ofBraided (unitDetects_fgModuleCat k)) _⟩

end TensorCat
