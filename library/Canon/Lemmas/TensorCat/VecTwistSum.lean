/-
Sums over the simple objects of finite-dimensional vector spaces of functions of the twist
and the dimension.
-/
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecTensor

/-!
# Sums over the simple objects of finite-dimensional vector spaces

The category of finite-dimensional vector spaces over a field with the trivial twist has one
class of simple objects, of twist `1` and dimension `1`: a sum over the classes of simple
objects of a function `F` of the twist and the dimension is `F 1 1`
(`TensorCat.fgModuleCat_finsum_simpleClass_refl`).
-/

universe u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type u) [Field k]

/-- A sum over the classes of simple objects of finite-dimensional vector spaces with the
trivial twist has one term, with twist `1` and dimension `1`. -/
theorem fgModuleCat_finsum_simpleClass_refl {M : Type*} [AddCommMonoid M] (F : k → k → M) :
    ∑ᶠ a : SimpleClass (FGModuleCat.{u} k),
        F (twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out)
          (ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out) = F 1 1 := by
  have : Simple (𝟙_ (FGModuleCat.{u} k)) := fgModuleCat_simple_field
  have ht : IsTwist (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
    (fgModuleCat_isModular_refl k).1.2.1
  rw [finsum_twistScalar_ribbonScalarDim_eq_sum_of_complete k
    (fun _ : Unit => 𝟙_ (FGModuleCat.{u} k)) (fun _ _ _ => rfl)
    (fun X _ => ⟨(), fgModuleCat_simple_iso X⟩)]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [ht.twistScalar_unit k (fgModuleCat_id_unit_ne_zero k),
    ht.ribbonScalarDim_unit k (fgModuleCat_id_unit_ne_zero k)]

end TensorCat
