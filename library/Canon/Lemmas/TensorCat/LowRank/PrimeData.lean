import Canon.TensorCat.Prime
import Canon.Lemmas.LowRank.PrimeData
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.FusionSubcategory

/-!
# The numbers of a prime modular category are prime data

Let `C` be a prime modular category over an algebraically closed field.  A set of classes of
simple objects that contains the class of the unit object and is closed under the fusion rule
spans a fusion subcategory, which is a modular subcategory exactly when the block of the
`S`-matrix on the set is invertible.  So the fusion rule and the `S`-matrix of `C` are prime
data in the sense of `ModularData.IsPrimeData`.

* `TensorCat.IsPrimeModular.forall_eq_unit_or_forall_mem`: a set of classes closed under fusion
  with an invertible block of the `S`-matrix is the class of the unit object or everything.
* `TensorCat.IsPrimeModular.isPrimeData`: the same, as `ModularData.IsPrimeData`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- In a prime modular category over an algebraically closed field, a set of classes of simple
objects that contains the class of the unit object, contains every class occurring in the
product of two of its classes, and on which the block of the `S`-matrix is invertible consists
of the class of the unit object alone or of all classes. -/
theorem IsPrimeModular.forall_eq_unit_or_forall_mem [DecidableEq (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPrimeModular k θ) (K : Finset (SimpleClass C))
    (h1 : SimpleClass.unit k C ∈ K)
    (hK : ∀ i j l : SimpleClass C, i ∈ K → j ∈ K → fusionCoeff k i.out j.out l.out ≠ 0 →
      l ∈ K)
    (hdet : IsUnit (Matrix.of fun a b : K => sMatrix k θ a b).det) :
    (∀ a ∈ K, a = SimpleClass.unit k C) ∨ ∀ a, a ∈ K := by
  have hP : IsThickMonoidal (ofSimpleClasses (K : Set (SimpleClass C))) :=
    isThickMonoidal_ofSimpleClasses k _ h1 hK
  have hdual : ∀ X : C, ofSimpleClasses (K : Set (SimpleClass C)) X →
      ofSimpleClasses (K : Set (SimpleClass C)) Xᘁ := fun X hX =>
    IsThickMonoidal.prop_rightDual k _ hX
  have hmem : ∀ a, a ∈ K ↔ ofSimpleClasses (K : Set (SimpleClass C)) a.out := fun a =>
    (ofSimpleClasses_out_iff k _ a).symm
  have hmod : IsModularSubcategory k θ (ofSimpleClasses (K : Set (SimpleClass C))) :=
    (isModularSubcategory_iff_isUnit_det k θ _ hdual hθ.1.1 K hmem).mpr hdet
  rcases hθ.2.2 _ hmod with h | h
  · left
    intro a ha
    obtain ⟨e⟩ := h a.out ((hmem a).mp ha) inferInstance
    obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e'.symm⟩
  · right
    intro a
    exact (hmem a).mpr (h a.out)

/-- The fusion rule and the `S`-matrix of a prime modular category over an algebraically closed
field are prime data. -/
theorem IsPrimeModular.isPrimeData [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsPrimeModular k θ) :
    ModularData.IsPrimeData (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (SimpleClass.unit k C) (sMatrix k θ) :=
  fun K h1 hK hdet => hθ.forall_eq_unit_or_forall_mem k K h1 hK hdet

end TensorCat
