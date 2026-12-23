import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Twist
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours

/-!
# Tensoring with a class of sheaves

The functors `O ⊗ -` on the homotopy category of sheaves depend, up to isomorphism, only on the
class of `O`.  They multiply as the classes do and commute with pullback.

## Main definitions and results

* `SatakeTheory.Tori.tensorClass c`: tensoring with a sheaf of class `c`, with
  `SatakeTheory.Tori.nonempty_tensorClass_mul_iso` and
  `SatakeTheory.Tori.nonempty_tensorClass_comp_sheafPullback_iso`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1 LanglandsTheory

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X Y D : Prestack k}

/-- Tensoring with a sheaf of a class. -/
def tensorClass (c : SheafClasses Y) : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Y) :=
  have := quasicategory_dgAlgebra k
  twist (exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y)).choose
      (exists_sheafClass_eq c).choose

/-- Tensoring with any sheaf of the class. -/
theorem nonempty_twist_iso_tensorClass [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {T : (QCoh Y : SSet.{u + 1}) ⊗ (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Y).IsTensorProduct T) (K : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (twist T K ≅ tensorClass (sheafClass K)) := by
  obtain ⟨i⟩ := nonempty_twist_comp_sheafPullback_iso hq (𝟙 Y) hT
    (exists_tensorProduct _).choose_spec
    (K' := (exists_sheafClass_eq (sheafClass K)).choose)
    ((exists_sheafClass_eq (sheafClass K)).choose_spec.trans (by
      rw [pullbackClass_sheafClass, underlyingPullback_id]; rfl))
  rw [sheafPullback_id] at i
  exact ⟨i⟩

/-- Tensoring in the monoidal homotopy category is tensoring with the class. -/
theorem nonempty_toSheafColours_comp_tensorRight_iso (o : sheafColours Y) :
    Nonempty (toSheafColours Y ⋙ tensorRight o ≅
      tensorClass (toSkeleton o) ⋙ toSheafColours Y) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨b, hb⟩ := exists_fibreObj_eq (sheafTensor Y) o.1 o.2
  obtain rfl : o = objColour b := Subtype.ext hb.symm
  obtain ⟨T, hT⟩ := exists_tensorProduct (sheafTensor Y)
  obtain ⟨i⟩ := nonempty_tensorRight_iso (C := sheafTensor Y) hT b
  obtain ⟨j⟩ := nonempty_twist_iso_tensorClass hq hT b
  exact ⟨i ≪≫ Functor.isoWhiskerRight j _⟩

/-- **Tensoring commutes with pullback.** -/
theorem nonempty_tensorClass_comp_sheafPullback_iso (f : X ⟶ Y) (c : SheafClasses Y) :
    Nonempty (tensorClass c ⋙ sheafPullback f ≅
      sheafPullback f ⋙ tensorClass (pullbackClass f c)) :=
  have := quasicategory_dgAlgebra k
  nonempty_twist_comp_sheafPullback_iso (isCoCartesianFamily_moduleFamilyProj k) f
    (exists_tensorProduct _).choose_spec
    (exists_tensorProduct _).choose_spec
    ((exists_sheafClass_eq _).choose_spec.trans
      (congrArg (pullbackClass f) (exists_sheafClass_eq c).choose_spec.symm))

/-- **Tensoring with two classes** is tensoring with their product. -/
theorem nonempty_tensorClass_mul_iso (c d : SheafClasses Y) :
    Nonempty (tensorClass c ⋙ tensorClass d ≅ tensorClass (c * d)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  obtain ⟨e⟩ := sheafClass_eq_mul_iff.1 ((exists_sheafClass_eq (c * d)).choose_spec.trans
    (congrArg₂ (· * ·) (exists_sheafClass_eq c).choose_spec.symm
      (exists_sheafClass_eq d).choose_spec.symm))
  obtain ⟨i⟩ := (areNaturallyEquivalent_tensor_const_mul (C := qcohMonoidal hq Y)
    (exists_tensorProduct _).choose_spec e.symm).nonempty_iso_hoFunctor
  exact ⟨eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm ≪≫ i⟩

/-- Tensoring with an invertible class comes from an equivalence of infinity-categories. -/
theorem exists_tensorClass_eq (c : (SheafClasses Y)ˣ) :
    ∃ f : (QCoh Y : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}),
      InfinityCat.IsEquivalence f ∧
        tensorClass (c : SheafClasses Y) = (hoFunctor.map f).toFunctor := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨y, hy⟩ := exists_sheafClass_eq ((c⁻¹ : (SheafClasses Y)ˣ) : SheafClasses Y)
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 ((congrArg₂ (· * ·)
    (exists_sheafClass_eq (c : SheafClasses Y)).choose_spec hy).trans c.mul_inv)
  exact ⟨_, LanglandsSpectral.RankOne.isEquivalence_tensor_const (C := qcohMonoidal hq Y)
    (exists_tensorProduct _).choose_spec e, rfl⟩

/-- Tensoring with an invertible class is an equivalence. -/
instance isEquivalence_tensorClass (c : (SheafClasses Y)ˣ) :
    (tensorClass (c : SheafClasses Y)).IsEquivalence := by
  obtain ⟨f, hf, e⟩ := exists_tensorClass_eq c
  rw [e]
  exact isEquivalence_hoFunctor_map hf

/-- Tensoring with the class of the structure sheaf is the identity. -/
theorem nonempty_tensorClass_one_iso : Nonempty (tensorClass (1 : SheafClasses Y) ≅ 𝟭 _) := by
  obtain ⟨i⟩ := nonempty_tensorClass_mul_iso (1 : SheafClasses Y) 1
  rw [mul_one] at i
  have : (tensorClass (1 : SheafClasses Y)).IsEquivalence :=
    isEquivalence_tensorClass (1 : (SheafClasses Y)ˣ)
  let E := (tensorClass (1 : SheafClasses Y)).asEquivalence
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i E.inverse ≪≫ E.unitIso.symm⟩

end SatakeTheory.Tori

end
