import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.MultiplicativeBundle

/-!
# The monoid of isomorphism classes of sheaves

Isomorphism classes of quasi-coherent sheaves form a commutative monoid under the tensor product.
Pullback is a homomorphism, and the classes of line bundles form a subgroup of the units.

See more: Lurie, *Higher algebra*, Section 7.2.1.

## Main definitions and results

* `DerivedGeometry.Prestack.SheafClasses Y`, `DerivedGeometry.Prestack.sheafClass`;
* `DerivedGeometry.Prestack.pullbackClass f`: pullback of classes;
* `DerivedGeometry.Prestack.IsLineBundle.exists_sheafClass_zpow`: powers of line bundles.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack
open PerfectStacks

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The tensor structure of sheaves is symmetric monoidal. -/
theorem isSymmetricMonoidal_qcoh (Y : Prestack k) : IsSymmetricMonoidal (qcohProj Y) :=
  have := quasicategory_dgAlgebra k
  isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y

/-- The monoid of isomorphism classes of sheaves. -/
@[reducible] def SheafClasses (Y : Prestack k) :=
  Skeleton (HomotopyQCoh Y (isSymmetricMonoidal_qcoh Y))

variable {Y Y' Y'' : Prestack k}

/-- Objects have one class exactly when they are isomorphic. -/
theorem toSkeleton_eq_toSkeleton_iff {C : Type*} [Category C] {A B : C} :
    toSkeleton A = toSkeleton B ↔ Nonempty (A ≅ B) :=
  Quotient.eq (r := isIsomorphicSetoid C)

/-- The class of a sheaf. -/
@[reducible] def sheafClass (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : SheafClasses Y :=
  toSkeleton (homotopyClass (isSymmetricMonoidal_qcoh Y) x)

/-- Sheaves have one class exactly when they are isomorphic. -/
theorem sheafClass_eq_iff {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    sheafClass x = sheafClass y ↔ Nonempty (hoObj x ≅ hoObj y) :=
  toSkeleton_eq_toSkeleton_iff.trans (nonempty_hoObj_iso_iff _).symm

/-- Every class is that of a sheaf. -/
theorem exists_sheafClass_eq (c : SheafClasses Y) : ∃ x, sheafClass x = c := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep c
  obtain ⟨x, hx⟩ := exists_homotopyClass_iso (isSymmetricMonoidal_qcoh Y) A
  exact ⟨x, Quotient.sound hx⟩

/-- A class is a product exactly when the sheaf is the tensor product. -/
theorem sheafClass_eq_mul_iff {x y t : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    sheafClass t = sheafClass x * sheafClass y ↔
      Nonempty (homotopyClass (isSymmetricMonoidal_qcoh Y) t ≅
        homotopyClass (isSymmetricMonoidal_qcoh Y) x ⊗
          homotopyClass (isSymmetricMonoidal_qcoh Y) y) := by
  rw [← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_toSkeleton_iff

/-- A product of classes is one exactly when the tensor product is a unit. -/
theorem sheafClass_mul_eq_one_iff {x y : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    sheafClass x * sheafClass y = 1 ↔
      Nonempty (homotopyClass (isSymmetricMonoidal_qcoh Y) x ⊗
        homotopyClass (isSymmetricMonoidal_qcoh Y) y ≅ 𝟙_ _) := by
  rw [← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_toSkeleton_iff

/-- Sheaves of one class pull back to sheaves of one class. -/
theorem sheafClass_pullback_congr (f : Y ⟶ Y') {x y : (QCoh Y' : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x = sheafClass y) :
    sheafClass ((underlyingPullback f).app (op ⦋0⦌) x) =
      sheafClass ((underlyingPullback f).app (op ⦋0⦌) y) :=
  sheafClass_eq_iff.2 (ZeroOnPoint.map_iso (underlyingPullback f) (sheafClass_eq_iff.1 h))

/-- The pullback of a class. -/
def pullbackClassFun (f : Y ⟶ Y') (c : SheafClasses Y') : SheafClasses Y :=
  sheafClass ((underlyingPullback f).app (op ⦋0⦌) (exists_sheafClass_eq c).choose)

theorem pullbackClassFun_sheafClass (f : Y ⟶ Y') (x : (QCoh Y' : SSet.{u + 1}) _⦋0⦌) :
    pullbackClassFun f (sheafClass x) = sheafClass ((underlyingPullback f).app (op ⦋0⦌) x) :=
  sheafClass_pullback_congr f (exists_sheafClass_eq _).choose_spec

/-- Pullback of classes is multiplicative. -/
def pullbackClass (f : Y ⟶ Y') : SheafClasses Y' →* SheafClasses Y where
  toFun := pullbackClassFun f
  map_one' := by
    have := quasicategory_dgAlgebra k
    obtain ⟨x, hx⟩ := exists_sheafClass_eq (1 : SheafClasses Y')
    rw [← hx, pullbackClassFun_sheafClass]
    have h := (isTensorOf_nil_iff (isSymmetricMonoidal_qcoh Y')).2
      (toSkeleton_eq_toSkeleton_iff.1 hx)
    have h' := isTensorOf_underlyingPullback f (M := fun i : Fin 0 => i.elim0) (t := x)
      (by convert h using 1)
    exact toSkeleton_eq_toSkeleton_iff.2 ((isTensorOf_nil_iff (isSymmetricMonoidal_qcoh Y)).1
      (by convert h' using 1))
  map_mul' c d := by
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq d
    obtain ⟨t, ht⟩ := exists_sheafClass_eq (sheafClass x * sheafClass y)
    rw [← ht, pullbackClassFun_sheafClass, pullbackClassFun_sheafClass,
      pullbackClassFun_sheafClass, sheafClass_eq_mul_iff]
    obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 ht
    exact nonempty_homotopyClass_pullback_iso_tensor _ _ f i

/-- Pullback of the class of a sheaf. -/
theorem pullbackClass_sheafClass (f : Y ⟶ Y') (x : (QCoh Y' : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass f (sheafClass x) = sheafClass ((underlyingPullback f).app (op ⦋0⦌) x) :=
  pullbackClassFun_sheafClass f x

/-- Pullback of classes along composites. -/
theorem pullbackClass_pullbackClass (f : Y ⟶ Y') (g : Y' ⟶ Y'') (c : SheafClasses Y'') :
    pullbackClass f (pullbackClass g c) = pullbackClass (f ≫ g) c := by
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass,
    underlyingPullback_underlyingPullback]

/-- A line bundle is a connective sheaf whose class has the class of a connective inverse. -/
theorem isLineBundle_iff_sheafClass {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsLineBundle Y L ↔ IsConnectiveSheaf Y L ∧
      ∃ L', IsConnectiveSheaf Y L' ∧ sheafClass L * sheafClass L' = 1 :=
  (isLineBundle_iff (isSymmetricMonoidal_qcoh Y)).trans (and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => sheafClass_mul_eq_one_iff.symm)

/-- **The integral powers of the class of a line bundle are classes of line bundles.** -/
theorem IsLineBundle.exists_sheafClass_zpow {L : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hL : IsLineBundle Y L) :
    ∃ g : (SheafClasses Y)ˣ, Units.val g = sheafClass L ∧
      ∀ n : ℤ, ∃ M, IsLineBundle Y M ∧ sheafClass M = Units.val (g ^ n) := by
  obtain ⟨hc, L', hc', h⟩ := isLineBundle_iff_sheafClass.1 hL
  let g : (SheafClasses Y)ˣ := ⟨sheafClass L, sheafClass L', h, (mul_comm _ _).trans h⟩
  have hmul : ∀ {M M'}, IsLineBundle Y M → IsLineBundle Y M' →
      ∀ {c c' : SheafClasses Y}, sheafClass M = c → sheafClass M' = c' →
        ∃ T, IsLineBundle Y T ∧ sheafClass T = c * c' := by
    intro M M' hM hM' c c' e e'
    obtain ⟨T, hT⟩ := exists_sheafClass_eq (sheafClass M * sheafClass M')
    obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hT
    exact ⟨T, hM.of_iso_tensor _ hM' i, hT.trans (congrArg₂ (· * ·) e e')⟩
  have hL' : IsLineBundle Y L' :=
    isLineBundle_iff_sheafClass.2 ⟨hc', L, hc, (mul_comm _ _).trans h⟩
  refine ⟨g, rfl, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero =>
    obtain ⟨T, hT, hT'⟩ := hmul hL hL' rfl rfl
    exact ⟨T, hT, hT'.trans h⟩
  | succ n ih =>
    obtain ⟨M, hM, hM'⟩ := ih
    obtain ⟨T, hT, hT'⟩ := hmul hM hL hM' rfl
    exact ⟨T, hT, by rw [hT', zpow_add_one, Units.val_mul]⟩
  | pred n ih =>
    obtain ⟨M, hM, hM'⟩ := ih
    obtain ⟨T, hT, hT'⟩ := hmul hM hL' hM' rfl
    exact ⟨T, hT, by rw [hT', zpow_sub_one, Units.val_mul]; rfl⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
