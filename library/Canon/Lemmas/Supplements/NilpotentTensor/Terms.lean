import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries
import Canon.Lemmas.Supplements.NilpotentTensor.Copies
import Canon.Lemmas.Supplements.NilpotentTensor.SimpleSubquotients
import Canon.Lemmas.TensorCat.DeligneProductPremodular

/-!
# The terms of the upper central series

The terms of the upper central series of a tensor category are tensor subcategories. They lie in the
terms of the series that is formed with tensor Serre subcategories, and have the same simple
objects. So a tensor category is nilpotent exactly when the unit object is the only simple object of
some term of either series.

## Main results

* `Supplements.NilpotentSeries.isTensorSubcategory_upperCentralTerm`
* `Supplements.NilpotentSeries.upperCentralTerm_iff_adjointSeries`
* `Supplements.NilpotentSeries.isUpperCentralNilpotent_iff_forall_simple`,
  `Supplements.NilpotentSeries.isUpperCentralNilpotent_iff_forall_simple_adjointSeries`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat ZeroObject

universe w v u

namespace Supplements.NilpotentSeries

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

namespace IsTensorSubcategory

variable {P : ObjectProperty C} (hP : IsTensorSubcategory P)

include hP
omit [Abelian C]

/-- A tensor subcategory is a monoidal subcategory. -/
theorem isMonoidal : P.IsMonoidal :=
  hP.1

/-- A tensor subcategory is closed under subobjects. -/
theorem isClosedUnderSubobjects : P.IsClosedUnderSubobjects :=
  hP.2.1

/-- A tensor subcategory is closed under quotients. -/
theorem isClosedUnderQuotients : P.IsClosedUnderQuotients :=
  hP.2.2.1

/-- A tensor subcategory is closed under finite direct sums. -/
theorem isClosedUnderFiniteProducts : P.IsClosedUnderFiniteProducts :=
  hP.2.2.2.1

/-- A tensor subcategory contains the unit object. -/
theorem prop_unit : P (𝟙_ C) :=
  hP.isMonoidal.prop_unit

/-- A tensor subcategory is closed under tensor products. -/
theorem prop_tensor (X Y : C) (hX : P X) (hY : P Y) : P (X ⊗ Y) :=
  hP.isMonoidal.prop_tensor X Y hX hY

/-- A tensor subcategory is closed under duals. -/
theorem prop_duals (X : C) (hX : P X) : P Xᘁ ∧ P (ᘁX) :=
  hP.2.2.2.2 X hX

/-- A tensor subcategory is closed under isomorphisms. -/
theorem prop_of_iso {X Y : C} (e : X ≅ Y) (hX : P X) : P Y :=
  have := hP.isClosedUnderQuotients
  P.prop_of_epi e.hom hX

end IsTensorSubcategory

/-- A class of objects that contains the unit object and is closed under tensor products, duals,
subobjects, quotients and direct sums of two objects is a tensor subcategory. -/
theorem isTensorSubcategory_of_biprod {P : ObjectProperty C} (h1 : P (𝟙_ C))
    (ht : ∀ {X Y : C}, P X → P Y → P (X ⊗ Y)) (hd : ∀ X : C, P X → P Xᘁ ∧ P (ᘁX))
    (hm : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], P Y → P X)
    (he : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y)
    (hb : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) : IsTensorSubcategory P := by
  have : P.IsClosedUnderIsomorphisms := ⟨fun e => he e.hom⟩
  have : P.ContainsZero := ⟨0, isZero_zero C, hm (0 : (0 : C) ⟶ 𝟙_ C) h1⟩
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    exact P.prop_of_iso
      (biprod.isoProd _ _ ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair p.diag)).symm ≪≫
        (limit.isLimit _).conePointUniqueUpToIso p.isLimit)
      (hb (p.prop_diag_obj ⟨WalkingPair.left⟩) (p.prop_diag_obj ⟨WalkingPair.right⟩))⟩
  exact ⟨{ prop_unit := h1, prop_tensor := fun _ _ => ht }, ⟨fun f _ => hm f⟩, ⟨fun f _ => he f⟩,
    .mk', hd⟩

/-- A tensor subcategory contains the direct sums of its objects. -/
theorem IsTensorSubcategory.prop_biproduct {P : ObjectProperty C} (hP : IsTensorSubcategory P)
    {m : ℕ} {S : Fin m → C} (hS : ∀ i, P (S i)) : P (⨁ S) :=
  have := hP.isClosedUnderFiniteProducts
  hP.prop_of_iso (biproduct.isoProduct S).symm (P.prop_product hS)

/-- A tensor subcategory contains the direct sum of two of its objects. -/
theorem IsTensorSubcategory.prop_biprod {P : ObjectProperty C} (hP : IsTensorSubcategory P)
    {X Y : C} (hX : P X) (hY : P Y) : P (X ⊞ Y) :=
  have := hP.isClosedUnderFiniteProducts
  hP.prop_of_iso (biprod.isoProd X Y).symm (P.prop_prod X Y hX hY)

/-- A tensor subcategory contains the direct sums of copies of the unit object. -/
theorem IsTensorSubcategory.prop_of_iso_biproduct_unit {P : ObjectProperty C}
    (hP : IsTensorSubcategory P) {X : C} {m : ℕ} (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) : P X :=
  hP.prop_of_iso e.symm (hP.prop_biproduct fun _ => hP.prop_unit)

/-- A tensor Serre subcategory is a tensor subcategory. -/
theorem IsTensorSubcategory.of_isSerreTensorSubcategory {P : ObjectProperty C}
    (hP : P.IsSerreTensorSubcategory) : IsTensorSubcategory P := by
  obtain ⟨_, _, h⟩ := hP
  exact isTensorSubcategory_of_biprod P.prop_unit P.prop_tensor h (fun f _ => P.prop_of_mono f)
    (fun f _ => P.prop_of_epi f) fun hX hY => P.prop_biprod hX hY

/-- The adjoint subcategory of a class of objects is a tensor subcategory. -/
theorem isTensorSubcategory_adjointOf (D : ObjectProperty C) :
    IsTensorSubcategory (adjointOf D) :=
  isTensorSubcategory_of_biprod (fun _ hP _ => hP.prop_unit)
    (fun hX hY P hP h => hP.prop_tensor _ _ (hX P hP h) (hY P hP h))
    (fun X hX => ⟨fun P hP h => (hP.prop_duals X (hX P hP h)).1,
      fun P hP h => (hP.prop_duals X (hX P hP h)).2⟩)
    (fun f _ hY P hP h => have := hP.isClosedUnderSubobjects; P.prop_of_mono f (hY P hP h))
    (fun f _ hX P hP h => have := hP.isClosedUnderQuotients; P.prop_of_epi f (hX P hP h))
    fun hX hY P hP h => hP.prop_biprod (hX P hP h) (hY P hP h)

/-- Every term of the upper central series is a tensor subcategory. -/
theorem isTensorSubcategory_upperCentralTerm :
    ∀ n : ℕ, IsTensorSubcategory (upperCentralTerm C n)
  | 0 => isTensorSubcategory_of_biprod trivial (fun _ _ => trivial) (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ => trivial
  | n + 1 => isTensorSubcategory_adjointOf (upperCentralTerm C n)

/-- The term `C⁽ⁿ⁺¹⁾` contains `X ⊗ Y` for every simple object `X` of `C⁽ⁿ⁾` and every right dual
`Y` of it. -/
theorem upperCentralTerm_succ_tensor (n : ℕ) (X Y : C) [ExactPairing X Y] (hX : Simple X)
    (hn : upperCentralTerm C n X) : upperCentralTerm C (n + 1) (X ⊗ Y) :=
  (isTensorSubcategory_upperCentralTerm (n + 1)).prop_of_iso
    (whiskerLeftIso X (rightDualIso inferInstance ‹ExactPairing X Y›)) fun _ _ h => h X hX hn

/-- The upper central series does not increase. -/
theorem upperCentralTerm_succ_le (n : ℕ) : upperCentralTerm C (n + 1) ≤ upperCentralTerm C n :=
  fun _ hY =>
    have h := isTensorSubcategory_upperCentralTerm (C := C) n
    hY _ h fun X _ hX => h.prop_tensor _ _ hX (h.prop_duals X hX).1

/-- Every term of the upper central series lies in the corresponding term of the series that is
formed with tensor Serre subcategories. -/
theorem upperCentralTerm_le_adjointSeries : ∀ n : ℕ, upperCentralTerm C n ≤ adjointSeries C n
  | 0 => le_rfl
  | n + 1 => fun _ hY Q hQ h => hY Q (.of_isSerreTensorSubcategory hQ) fun X hX hn =>
      h X hX (upperCentralTerm_le_adjointSeries n X hn)

/-- If every object has finite length, then a term of the upper central series and the corresponding
term of the series that is formed with tensor Serre subcategories have the same simple objects. -/
theorem upperCentralTerm_iff_adjointSeries (hC : ∀ X : C, HasFiniteLength X) (n : ℕ) {X : C}
    (hX : Simple X) : upperCentralTerm C n X ↔ adjointSeries C n X := by
  refine ⟨upperCentralTerm_le_adjointSeries n X, ?_⟩
  induction n generalizing X with
  | zero => exact id
  | succ n ih =>
    let _ : RigidCategory C := {}
    intro h
    obtain ⟨_, _, _, _, hd⟩ := isTensorSubcategory_upperCentralTerm (C := C) (n + 1)
    exact h (simpleSubquotientsIn (upperCentralTerm C (n + 1)))
      (isSerreTensorSubcategory_simpleSubquotientsIn hC hd)
      (fun Y hY hn S T i p _ _ _ => (upperCentralTerm C (n + 1)).prop_of_epi p <|
        (upperCentralTerm C (n + 1)).prop_of_mono i fun _ _ h => h Y hY (ih hY hn))
      (𝟙 X) (𝟙 X) inferInstance inferInstance hX

/-- If the unit object is simple, then the direct sums of copies of the unit object form a tensor
subcategory. -/
theorem isTensorSubcategory_unit_copies [Simple (𝟙_ C)] : IsTensorSubcategory fun X : C =>
    ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  let _ : RigidCategory C := {}
  have := monoidalPreadditive_of_rigid (E := C)
  isTensorSubcategory_of_biprod
    (exists_iso_copies_iff.2 ⟨Unit, inferInstance, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩)
    exists_iso_unit_copies_tensor
    (fun _ hX => ⟨exists_iso_unit_copies_rightDual hX, exists_iso_unit_copies_leftDual hX⟩)
    (fun f _ => exists_iso_copies_of_mono f) (fun f _ => exists_iso_copies_of_epi f)
    exists_iso_copies_biprod

/-- The category is nilpotent exactly when every object of some term of the upper central series is
a direct sum of copies of the unit object. -/
theorem isUpperCentralNilpotent_iff_exists_unit_copies :
    IsUpperCentralNilpotent C ↔ ∃ n : ℕ, ∀ X : C, upperCentralTerm C n X →
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  exists_congr fun n => forall_congr' fun _ => ⟨Iff.mp, fun h => ⟨h, fun ⟨_, ⟨e⟩⟩ =>
    (isTensorSubcategory_upperCentralTerm n).prop_of_iso_biproduct_unit e⟩⟩

/-- If the unit object is simple, then the category is nilpotent exactly when the unit object is the
only simple object of some term of the upper central series. -/
theorem isUpperCentralNilpotent_iff_forall_simple [Simple (𝟙_ C)] :
    IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Simple X → upperCentralTerm C n X → Nonempty (X ≅ 𝟙_ C) := by
  refine isUpperCentralNilpotent_iff_exists_unit_copies.trans ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, fun X _ hX => ?_⟩
    obtain ⟨m, ⟨e⟩⟩ := hn X hX
    obtain ⟨i, hi⟩ : ∃ i, e.hom ≫ biproduct.π (fun _ : Fin m => 𝟙_ C) i ≠ 0 := by
      by_contra! h
      refine id_nonzero X ?_
      rw [← e.hom_inv_id, show e.hom = 0 from biproduct.hom_ext _ _ fun i => by simpa using h i,
        zero_comp]
    have := isIso_of_hom_simple hi
    exact ⟨asIso (e.hom ≫ biproduct.π (fun _ : Fin m => 𝟙_ C) i)⟩
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, fun X hX => hX _ isTensorSubcategory_unit_copies fun Y hY hYn => ?_⟩
    obtain ⟨e⟩ := hn Y hY hYn
    have h := isTensorSubcategory_unit_copies (C := C)
    have h1 := h.prop_of_iso e.symm h.prop_unit
    exact h.prop_tensor _ _ h1 (h.prop_duals Y h1).1

/-- A category with simple unit object and objects of finite length is nilpotent exactly when the
unit object is the only simple object of some term of the series that is formed with tensor Serre
subcategories. -/
theorem isUpperCentralNilpotent_iff_forall_simple_adjointSeries [Simple (𝟙_ C)]
    (hC : ∀ X : C, HasFiniteLength X) :
    IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Simple X → adjointSeries C n X → Nonempty (X ≅ 𝟙_ C) :=
  isUpperCentralNilpotent_iff_forall_simple.trans <| exists_congr fun n => forall_congr' fun _ =>
    forall_congr' fun hX => imp_congr_left (upperCentralTerm_iff_adjointSeries hC n hX)

end Supplements.NilpotentSeries
