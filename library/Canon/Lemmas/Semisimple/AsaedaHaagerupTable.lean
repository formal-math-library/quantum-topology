import Canon.Lemmas.Semisimple.AsaedaHaagerupCalculus
import Canon.Lemmas.Subfactor.AsaedaHaagerupGram

/-!
# The two tables of the nine objects of the Asaeda–Haagerup fusion rules

Let `K` be a Frobenius class with generator `G` in a linear monoidal category, `S` a member with
`S ⊗ S ≅ 𝟙`, and let `G` have the Temperley–Lieb structure `G ≅ 𝟙 ⊞ Y`, `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`,
`Z ⊗ Y ≅ Y ⊞ Z ⊞ V`, `Y ⊗ Z ≅ Y ⊞ Z ⊞ V'`. Let `R` be the complement of `S ⊗ Y ⊗ S` in
`Y ⊗ S ⊗ Y`, and suppose that `S ⊗ Z ⊗ S ≅ Z`, `S ⊗ R ≅ R ≅ R ⊗ S` and `V ≅ S ⊗ Z ⊞ R ≅ V'`.
This file computes the products of the nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S` with
`G` on both sides, as formal sums of the nine.

## Main statements

* `CategoryTheory.ObjectProperty.SumEq.hasMultiplicity`: a formal sum of members of a family
  gives the multiplicities with respect to that family.
* `CategoryTheory.AsaedaHaagerupCount.prop_nine`: the nine objects belong to the class.
* `CategoryTheory.AsaedaHaagerupCount.hasMultiplicity_nine_tensor_gen`: `T a ⊗ G` is the sum of
  the nine with the multiplicities of column `a` of `Subfactor.AsaedaHaagerupGram.rightTable`.
* `CategoryTheory.AsaedaHaagerupCount.hasMultiplicity_gen_tensor_nine`: `G ⊗ T a` is the sum of
  the nine with the multiplicities of column `a` of `Subfactor.AsaedaHaagerupGram.leftTable`.

Since `T ⊗ G` is the sum of `T` and `T ⊗ Y`, and `G ⊗ T` of `T` and `Y ⊗ T`, the tables follow
from the products with `Y`. Seven of these on each side are read off from the hypotheses by
associativity. The products `R ⊗ Y` and `Y ⊗ R` are found by cancellation: tensoring
`Y ⊗ S ⊗ Y = S ⊗ Y ⊗ S + R` with `Y` gives `Y S Y Y = S Y S Y + R Y` and
`Y Y S Y = Y S Y S + Y R`, and the other three products are known.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory

section SumEq

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The sum of the dimensions of the spaces of morphisms out of the members `T a`, `a` in the
list `l`, counts every `T a` as often as `a` occurs in `l`. -/
theorem homSum_map_eq_sum_count {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → C)
    (l : List ι) (W : C) :
    homSum k (l.map T) W = ∑ a, l.count a * finrank k (T a ⟶ W) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, homSum_cons, ih]
    simp only [List.count_cons, beq_iff_eq, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact add_comm _ _

variable {K : ObjectProperty C}

/-- An object that is the formal sum of the members `T a`, `a` in the list `l`, of a family
has, with respect to that family, the multiplicities that count the occurrences in `l`. -/
theorem ObjectProperty.SumEq.hasMultiplicity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → C} {X : C} (l : List ι) (h : K.SumEq k [X] (l.map T)) :
    K.HasMultiplicity k T (fun a => l.count a) X :=
  ⟨h.left X (List.mem_singleton_self X), fun W hW => by
    rw [h.finrank_eq hW, homSum_map_eq_sum_count]⟩

/-- A formal sum from the dimensions of the spaces of morphisms out of an object. -/
theorem ObjectProperty.SumEq.of_finrank_eq {X : C} {L : List C} (hX : K X) (hL : L.Forall K)
    (h : ∀ W : C, K W → finrank k (X ⟶ W) = homSum k L W) : K.SumEq k [X] L :=
  ⟨fun A hA => by rw [List.mem_singleton.1 hA]; exact hX, List.forall_iff_forall_mem.1 hL,
    fun W hW => by rw [homSum_cons, homSum_nil, add_zero]; exact h W hW⟩

end SumEq

namespace AsaedaHaagerupCount

open Subfactor.AsaedaHaagerupGram (rightTable leftTable)

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]

variable {K : ObjectProperty C} {G S Y Z V V' R : C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The nine objects belong to the class. -/
theorem prop_nine (hK : K.IsFrobeniusClass k G) (hS : K S)
    (hTL : TemperleyLieb k K G Y Z V V') (hN : Nine k K S Y Z R) (a : Fin 9) :
    K (nine S Y Z R a) := by
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  fin_cases a
  · exact hK.prop_unit
  · exact hY
  · exact hZ
  · exact hK.prop_tensor hS hZ
  · exact hK.prop_tensor hS hY
  · exact hS
  · exact hN.prop_R
  · exact hK.prop_tensor hS (hK.prop_tensor hY hS)
  · exact hK.prop_tensor hY hS

/-! ### Products with `Y` -/

section Products

variable (hK : K.IsFrobeniusClass k G) (hS : K S) (hSS : Nonempty (S ⊗ S ≅ 𝟙_ C))
  (hTL : TemperleyLieb k K G Y Z V V') (hN : Nine k K S Y Z R)
  (hSR : Nonempty (S ⊗ R ≅ R)) (hRS : Nonempty (R ⊗ S ≅ R))
  (hV : Nonempty (V ≅ (S ⊗ Z) ⊞ R)) (hV' : Nonempty (V' ≅ (S ⊗ Z) ⊞ R))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hK hS hTL hN hV in
/-- `Z ⊗ Y` is the formal sum of `Y`, `Z`, `S ⊗ Z` and `R`. -/
theorem sumEq_Z_tensor_Y : K.SumEq k [Z ⊗ Y] [Y, Z, S ⊗ Z, R] := by
  obtain ⟨eV⟩ := hV
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hR := hN.prop_R
  have hSZ := hK.prop_tensor hS hZ
  refine .of_finrank_eq (hK.prop_tensor hZ hY) ⟨hY, hZ, hSZ, hR⟩ fun W hW => ?_
  have h1 := (hTL.sumEq_right hK).finrank_eq hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eV (Iso.refl W)
  have h3 := hK.toIsSchurClass.finrank_biprod_hom hSZ hR hW
  simp only [homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hK hS hTL hN hV' in
/-- `Y ⊗ Z` is the formal sum of `Y`, `Z`, `S ⊗ Z` and `R`. -/
theorem sumEq_Y_tensor_Z : K.SumEq k [Y ⊗ Z] [Y, Z, S ⊗ Z, R] := by
  obtain ⟨eV'⟩ := hV'
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hR := hN.prop_R
  have hSZ := hK.prop_tensor hS hZ
  refine .of_finrank_eq (hK.prop_tensor hY hZ) ⟨hY, hZ, hSZ, hR⟩ fun W hW => ?_
  have h1 := (hTL.sumEq_left hK).finrank_eq hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eV' (Iso.refl W)
  have h3 := hK.toIsSchurClass.finrank_biprod_hom hSZ hR hW
  simp only [homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hK hS hTL hN in
/-- `Y ⊗ S ⊗ Y` is the formal sum of `S ⊗ Y ⊗ S` and `R`. -/
theorem sumEq_Y_tensor_SY : K.SumEq k [Y ⊗ (S ⊗ Y)] [S ⊗ (Y ⊗ S), R] := by
  obtain ⟨e⟩ := hN.split
  have hY := hTL.prop_Y
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor hY (hK.prop_tensor hS hY)) e).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass
      (hK.prop_tensor hS (hK.prop_tensor hY hS)) hN.prop_R)

include hK hS hSS hTL hN hSR hV in
/-- `S ⊗ Z ⊗ Y` is the formal sum of `S ⊗ Y`, `S ⊗ Z`, `Z` and `R`. -/
theorem sumEq_SZ_tensor_Y : K.SumEq k [(S ⊗ Z) ⊗ Y] [S ⊗ Y, S ⊗ Z, Z, R] := by
  obtain ⟨e⟩ := hSS
  obtain ⟨eSR⟩ := hSR
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hR := hN.prop_R
  have hSZ := hK.prop_tensor hS hZ
  refine .of_finrank_eq (hK.prop_tensor hSZ hY) ⟨hK.prop_tensor hS hY, hSZ, hZ, hR⟩
    fun W hW => ?_
  have h1 := ((ObjectProperty.isLeftCongr_of_invol hK hS e).2 _ _
    (sumEq_Z_tensor_Y hK hS hTL hN hV)).homSum_eq W hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ S Z Y) (Iso.refl W)
  have h3 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (involTensorIso e Z)
    (Iso.refl W)
  have h4 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eSR (Iso.refl W)
  simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

omit [MonoidalLinear k C] in
include hK hS hTL in
/-- `S ⊗ Y ⊗ Y` is the formal sum of `S`, `S ⊗ Y` and `S ⊗ Z`. -/
theorem sumEq_SY_tensor_Y : K.SumEq k [(S ⊗ Y) ⊗ Y] [S, S ⊗ Y, S ⊗ Z] := by
  have hY := hTL.prop_Y
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor (hK.prop_tensor hS hY) hY) (α_ S Y Y)).trans (hTL.sumEq_tensor_sq hK hS)

include hK hS hSS hTL hN hSR in
/-- `S ⊗ Y ⊗ S ⊗ Y` is the formal sum of `Y ⊗ S` and `R`. -/
theorem sumEq_SYS_tensor_Y : K.SumEq k [(S ⊗ (Y ⊗ S)) ⊗ Y] [Y ⊗ S, R] := by
  obtain ⟨e⟩ := hSS
  obtain ⟨eSR⟩ := hSR
  have hY := hTL.prop_Y
  have hYS := hK.prop_tensor hY hS
  refine .of_finrank_eq (hK.prop_tensor (hK.prop_tensor hS hYS) hY) ⟨hYS, hN.prop_R⟩
    fun W hW => ?_
  have h1 := ((ObjectProperty.isLeftCongr_of_invol hK hS e).2 _ _
    (sumEq_Y_tensor_SY hK hS hTL hN)).homSum_eq W hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
    (α_ S (Y ⊗ S) Y ≪≫ whiskerLeftIso S (α_ Y S Y)) (Iso.refl W)
  have h3 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (involTensorIso e (Y ⊗ S))
    (Iso.refl W)
  have h4 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eSR (Iso.refl W)
  simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hK hS hTL hN in
/-- `Y ⊗ S ⊗ Y`, bracketed from the left, is the formal sum of `S ⊗ Y ⊗ S` and `R`. -/
theorem sumEq_YS_tensor_Y : K.SumEq k [(Y ⊗ S) ⊗ Y] [S ⊗ (Y ⊗ S), R] := by
  have hY := hTL.prop_Y
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor (hK.prop_tensor hY hS) hY) (α_ Y S Y)).trans
    (sumEq_Y_tensor_SY hK hS hTL hN)

include hK hS hSS hTL hN hRS hV' in
/-- `Y ⊗ S ⊗ Z` is the formal sum of `Y ⊗ S`, `S ⊗ Z`, `Z` and `R`. -/
theorem sumEq_Y_tensor_SZ : K.SumEq k [Y ⊗ (S ⊗ Z)] [Y ⊗ S, S ⊗ Z, Z, R] := by
  obtain ⟨e⟩ := hSS
  obtain ⟨eRS⟩ := hRS
  obtain ⟨c⟩ := hN.conj
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hR := hN.prop_R
  have hSZ := hK.prop_tensor hS hZ
  refine .of_finrank_eq (hK.prop_tensor hY hSZ) ⟨hK.prop_tensor hY hS, hSZ, hZ, hR⟩
    fun W hW => ?_
  have h1 := ((ObjectProperty.isRightCongr_of_invol hK hS e).2 _ _
    (sumEq_Y_tensor_Z hK hS hTL hN hV')).homSum_eq W hW
  -- `Z ⊗ S ≅ S ⊗ Z`
  let s : Z ⊗ S ≅ S ⊗ Z := (involTensorIso e (Z ⊗ S)).symm ≪≫ whiskerLeftIso S c
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
    (whiskerLeftIso Y s.symm ≪≫ (α_ Y Z S).symm) (Iso.refl W)
  have h3 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) s (Iso.refl W)
  have h4 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ S Z S ≪≫ c)
    (Iso.refl W)
  have h5 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eRS (Iso.refl W)
  simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

include hK hS hSS hTL hN hSR hRS hV' in
/-- `R ⊗ Y` is the formal sum of `Z`, `S ⊗ Z`, `R`, `S ⊗ Y ⊗ S` and `Y ⊗ S`: the complement of
`S ⊗ Y ⊗ S ⊗ Y` in `Y ⊗ S ⊗ Y ⊗ Y`. -/
theorem sumEq_R_tensor_Y : K.SumEq k [R ⊗ Y] [Z, S ⊗ Z, R, S ⊗ (Y ⊗ S), Y ⊗ S] := by
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hR := hN.prop_R
  have hYS := hK.prop_tensor hY hS
  refine .of_finrank_eq (hK.prop_tensor hR hY)
    ⟨hZ, hK.prop_tensor hS hZ, hR, hK.prop_tensor hS hYS, hYS⟩ fun W hW => ?_
  have h1 := ((hTL.isRightCongr_Y hK).2 _ _ (sumEq_Y_tensor_SY hK hS hTL hN)).homSum_eq W hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ Y (S ⊗ Y) Y)
    (Iso.refl W)
  have h3 := ((hTL.isLeftCongr_Y hK).2 _ _ (sumEq_SY_tensor_Y hK hS hTL)).homSum_eq W hW
  have h4 := (sumEq_Y_tensor_SY hK hS hTL hN).finrank_eq hW
  have h5 := (sumEq_Y_tensor_SZ hK hS hSS hTL hN hRS hV').finrank_eq hW
  have h6 := (sumEq_SYS_tensor_Y hK hS hSS hTL hN hSR).finrank_eq hW
  simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero]
    at h1 h3 h4 h5 h6 ⊢
  omega

include hK hS hSS hTL hN hRS in
/-- `Y ⊗ S ⊗ Y ⊗ S` is the formal sum of `S ⊗ Y` and `R`. -/
theorem sumEq_Y_tensor_SYS : K.SumEq k [Y ⊗ (S ⊗ (Y ⊗ S))] [S ⊗ Y, R] := by
  obtain ⟨e⟩ := hSS
  obtain ⟨eRS⟩ := hRS
  have hY := hTL.prop_Y
  have hSY := hK.prop_tensor hS hY
  refine .of_finrank_eq (hK.prop_tensor hY (hK.prop_tensor hS (hK.prop_tensor hY hS)))
    ⟨hSY, hN.prop_R⟩ fun W hW => ?_
  have h1 := ((ObjectProperty.isRightCongr_of_invol hK hS e).2 _ _
    (sumEq_Y_tensor_SY hK hS hTL hN)).homSum_eq W hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
    (whiskerLeftIso Y (α_ S Y S).symm ≪≫ (α_ Y (S ⊗ Y) S).symm) (Iso.refl W)
  have h3 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
    (α_ S (Y ⊗ S) S ≪≫ whiskerLeftIso S (tensorInvolIso e Y)) (Iso.refl W)
  have h4 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) eRS (Iso.refl W)
  simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

omit [MonoidalLinear k C] in
include hK hS hSS hTL hN in
/-- `Y ⊗ Y ⊗ S` is the formal sum of `S`, `Y ⊗ S` and `S ⊗ Z`. -/
theorem sumEq_Y_tensor_YS : K.SumEq k [Y ⊗ (Y ⊗ S)] [S, Y ⊗ S, S ⊗ Z] := by
  obtain ⟨e⟩ := hSS
  obtain ⟨c⟩ := hN.conj
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hYS := hK.prop_tensor hY hS
  refine .of_finrank_eq (hK.prop_tensor hY hYS) ⟨hS, hYS, hK.prop_tensor hS hZ⟩
    fun W hW => ?_
  have h1 := (hTL.sumEq_sq_tensor hK hS).finrank_eq hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ Y Y S).symm
    (Iso.refl W)
  have h3 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k)
    ((involTensorIso e (Z ⊗ S)).symm ≪≫ whiskerLeftIso S c) (Iso.refl W)
  simp only [homSum_cons, homSum_nil, add_zero] at h1 ⊢
  omega

include hK hS hSS hTL hN hSR hV in
/-- `Z ⊗ S ⊗ Y` is the formal sum of `S ⊗ Y`, `S ⊗ Z`, `Z` and `R`. -/
theorem sumEq_Z_tensor_SY : K.SumEq k [Z ⊗ (S ⊗ Y)] [S ⊗ Y, S ⊗ Z, Z, R] := by
  obtain ⟨e⟩ := hSS
  obtain ⟨c⟩ := hN.conj
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor hZ (hK.prop_tensor hS hY))
    ((α_ Z S Y).symm ≪≫
      whiskerRightIso ((involTensorIso e (Z ⊗ S)).symm ≪≫ whiskerLeftIso S c) Y)).trans
    (sumEq_SZ_tensor_Y hK hS ⟨e⟩ hTL hN hSR hV)

include hK hS hSS hTL hN hSR hRS hV in
/-- `Y ⊗ R` is the formal sum of `Z`, `S ⊗ Z`, `S ⊗ Y`, `R` and `S ⊗ Y ⊗ S`: the complement of
`Y ⊗ S ⊗ Y ⊗ S` in `Y ⊗ Y ⊗ S ⊗ Y`. -/
theorem sumEq_Y_tensor_R : K.SumEq k [Y ⊗ R] [Z, S ⊗ Z, S ⊗ Y, R, S ⊗ (Y ⊗ S)] := by
  have hY := hTL.prop_Y
  have hZ := hTL.prop_Z
  have hR := hN.prop_R
  have hSY := hK.prop_tensor hS hY
  refine .of_finrank_eq (hK.prop_tensor hY hR)
    ⟨hZ, hK.prop_tensor hS hZ, hSY, hR, hK.prop_tensor hS (hK.prop_tensor hY hS)⟩
    fun W hW => ?_
  have h1 := ((hTL.isLeftCongr_Y hK).2 _ _ (sumEq_Y_tensor_SY hK hS hTL hN)).homSum_eq W hW
  have h2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ Y Y (S ⊗ Y)).symm
    (Iso.refl W)
  have h3 := (hTL.sumEq_sq_tensor hK hSY).finrank_eq hW
  have h4 := (sumEq_Y_tensor_SY hK hS hTL hN).finrank_eq hW
  have h5 := (sumEq_Z_tensor_SY hK hS hSS hTL hN hSR hV).finrank_eq hW
  have h6 := (sumEq_Y_tensor_SYS hK hS hSS hTL hN hRS).finrank_eq hW
  simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero]
    at h1 h3 h4 h5 h6 ⊢
  omega

end Products

/-! ### The two tables -/

/-- **The right table.** The products of the nine objects with `G` on the right. -/
theorem hasMultiplicity_nine_tensor_gen (hK : K.IsFrobeniusClass k G) (hS : K S)
    (hSS : Nonempty (S ⊗ S ≅ 𝟙_ C)) (hTL : TemperleyLieb k K G Y Z V V')
    (hN : Nine k K S Y Z R) (hSR : Nonempty (S ⊗ R ≅ R)) (hRS : Nonempty (R ⊗ S ≅ R))
    (hV : Nonempty (V ≅ (S ⊗ Z) ⊞ R)) (hV' : Nonempty (V' ≅ (S ⊗ Z) ⊞ R)) (a : Fin 9) :
    K.HasMultiplicity k (nine S Y Z R) (fun b => rightTable b a) (nine S Y Z R a ⊗ G) := by
  have hT := prop_nine hK hS hTL hN
  have hSc := hK.toIsSchurClass
  have hY := hTL.prop_Y
  -- `T a ⊗ G` is the sum of `T a` and `T a ⊗ Y`
  have key : ∀ (a : Fin 9) (l : List (Fin 9)), (∀ b, rightTable b a = (a :: l).count b) →
      K.SumEq k [nine S Y Z R a ⊗ Y] (l.map (nine S Y Z R)) →
      K.HasMultiplicity k (nine S Y Z R) (fun b => rightTable b a) (nine S Y Z R a ⊗ G) := by
    intro a l hl h
    rw [funext hl]
    exact ObjectProperty.SumEq.hasMultiplicity (a :: l) ((hTL.sumEq_tensor_gen hK (hT a)).trans
      ((ObjectProperty.SumEq.refl (L := [nine S Y Z R a])
        fun X hX => by rw [List.mem_singleton.1 hX]; exact hT a).append h))
  fin_cases a
  · exact key 0 [1] (by intro b; fin_cases b <;> rfl)
      (ObjectProperty.SumEq.of_iso hSc (hK.prop_tensor hK.prop_unit hY) (λ_ Y))
  · exact key 1 [0, 1, 2] (by intro b; fin_cases b <;> rfl) (hTL.sumEq_sq hK)
  · exact key 2 [1, 2, 3, 6] (by intro b; fin_cases b <;> rfl)
      (sumEq_Z_tensor_Y hK hS hTL hN hV)
  · exact key 3 [4, 3, 2, 6] (by intro b; fin_cases b <;> rfl)
      (sumEq_SZ_tensor_Y hK hS hSS hTL hN hSR hV)
  · exact key 4 [5, 4, 3] (by intro b; fin_cases b <;> rfl) (sumEq_SY_tensor_Y hK hS hTL)
  · exact key 5 [4] (by intro b; fin_cases b <;> rfl)
      (ObjectProperty.SumEq.refl (L := [S ⊗ Y])
        fun X hX => by rw [List.mem_singleton.1 hX]; exact hK.prop_tensor hS hY)
  · exact key 6 [2, 3, 6, 7, 8] (by intro b; fin_cases b <;> rfl)
      (sumEq_R_tensor_Y hK hS hSS hTL hN hSR hRS hV')
  · exact key 7 [8, 6] (by intro b; fin_cases b <;> rfl)
      (sumEq_SYS_tensor_Y hK hS hSS hTL hN hSR)
  · exact key 8 [7, 6] (by intro b; fin_cases b <;> rfl) (sumEq_YS_tensor_Y hK hS hTL hN)

/-- **The left table.** The products of the nine objects with `G` on the left. -/
theorem hasMultiplicity_gen_tensor_nine (hK : K.IsFrobeniusClass k G) (hS : K S)
    (hSS : Nonempty (S ⊗ S ≅ 𝟙_ C)) (hTL : TemperleyLieb k K G Y Z V V')
    (hN : Nine k K S Y Z R) (hSR : Nonempty (S ⊗ R ≅ R)) (hRS : Nonempty (R ⊗ S ≅ R))
    (hV : Nonempty (V ≅ (S ⊗ Z) ⊞ R)) (hV' : Nonempty (V' ≅ (S ⊗ Z) ⊞ R)) (a : Fin 9) :
    K.HasMultiplicity k (nine S Y Z R) (fun b => leftTable b a) (G ⊗ nine S Y Z R a) := by
  have hT := prop_nine hK hS hTL hN
  have hSc := hK.toIsSchurClass
  have hY := hTL.prop_Y
  -- `G ⊗ T a` is the sum of `T a` and `Y ⊗ T a`
  have key : ∀ (a : Fin 9) (l : List (Fin 9)), (∀ b, leftTable b a = (a :: l).count b) →
      K.SumEq k [Y ⊗ nine S Y Z R a] (l.map (nine S Y Z R)) →
      K.HasMultiplicity k (nine S Y Z R) (fun b => leftTable b a) (G ⊗ nine S Y Z R a) := by
    intro a l hl h
    rw [funext hl]
    exact ObjectProperty.SumEq.hasMultiplicity (a :: l) ((hTL.sumEq_gen_tensor hK (hT a)).trans
      ((ObjectProperty.SumEq.refl (L := [nine S Y Z R a])
        fun X hX => by rw [List.mem_singleton.1 hX]; exact hT a).append h))
  fin_cases a
  · exact key 0 [1] (by intro b; fin_cases b <;> rfl)
      (ObjectProperty.SumEq.of_iso hSc (hK.prop_tensor hY hK.prop_unit) (ρ_ Y))
  · exact key 1 [0, 1, 2] (by intro b; fin_cases b <;> rfl) (hTL.sumEq_sq hK)
  · exact key 2 [1, 2, 3, 6] (by intro b; fin_cases b <;> rfl)
      (sumEq_Y_tensor_Z hK hS hTL hN hV')
  · exact key 3 [8, 3, 2, 6] (by intro b; fin_cases b <;> rfl)
      (sumEq_Y_tensor_SZ hK hS hSS hTL hN hRS hV')
  · exact key 4 [7, 6] (by intro b; fin_cases b <;> rfl) (sumEq_Y_tensor_SY hK hS hTL hN)
  · exact key 5 [8] (by intro b; fin_cases b <;> rfl)
      (ObjectProperty.SumEq.refl (L := [Y ⊗ S])
        fun X hX => by rw [List.mem_singleton.1 hX]; exact hK.prop_tensor hY hS)
  · exact key 6 [2, 3, 4, 6, 7] (by intro b; fin_cases b <;> rfl)
      (sumEq_Y_tensor_R hK hS hSS hTL hN hSR hRS hV)
  · exact key 7 [4, 6] (by intro b; fin_cases b <;> rfl)
      (sumEq_Y_tensor_SYS hK hS hSS hTL hN hRS)
  · exact key 8 [5, 8, 3] (by intro b; fin_cases b <;> rfl)
      (sumEq_Y_tensor_YS hK hS hSS hTL hN)

end AsaedaHaagerupCount

end CategoryTheory
