import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Semisimple.HaagerupInduced
import Canon.Lemmas.Semisimple.SumEq
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The Temperley–Lieb part of the count for the Asaeda–Haagerup pair

Let `K` be a Frobenius class with generator `G` in a linear monoidal category (the even bimodules
of a subalgebra, with the bimodule of the larger algebra), with an induction to a Schur class, a
restriction functor and a rank with `ρ (A ⊗ G) = r ρ A`, where `r ^ 2 = 5 r - 2`. From five
bounds on the dimensions of the spaces of morphisms between the first three tensor powers of `G`
this file derives the decompositions `G ≅ 𝟙 ⊞ Y`, `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`, `Z ⊗ Y ≅ Y ⊞ Z ⊞ V` and
`Y ⊗ Z ≅ Y ⊞ Z ⊞ V'` of `CategoryTheory.AsaedaHaagerupCount.TemperleyLieb`. The rank replaces
the positivity argument of Lemma 1 of Asaeda and Haagerup: it shows that `Y` and `Z` are not
zero and that the multiplicities of `Y` in `Y ⊗ Y` and of `Z` in `Y ⊗ Z` are not zero.

## Main definitions

* `CategoryTheory.AsaedaHaagerupCount.IsRank`: a rank on a class of objects.

## Main statements

* `CategoryTheory.AsaedaHaagerupCount.finrank_tensor_compl_hom`,
  `CategoryTheory.AsaedaHaagerupCount.finrank_compl_tensor_hom`: Frobenius reciprocity for the
  complement `Y` of the unit object in the generator.
* `CategoryTheory.AsaedaHaagerupCount.exists_iso_unit_biprod`,
  `CategoryTheory.AsaedaHaagerupCount.exists_iso_sq`,
  `CategoryTheory.AsaedaHaagerupCount.finrank_right_hom_eq_left`,
  `CategoryTheory.AsaedaHaagerupCount.finrank_left_hom_ne_zero`,
  `CategoryTheory.AsaedaHaagerupCount.exists_iso_biprod_of_formula`: the steps of the count.
* `CategoryTheory.AsaedaHaagerupCount.exists_temperleyLieb`: the Temperley–Lieb part.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory.AsaedaHaagerupCount

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [HasBinaryBiproducts D]

variable {K : ObjectProperty C} {G Y Z : C}

/-! ### The complement of the unit object in the generator -/

/-- `X ⊗ G ≅ X ⊞ X ⊗ Y` when `G ≅ 𝟙 ⊞ Y`. -/
noncomputable def tensorGenIso (e : G ≅ 𝟙_ C ⊞ Y) (X : C) : X ⊗ G ≅ X ⊞ X ⊗ Y :=
  whiskerLeftIso X e ≪≫ HaagerupCount.whiskerLeftBiprodIso X (𝟙_ C) Y ≪≫
    biprod.mapIso (ρ_ X) (Iso.refl (X ⊗ Y))

/-- `G ⊗ X ≅ X ⊞ Y ⊗ X` when `G ≅ 𝟙 ⊞ Y`. -/
noncomputable def genTensorIso (e : G ≅ 𝟙_ C ⊞ Y) (X : C) : G ⊗ X ≅ X ⊞ Y ⊗ X :=
  whiskerRightIso e X ≪≫ HaagerupCount.biprodWhiskerRightIso (𝟙_ C) Y X ≪≫
    biprod.mapIso (λ_ X) (Iso.refl (Y ⊗ X))

section Compl

variable (hK : K.IsFrobeniusClass k G) (hY : K Y) (e : G ≅ 𝟙_ C ⊞ Y)

include hK hY e

omit [MonoidalPreadditive C] in
/-- The generator is the formal sum of the unit object and its complement. -/
theorem sumEq_gen : K.SumEq k [G] [𝟙_ C, Y] :=
  (ObjectProperty.SumEq.of_iso hK.toIsSchurClass hK.prop_gen e).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass hK.prop_unit hY)

/-- `A ⊗ G` is the formal sum of `A` and `A ⊗ Y`. -/
theorem sumEq_tensor_gen {A : C} (hA : K A) : K.SumEq k [A ⊗ G] [A, A ⊗ Y] :=
  (ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hA hK.prop_gen)
    (tensorGenIso e A)).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass hA (hK.prop_tensor hA hY))

/-- `G ⊗ A` is the formal sum of `A` and `Y ⊗ A`. -/
theorem sumEq_gen_tensor {A : C} (hA : K A) : K.SumEq k [G ⊗ A] [A, Y ⊗ A] :=
  (ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hK.prop_gen hA)
    (genTensorIso e A)).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass hA (hK.prop_tensor hY hA))

/-- Frobenius reciprocity on the right for the complement of the unit object in the
generator. -/
theorem finrank_tensor_compl_hom {A B : C} (hA : K A) (hB : K B) :
    finrank k (A ⊗ Y ⟶ B) = finrank k (A ⟶ B ⊗ Y) := by
  have hS := hK.toIsSchurClass
  have hBY : K (B ⊗ Y) := hK.prop_tensor hB hY
  have h1 := (sumEq_tensor_gen hK hY e hA).finrank_eq hB
  have h2 := (sumEq_tensor_gen hK hY e hB).finrank_eq hA
  rw [← hS.finrank_comm hA (hK.prop_tensor hB hK.prop_gen)] at h2
  have h3 := hK.finrank_tensorRight hA hB
  simp only [homSum_cons, homSum_nil, add_zero] at h1 h2
  rw [hS.finrank_comm hA hBY]
  have h4 := hS.finrank_comm hA hB
  omega

/-- Frobenius reciprocity on the left for the complement of the unit object in the
generator. -/
theorem finrank_compl_tensor_hom {A B : C} (hA : K A) (hB : K B) :
    finrank k (Y ⊗ A ⟶ B) = finrank k (A ⟶ Y ⊗ B) := by
  have hS := hK.toIsSchurClass
  have hYB : K (Y ⊗ B) := hK.prop_tensor hY hB
  have h1 := (sumEq_gen_tensor hK hY e hA).finrank_eq hB
  have h2 := (sumEq_gen_tensor hK hY e hB).finrank_eq hA
  rw [← hS.finrank_comm hA (hK.prop_tensor hK.prop_gen hB)] at h2
  have h3 := hK.finrank_tensorLeft hA hB
  simp only [homSum_cons, homSum_nil, add_zero] at h1 h2
  rw [hS.finrank_comm hA hYB]
  have h4 := hS.finrank_comm hA hB
  omega

/-- Tensoring on the right with the complement of the unit object in the generator respects
the equality of formal sums. -/
theorem isRightCongr_compl : K.IsRightCongr k Y :=
  ObjectProperty.IsRightCongr.of_biprod hK
    (ObjectProperty.IsRightCongr.of_iso hK (ObjectProperty.isRightCongr_gen hK) e)
    (ObjectProperty.isRightCongr_unit hK) hY

end Compl

/-! ### Ranks -/

/-- A *rank* on the class `K` with generator `G`: a real number for every object, invariant
under isomorphisms of members of `K`, additive on direct sums of members, multiplied by `r`
under tensoring with `G` on the right, `1` on the unit object, and zero on no member other than
the zero objects. -/
structure IsRank (K : ObjectProperty C) (G : C) (ρ : C → ℝ) (r : ℝ) : Prop where
  /-- The rank is invariant under isomorphisms. -/
  iso : ∀ {A B : C}, K A → (A ≅ B) → ρ A = ρ B
  /-- The rank is additive. -/
  add : ∀ {A B : C}, K A → K B → ρ (A ⊞ B) = ρ A + ρ B
  /-- Tensoring with the generator on the right multiplies the rank by `r`. -/
  gen : ∀ {A : C}, K A → ρ (A ⊗ G) = r * ρ A
  /-- The rank of the unit object is `1`. -/
  unit : ρ (𝟙_ C) = 1
  /-- A member of rank zero is a zero object. -/
  isZero : ∀ {A : C}, K A → ρ A = 0 → IsZero A

namespace IsRank

variable {ρ : C → ℝ} {r : ℝ} (hρ : IsRank K G ρ r) (hK : K.IsFrobeniusClass k G)

include hρ

omit [MonoidalPreadditive C] in
/-- A zero object has rank zero. -/
theorem eq_zero_of_isZero {A : C} (hA : K A) (h : IsZero A) : ρ A = 0 := by
  have h1 := hρ.iso hA (isoBiprodZero h : A ≅ A ⊞ A)
  rw [hρ.add hA hA] at h1
  linarith

include hK

omit [MonoidalPreadditive C] in
/-- The rank of the generator is `r`. -/
theorem rank_gen : ρ G = r := by
  have h1 := hρ.iso (hK.prop_tensor hK.prop_unit hK.prop_gen) (λ_ G)
  rw [hρ.gen hK.prop_unit, hρ.unit, mul_one] at h1
  exact h1.symm

variable (hY : K Y) (e : G ≅ 𝟙_ C ⊞ Y)

include hY e

omit [MonoidalPreadditive C] in
/-- The rank of the complement of the unit object in the generator is `r - 1`. -/
theorem rank_compl : ρ Y = r - 1 := by
  have h1 := hρ.iso hK.prop_gen e
  rw [hρ.rank_gen hK, hρ.add hK.prop_unit hY, hρ.unit] at h1
  linarith

/-- Tensoring on the right with the complement of the unit object in the generator multiplies
the rank by `r - 1`. -/
theorem rank_tensor_compl {A : C} (hA : K A) : ρ (A ⊗ Y) = (r - 1) * ρ A := by
  have h1 := hρ.iso (hK.prop_tensor hA hK.prop_gen) (tensorGenIso e A)
  rw [hρ.gen hA, hρ.add hA (hK.prop_tensor hA hY)] at h1
  linarith

/-- The rank of `G ⊗ A` is the sum of the ranks of `A` and of `Y ⊗ A`. -/
theorem rank_gen_tensor {A : C} (hA : K A) : ρ (G ⊗ A) = ρ A + ρ (Y ⊗ A) := by
  rw [hρ.iso (hK.prop_tensor hK.prop_gen hA) (genTensorIso e A),
    hρ.add hA (hK.prop_tensor hY hA)]

variable (hZ : K Z) (e₂ : Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z)

include hZ e₂

/-- The rank of the complement of `𝟙 ⊞ Y` in `Y ⊗ Y` is `(r - 1) ^ 2 - r`. -/
theorem rank_sq_compl : ρ Z = (r - 1) ^ 2 - r := by
  have h1 := hρ.iso (hK.prop_tensor hY hY) e₂
  rw [hρ.rank_tensor_compl hK hY e hY, hρ.rank_compl hK hY e,
    hρ.add (hK.prop_biprod hK.prop_unit hY) hZ, hρ.add hK.prop_unit hY, hρ.unit,
    hρ.rank_compl hK hY e] at h1
  linarith

/-- Tensoring on the right with the complement of `𝟙 ⊞ Y` in `Y ⊗ Y` multiplies the rank by
`(r - 1) ^ 2 - r`. -/
theorem rank_tensor_sq_compl {A : C} (hA : K A) : ρ (A ⊗ Z) = ((r - 1) ^ 2 - r) * ρ A := by
  have hAY : K (A ⊗ Y) := hK.prop_tensor hA hY
  have h1 := hρ.iso (hK.prop_tensor hAY hY)
    (α_ A Y Y ≪≫ whiskerLeftIso A e₂ ≪≫
      HaagerupCount.whiskerLeftBiprodIso A (𝟙_ C ⊞ Y) Z ≪≫
      biprod.mapIso (HaagerupCount.whiskerLeftBiprodIso A (𝟙_ C) Y ≪≫
        biprod.mapIso (ρ_ A) (Iso.refl (A ⊗ Y))) (Iso.refl (A ⊗ Z)))
  rw [hρ.rank_tensor_compl hK hY e hAY, hρ.rank_tensor_compl hK hY e hA,
    hρ.add (hK.prop_biprod hA hAY) (hK.prop_tensor hA hZ), hρ.add hA hAY,
    hρ.rank_tensor_compl hK hY e hA] at h1
  linarith

end IsRank

/-! ### The first two steps: the complement `Y` of the unit object in `G` -/

section StepOne

variable {ρ : C → ℝ} {r : ℝ}

omit [MonoidalPreadditive C] in
/-- **Step 1.** If the space of morphisms from the unit object to `G` is one-dimensional and
the endomorphisms of `G` have dimension at most `2`, then `G ≅ 𝟙 ⊞ Y` with no non-zero
morphism from `𝟙` to `Y` and `Y` with one-dimensional endomorphisms: `Y` is not zero because
its rank is `r - 1`. -/
theorem exists_iso_unit_biprod (hK : K.IsFrobeniusClass k G) (hρ : IsRank K G ρ r)
    (hr : r ^ 2 = 5 * r - 2) (h1 : finrank k (𝟙_ C ⟶ G) = 1) (h2 : finrank k (G ⟶ G) ≤ 2) :
    ∃ Y : C, K Y ∧ Nonempty (G ≅ 𝟙_ C ⊞ Y) ∧ finrank k (𝟙_ C ⟶ Y) = 0 ∧
      finrank k (Y ⟶ Y) = 1 := by
  have hS := hK.toIsSchurClass
  obtain ⟨Y, hY, ⟨e⟩⟩ := hS.exists_iso_biprod hK.prop_unit hK.prop_gen hK.finrank_end_unit
    (by rw [h1]; exact one_ne_zero)
  have sG := sumEq_gen hK hY e
  have h3 := sG.finrank_eq hK.prop_unit
  have h4 := sG.finrank_eq hY
  have h5 := sG.finrank_eq hK.prop_gen
  simp only [homSum_cons, homSum_nil, add_zero] at h3 h4 h5
  have c1 := hS.finrank_comm hK.prop_unit hK.prop_gen
  have c2 := hS.finrank_comm hK.prop_unit hY
  have c3 := hS.finrank_comm hY hK.prop_gen
  have hu := hK.finrank_end_unit
  have hYY : finrank k (Y ⟶ Y) ≠ 0 := by
    intro h0
    have hz := hρ.eq_zero_of_isZero hY (hS.isZero_of_finrank_end_eq_zero hY h0)
    rw [hρ.rank_compl hK hY e] at hz
    have hr1 : r = 1 := by linarith
    rw [hr1] at hr
    norm_num at hr
  exact ⟨Y, hY, ⟨e⟩, by omega, by omega⟩

/-- **Step 2.** There is a non-zero morphism from `Y ⊗ Y` to `Y`: otherwise the induced objects
`I Y` and `I 𝟙` would be isomorphic, hence `G ⊗ Y ≅ G` by restriction, which the ranks
forbid. -/
theorem finrank_sq_hom_compl_ne_zero (hK : K.IsFrobeniusClass k G) (hρ : IsRank K G ρ r)
    (hr : r ^ 2 = 5 * r - 2) {L : ObjectProperty D} {I : C ⥤ D} {T : D ⥤ D}
    (hI : HaagerupCount.IsInduction k K G L I T) (Res : D ⥤ C)
    (hResI : ∀ X, K X → Nonempty (Res.obj (I.obj X) ≅ G ⊗ X)) (hY : K Y) (e : G ≅ 𝟙_ C ⊞ Y)
    (hUY : finrank k (𝟙_ C ⟶ Y) = 0) (hYY : finrank k (Y ⟶ Y) = 1) :
    finrank k (Y ⊗ Y ⟶ Y) ≠ 0 := by
  intro ht
  have hS := hK.toIsSchurClass
  have hu := hK.finrank_end_unit
  have hU := hK.prop_unit
  have sG := sumEq_gen hK hY e
  have n1 := (sumEq_gen_tensor hK hY e hY).finrank_eq hY
  have n2 := sG.finrank_eq hU
  have n3 := sG.finrank_eq hY
  simp only [homSum_cons, homSum_nil, add_zero] at n1 n2 n3
  have c1 := hS.finrank_comm hY (hK.prop_tensor hK.prop_gen hY)
  have c2 := hS.finrank_comm hU hK.prop_gen
  have c3 := hS.finrank_comm hY hK.prop_gen
  have c4 := hS.finrank_comm hU hY
  have a1 : finrank k (I.obj Y ⟶ I.obj Y) = 1 := by
    rw [hI.finrank_ind hY hY]
    omega
  have a2 : finrank k (I.obj (𝟙_ C) ⟶ I.obj (𝟙_ C)) = 1 := by
    rw [hI.finrank_ind hU hU,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl (𝟙_ C)) (ρ_ G)]
    omega
  have a3 : finrank k (I.obj Y ⟶ I.obj (𝟙_ C)) ≠ 0 := by
    rw [hI.finrank_ind hY hU,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Y) (ρ_ G)]
    omega
  obtain ⟨eI⟩ := hI.schur.nonempty_iso_of_finrank_ne_zero (hI.prop_ind hY) (hI.prop_ind hU)
    a1 a2 a3
  obtain ⟨r1⟩ := hResI Y hY
  obtain ⟨r2⟩ := hResI (𝟙_ C) hU
  have h1 := hρ.iso (hK.prop_tensor hK.prop_gen hY)
    (r1.symm ≪≫ Res.mapIso eI ≪≫ r2 ≪≫ ρ_ G)
  rw [hρ.rank_gen_tensor hK hY e hY, hρ.rank_tensor_compl hK hY e hY, hρ.rank_compl hK hY e,
    hρ.rank_gen hK] at h1
  have hr1 : r = 2 / 3 := by linarith
  rw [hr1] at hr
  norm_num at hr

end StepOne

/-! ### The third step: the complement `Z` of `𝟙 ⊞ Y` in `Y ⊗ Y` -/

section Square

variable (hK : K.IsFrobeniusClass k G) (hY : K Y) (hZ : K Z)

include hK hY hZ

omit [MonoidalPreadditive C] in
/-- `Y ⊗ Y` is the formal sum of `𝟙`, `Y` and `Z`. -/
theorem sumEq_sq (e₂ : Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z) : K.SumEq k [Y ⊗ Y] [𝟙_ C, Y, Z] :=
  ((ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hY hY) e₂).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass (hK.prop_biprod hK.prop_unit hY) hZ)).trans
    ((ObjectProperty.SumEq.biprod hK.toIsSchurClass hK.prop_unit hY).append
      (ObjectProperty.SumEq.refl (L := [Z]) fun A hA => by rwa [List.mem_singleton.1 hA]))

/-- `G ⊗ G` is the formal sum of two copies of `𝟙`, three of `Y` and one of `Z`. -/
theorem sumEq_gen_gen (e : G ≅ 𝟙_ C ⊞ Y) (e₂ : Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z) :
    K.SumEq k [G ⊗ G] [𝟙_ C, Y, Y, 𝟙_ C, Y, Z] :=
  (sumEq_tensor_gen hK hY e hK.prop_gen).trans
    ((sumEq_gen hK hY e).append ((sumEq_gen_tensor hK hY e hY).trans
      ((ObjectProperty.SumEq.refl (L := [Y]) fun A hA => by rwa [List.mem_singleton.1 hA]).append
        (sumEq_sq hK hY hZ e₂))))

end Square

section StepThree

variable {ρ : C → ℝ} {r : ℝ}

/-- **Step 3.** `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`, where `𝟙`, `Y`, `Z` have one-dimensional endomorphisms
and no non-zero morphisms between two of them: the bound `14` for the endomorphisms of `G ⊗ G`
leaves room for nothing else, and `Z` is not zero because its rank is `(r - 1) ^ 2 - r`. -/
theorem exists_iso_sq (hK : K.IsFrobeniusClass k G) (hρ : IsRank K G ρ r)
    (hr : r ^ 2 = 5 * r - 2) (hY : K Y) (e : G ≅ 𝟙_ C ⊞ Y)
    (hUY : finrank k (𝟙_ C ⟶ Y) = 0) (hYY : finrank k (Y ⟶ Y) = 1)
    (ht : finrank k (Y ⊗ Y ⟶ Y) ≠ 0) (h4 : finrank k (G ⊗ G ⟶ G ⊗ G) ≤ 14) :
    ∃ Z : C, K Z ∧ Nonempty (Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z) ∧
      ∀ a b : Fin 3, finrank k (![𝟙_ C, Y, Z] a ⟶ ![𝟙_ C, Y, Z] b) = if a = b then 1 else 0 := by
  have hS := hK.toIsSchurClass
  have hu := hK.finrank_end_unit
  have hU := hK.prop_unit
  have hY2 : K (Y ⊗ Y) := hK.prop_tensor hY hY
  have hG2 : K (G ⊗ G) := hK.prop_tensor hK.prop_gen hK.prop_gen
  have n1 : finrank k (Y ⊗ Y ⟶ 𝟙_ C) = 1 := by
    rw [finrank_tensor_compl_hom hK hY e hY hU,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Y) (λ_ Y), hYY]
  obtain ⟨W, hW, ⟨f₁⟩⟩ := hS.exists_iso_biprod hU hY2 hu
    (by rw [hS.finrank_comm hU hY2, n1]; exact one_ne_zero)
  have n2 : finrank k (Y ⟶ W) ≠ 0 := by
    have h := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Y) f₁
    rw [hS.finrank_hom_biprod hU hW hY, hS.finrank_comm hY hY2, hS.finrank_comm hY hU,
      hUY] at h
    omega
  obtain ⟨Z, hZ, ⟨f₂⟩⟩ := hS.exists_iso_biprod hY hW hYY n2
  have e₂ : Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z :=
    f₁ ≪≫ biprod.mapIso (Iso.refl (𝟙_ C)) f₂ ≪≫ (biprod.associator (𝟙_ C) Y Z).symm
  have sYY := sumEq_sq hK hY hZ e₂
  have sGG := sumEq_gen_gen hK hY hZ e e₂
  have m1 := sYY.finrank_eq hU
  have g1 := sGG.finrank_eq hU
  have g2 := sGG.finrank_eq hY
  have g3 := sGG.finrank_eq hZ
  have g4 := sGG.finrank_eq hG2
  simp only [homSum_cons, homSum_nil, add_zero] at m1 g1 g2 g3 g4
  have c1 := hS.finrank_comm hU hG2
  have c2 := hS.finrank_comm hY hG2
  have c3 := hS.finrank_comm hZ hG2
  have c4 := hS.finrank_comm hU hY
  have c5 := hS.finrank_comm hU hZ
  have c6 := hS.finrank_comm hY hZ
  have hZZ : finrank k (Z ⟶ Z) ≠ 0 := by
    intro h0
    have hz := hρ.eq_zero_of_isZero hZ (hS.isZero_of_finrank_end_eq_zero hZ h0)
    rw [hρ.rank_sq_compl hK hY e hZ e₂] at hz
    have hr1 : r = 1 / 2 := by linarith
    rw [hr1] at hr
    norm_num at hr
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := by omega
  have o12 : finrank k (Y ⟶ Z) = 0 := by omega
  have o22 : finrank k (Z ⟶ Z) = 1 := by omega
  have o10 : finrank k (Y ⟶ 𝟙_ C) = 0 := by omega
  have o20 : finrank k (Z ⟶ 𝟙_ C) = 0 := by omega
  have o21 : finrank k (Z ⟶ Y) = 0 := by omega
  refine ⟨Z, hZ, ⟨e₂⟩, fun a b => ?_⟩
  fin_cases a <;> fin_cases b
  exacts [hu, hUY, o02, o10, hYY, o12, o20, o21, o22]

end StepThree

/-! ### The third tensor power of the generator -/

section Cube

variable (hK : K.IsFrobeniusClass k G) (hY : K Y) (hZ : K Z) (e : G ≅ 𝟙_ C ⊞ Y)
  (e₂ : Y ⊗ Y ≅ (𝟙_ C ⊞ Y) ⊞ Z)

include hK hY hZ e e₂

/-- `(G ⊗ G) ⊗ G` is the formal sum of five copies of `𝟙`, eight of `Y`, four of `Z` and of
`Z ⊗ Y`. -/
theorem finrank_gen_gen_gen_hom {W : C} (hW : K W) :
    finrank k ((G ⊗ G) ⊗ G ⟶ W) = 5 * finrank k (𝟙_ C ⟶ W) + 8 * finrank k (Y ⟶ W) +
      4 * finrank k (Z ⟶ W) + finrank k (Z ⊗ Y ⟶ W) := by
  have hU := hK.prop_unit
  have sYY := sumEq_sq hK hY hZ e₂
  have sU : K.SumEq k [𝟙_ C ⊗ G] [𝟙_ C, Y] :=
    (ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hU hK.prop_gen) (λ_ G)).trans
      (sumEq_gen hK hY e)
  have sY : K.SumEq k [Y ⊗ G] [Y, 𝟙_ C, Y, Z] :=
    (sumEq_tensor_gen hK hY e hY).trans
      ((ObjectProperty.SumEq.refl (L := [Y]) fun A hA => by
        rwa [List.mem_singleton.1 hA]).append sYY)
  have sZ := sumEq_tensor_gen hK hY e hZ
  have s := ((ObjectProperty.isRightCongr_gen hK).2 _ _ (sumEq_gen_gen hK hY hZ e e₂)).trans
    (sU.append (sY.append (sY.append (sU.append (sY.append sZ)))))
  have h := s.finrank_eq hW
  simp only [List.cons_append, List.nil_append, homSum_cons, homSum_nil, add_zero] at h
  omega

/-- `G ⊗ (G ⊗ G)` is the formal sum of five copies of `𝟙`, eight of `Y`, four of `Z` and of
`Y ⊗ Z`. -/
theorem finrank_gen_gen_gen_hom' {W : C} (hW : K W) :
    finrank k (G ⊗ (G ⊗ G) ⟶ W) = 5 * finrank k (𝟙_ C ⟶ W) + 8 * finrank k (Y ⟶ W) +
      4 * finrank k (Z ⟶ W) + finrank k (Y ⊗ Z ⟶ W) := by
  have hU := hK.prop_unit
  have sYY := sumEq_sq hK hY hZ e₂
  have sU : K.SumEq k [G ⊗ 𝟙_ C] [𝟙_ C, Y] :=
    (ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hK.prop_gen hU) (ρ_ G)).trans
      (sumEq_gen hK hY e)
  have sY : K.SumEq k [G ⊗ Y] [Y, 𝟙_ C, Y, Z] :=
    (sumEq_gen_tensor hK hY e hY).trans
      ((ObjectProperty.SumEq.refl (L := [Y]) fun A hA => by
        rwa [List.mem_singleton.1 hA]).append sYY)
  have sZ := sumEq_gen_tensor hK hY e hZ
  have s := ((ObjectProperty.isLeftCongr_gen hK).2 _ _ (sumEq_gen_gen hK hY hZ e e₂)).trans
    (sU.append (sY.append (sY.append (sU.append (sY.append sZ)))))
  have h := s.finrank_eq hW
  simp only [List.cons_append, List.nil_append, homSum_cons, homSum_nil, add_zero] at h
  omega

variable (horth : ∀ a b : Fin 3,
  finrank k (![𝟙_ C, Y, Z] a ⟶ ![𝟙_ C, Y, Z] b) = if a = b then 1 else 0)

include horth

omit e₂ in
/-- There is no non-zero morphism from `Z ⊗ Y` to the unit object. -/
theorem finrank_right_hom_unit : finrank k (Z ⊗ Y ⟶ 𝟙_ C) = 0 := by
  rw [finrank_tensor_compl_hom hK hY e hZ hK.prop_unit,
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Z) (λ_ Y)]
  exact horth 2 1

/-- The space of morphisms from `Z ⊗ Y` to `Y` is one-dimensional. -/
theorem finrank_right_hom_compl : finrank k (Z ⊗ Y ⟶ Y) = 1 := by
  have h := (sumEq_sq hK hY hZ e₂).finrank_eq hZ
  simp only [homSum_cons, homSum_nil, add_zero] at h
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := horth 0 2
  have o12 : finrank k (Y ⟶ Z) = 0 := horth 1 2
  have o22 : finrank k (Z ⟶ Z) = 1 := horth 2 2
  rw [finrank_tensor_compl_hom hK hY e hZ hY,
    hK.toIsSchurClass.finrank_comm hZ (hK.prop_tensor hY hY)]
  omega

omit e₂ in
/-- There is no non-zero morphism from `Y ⊗ Z` to the unit object. -/
theorem finrank_left_hom_unit : finrank k (Y ⊗ Z ⟶ 𝟙_ C) = 0 := by
  rw [finrank_compl_tensor_hom hK hY e hZ hK.prop_unit,
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Z) (ρ_ Y)]
  exact horth 2 1

/-- The space of morphisms from `Y ⊗ Z` to `Y` is one-dimensional. -/
theorem finrank_left_hom_compl : finrank k (Y ⊗ Z ⟶ Y) = 1 := by
  have h := (sumEq_sq hK hY hZ e₂).finrank_eq hZ
  simp only [homSum_cons, homSum_nil, add_zero] at h
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := horth 0 2
  have o12 : finrank k (Y ⟶ Z) = 0 := horth 1 2
  have o22 : finrank k (Z ⟶ Z) = 1 := horth 2 2
  rw [finrank_compl_tensor_hom hK hY e hZ hY,
    hK.toIsSchurClass.finrank_comm hZ (hK.prop_tensor hY hY)]
  omega

/-- The morphisms to `G ⊗ G` from an object `P` which is the formal sum of five copies of `𝟙`,
eight of `Y`, four of `Z` and of an object `X` with `dim Hom (X, 𝟙) = 0` and
`dim Hom (X, Y) = 1`. -/
theorem finrank_hom_gen_gen_of_formula {P X : C} (hP : K P)
    (hPf : ∀ W : C, K W → finrank k (P ⟶ W) = 5 * finrank k (𝟙_ C ⟶ W) +
      8 * finrank k (Y ⟶ W) + 4 * finrank k (Z ⟶ W) + finrank k (X ⟶ W))
    (hXU : finrank k (X ⟶ 𝟙_ C) = 0) (hXY : finrank k (X ⟶ Y) = 1) :
    finrank k (P ⟶ G ⊗ G) = 41 + finrank k (X ⟶ Z) := by
  have hS := hK.toIsSchurClass
  have hU := hK.prop_unit
  have hG2 : K (G ⊗ G) := hK.prop_tensor hK.prop_gen hK.prop_gen
  have f0 := (sumEq_gen_gen hK hY hZ e e₂).finrank_eq hP
  simp only [homSum_cons, homSum_nil, add_zero] at f0
  have c1 := hS.finrank_comm hP hG2
  have c2 := hS.finrank_comm hU hP
  have c3 := hS.finrank_comm hY hP
  have c4 := hS.finrank_comm hZ hP
  have p1 := hPf _ hU
  have p2 := hPf _ hY
  have p3 := hPf _ hZ
  have o00 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := horth 0 0
  have o01 : finrank k (𝟙_ C ⟶ Y) = 0 := horth 0 1
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := horth 0 2
  have o10 : finrank k (Y ⟶ 𝟙_ C) = 0 := horth 1 0
  have o11 : finrank k (Y ⟶ Y) = 1 := horth 1 1
  have o12 : finrank k (Y ⟶ Z) = 0 := horth 1 2
  have o20 : finrank k (Z ⟶ 𝟙_ C) = 0 := horth 2 0
  have o21 : finrank k (Z ⟶ Y) = 0 := horth 2 1
  have o22 : finrank k (Z ⟶ Z) = 1 := horth 2 2
  omega

/-- **Step 4.** The spaces of morphisms from `Z ⊗ Y` and from `Y ⊗ Z` to `Z` have the same
dimension, at most `1`: both are the excess over `41` of the dimension of the space of
morphisms from the third tensor power of `G` to the second. -/
theorem finrank_right_hom_eq_left (h5 : finrank k ((G ⊗ G) ⊗ G ⟶ G ⊗ G) ≤ 42) :
    finrank k (Z ⊗ Y ⟶ Z) = finrank k (Y ⊗ Z ⟶ Z) ∧ finrank k (Y ⊗ Z ⟶ Z) ≤ 1 := by
  have hG := hK.prop_gen
  have hG2 : K (G ⊗ G) := hK.prop_tensor hG hG
  have a := finrank_hom_gen_gen_of_formula hK hY hZ e e₂ horth (hK.prop_tensor hG2 hG)
    (fun W hW => finrank_gen_gen_gen_hom hK hY hZ e e₂ hW)
    (finrank_right_hom_unit hK hY hZ e horth) (finrank_right_hom_compl hK hY hZ e e₂ horth)
  have b := finrank_hom_gen_gen_of_formula hK hY hZ e e₂ horth (hK.prop_tensor hG hG2)
    (fun W hW => finrank_gen_gen_gen_hom' hK hY hZ e e₂ hW)
    (finrank_left_hom_unit hK hY hZ e horth) (finrank_left_hom_compl hK hY hZ e e₂ horth)
  have c := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ G G G)
    (Iso.refl (G ⊗ G))
  omega

variable {ρ : C → ℝ} {r : ℝ}

/-- **Step 5.** There is a non-zero morphism from `Y ⊗ Z` to `Z`: otherwise `I Y ≅ I 𝟙 ⊞ I Z`,
hence `G ⊗ Y ≅ G ⊞ G ⊗ Z` by restriction, so `Y ⊗ Z` has the rank of its summand `Y` and is
isomorphic to it; then `Z ⊗ Z` is the unit object and the rank of `Z` is `1` or `-1`. -/
theorem finrank_left_hom_ne_zero (hρ : IsRank K G ρ r) (hr : r ^ 2 = 5 * r - 2)
    {L : ObjectProperty D} {I : C ⥤ D} {T : D ⥤ D}
    (hI : HaagerupCount.IsInduction k K G L I T) (Res : D ⥤ C)
    (hResI : ∀ X, K X → Nonempty (Res.obj (I.obj X) ≅ G ⊗ X))
    (hResB : ∀ W W' : D, Nonempty (Res.obj (W ⊞ W') ≅ Res.obj W ⊞ Res.obj W')) :
    finrank k (Y ⊗ Z ⟶ Z) ≠ 0 := by
  intro hs
  have hS := hK.toIsSchurClass
  have hL := hI.schur
  have hU := hK.prop_unit
  have hG := hK.prop_gen
  have hYZ : K (Y ⊗ Z) := hK.prop_tensor hY hZ
  have hZ2 : K (Z ⊗ Z) := hK.prop_tensor hZ hZ
  have o00 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := horth 0 0
  have o01 : finrank k (𝟙_ C ⟶ Y) = 0 := horth 0 1
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := horth 0 2
  have o10 : finrank k (Y ⟶ 𝟙_ C) = 0 := horth 1 0
  have o11 : finrank k (Y ⟶ Y) = 1 := horth 1 1
  have o12 : finrank k (Y ⟶ Z) = 0 := horth 1 2
  have o20 : finrank k (Z ⟶ 𝟙_ C) = 0 := horth 2 0
  have o21 : finrank k (Z ⟶ Y) = 0 := horth 2 1
  have o22 : finrank k (Z ⟶ Z) = 1 := horth 2 2
  have sG := sumEq_gen hK hY e
  have sYY := sumEq_sq hK hY hZ e₂
  -- the numbers in the class `K`
  have n1 := (sumEq_gen_tensor hK hY e hZ).finrank_eq hZ
  have n2 := (sumEq_gen_tensor hK hY e hY).finrank_eq hU
  have n3 := (sumEq_gen_tensor hK hY e hY).finrank_eq hY
  have n4 := (sumEq_gen_tensor hK hY e hY).finrank_eq hZ
  have n5 := sG.finrank_eq hU
  have n6 := sG.finrank_eq hZ
  have m1 := sYY.finrank_eq hU
  have m2 := sYY.finrank_eq hY
  have m3 := sYY.finrank_eq hZ
  simp only [homSum_cons, homSum_nil, add_zero] at n1 n2 n3 n4 n5 n6 m1 m2 m3
  have c1 := hS.finrank_comm hZ (hK.prop_tensor hG hZ)
  have c2 := hS.finrank_comm hU (hK.prop_tensor hG hY)
  have c3 := hS.finrank_comm hY (hK.prop_tensor hG hY)
  have c4 := hS.finrank_comm hZ (hK.prop_tensor hG hY)
  have c5 := hS.finrank_comm hU hG
  have c6 := hS.finrank_comm hZ hG
  -- the numbers between the induced objects
  have b1 : finrank k (I.obj Z ⟶ I.obj Z) = 1 := by
    rw [hI.finrank_ind hZ hZ]
    omega
  have b2 : finrank k (I.obj (𝟙_ C) ⟶ I.obj (𝟙_ C)) = 1 := by
    rw [hI.finrank_ind hU hU,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl (𝟙_ C)) (ρ_ G)]
    omega
  have b3 : finrank k (I.obj (𝟙_ C) ⟶ I.obj Y) = 1 := by
    rw [hI.finrank_ind hU hY]
    omega
  have b4 : finrank k (I.obj Y ⟶ I.obj Y) = 2 := by
    rw [hI.finrank_ind hY hY]
    omega
  have b5 : finrank k (I.obj Z ⟶ I.obj Y) = 1 := by
    rw [hI.finrank_ind hZ hY]
    omega
  have b6 : finrank k (I.obj Z ⟶ I.obj (𝟙_ C)) = 0 := by
    rw [hI.finrank_ind hZ hU,
      ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Z) (ρ_ G)]
    omega
  have lU := hI.prop_ind hU
  have lY := hI.prop_ind hY
  have lZ := hI.prop_ind hZ
  -- `I Y ≅ I 𝟙 ⊞ I Z`
  obtain ⟨c, hc, ⟨g⟩⟩ := hL.exists_iso_biprod lU lY b2 (by rw [b3]; exact one_ne_zero)
  have d1 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl (I.obj (𝟙_ C))) g
  rw [hL.finrank_hom_biprod lU hc lU] at d1
  have d2 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) g g
  rw [hL.finrank_biprod_hom lU hc (hL.prop_biprod lU hc), hL.finrank_hom_biprod lU hc lU,
    hL.finrank_hom_biprod lU hc hc] at d2
  have d3 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl (I.obj Z)) g
  rw [hL.finrank_hom_biprod lU hc lZ] at d3
  have d4 := hL.finrank_comm hc lU
  obtain ⟨g'⟩ := hL.nonempty_iso_of_finrank_ne_zero lZ hc b1 (by omega) (by omega)
  -- `G ⊗ Y ≅ G ⊗ 𝟙 ⊞ G ⊗ Z`, and the rank of `Y ⊗ Z`
  obtain ⟨r1⟩ := hResI Y hY
  obtain ⟨r2⟩ := hResI (𝟙_ C) hU
  obtain ⟨r3⟩ := hResI Z hZ
  obtain ⟨r4⟩ := hResB (I.obj (𝟙_ C)) (I.obj Z)
  have h1 := hρ.iso (hK.prop_tensor hG hY)
    (r1.symm ≪≫ Res.mapIso (g ≪≫ biprod.mapIso (Iso.refl (I.obj (𝟙_ C))) g'.symm) ≪≫ r4 ≪≫
      biprod.mapIso r2 r3)
  rw [hρ.add (hK.prop_tensor hG hU) (hK.prop_tensor hG hZ), hρ.rank_gen_tensor hK hY e hY,
    hρ.rank_gen_tensor hK hY e hZ, hρ.iso (hK.prop_tensor hG hU) (ρ_ G), hρ.rank_gen hK,
    hρ.rank_tensor_compl hK hY e hY, hρ.rank_compl hK hY e,
    hρ.rank_sq_compl hK hY e hZ e₂] at h1
  have h2 : ρ (Y ⊗ Z) = r - 1 := by linarith
  -- `Y ⊗ Z ≅ Y`
  obtain ⟨W, hW, ⟨j⟩⟩ := hS.exists_iso_biprod hY hYZ o11
    (by rw [hS.finrank_comm hY hYZ, finrank_left_hom_compl hK hY hZ e e₂ horth]
        exact one_ne_zero)
  have h3 := hρ.iso hYZ j
  rw [hρ.add hY hW, h2, hρ.rank_compl hK hY e] at h3
  have hW0 : IsZero W := hρ.isZero hW (by linarith)
  have j' : Y ⊗ Z ≅ Y := j ≪≫ (isoBiprodZero hW0).symm
  -- `Z ⊗ Z` has the morphisms of the unit object
  have cY := isRightCongr_compl hK hY e
  have cZ : K.IsRightCongr k Z :=
    ObjectProperty.IsRightCongr.of_biprod hK
      (ObjectProperty.IsRightCongr.of_iso hK (ObjectProperty.IsRightCongr.tensor hK cY cY) e₂)
      (ObjectProperty.IsRightCongr.biprod hK (ObjectProperty.isRightCongr_unit hK) cY) hZ
  have s1 := cZ.2 _ _ sYY
  have s2 : K.SumEq k [(Y ⊗ Y) ⊗ Z] [Y ⊗ Y] :=
    ObjectProperty.SumEq.of_iso hS (hK.prop_tensor (hK.prop_tensor hY hY) hZ)
      (α_ Y Y Z ≪≫ whiskerLeftIso Y j')
  have hZZf : ∀ W : C, K W → finrank k (Z ⊗ Z ⟶ W) = finrank k (𝟙_ C ⟶ W) := by
    intro W hW
    have t1 := s1.finrank_eq hW
    have t2 := s2.finrank_eq hW
    have t3 := sYY.finrank_eq hW
    simp only [List.map_cons, List.map_nil, homSum_cons, homSum_nil, add_zero] at t1 t2 t3
    have t4 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (λ_ Z) (Iso.refl W)
    have t5 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) j' (Iso.refl W)
    omega
  have q1 := hZZf _ hU
  have q2 := hZZf _ hZ2
  have q3 := hS.finrank_comm hU hZ2
  obtain ⟨i⟩ := hS.nonempty_iso_of_finrank_ne_zero hZ2 hU (by omega) o00 (by omega)
  have h4 := hρ.iso hZ2 i
  rw [hρ.rank_tensor_sq_compl hK hY e hZ e₂ hZ, hρ.rank_sq_compl hK hY e hZ e₂, hρ.unit] at h4
  have h5 : (r - 1) ^ 2 - r = 2 * r - 1 := by linarith
  rw [h5] at h4
  have hr1 : r = 1 / 2 := by linarith
  rw [hr1] at hr
  norm_num at hr

end Cube

/-! ### The last step: the remainders -/

section Remainder

variable (hS : K.IsSchurClass k) (hU : K (𝟙_ C)) (hY : K Y) (hZ : K Z)
  (horth : ∀ a b : Fin 3,
    finrank k (![𝟙_ C, Y, Z] a ⟶ ![𝟙_ C, Y, Z] b) = if a = b then 1 else 0)

include hS hU hY hZ horth

omit [MonoidalPreadditive C] in
/-- **Step 6.** Let `𝟙`, `Y`, `Z` be members of a Schur class with one-dimensional
endomorphisms and no non-zero morphisms between two of them, `X` a member with
`dim Hom (X, 𝟙) = 0`, `dim Hom (X, Y) = dim Hom (X, Z) = 1`, and `P` a member which is the formal
sum of five copies of `𝟙`, eight of `Y`, four of `Z` and of `X`, with endomorphisms of dimension
at most `133`. Then `X ≅ Y ⊞ Z ⊞ V`, where `V` receives no non-zero morphism from `𝟙`, `Y`, `Z`
and has endomorphisms of dimension at most `2`. -/
theorem exists_iso_biprod_of_formula {P X : C} (hP : K P) (hX : K X)
    (hPf : ∀ W : C, K W → finrank k (P ⟶ W) = 5 * finrank k (𝟙_ C ⟶ W) +
      8 * finrank k (Y ⟶ W) + 4 * finrank k (Z ⟶ W) + finrank k (X ⟶ W))
    (hXU : finrank k (X ⟶ 𝟙_ C) = 0) (hXY : finrank k (X ⟶ Y) = 1)
    (hXZ : finrank k (X ⟶ Z) = 1) (hPP : finrank k (P ⟶ P) ≤ 133) :
    ∃ V : C, K V ∧ Nonempty (X ≅ (Y ⊞ Z) ⊞ V) ∧
      (∀ a : Fin 3, finrank k (![𝟙_ C, Y, Z] a ⟶ V) = 0) ∧ finrank k (V ⟶ V) ≤ 2 := by
  have o00 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := horth 0 0
  have o01 : finrank k (𝟙_ C ⟶ Y) = 0 := horth 0 1
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := horth 0 2
  have o10 : finrank k (Y ⟶ 𝟙_ C) = 0 := horth 1 0
  have o11 : finrank k (Y ⟶ Y) = 1 := horth 1 1
  have o12 : finrank k (Y ⟶ Z) = 0 := horth 1 2
  have o20 : finrank k (Z ⟶ 𝟙_ C) = 0 := horth 2 0
  have o21 : finrank k (Z ⟶ Y) = 0 := horth 2 1
  have o22 : finrank k (Z ⟶ Z) = 1 := horth 2 2
  obtain ⟨W, hW, ⟨f₁⟩⟩ := hS.exists_iso_biprod hY hX o11
    (by rw [hS.finrank_comm hY hX, hXY]; exact one_ne_zero)
  have n : finrank k (Z ⟶ W) ≠ 0 := by
    have h := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl Z) f₁
    rw [hS.finrank_hom_biprod hY hW hZ, hS.finrank_comm hZ hX, hXZ, o21] at h
    omega
  obtain ⟨V, hV, ⟨f₂⟩⟩ := hS.exists_iso_biprod hZ hW o22 n
  have f : X ≅ (Y ⊞ Z) ⊞ V :=
    f₁ ≪≫ biprod.mapIso (Iso.refl Y) f₂ ≪≫ (biprod.associator Y Z V).symm
  have sX : K.SumEq k [X] [Y, Z, V] :=
    ((ObjectProperty.SumEq.of_iso hS hX f).trans
      (ObjectProperty.SumEq.biprod hS (hS.prop_biprod hY hZ) hV)).trans
      ((ObjectProperty.SumEq.biprod hS hY hZ).append
        (ObjectProperty.SumEq.refl (L := [V]) fun A hA => by rwa [List.mem_singleton.1 hA]))
  have x1 := sX.finrank_eq hU
  have x2 := sX.finrank_eq hY
  have x3 := sX.finrank_eq hZ
  have x4 := sX.finrank_eq hV
  have x5 := sX.finrank_eq hP
  simp only [homSum_cons, homSum_nil, add_zero] at x1 x2 x3 x4 x5
  have p1 := hPf _ hU
  have p2 := hPf _ hY
  have p3 := hPf _ hZ
  have p4 := hPf _ hV
  have p5 := hPf _ hP
  have c1 := hS.finrank_comm hU hP
  have c2 := hS.finrank_comm hY hP
  have c3 := hS.finrank_comm hZ hP
  have c4 := hS.finrank_comm hV hP
  have c5 := hS.finrank_comm hU hV
  have c6 := hS.finrank_comm hY hV
  have c7 := hS.finrank_comm hZ hV
  have v1 : finrank k (𝟙_ C ⟶ V) = 0 := by omega
  have v2 : finrank k (Y ⟶ V) = 0 := by omega
  have v3 : finrank k (Z ⟶ V) = 0 := by omega
  refine ⟨V, hV, ⟨f⟩, fun a => ?_, by omega⟩
  fin_cases a
  exacts [v1, v2, v3]

end Remainder

/-! ### The Temperley–Lieb part -/

/-- **Row L-T.** Let `K` be a Frobenius class with generator `G`, with an induction `I`, `T` to
a Schur class `L` (`X ↦ M ⊗_N X`) and a restriction functor `Res` with `Res (I X) ≅ G ⊗ X`
that preserves binary direct sums, and a rank `ρ` on `K`: invariant under isomorphisms, additive,
`ρ (A ⊗ G) = r ρ A`, `ρ 𝟙 = 1`, zero only on zero objects, where `r ^ 2 = 5 r - 2`. If the
dimensions of `Hom (𝟙, G)`, `End G`, `End (G ⊗ G)`, `Hom (G ⊗ G ⊗ G, G ⊗ G)`,
`End (G ⊗ G ⊗ G)` are `1` and at most `2`, `14`, `42`, `133`, then `G` has the Temperley–Lieb
structure up to the third level. -/
theorem exists_temperleyLieb (hK : K.IsFrobeniusClass k G)
    {L : ObjectProperty D} {I : C ⥤ D} {T : D ⥤ D} (hI : HaagerupCount.IsInduction k K G L I T)
    (Res : D ⥤ C) (hResI : ∀ X, K X → Nonempty (Res.obj (I.obj X) ≅ G ⊗ X))
    (hResB : ∀ W W' : D, Nonempty (Res.obj (W ⊞ W') ≅ Res.obj W ⊞ Res.obj W'))
    (ρ : C → ℝ) {r : ℝ} (hr : r ^ 2 = 5 * r - 2)
    (hρiso : ∀ {A B : C}, K A → (A ≅ B) → ρ A = ρ B)
    (hρadd : ∀ {A B : C}, K A → K B → ρ (A ⊞ B) = ρ A + ρ B)
    (hρG : ∀ {A : C}, K A → ρ (A ⊗ G) = r * ρ A) (hρ1 : ρ (𝟙_ C) = 1)
    (hρ0 : ∀ {A : C}, K A → ρ A = 0 → IsZero A)
    (h1 : finrank k (𝟙_ C ⟶ G) = 1) (h2 : finrank k (G ⟶ G) ≤ 2)
    (h4 : finrank k (G ⊗ G ⟶ G ⊗ G) ≤ 14)
    (h5 : finrank k ((G ⊗ G) ⊗ G ⟶ G ⊗ G) ≤ 42)
    (h6 : finrank k ((G ⊗ G) ⊗ G ⟶ (G ⊗ G) ⊗ G) ≤ 133) :
    ∃ Y Z V V' : C, TemperleyLieb k K G Y Z V V' := by
  have hρ : IsRank K G ρ r := ⟨hρiso, hρadd, hρG, hρ1, hρ0⟩
  have hS := hK.toIsSchurClass
  have hU := hK.prop_unit
  have hG := hK.prop_gen
  have hG2 : K (G ⊗ G) := hK.prop_tensor hG hG
  obtain ⟨Y, hY, ⟨e⟩, hUY, hYY⟩ := exists_iso_unit_biprod hK hρ hr h1 h2
  have ht := finrank_sq_hom_compl_ne_zero hK hρ hr hI Res hResI hY e hUY hYY
  obtain ⟨Z, hZ, ⟨e₂⟩, horth⟩ := exists_iso_sq hK hρ hr hY e hUY hYY ht h4
  obtain ⟨hs, hs'⟩ := finrank_right_hom_eq_left hK hY hZ e e₂ horth h5
  have hs'' := finrank_left_hom_ne_zero hK hY hZ e e₂ horth hρ hr hI Res hResI hResB
  have h6' : finrank k (G ⊗ (G ⊗ G) ⟶ G ⊗ (G ⊗ G)) ≤ 133 := by
    rwa [← ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ G G G) (α_ G G G)]
  obtain ⟨V, hV, ⟨f⟩, hV0, hVV⟩ := exists_iso_biprod_of_formula hS hU hY hZ horth
    (hK.prop_tensor hG2 hG) (hK.prop_tensor hZ hY)
    (fun W hW => finrank_gen_gen_gen_hom hK hY hZ e e₂ hW)
    (finrank_right_hom_unit hK hY hZ e horth) (finrank_right_hom_compl hK hY hZ e e₂ horth)
    (by omega) h6
  obtain ⟨V', hV', ⟨f'⟩, hV'0, hV'V'⟩ := exists_iso_biprod_of_formula hS hU hY hZ horth
    (hK.prop_tensor hG hG2) (hK.prop_tensor hY hZ)
    (fun W hW => finrank_gen_gen_gen_hom' hK hY hZ e e₂ hW)
    (finrank_left_hom_unit hK hY hZ e horth) (finrank_left_hom_compl hK hY hZ e e₂ horth)
    (by omega) h6'
  exact ⟨Y, Z, V, V',
    { prop_Y := hY
      prop_Z := hZ
      prop_V := hV
      prop_V' := hV'
      gen := ⟨e⟩
      sq := ⟨e₂⟩
      right := ⟨f⟩
      left := ⟨f'⟩
      orth := horth
      hom_V := hV0
      hom_V' := hV'0
      end_V := hVV
      end_V' := hV'V' }⟩

end CategoryTheory.AsaedaHaagerupCount
