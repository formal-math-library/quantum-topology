import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Semisimple.HaagerupInduced
import Canon.Lemmas.Subfactor.AsaedaHaagerupGram

/-!
# The six induced objects of the Asaeda–Haagerup fusion rules

Let `K` be a Frobenius class of a monoidal category `C` with generator `G`, and let nine members
`T = nine S Y Z R` of `K` be orthonormal, with the products `T a ⊗ G` and `G ⊗ T a` given by
the two tables of the first graph of the Asaeda–Haagerup pair. Let `I : C ⥤ D` ("induction",
`X ↦ M ⊗_N X`) and `T : D ⥤ D` ("tensoring with `G` on the right") be as in
`CategoryTheory.HaagerupCount.IsInduction`. Then `I 𝟙` is a direct summand of `I Y`, its
complement `c` is a direct summand of `I Z`, and `I S` is a direct summand of `I (Y ⊗ S)`; with
`e`, `c'` the complements, the six objects `I 𝟙`, `c`, `e`, `I (S ⊗ Y)`, `I S`, `c'` have
one-dimensional endomorphisms, no non-zero morphisms between two of them, and the spaces of
morphisms from their products with `G` to them have the dimensions
`Subfactor.AsaedaHaagerupGram.dualTable`; every object with one-dimensional endomorphisms that
receives a non-zero morphism from such a product is isomorphic to one of the six
(`CategoryTheory.AsaedaHaagerupCount.exists_six`).

All dimensions reduce to `C` by `IsInduction.finrank_ind` and `T (I X) ≅ I (X ⊗ G)`, where they
are entries of products of the two tables
(`CategoryTheory.HaagerupCount.IsInduction.finrank_ind_hom_ind`). The six objects are
combinations with integer coefficients of the nine induced objects `I (T a)`
(`CategoryTheory.AsaedaHaagerupCount.sixCoeff`, for instance `e = I Z - I Y + I 𝟙`), so the
dimensions for them follow by additivity, and the numbers are checked by `decide`.
-/

open CategoryTheory Limits Module MonoidalCategory

universe v' u' v u

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [HasBinaryBiproducts D]

/-! ### Morphisms between induced objects -/

namespace HaagerupCount.IsInduction

variable {K : ObjectProperty C} {G : C} {L : ObjectProperty D} {I : C ⥤ D} {T : D ⥤ D}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → C} {QR QL : Matrix ι ι ℕ}

section

variable (hI : IsInduction k K G L I T) (hK : K.IsFrobeniusClass k G) (hB : ∀ a, K (B a))
  (horth : ∀ a b, finrank k (B a ⟶ B b) = if a = b then 1 else 0)
  (hQR : ∀ a, K.HasMultiplicity k B (fun b => QR b a) (B a ⊗ G))
  (hQL : ∀ a, K.HasMultiplicity k B (fun b => QL b a) (G ⊗ B a))

include hI hK hB horth hQL

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Morphisms between the images under induction of two members of an orthonormal family `B`
of a Frobenius class: their dimension is an entry of the table `QL` of the products `G ⊗ B a`. -/
theorem finrank_ind_hom_ind (a b : ι) : finrank k (I.obj (B a) ⟶ I.obj (B b)) = QL a b := by
  rw [hI.finrank_ind (hB a) (hB b)]
  exact (hQL b).finrank_hom_left hK.toIsSchurClass hB horth a

include hQR

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Morphisms from the image under induction of a member of an orthonormal family `B`, tensored
with `G`, to the image of another member: their dimension is an entry of the product of the
tables `QR` of the products `B a ⊗ G` and `QL` of the products `G ⊗ B a`. -/
theorem finrank_step_ind_hom_ind (a b : ι) :
    finrank k (T.obj (I.obj (B a)) ⟶ I.obj (B b)) = ∑ u, QR u a * QL u b := by
  obtain ⟨e⟩ := hI.step_ind (B a)
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e (Iso.refl _),
    hI.finrank_ind (hQR a).1 (hB b)]
  exact ObjectProperty.HasMultiplicity.finrank_hom hK.toIsSchurClass hB horth (hQR a) (hQL b)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Morphisms between the images under induction of two members of an orthonormal family `B`,
both tensored with `G`: their dimension is an entry of the product of the tables `QR`, `QL` and
`QR`. -/
theorem finrank_step_ind_hom_step_ind (a b : ι) :
    finrank k (T.obj (I.obj (B a)) ⟶ T.obj (I.obj (B b))) =
      ∑ u, QR u a * ∑ w, QL u w * QR w b := by
  obtain ⟨e⟩ := hI.step_ind (B a)
  obtain ⟨e'⟩ := hI.step_ind (B b)
  rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e e',
    hI.finrank_ind (hQR a).1 (hQR b).1]
  exact ObjectProperty.HasMultiplicity.finrank_hom hK.toIsSchurClass hB horth (hQR a)
    (ObjectProperty.HasMultiplicity.tensorLeft hK hB QL hQL (hQR b))

end

end HaagerupCount.IsInduction

namespace AsaedaHaagerupCount

open Subfactor.AsaedaHaagerupGram (rightTable leftTable dualTable)

/-! ### The numbers -/

/-- The six induced objects `I 𝟙, c, e, I (S Y), I S, c'` as combinations of the images under
induction of the nine objects `𝟙, Y, Z, S Z, S Y, S, R, S Y S, Y S`: from `I Y ≅ I 𝟙 ⊞ c`,
`I Z ≅ c ⊞ e` and `I (Y S) ≅ I S ⊞ c'`, the rows are `I 𝟙`, `I Y - I 𝟙`, `I Z - I Y + I 𝟙`,
`I (S Y)`, `I S` and `I (Y S) - I S`. -/
def sixCoeff : Matrix (Fin 6) (Fin 9) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     -1, 1, 0, 0, 0, 0, 0, 0, 0;
     1, -1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0, 1]

/-- The dimensions of the spaces of morphisms between the six objects: the combinations
`sixCoeff` are orthonormal for the table of the products with `G` on the left. -/
theorem sum_sixCoeff_leftTable : ∀ i j : Fin 6,
    ∑ a, ∑ b, sixCoeff i a * sixCoeff j b * (leftTable a b : ℤ) = if i = j then 1 else 0 := by
  decide

/-- The dimensions of the spaces of morphisms from the six objects tensored with `G` to the six
objects are the numbers of paths of length two in the second graph. -/
theorem sum_sixCoeff_rightTable_leftTable : ∀ i j : Fin 6,
    ∑ a, ∑ b, sixCoeff i a * sixCoeff j b * ((∑ u, rightTable u a * leftTable u b : ℕ) : ℤ) =
      (dualTable i j : ℤ) := by
  decide

/-- The dimensions of the spaces of endomorphisms of the six objects tensored with `G` are the
sums of the squares of the rows of the table of the second graph. -/
theorem sum_sixCoeff_rightTable_leftTable_rightTable : ∀ i : Fin 6,
    ∑ a, ∑ b, sixCoeff i a * sixCoeff i b *
      ((∑ u, rightTable u a * ∑ w, leftTable u w * rightTable w b : ℕ) : ℤ) =
        ((∑ j, dualTable i j ^ 2 : ℕ) : ℤ) := by
  decide

variable {K : ObjectProperty C} {G S Y Z R : C}

omit [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] [Preadditive D]
  [HasBinaryBiproducts D] in
/-- A number `φ` attached to the objects of `D` that adds up along `I Y ≅ I 𝟙 ⊞ c`,
`I Z ≅ c ⊞ e` and `I (Y ⊗ S) ≅ I S ⊞ c'` takes on the six objects the values of the
combinations `sixCoeff` of its values on the images of the nine objects. -/
theorem natCast_six_eq_sum_sixCoeff (I : C ⥤ D) {c e c' : D} (φ : D → ℕ)
    (h₁ : φ (I.obj Y) = φ (I.obj (𝟙_ C)) + φ c) (h₂ : φ (I.obj Z) = φ c + φ e)
    (h₃ : φ (I.obj (Y ⊗ S)) = φ (I.obj S) + φ c') (i : Fin 6) :
    (φ (six I S Y c e c' i) : ℤ) = ∑ a, sixCoeff i a * (φ (I.obj (nine S Y Z R a)) : ℤ) := by
  fin_cases i <;> simp [Fin.sum_univ_succ, sixCoeff, six, nine] <;> omega

/-! ### The six objects -/

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The six induced objects.** Let the nine objects be orthonormal members of a Frobenius
class `K` with generator `G`, with the two tables, and let `I`, `T` be an induction to a Schur
class `L`. Then there are `c`, `e`, `c'` in `L` (the complements in `I Y ≅ I 𝟙 ⊞ c`,
`I Z ≅ c ⊞ e`, `I (Y ⊗ S) ≅ I S ⊞ c'`) such that the six objects
`I 𝟙, c, e, I (S ⊗ Y), I S, c'` are orthonormal, the dimensions of the spaces of morphisms from
`T (A i)` to `A j` are the entries of `dualTable`, and every member of `L` with one-dimensional
endomorphisms that receives a non-zero morphism from some `T (A i)` is isomorphic to one of the
six. -/
theorem exists_six (hK : K.IsFrobeniusClass k G) (hT : ∀ a, K (nine S Y Z R a))
    (horth : ∀ a b, finrank k (nine S Y Z R a ⟶ nine S Y Z R b) = if a = b then 1 else 0)
    (hright : ∀ a, K.HasMultiplicity k (nine S Y Z R) (fun b => rightTable b a)
      (nine S Y Z R a ⊗ G))
    (hleft : ∀ a, K.HasMultiplicity k (nine S Y Z R) (fun b => leftTable b a)
      (G ⊗ nine S Y Z R a))
    {L : ObjectProperty D} {I : C ⥤ D} {T : D ⥤ D}
    (hI : HaagerupCount.IsInduction k K G L I T) :
    ∃ c e c' : D, L c ∧ L e ∧ L c' ∧
      (∀ i j, finrank k (six I S Y c e c' i ⟶ six I S Y c e c' j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank k (T.obj (six I S Y c e c' i) ⟶ six I S Y c e c' j) = dualTable i j) ∧
      ∀ (i : Fin 6) (W : D), L W → finrank k (W ⟶ W) = 1 →
        finrank k (T.obj (six I S Y c e c' i) ⟶ W) ≠ 0 →
          ∃ j, Nonempty (W ≅ six I S Y c e c' j) := by
  have hs : L.IsSchurClass k := hI.schur
  -- the images of the nine objects and the dimensions between them
  have hLJ : ∀ a, L (I.obj (nine S Y Z R a)) := fun a => hI.prop_ind (hT a)
  have G1 : ∀ a b, finrank k (I.obj (nine S Y Z R a) ⟶ I.obj (nine S Y Z R b)) =
      leftTable a b := hI.finrank_ind_hom_ind hK hT horth hleft
  have G2 : ∀ a b, finrank k (T.obj (I.obj (nine S Y Z R a)) ⟶ I.obj (nine S Y Z R b)) =
      ∑ u, rightTable u a * leftTable u b :=
    hI.finrank_step_ind_hom_ind hK hT horth hright hleft
  have G3 : ∀ a b,
      finrank k (T.obj (I.obj (nine S Y Z R a)) ⟶ T.obj (I.obj (nine S Y Z R b))) =
        ∑ u, rightTable u a * ∑ w, leftTable u w * rightTable w b :=
    hI.finrank_step_ind_hom_step_ind hK hT horth hright hleft
  -- the four counts are additive along a decomposition into two members of `L`
  have add₁ : ∀ {P Q B : D}, L P → L Q → (B ≅ P ⊞ Q) → ∀ W, L W →
      finrank k (B ⟶ W) = finrank k (P ⟶ W) + finrank k (Q ⟶ W) := fun hP hQ e₀ W hW => by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e₀ (Iso.refl W),
      hs.finrank_biprod_hom hP hQ hW]
  have add₂ : ∀ {P Q B : D}, L P → L Q → (B ≅ P ⊞ Q) → ∀ W, L W →
      finrank k (W ⟶ B) = finrank k (W ⟶ P) + finrank k (W ⟶ Q) := fun hP hQ e₀ W hW => by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl W) e₀,
      hs.finrank_hom_biprod hP hQ hW]
  have add₃ : ∀ {P Q B : D}, L P → L Q → (B ≅ P ⊞ Q) → ∀ W, L W →
      finrank k (T.obj B ⟶ W) = finrank k (T.obj P ⟶ W) + finrank k (T.obj Q ⟶ W) :=
    fun {P Q B} hP hQ e₀ W hW => by
      obtain ⟨e'⟩ := hI.step_biprod P Q
      exact add₁ (hI.prop_step hP) (hI.prop_step hQ) (T.mapIso e₀ ≪≫ e') W hW
  have add₄ : ∀ {P Q B : D}, L P → L Q → (B ≅ P ⊞ Q) → ∀ W, L W →
      finrank k (W ⟶ T.obj B) = finrank k (W ⟶ T.obj P) + finrank k (W ⟶ T.obj Q) :=
    fun {P Q B} hP hQ e₀ W hW => by
      obtain ⟨e'⟩ := hI.step_biprod P Q
      exact add₂ (hI.prop_step hP) (hI.prop_step hQ) (T.mapIso e₀ ≪≫ e') W hW
  -- the complement `c` of `I 𝟙` in `I Y` has one-dimensional endomorphisms and maps to `I Z`
  obtain ⟨c, hc, ⟨e₁⟩⟩ := hs.exists_iso_biprod (hLJ 0) (hLJ 1) (G1 0 0)
    (by rw [G1 0 1]; decide)
  have hcc : finrank k (c ⟶ c) = 1 := by
    have h1 := add₁ (hLJ 0) hc e₁ _ (hLJ 1)
    have h2 := add₂ (hLJ 0) hc e₁ _ hc
    have h3 := add₂ (hLJ 0) hc e₁ _ (hLJ 0)
    have h4 := hs.finrank_comm (hLJ 0) hc
    have h5 := G1 1 1
    have h6 := G1 0 1
    have h7 := G1 0 0
    have h8 : leftTable 1 1 = 2 := rfl
    have h9 : leftTable 0 1 = 1 := rfl
    have h10 : leftTable 0 0 = 1 := rfl
    omega
  have hcZ : finrank k (c ⟶ I.obj (nine S Y Z R 2)) ≠ 0 := by
    have h1 := add₁ (hLJ 0) hc e₁ _ (hLJ 2)
    have h2 := G1 1 2
    have h3 := G1 0 2
    have h4 : leftTable 1 2 = 1 := rfl
    have h5 : leftTable 0 2 = 0 := rfl
    omega
  -- the complement `e` of `c` in `I Z` and the complement `c'` of `I S` in `I (Y ⊗ S)`
  obtain ⟨e, he, ⟨e₂⟩⟩ := hs.exists_iso_biprod hc (hLJ 2) hcc hcZ
  obtain ⟨c', hc', ⟨e₃⟩⟩ := hs.exists_iso_biprod (hLJ 5) (hLJ 8) (G1 5 5)
    (by rw [G1 5 8]; decide)
  refine ⟨c, e, c', hc, he, hc', ?_⟩
  have hLA : ∀ i, L (six I S Y c e c' i) := fun i =>
    match i with
    | 0 => hLJ 0
    | 1 => hc
    | 2 => he
    | 3 => hLJ 4
    | 4 => hLJ 5
    | 5 => hc'
  -- the four counts on the six objects, from those on the images of the nine
  have c1 : ∀ i W, L W → (finrank k (six I S Y c e c' i ⟶ W) : ℤ) =
      ∑ a, sixCoeff i a * (finrank k (I.obj (nine S Y Z R a) ⟶ W) : ℤ) := fun i W hW =>
    natCast_six_eq_sum_sixCoeff I (fun X => finrank k (X ⟶ W)) (add₁ (hLJ 0) hc e₁ W hW)
      (add₁ hc he e₂ W hW) (add₁ (hLJ 5) hc' e₃ W hW) i
  have c2 : ∀ i W, L W → (finrank k (W ⟶ six I S Y c e c' i) : ℤ) =
      ∑ a, sixCoeff i a * (finrank k (W ⟶ I.obj (nine S Y Z R a)) : ℤ) := fun i W hW =>
    natCast_six_eq_sum_sixCoeff I (fun X => finrank k (W ⟶ X)) (add₂ (hLJ 0) hc e₁ W hW)
      (add₂ hc he e₂ W hW) (add₂ (hLJ 5) hc' e₃ W hW) i
  have c3 : ∀ i W, L W → (finrank k (T.obj (six I S Y c e c' i) ⟶ W) : ℤ) =
      ∑ a, sixCoeff i a * (finrank k (T.obj (I.obj (nine S Y Z R a)) ⟶ W) : ℤ) :=
    fun i W hW =>
      natCast_six_eq_sum_sixCoeff I (fun X => finrank k (T.obj X ⟶ W))
        (add₃ (hLJ 0) hc e₁ W hW) (add₃ hc he e₂ W hW) (add₃ (hLJ 5) hc' e₃ W hW) i
  have c4 : ∀ i W, L W → (finrank k (W ⟶ T.obj (six I S Y c e c' i)) : ℤ) =
      ∑ a, sixCoeff i a * (finrank k (W ⟶ T.obj (I.obj (nine S Y Z R a))) : ℤ) :=
    fun i W hW =>
      natCast_six_eq_sum_sixCoeff I (fun X => finrank k (W ⟶ T.obj X))
        (add₄ (hLJ 0) hc e₁ W hW) (add₄ hc he e₂ W hW) (add₄ (hLJ 5) hc' e₃ W hW) i
  -- the three tables
  have t1 : ∀ i j, finrank k (six I S Y c e c' i ⟶ six I S Y c e c' j) =
      if i = j then 1 else 0 := by
    intro i j
    have h : (finrank k (six I S Y c e c' i ⟶ six I S Y c e c' j) : ℤ) =
        if i = j then 1 else 0 := by
      rw [c1 i _ (hLA j), ← sum_sixCoeff_leftTable i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hLJ a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [G1 a b]
      ring
    exact_mod_cast h
  have t2 : ∀ i j, finrank k (T.obj (six I S Y c e c' i) ⟶ six I S Y c e c' j) =
      dualTable i j := by
    intro i j
    have h : (finrank k (T.obj (six I S Y c e c' i) ⟶ six I S Y c e c' j) : ℤ) =
        (dualTable i j : ℤ) := by
      rw [c3 i _ (hLA j), ← sum_sixCoeff_rightTable_leftTable i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hI.prop_step (hLJ a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [G2 a b]
      ring
    exact_mod_cast h
  have t3 : ∀ i, finrank k (T.obj (six I S Y c e c' i) ⟶ T.obj (six I S Y c e c' i)) =
      ∑ j, dualTable i j ^ 2 := by
    intro i
    have h : (finrank k (T.obj (six I S Y c e c' i) ⟶ T.obj (six I S Y c e c' i)) : ℤ) =
        ((∑ j, dualTable i j ^ 2 : ℕ) : ℤ) := by
      rw [c3 i _ (hI.prop_step (hLA i)), ← sum_sixCoeff_rightTable_leftTable_rightTable i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c4 i _ (hI.prop_step (hLJ a)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [G3 a b]
      ring
    exact_mod_cast h
  refine ⟨t1, t2, fun i W hW hW1 hne => ?_⟩
  refine hs.exists_iso_of_finrank_end_eq (T := six I S Y c e c') hLA t1 (hI.prop_step (hLA i)) ?_
    hW hW1 hne
  rw [t3 i]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs.finrank_comm (hLA j) (hI.prop_step (hLA i)), t2 i j]

end AsaedaHaagerupCount

end CategoryTheory
