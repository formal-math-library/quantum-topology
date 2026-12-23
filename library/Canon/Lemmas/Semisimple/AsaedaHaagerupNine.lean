import Canon.Lemmas.Semisimple.AsaedaHaagerupBounds
import Canon.Lemmas.Semisimple.AsaedaHaagerupCalculus

/-!
# Counting for the Asaeda–Haagerup pair: the nine objects

Let `K` be a Frobenius class with generator `G` in a linear monoidal category, `S` a member with
`S ⊗ S ≅ 𝟙`, and let `G` have the Temperley–Lieb structure `G ≅ 𝟙 ⊞ Y`, `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`.
If the dimensions of the spaces of morphisms between the words in `G` and `S` obey the bounds
of `CategoryTheory.AsaedaHaagerupCount.Bounds`, then the eight objects `𝟙, Y, Z, S Z, S Y, S,
S Y S, Y S` are orthonormal, `Y S Y ≅ S Y S ⊞ R` where `R` has one-dimensional endomorphisms and
no non-zero morphisms to the eight, and `S Z S ≅ Z` (`CategoryTheory.AsaedaHaagerupCount.
exists_nine`).

Write `⟨A, B⟩` for the dimension of the space of morphisms `A ⟶ B`. Every word in `G` and `S` of
length at most three is a formal sum of the words in `Y`, `Z` and `S`, so each bound is a sum of
numbers `⟨A, B⟩` over pairs of such words; the bounds are sharp enough to give the
orthonormality of the eight (`Bounds.finrank_hom_eight`) and the morphisms out of `Y S Y`
(`Bounds.finrank_hom_word_eight`). Frobenius reciprocity for `Y` gives
`⟨Y S Y, Y S Y⟩ = 1 + ⟨S Z S, Z⟩` (`Bounds.finrank_end_word`). If `⟨S Z S, Z⟩` were zero, then
`S Y S ≅ Y S Y`, hence `Y Y S ≅ Y S Y S Y ≅ S Y Y` (`sqInvolIso`), and `Z S` would be a summand
of `S Y Y` without being one of `S`, `S Y`, `S Z` (`Bounds.finrank_conj`).
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.AsaedaHaagerupCount

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]

variable {K : ObjectProperty C} {G S Y Z V V' : C}

/-- The eight objects `𝟙, Y, Z, S Z, S Y, S, S Y S, Y S`: the nine without `R`. -/
def eight (S Y Z : C) : Fin 8 → C :=
  ![𝟙_ C, Y, Z, S ⊗ Z, S ⊗ Y, S, S ⊗ (Y ⊗ S), Y ⊗ S]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasBinaryBiproducts C] in
/-- The nine objects are the eight, with `R` inserted in the seventh place. -/
theorem nine_succAbove (S Y Z R : C) (i : Fin 8) :
    nine S Y Z R ((6 : Fin 9).succAbove i) = eight S Y Z i := by
  fin_cases i <;> rfl

/-! ### The words of length at most three -/

namespace TemperleyLieb

variable (hK : K.IsFrobeniusClass k G) (h : TemperleyLieb k K G Y Z V V')

include hK h

omit [MonoidalLinear k C] in
/-- `G ⊗ G` is the formal sum of `𝟙, Y, Y, 𝟙, Y, Z`. -/
theorem sumEq_gen_sq : K.SumEq k [G ⊗ G] [𝟙_ C, Y, Y, 𝟙_ C, Y, Z] :=
  (h.sumEq_tensor_gen hK hK.prop_gen).trans ((h.sumEq_gen hK).append
    ((h.sumEq_gen_tensor hK h.prop_Y).trans
      ((ObjectProperty.SumEq.singleton h.prop_Y).append (h.sumEq_sq hK))))

omit [MonoidalLinear k C] in
/-- `A ⊗ (G ⊗ G)` is the formal sum of `A, A Y, A Y, A, A Y, A Z`. -/
theorem sumEq_tensor_gen_sq {A : C} (hA : K A) :
    K.SumEq k [A ⊗ (G ⊗ G)] [A, A ⊗ Y, A ⊗ Y, A, A ⊗ Y, A ⊗ Z] := by
  have hAG := hK.prop_tensor hA hK.prop_gen
  have hAY := hK.prop_tensor hA h.prop_Y
  have h0 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor hA (hK.prop_tensor hK.prop_gen hK.prop_gen)) (α_ A G G).symm
  have h1 := h.sumEq_tensor_gen hK hAG
  have h2 := h.sumEq_tensor_gen hK hA
  have h3 := (h.isRightCongr_Y hK).2 _ _ h2
  have h4 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hAY h.prop_Y)
    (α_ A Y Y)
  have h5 := h.sumEq_tensor_sq hK hA
  exact h0.trans (h1.trans (h2.append
    (h3.trans ((ObjectProperty.SumEq.singleton hAY).append (h4.trans h5)))))

omit [MonoidalLinear k C] in
/-- `G ⊗ (A ⊗ G)` is the formal sum of `A, A Y, Y A, Y A Y`. -/
theorem sumEq_gen_tensor_gen {A : C} (hA : K A) :
    K.SumEq k [G ⊗ (A ⊗ G)] [A, A ⊗ Y, Y ⊗ A, Y ⊗ (A ⊗ Y)] := by
  have h2 := h.sumEq_tensor_gen hK hA
  exact (h.sumEq_gen_tensor hK (hK.prop_tensor hA hK.prop_gen)).trans
    (h2.append ((h.isLeftCongr_Y hK).2 _ _ h2))

/-- `S ⊗ (G ⊗ S)` is the formal sum of `𝟙` and `S Y S`, for `S` with `S ⊗ S ≅ 𝟙`. -/
theorem sumEq_invol_gen_invol (hS : K S) (e : S ⊗ S ≅ 𝟙_ C) :
    K.SumEq k [S ⊗ (G ⊗ S)] [𝟙_ C, S ⊗ (Y ⊗ S)] :=
  ((ObjectProperty.isLeftCongr_of_invol hK hS e).2 _ _ (h.sumEq_gen_tensor hK hS)).trans
    ((ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hS hS) e).append
      (ObjectProperty.SumEq.singleton (hK.prop_tensor hS (hK.prop_tensor h.prop_Y hS))))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The eight objects belong to the class. -/
theorem prop_eight (hS : K S) (a : Fin 8) : K (eight S Y Z a) := by
  fin_cases a
  exacts [hK.prop_unit, h.prop_Y, h.prop_Z, hK.prop_tensor hS h.prop_Z,
    hK.prop_tensor hS h.prop_Y, hS, hK.prop_tensor hS (hK.prop_tensor h.prop_Y hS),
    hK.prop_tensor h.prop_Y hS]

end TemperleyLieb

/-! ### The eight objects are orthonormal -/

section Eight

variable (hK : K.IsFrobeniusClass k G) (hS : K S) (e : S ⊗ S ≅ 𝟙_ C)
  (hTL : TemperleyLieb k K G Y Z V V') (hB : Bounds k G S)

include hK hS e hTL hB

/-- The objects `𝟙, Y, Z` have no non-zero morphisms to `S Z, S Y, S, S Y S, Y S`. -/
theorem Bounds.finrank_hom_eq_zero (a : Fin 3) (b : Fin 5) :
    finrank k (![𝟙_ C, Y, Z] a ⟶ ![S ⊗ Z, S ⊗ Y, S, S ⊗ (Y ⊗ S), Y ⊗ S] b) = 0 := by
  have o00 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := hTL.orth 0 0
  have wG := hTL.sumEq_gen hK
  have wGG := hTL.sumEq_gen_sq hK
  have wSG := hTL.sumEq_tensor_gen hK hS
  have wGS := hTL.sumEq_gen_tensor hK hS
  have wSGS := hTL.sumEq_invol_gen_invol hK hS e
  have wSGG := hTL.sumEq_tensor_gen_sq hK hS
  have f1 : (finrank k (𝟙_ C ⟶ S) = 0 ∧ finrank k (𝟙_ C ⟶ S ⊗ Y) = 0) ∧
      finrank k (Y ⟶ S) = 0 ∧ finrank k (Y ⟶ S ⊗ Y) = 0 := by
    have b := wG.finrank_eq_pairSum hK.toIsSchurClass wSG
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_G_SG
    omega
  have f2 : finrank k (𝟙_ C ⟶ Y ⊗ S) = 0 ∧ finrank k (Y ⟶ Y ⊗ S) = 0 := by
    have b := wG.finrank_eq_pairSum hK.toIsSchurClass wGS
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_G_GS
    omega
  have f3 : finrank k (𝟙_ C ⟶ S ⊗ (Y ⊗ S)) = 0 ∧ finrank k (Y ⟶ S ⊗ (Y ⊗ S)) = 0 := by
    have b := wG.finrank_eq_pairSum hK.toIsSchurClass wSGS
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_G_SGS
    omega
  have f5 : finrank k (Z ⟶ S) = 0 ∧ finrank k (Z ⟶ S ⊗ Y) = 0 := by
    have b := wGG.finrank_eq_pairSum hK.toIsSchurClass wSG
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GG_SG
    omega
  have f6 : finrank k (Z ⟶ Y ⊗ S) = 0 := by
    have b := wGG.finrank_eq_pairSum hK.toIsSchurClass wGS
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GG_GS
    omega
  have f7 : finrank k (Z ⟶ S ⊗ (Y ⊗ S)) = 0 := by
    have b := wGG.finrank_eq_pairSum hK.toIsSchurClass wSGS
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GG_SGS
    omega
  have f8 : finrank k (𝟙_ C ⟶ S ⊗ Z) = 0 ∧ finrank k (Y ⟶ S ⊗ Z) = 0 ∧
      finrank k (Z ⟶ S ⊗ Z) = 0 := by
    have b := wGG.finrank_eq_pairSum hK.toIsSchurClass wSGG
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GG_SGG
    omega
  fin_cases a <;> fin_cases b
  exacts [f8.1, f1.1.2, f1.1.1, f3.1, f2.1, f8.2.1, f1.2.2, f1.2.1, f3.2, f2.2, f8.2.2, f5.2,
    f5.1, f7, f6]

/-- The eight objects `𝟙, Y, Z, S Z, S Y, S, S Y S, Y S` are orthonormal. -/
theorem Bounds.finrank_hom_eight (a b : Fin 8) :
    finrank k (eight S Y Z a ⟶ eight S Y Z b) = if a = b then 1 else 0 := by
  have hE := hTL.prop_eight hK hS
  suffices H : ∀ a b : Fin 8, a ≤ b →
      finrank k (eight S Y Z a ⟶ eight S Y Z b) = if a = b then 1 else 0 by
    rcases le_total a b with hab | hab
    · exact H a b hab
    · rw [hK.finrank_comm (hE a) (hE b), H b a hab]
      simp only [eq_comm]
  have z := hB.finrank_hom_eq_zero hK hS e hTL
  have o00 : finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := hTL.orth 0 0
  have o11 : finrank k (Y ⟶ Y) = 1 := hTL.orth 1 1
  have o22 : finrank k (Z ⟶ Z) = 1 := hTL.orth 2 2
  have o01 : finrank k (𝟙_ C ⟶ Y) = 0 := hTL.orth 0 1
  have o02 : finrank k (𝟙_ C ⟶ Z) = 0 := hTL.orth 0 2
  have o12 : finrank k (Y ⟶ Z) = 0 := hTL.orth 1 2
  have o10 : finrank k (Y ⟶ 𝟙_ C) = 0 := hTL.orth 1 0
  have o20 : finrank k (Z ⟶ 𝟙_ C) = 0 := hTL.orth 2 0
  have o21 : finrank k (Z ⟶ Y) = 0 := hTL.orth 2 1
  have z03 : finrank k (𝟙_ C ⟶ S ⊗ Z) = 0 := z 0 0
  have z04 : finrank k (𝟙_ C ⟶ S ⊗ Y) = 0 := z 0 1
  have z05 : finrank k (𝟙_ C ⟶ S) = 0 := z 0 2
  have z06 : finrank k (𝟙_ C ⟶ S ⊗ (Y ⊗ S)) = 0 := z 0 3
  have z07 : finrank k (𝟙_ C ⟶ Y ⊗ S) = 0 := z 0 4
  have z13 : finrank k (Y ⟶ S ⊗ Z) = 0 := z 1 0
  have z14 : finrank k (Y ⟶ S ⊗ Y) = 0 := z 1 1
  have z15 : finrank k (Y ⟶ S) = 0 := z 1 2
  have z16 : finrank k (Y ⟶ S ⊗ (Y ⊗ S)) = 0 := z 1 3
  have z17 : finrank k (Y ⟶ Y ⊗ S) = 0 := z 1 4
  have z23 : finrank k (Z ⟶ S ⊗ Z) = 0 := z 2 0
  have z24 : finrank k (Z ⟶ S ⊗ Y) = 0 := z 2 1
  have z25 : finrank k (Z ⟶ S) = 0 := z 2 2
  have z26 : finrank k (Z ⟶ S ⊗ (Y ⊗ S)) = 0 := z 2 3
  have z27 : finrank k (Z ⟶ Y ⊗ S) = 0 := z 2 4
  have d33 : finrank k (S ⊗ Z ⟶ S ⊗ Z) = 1 := (finrank_tensorLeft_hom e e Z Z).trans o22
  have d44 : finrank k (S ⊗ Y ⟶ S ⊗ Y) = 1 := (finrank_tensorLeft_hom e e Y Y).trans o11
  have d55 : finrank k (S ⟶ S) = 1 := (finrank_invol_hom_invol e).trans hK.finrank_end_unit
  have d77 : finrank k (Y ⊗ S ⟶ Y ⊗ S) = 1 := (finrank_tensorRight_hom e e Y Y).trans o11
  have d66 : finrank k (S ⊗ (Y ⊗ S) ⟶ S ⊗ (Y ⊗ S)) = 1 :=
    (finrank_tensorLeft_hom e e (Y ⊗ S) (Y ⊗ S)).trans d77
  have f34 : finrank k (S ⊗ Z ⟶ S ⊗ Y) = 0 := (finrank_tensorLeft_hom e e Z Y).trans o21
  have f35 : finrank k (S ⊗ Z ⟶ S) = 0 := (finrank_tensor_hom_invol e Z).trans o20
  have f36 : finrank k (S ⊗ Z ⟶ S ⊗ (Y ⊗ S)) = 0 :=
    (finrank_tensorLeft_hom e e Z (Y ⊗ S)).trans z27
  have f45 : finrank k (S ⊗ Y ⟶ S) = 0 := (finrank_tensor_hom_invol e Y).trans o10
  have f46 : finrank k (S ⊗ Y ⟶ S ⊗ (Y ⊗ S)) = 0 :=
    (finrank_tensorLeft_hom e e Y (Y ⊗ S)).trans z17
  have f56 : finrank k (S ⟶ S ⊗ (Y ⊗ S)) = 0 := (finrank_invol_hom_tensor e (Y ⊗ S)).trans z07
  have f67 : finrank k (S ⊗ (Y ⊗ S) ⟶ Y ⊗ S) = 0 :=
    (ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ S Y S).symm
      (Iso.refl (Y ⊗ S))).trans ((finrank_tensorRight_hom e e (S ⊗ Y) Y).trans
        ((hK.finrank_comm (hE 4) hTL.prop_Y).trans z14))
  have f4 : finrank k (S ⟶ Y ⊗ S) = 0 ∧ finrank k (S ⊗ Y ⟶ Y ⊗ S) = 0 := by
    have b := (hTL.sumEq_tensor_gen hK hS).finrank_eq_pairSum hK.toIsSchurClass
      (hTL.sumEq_gen_tensor hK hS)
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_SG_GS
    omega
  have f37 : finrank k (S ⊗ Z ⟶ Y ⊗ S) = 0 := by
    have b := (hTL.sumEq_gen_tensor_gen hK hS).finrank_eq_pairSum hK.toIsSchurClass
      (hTL.sumEq_tensor_gen_sq hK hS)
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GSG_SGG
    have h := hK.finrank_comm (hE 3) (hE 7)
    change finrank k (S ⊗ Z ⟶ Y ⊗ S) = finrank k (Y ⊗ S ⟶ S ⊗ Z) at h
    omega
  intro a b
  fin_cases a <;> fin_cases b
  exacts [fun _ => o00, fun _ => o01, fun _ => o02, fun _ => z03, fun _ => z04, fun _ => z05,
    fun _ => z06, fun _ => z07,
    fun h => absurd h (by decide), fun _ => o11, fun _ => o12, fun _ => z13, fun _ => z14,
    fun _ => z15, fun _ => z16, fun _ => z17,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => o22, fun _ => z23,
    fun _ => z24, fun _ => z25, fun _ => z26, fun _ => z27,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => d33, fun _ => f34, fun _ => f35, fun _ => f36, fun _ => f37,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ => d44, fun _ => f45, fun _ => f46, fun _ => f4.2,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => d55, fun _ => f56,
    fun _ => f4.1,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => d66, fun _ => f67,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ => d77]

/-- The word `Y S Y` has a one-dimensional space of morphisms to `S Y S` and no non-zero
morphism to the seven other objects. -/
theorem Bounds.finrank_hom_word_eight (a : Fin 8) :
    finrank k (Y ⊗ (S ⊗ Y) ⟶ eight S Y Z a) = if a = 6 then 1 else 0 := by
  have hE := hTL.prop_eight hK hS
  have orth := hB.finrank_hom_eight hK hS e hTL
  have hQ : K (Y ⊗ (S ⊗ Y)) := hK.prop_tensor hTL.prop_Y (hE 4)
  have d44 : finrank k (S ⊗ Y ⟶ S ⊗ Y) = 1 := orth 4 4
  have d55 : finrank k (S ⟶ S) = 1 := orth 5 5
  have d77 : finrank k (Y ⊗ S ⟶ Y ⊗ S) = 1 := orth 7 7
  have wGSG := hTL.sumEq_gen_tensor_gen hK hS
  have f11 : finrank k (Y ⊗ (S ⊗ Y) ⟶ 𝟙_ C) = 0 ∧ finrank k (Y ⊗ (S ⊗ Y) ⟶ Y) = 0 ∧
      finrank k (Y ⊗ (S ⊗ Y) ⟶ Z) = 0 := by
    have b := wGSG.finrank_eq_pairSum hK.toIsSchurClass (hTL.sumEq_gen_sq hK)
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GSG_GG
    omega
  have f12 : finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ Z) = 0 ∧ finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ Y) = 0 ∧
      finrank k (Y ⊗ (S ⊗ Y) ⟶ S) = 0 := by
    have b := wGSG.finrank_eq_pairSum hK.toIsSchurClass (hTL.sumEq_tensor_gen_sq hK hS)
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GSG_SGG
    omega
  have f9 : finrank k (Y ⊗ (S ⊗ Y) ⟶ Y ⊗ S) = 0 := by
    have b := wGSG.finrank_eq_pairSum hK.toIsSchurClass (hTL.sumEq_gen_tensor hK hS)
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.hom_GSG_GS
    omega
  have f10 : finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ (Y ⊗ S)) = 1 := by
    have b := (hTL.sumEq_invol_gen_invol hK hS e).finrank_eq_pairSum hK.toIsSchurClass wGSG
    simp only [pairSum_cons_left, pairSum_nil_left, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at b
    have c := hB.finrank_hom_SGS_GSG hK hS
    have h1 : finrank k (𝟙_ C ⟶ S) = 0 := orth 0 5
    have h2 : finrank k (𝟙_ C ⟶ S ⊗ Y) = 0 := orth 0 4
    have h3 : finrank k (𝟙_ C ⟶ Y ⊗ S) = 0 := orth 0 7
    have h4 := hK.finrank_comm hK.prop_unit hQ
    have h5 : finrank k (S ⊗ (Y ⊗ S) ⟶ S) = 0 := orth 6 5
    have h6 : finrank k (S ⊗ (Y ⊗ S) ⟶ S ⊗ Y) = 0 := orth 6 4
    have h7 : finrank k (S ⊗ (Y ⊗ S) ⟶ Y ⊗ S) = 0 := orth 6 7
    have h8 := hK.finrank_comm (hE 6) hQ
    change finrank k (S ⊗ (Y ⊗ S) ⟶ Y ⊗ (S ⊗ Y)) = finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ (Y ⊗ S)) at h8
    omega
  fin_cases a
  exacts [f11.1, f11.2.1, f11.2.2, f12.1, f12.2.1, f12.2.2, f10, f9]

/-- `dim Hom (S (Y Y), Z S) = dim Hom (S Z S, Z)`. -/
theorem Bounds.finrank_hom_invol_sq :
    finrank k (S ⊗ (Y ⊗ Y) ⟶ Z ⊗ S) = finrank k (S ⊗ (Z ⊗ S) ⟶ Z) := by
  have orth := hB.finrank_hom_eight hK hS e hTL
  have h1 := (hTL.sumEq_tensor_sq hK hS).finrank_eq (hK.prop_tensor hTL.prop_Z hS)
  simp only [homSum_cons, homSum_nil, add_zero] at h1
  have h2 : finrank k (S ⟶ Z ⊗ S) = 0 := (finrank_invol_hom_tensor' e Z).trans (orth 0 2)
  have h3 : finrank k (S ⊗ Y ⟶ Z ⊗ S) = 0 :=
    (ObjectProperty.finrank_tensor_invol_hom e (S ⊗ Y) Z).symm.trans
      ((ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ S Y S) (Iso.refl Z)).trans
        (orth 6 2))
  have h4 : finrank k (S ⊗ Z ⟶ Z ⊗ S) = finrank k (S ⊗ (Z ⊗ S) ⟶ Z) :=
    (ObjectProperty.finrank_tensor_invol_hom e (S ⊗ Z) Z).symm.trans
      (ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ S Z S) (Iso.refl Z))
  omega

/-- `dim End (Y S Y) = 1 + dim Hom (S Z S, Z)`. -/
theorem Bounds.finrank_end_word :
    finrank k (Y ⊗ (S ⊗ Y) ⟶ Y ⊗ (S ⊗ Y)) = 1 + finrank k (S ⊗ (Z ⊗ S) ⟶ Z) := by
  have hSY : K (S ⊗ Y) := hK.prop_tensor hS hTL.prop_Y
  have hZS : K (Z ⊗ S) := hK.prop_tensor hTL.prop_Z hS
  have hQ : K (Y ⊗ (S ⊗ Y)) := hK.prop_tensor hTL.prop_Y hSY
  have h1 := hTL.finrank_tensorLeft_Y hK hSY hQ
  have h2 := hK.finrank_comm hSY (hK.prop_tensor hTL.prop_Y hQ)
  have h3 : finrank k (Y ⊗ (Y ⊗ (S ⊗ Y)) ⟶ S ⊗ Y) = finrank k ((Y ⊗ Y) ⊗ (S ⊗ Y) ⟶ S ⊗ Y) :=
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ Y Y (S ⊗ Y)).symm (Iso.refl _)
  have h4 := (hTL.sumEq_sq_tensor hK hSY).finrank_eq hSY
  simp only [homSum_cons, homSum_nil, add_zero] at h4
  have h5 : finrank k (S ⊗ Y ⟶ S ⊗ Y) = 1 := hB.finrank_hom_eight hK hS e hTL 4 4
  have h6 : finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ Y) = 0 := hB.finrank_hom_word_eight hK hS e hTL 4
  have h7 : finrank k (Z ⊗ (S ⊗ Y) ⟶ S ⊗ Y) = finrank k ((Z ⊗ S) ⊗ Y ⟶ S ⊗ Y) :=
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ Z S Y).symm (Iso.refl _)
  have h8 := hTL.finrank_tensorRight_Y hK hZS hSY
  have h9 := hK.finrank_comm hZS (hK.prop_tensor hSY hTL.prop_Y)
  have h10 : finrank k ((S ⊗ Y) ⊗ Y ⟶ Z ⊗ S) = finrank k (S ⊗ (Y ⊗ Y) ⟶ Z ⊗ S) :=
    ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (α_ S Y Y) (Iso.refl _)
  have h11 := hB.finrank_hom_invol_sq hK hS e hTL
  omega

end Eight

/-- If `S ⊗ S ≅ 𝟙` and `S ⊗ (Y ⊗ S) ≅ Y ⊗ (S ⊗ Y)`, then `(Y ⊗ Y) ⊗ S ≅ S ⊗ (Y ⊗ Y)`: both are
isomorphic to the word `Y S Y S Y`. -/
def sqInvolIso (e : S ⊗ S ≅ 𝟙_ C) (φ : S ⊗ (Y ⊗ S) ≅ Y ⊗ (S ⊗ Y)) :
    (Y ⊗ Y) ⊗ S ≅ S ⊗ (Y ⊗ Y) :=
  α_ Y Y S ≪≫ whiskerLeftIso Y (involTensorIso e (Y ⊗ S)).symm ≪≫
    whiskerLeftIso Y (whiskerLeftIso S φ) ≪≫ whiskerLeftIso Y (α_ S Y (S ⊗ Y)).symm ≪≫
    (α_ Y (S ⊗ Y) (S ⊗ Y)).symm ≪≫ whiskerRightIso φ.symm (S ⊗ Y) ≪≫
    α_ S (Y ⊗ S) (S ⊗ Y) ≪≫ whiskerLeftIso S (α_ Y S (S ⊗ Y)) ≪≫
    whiskerLeftIso S (whiskerLeftIso Y (involTensorIso e Y))

section Nine

variable (hK : K.IsFrobeniusClass k G) (hS : K S) (e : S ⊗ S ≅ 𝟙_ C)
  (hTL : TemperleyLieb k K G Y Z V V') (hB : Bounds k G S)

include hK hS e hTL hB

/-- `dim Hom (S Z S, Z) = 1`: otherwise `S Y S ≅ Y S Y`, hence `Y Y S ≅ S Y Y`, and `Z S` would
be a summand of `S Y Y` without being one of `S`, `S Y`, `S Z`. -/
theorem Bounds.finrank_conj : finrank k (S ⊗ (Z ⊗ S) ⟶ Z) = 1 := by
  have hE := hTL.prop_eight hK hS
  have orth := hB.finrank_hom_eight hK hS e hTL
  have o22 : finrank k (Z ⟶ Z) = 1 := orth 2 2
  have d : finrank k (S ⊗ (Z ⊗ S) ⟶ S ⊗ (Z ⊗ S)) = 1 :=
    (finrank_tensorLeft_hom e e (Z ⊗ S) (Z ⊗ S)).trans ((finrank_tensorRight_hom e e Z Z).trans o22)
  have hSZS : K (S ⊗ (Z ⊗ S)) := hK.prop_tensor hS (hK.prop_tensor hTL.prop_Z hS)
  by_cases h0 : finrank k (S ⊗ (Z ⊗ S) ⟶ Z) = 0
  · exfalso
    have hQ : K (Y ⊗ (S ⊗ Y)) := hK.prop_tensor hTL.prop_Y (hE 4)
    have hQQ := hB.finrank_end_word hK hS e hTL
    rw [h0] at hQQ
    have d66 : finrank k (S ⊗ (Y ⊗ S) ⟶ S ⊗ (Y ⊗ S)) = 1 := orth 6 6
    have r6 : finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ (Y ⊗ S)) = 1 := hB.finrank_hom_word_eight hK hS e hTL 6
    have hSYS : K (S ⊗ (Y ⊗ S)) := hE 6
    have hne : finrank k (S ⊗ (Y ⊗ S) ⟶ Y ⊗ (S ⊗ Y)) ≠ 0 := by
      rw [hK.finrank_comm hSYS hQ, r6]
      exact one_ne_zero
    obtain ⟨φ⟩ := hK.nonempty_iso_of_finrank_ne_zero hSYS hQ d66 hQQ hne
    have h1 := ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (sqInvolIso e φ)
      (Iso.refl (Z ⊗ S))
    have h2 := finrank_tensorRight_hom (k := k) e e (Y ⊗ Y) Z
    have h3 := (hTL.sumEq_sq hK).finrank_eq hTL.prop_Z
    simp only [homSum_cons, homSum_nil, add_zero] at h3
    have h4 := hB.finrank_hom_invol_sq hK hS e hTL
    omega
  · obtain ⟨ψ⟩ := hK.nonempty_iso_of_finrank_ne_zero hSZS hTL.prop_Z d o22 h0
    exact (ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) ψ (Iso.refl Z)).trans o22

end Nine

/-- **The nine objects.** In a Frobenius class with generator `G`, let `S` be a member with
`S ⊗ S ≅ 𝟙` and let `G` have the Temperley–Lieb structure `G ≅ 𝟙 ⊞ Y`, `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`.
If the dimensions of the spaces of morphisms between the words in `G` and `S` obey the bounds,
then the eight objects `𝟙, Y, Z, S Z, S Y, S, S Y S, Y S` are orthonormal, `S Y S` is a direct
summand of `Y S Y` whose complement `R` has one-dimensional endomorphisms and no non-zero
morphisms to the eight, and `S Z S ≅ Z`. -/
theorem exists_nine (hK : K.IsFrobeniusClass k G) (hS : K S) (hSS : Nonempty (S ⊗ S ≅ 𝟙_ C))
    (hTL : TemperleyLieb k K G Y Z V V') (hB : Bounds k G S) :
    ∃ R : C, Nine k K S Y Z R := by
  obtain ⟨e⟩ := hSS
  have hE := hTL.prop_eight hK hS
  have orth := hB.finrank_hom_eight hK hS e hTL
  have row := hB.finrank_hom_word_eight hK hS e hTL
  have hSYS : K (S ⊗ (Y ⊗ S)) := hE 6
  have hQ : K (Y ⊗ (S ⊗ Y)) := hK.prop_tensor hTL.prop_Y (hE 4)
  have d66 : finrank k (S ⊗ (Y ⊗ S) ⟶ S ⊗ (Y ⊗ S)) = 1 := orth 6 6
  have r6 : finrank k (Y ⊗ (S ⊗ Y) ⟶ S ⊗ (Y ⊗ S)) = 1 := row 6
  have hcomm := hK.finrank_comm hSYS hQ
  obtain ⟨R, hR, ⟨φ⟩⟩ := hK.exists_iso_biprod hSYS hQ d66 (by rw [hcomm, r6]; exact one_ne_zero)
  have t1 := hB.finrank_conj hK hS e hTL
  have o22 : finrank k (Z ⟶ Z) = 1 := orth 2 2
  have hconj : Nonempty (S ⊗ (Z ⊗ S) ≅ Z) :=
    hK.nonempty_iso_of_finrank_ne_zero (hK.prop_tensor hS (hK.prop_tensor hTL.prop_Z hS))
      hTL.prop_Z ((finrank_tensorLeft_hom e e (Z ⊗ S) (Z ⊗ S)).trans
        ((finrank_tensorRight_hom e e Z Z).trans o22)) o22 (by rw [t1]; exact one_ne_zero)
  have hQQ := hB.finrank_end_word hK hS e hTL
  rw [t1] at hQQ
  have hsplit : ∀ X, K X → finrank k (Y ⊗ (S ⊗ Y) ⟶ X) =
      finrank k (S ⊗ (Y ⊗ S) ⟶ X) + finrank k (R ⟶ X) := fun X hX => by
    rw [ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) φ (Iso.refl X),
      hK.finrank_biprod_hom hSYS hR hX]
  have hRE : ∀ a, finrank k (R ⟶ eight S Y Z a) = 0 := by
    intro a
    have h1 := hsplit _ (hE a)
    have h2 : finrank k (S ⊗ (Y ⊗ S) ⟶ eight S Y Z a) = if (6 : Fin 8) = a then 1 else 0 :=
      orth 6 a
    rw [row a, h2] at h1
    by_cases h : a = 6
    · rw [if_pos h, if_pos h.symm] at h1
      omega
    · rw [if_neg h, if_neg (Ne.symm h)] at h1
      omega
  have hRR : finrank k (R ⟶ R) = 1 := by
    have h1 := hsplit _ hQ
    have h2 := hsplit _ hR
    have h3 := hK.finrank_comm hQ hR
    have h4 := hK.finrank_comm hSYS hR
    have h5 : finrank k (R ⟶ S ⊗ (Y ⊗ S)) = 0 := hRE 6
    omega
  refine ⟨R, hR, ⟨φ⟩, hconj, fun a b => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove 6 a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove 6 b with rfl | ⟨j, rfl⟩
  · rw [if_pos rfl]
    exact hRR
  · rw [nine_succAbove, if_neg (Fin.succAbove_ne 6 j).symm]
    exact hRE j
  · rw [nine_succAbove, if_neg (Fin.succAbove_ne 6 i)]
    exact (hK.finrank_comm (hE i) hR).trans (hRE i)
  · rw [nine_succAbove, nine_succAbove, orth i j]
    simp only [Fin.succAbove_right_inj]

end CategoryTheory.AsaedaHaagerupCount
