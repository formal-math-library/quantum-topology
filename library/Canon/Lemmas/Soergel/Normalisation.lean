import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.TensorShift

/-!
# The two normalisations of the Rouquier complex

The complexes `B_i(-1) → R` and `R → B_i(1)` of a crossing and of its inverse in the
normalisation of Hogancamp and Mellit are the complexes `B_i → R(1)` and `R(-1) → B_i` of Elias
and Hogancamp, shifted by `Q T⁻¹` and `Q⁻¹ T`.  This file proves these two identifications and
transports the relations between the complexes of Elias and Hogancamp along them:

* `HtpyEquiv.shift_shift`, `HtpyEquiv.shift_zero`, `HtpyEquiv.shift_tensor_shift`: shifts
  compose, the shift by `(0, 0)` does nothing, and the shifts of the two factors of a tensor
  product add up;
* `HtpyData.shiftCone`: a shifted cone is a cone;
* `positiveEH_shift`, `negativeEH_shift`: the two identifications;
* `rouquierHM_htpyEquiv_of_mk_eq`: in the normalisation of Hogancamp and Mellit, the Rouquier
  complexes of two words of the same braid are homotopy equivalent;
* `rouquierHM_htpyEquiv_shift_rouquierEH`: the Rouquier complex of a word in the normalisation
  of Hogancamp and Mellit is the one of Elias and Hogancamp shifted by `(Q T⁻¹)^e`, where `e`
  is the exponent sum of the word.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Shift

variable (M : BimoduleComplex k n) (a b c d : ℤ)

/-- The identity from a complex to its shift multiplies the differential by `(-1)^b`. -/
theorem unshift_symm_d (m : M.carrier) :
    (unshift M a b).symm (M.d m) =
      ((b.negOnePow : ℤ) : k) • (M.shift a b).d ((unshift M a b).symm m) := by
  apply (unshift M a b).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, unshift_d, LinearEquiv.apply_symm_apply,
    smul_smul, negOnePow_mul_self, one_smul]

/-- The identity, as a linear equivalence from a twice shifted complex to the complex shifted
once by the sum of the two shifts. -/
def shiftShiftEquiv (e f : ℤ) :
    ((M.shift a b).shift c d).carrier ≃ₗ[k] (M.shift e f).carrier :=
  (unshift (M.shift a b) c d).trans ((unshift M a b).trans (unshift M e f).symm)

/-- The identity from a twice shifted complex to the complex shifted by the sum of the shifts
is a bimodule map preserving both degrees. -/
theorem shiftShiftEquiv_isBimodHom {e f : ℤ} (he : a + c = e) (hf : b + d = f) :
    IsBimodHom ((M.shift a b).shift c d) (M.shift e f) 0 0
      (shiftShiftEquiv M a b c d e f).toLinearMap :=
  ((isBimodHom_unshift_symm M e f).comp ((isBimodHom_unshift M a b).comp
    (isBimodHom_unshift (M.shift a b) c d))).congr_deg (by rw [← he]; ring) (by rw [← hf]; ring)

/-- The identity from a twice shifted complex to the complex shifted by the sum of the shifts
commutes with the differentials. -/
theorem shiftShiftEquiv_d {e f : ℤ} (hf : b + d = f) (m : ((M.shift a b).shift c d).carrier) :
    shiftShiftEquiv M a b c d e f (((M.shift a b).shift c d).d m) =
      (M.shift e f).d (shiftShiftEquiv M a b c d e f m) := by
  apply (unshift M e f).injective
  rw [unshift_d]
  change unshift M a b (unshift (M.shift a b) c d (((M.shift a b).shift c d).d m)) =
    ((f.negOnePow : ℤ) : k) • M.d (unshift M a b (unshift (M.shift a b) c d m))
  rw [unshift_d, map_smul, unshift_d, smul_smul, ← hf, Int.negOnePow_add]
  congr 1
  push_cast
  ring

/-- Shifts compose: `Q^c T^d (Q^a T^b M) ≃ Q^(a + c) T^(b + d) M`. -/
theorem HtpyEquiv.shift_shift {e f : ℤ} (he : a + c = e) (hf : b + d = f) :
    HtpyEquiv ((M.shift a b).shift c d) (M.shift e f) :=
  ⟨HtpyData.ofEquiv' (shiftShiftEquiv M a b c d e f) (shiftShiftEquiv_isBimodHom M a b c d he hf)
    (shiftShiftEquiv_d M a b c d hf)⟩

/-- The shift by `(0, 0)` does nothing. -/
theorem HtpyEquiv.shift_zero : HtpyEquiv (M.shift 0 0) M :=
  ⟨HtpyData.ofEquiv' (unshift M 0 0)
    ((isBimodHom_unshift M 0 0).congr_deg neg_zero neg_zero)
    (fun m => by rw [unshift_d, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul])⟩

end Shift

section ShiftCone

variable {A B A' B' : BimoduleComplex k n} (f : A.carrier →ₗ[k] B.carrier)
  (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (f' : A'.carrier →ₗ[k] B'.carrier)
  (hf' : A'.IsHom B' 1 f') (hd' : B'.d ∘ₗ f' + f' ∘ₗ A'.d = 0) (a b : ℤ)
  (eA : A.carrier ≃ₗ[k] A'.carrier) (eB : B.carrier ≃ₗ[k] B'.carrier)

/-- An element of a cone is homogeneous exactly when its two components are. -/
theorem mem_cone_piece_iff {p q : ℤ} {m : (cone A B f hf hd).carrier} :
    m ∈ (cone A B f hf hd).piece p q ↔
      coneFst A B f hf hd m ∈ A.piece p q ∧ coneSnd A B f hf hd m ∈ B.piece p q := Iff.rfl

/-- Linear equivalences of the two terms induce a linear equivalence of cones. -/
def coneCongrEquiv : (cone A B f hf hd).carrier ≃ₗ[k] (cone A' B' f' hf' hd').carrier :=
  LinearEquiv.ofLinearMap
    (coneInl A' B' f' hf' hd' ∘ₗ eA.toLinearMap ∘ₗ coneFst A B f hf hd +
      coneInr A' B' f' hf' hd' ∘ₗ eB.toLinearMap ∘ₗ coneSnd A B f hf hd)
    (coneInl A B f hf hd ∘ₗ eA.symm.toLinearMap ∘ₗ coneFst A' B' f' hf' hd' +
      coneInr A B f hf hd ∘ₗ eB.symm.toLinearMap ∘ₗ coneSnd A' B' f' hf' hd')
    (by
      ext u
      refine cone_ext A' B' f' hf' hd' ?_ ?_ <;>
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.add_apply, map_add, coneFst_coneInl, coneFst_coneInr, coneSnd_coneInl,
          coneSnd_coneInr, map_zero, add_zero, zero_add, LinearEquiv.apply_symm_apply,
          LinearMap.id_coe, id_eq])
    (by
      ext m
      refine cone_ext A B f hf hd ?_ ?_ <;>
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.add_apply, map_add, coneFst_coneInl, coneFst_coneInr, coneSnd_coneInl,
          coneSnd_coneInr, map_zero, add_zero, zero_add, LinearEquiv.symm_apply_apply,
          LinearMap.id_coe, id_eq])

/-- Linear equivalences of the two terms induce a linear equivalence from a shifted cone to a
cone. -/
def shiftConeEquiv :
    ((cone A B f hf hd).shift a b).carrier ≃ₗ[k] (cone A' B' f' hf' hd').carrier :=
  (unshift (cone A B f hf hd) a b).trans (coneCongrEquiv f hf hd f' hf' hd' eA eB)

/-- The first component of the image of an element of a shifted cone. -/
theorem coneFst_shiftConeEquiv (m : ((cone A B f hf hd).shift a b).carrier) :
    coneFst A' B' f' hf' hd' (shiftConeEquiv f hf hd f' hf' hd' a b eA eB m) =
      eA (coneFst A B f hf hd (unshift (cone A B f hf hd) a b m)) := by
  have h : shiftConeEquiv f hf hd f' hf' hd' a b eA eB m =
      coneInl A' B' f' hf' hd' (eA (coneFst A B f hf hd (unshift (cone A B f hf hd) a b m))) +
        coneInr A' B' f' hf' hd'
          (eB (coneSnd A B f hf hd (unshift (cone A B f hf hd) a b m))) := rfl
  rw [h, map_add, coneFst_coneInl, coneFst_coneInr, add_zero]

/-- The second component of the image of an element of a shifted cone. -/
theorem coneSnd_shiftConeEquiv (m : ((cone A B f hf hd).shift a b).carrier) :
    coneSnd A' B' f' hf' hd' (shiftConeEquiv f hf hd f' hf' hd' a b eA eB m) =
      eB (coneSnd A B f hf hd (unshift (cone A B f hf hd) a b m)) := by
  have h : shiftConeEquiv f hf hd f' hf' hd' a b eA eB m =
      coneInl A' B' f' hf' hd' (eA (coneFst A B f hf hd (unshift (cone A B f hf hd) a b m))) +
        coneInr A' B' f' hf' hd'
          (eB (coneSnd A B f hf hd (unshift (cone A B f hf hd) a b m))) := rfl
  rw [h, map_add, coneSnd_coneInl, coneSnd_coneInr, zero_add]

/-- The equivalence from a shifted cone to a cone induced by bimodule isomorphisms of the terms
of bidegree `(a, b)` is a bimodule map preserving both degrees. -/
theorem shiftConeEquiv_isBimodHom (hA : IsBimodHom A A' a b eA.toLinearMap)
    (hB : IsBimodHom B B' a b eB.toLinearMap) :
    IsBimodHom ((cone A B f hf hd).shift a b) (cone A' B' f' hf' hd') 0 0
      (shiftConeEquiv f hf hd f' hf' hd' a b eA eB).toLinearMap where
  xl p m := by
    refine cone_ext A' B' f' hf' hd' ?_ ?_
    · rw [(isBimodHom_coneFst A' B' f' hf' hd').xl, LinearEquiv.coe_coe, coneFst_shiftConeEquiv,
        coneFst_shiftConeEquiv, unshift_xl, (isBimodHom_coneFst A B f hf hd).xl]
      exact hA.xl p _
    · rw [(isBimodHom_coneSnd A' B' f' hf' hd').xl, LinearEquiv.coe_coe, coneSnd_shiftConeEquiv,
        coneSnd_shiftConeEquiv, unshift_xl, (isBimodHom_coneSnd A B f hf hd).xl]
      exact hB.xl p _
  xr p m := by
    refine cone_ext A' B' f' hf' hd' ?_ ?_
    · rw [(isBimodHom_coneFst A' B' f' hf' hd').xr, LinearEquiv.coe_coe, coneFst_shiftConeEquiv,
        coneFst_shiftConeEquiv, unshift_xr, (isBimodHom_coneFst A B f hf hd).xr]
      exact hA.xr p _
    · rw [(isBimodHom_coneSnd A' B' f' hf' hd').xr, LinearEquiv.coe_coe, coneSnd_shiftConeEquiv,
        coneSnd_shiftConeEquiv, unshift_xr, (isBimodHom_coneSnd A B f hf hd).xr]
      exact hB.xr p _
  mem p q m hm := by
    obtain ⟨h1, h2⟩ := (mem_cone_piece_iff f hf hd).1
      ((mem_shift_piece_iff (cone A B f hf hd) a b).1 hm)
    rw [add_zero, add_zero, mem_cone_piece_iff, LinearEquiv.coe_coe, coneFst_shiftConeEquiv,
      coneSnd_shiftConeEquiv]
    have e1 := hA.mem _ _ _ h1
    have e2 := hB.mem _ _ _ h2
    rw [sub_add_cancel, sub_add_cancel] at e1 e2
    exact ⟨e1, e2⟩

/-- The equivalence from a shifted cone to a cone commutes with the differentials when the
equivalences of the terms commute with the differentials and intertwine the two connecting maps,
each up to the sign `(-1)^b` of the shift. -/
theorem shiftConeEquiv_d
    (hAd : ∀ m, eA (A.d m) = ((b.negOnePow : ℤ) : k) • A'.d (eA m))
    (hBd : ∀ m, eB (B.d m) = ((b.negOnePow : ℤ) : k) • B'.d (eB m))
    (hφ : ∀ m, f' (eA m) = ((b.negOnePow : ℤ) : k) • eB (f m))
    (m : ((cone A B f hf hd).shift a b).carrier) :
    shiftConeEquiv f hf hd f' hf' hd' a b eA eB (((cone A B f hf hd).shift a b).d m) =
      (cone A' B' f' hf' hd').d (shiftConeEquiv f hf hd f' hf' hd' a b eA eB m) := by
  refine cone_ext A' B' f' hf' hd' ?_ ?_
  · rw [coneFst_shiftConeEquiv, unshift_d, cone_d_apply, cone_d_apply, map_smul, map_add,
      coneFst_coneInl, coneFst_coneInr, add_zero, map_smul, hAd, smul_smul, negOnePow_mul_self,
      one_smul, map_add, coneFst_coneInl, coneFst_coneInr, add_zero, coneFst_shiftConeEquiv]
  · rw [coneSnd_shiftConeEquiv, unshift_d, cone_d_apply, cone_d_apply, map_smul, map_add,
      coneSnd_coneInl, coneSnd_coneInr, zero_add, map_smul, map_add, hBd, smul_add, smul_smul,
      negOnePow_mul_self, one_smul, map_add, coneSnd_coneInl, coneSnd_coneInr, zero_add,
      coneFst_shiftConeEquiv, coneSnd_shiftConeEquiv, hφ]

/-- A shifted cone is isomorphic to a cone whose terms are isomorphic to the shifted terms,
compatibly with the connecting maps up to the sign of the shift. -/
def HtpyData.shiftCone (hA : IsBimodHom A A' a b eA.toLinearMap)
    (hB : IsBimodHom B B' a b eB.toLinearMap)
    (hAd : ∀ m, eA (A.d m) = ((b.negOnePow : ℤ) : k) • A'.d (eA m))
    (hBd : ∀ m, eB (B.d m) = ((b.negOnePow : ℤ) : k) • B'.d (eB m))
    (hφ : ∀ m, f' (eA m) = ((b.negOnePow : ℤ) : k) • eB (f m)) :
    HtpyData ((cone A B f hf hd).shift a b) (cone A' B' f' hf' hd') :=
  HtpyData.ofEquiv' (shiftConeEquiv f hf hd f' hf' hd' a b eA eB)
    (shiftConeEquiv_isBimodHom f hf hd f' hf' hd' a b eA eB hA hB)
    (shiftConeEquiv_d f hf hd f' hf' hd' a b eA eB hAd hBd hφ)

end ShiftCone

/-- Shifts of the two factors of a tensor product add up:
`(Q^a T^b M) ⊗ (Q^c T^d N) ≃ Q^(a + c) T^(b + d) (M ⊗ N)`. -/
theorem HtpyEquiv.shift_tensor_shift (M N : BimoduleComplex k n) (a b c d : ℤ) {e f : ℤ}
    (he : c + a = e) (hf : d + b = f) :
    HtpyEquiv ((M.shift a b).tensor (N.shift c d)) ((M.tensor N).shift e f) :=
  (HtpyEquiv.trans ⟨HtpyData.shiftTensor M (N.shift c d) a b⟩
    ((HtpyEquiv.tensorShift M N c d).shift a b)).trans
    (HtpyEquiv.shift_shift (M.tensor N) c d a b he hf)

end BimoduleComplex

open BimoduleComplex

section Letters

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The complex `B_i(-1) → R` of a positive crossing in the normalisation of Hogancamp and
Mellit is the complex `B_i → R(1)` of Elias and Hogancamp shifted by `Q T⁻¹`. -/
theorem positiveEH_shift : HtpyEquiv ((positiveEH k n i).shift 1 (-1)) (positiveHM k n i) := by
  have h0 : (regular k n).d = 0 := rfl
  have hneg : ((unshift (regular k n) (-1) 1).trans (LinearEquiv.neg k)).toLinearMap =
      -(unshift (regular k n) (-1) 1).toLinearMap := LinearMap.ext fun _ => rfl
  unfold positiveEH positiveHM
  refine ⟨HtpyData.shiftCone _ _ _ _ _ _ 1 (-1) (unshift (soergel k n i) 1 (-1)).symm
    ((unshift (regular k n) (-1) 1).trans (LinearEquiv.neg k)) ?_ ?_ ?_ ?_ ?_⟩
  · exact isBimodHom_unshift_symm (soergel k n i) 1 (-1)
  · rw [hneg]
    exact (isBimodHom_unshift (regular k n) (-1) 1).neg.congr_deg (by norm_num) rfl
  · exact fun m => unshift_symm_d (soergel k n i) 1 (-1) m
  · intro m
    rw [h0, LinearMap.zero_apply, smul_zero, shift_d_eq_zero _ _ _ h0, LinearMap.zero_apply,
      map_zero]
  · intro m
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul, LinearEquiv.trans_apply, LinearEquiv.neg_apply, neg_neg]
    rfl

/-- The complex `R → B_i(1)` of a negative crossing in the normalisation of Hogancamp and
Mellit is the complex `R(-1) → B_i` of Elias and Hogancamp shifted by `Q⁻¹ T`. -/
theorem negativeEH_shift : HtpyEquiv ((negativeEH k n i).shift (-1) 1) (negativeHM k n i) := by
  have h0 : (regular k n).d = 0 := rfl
  have hneg : ((unshift (regular k n) 1 (-1)).trans (LinearEquiv.neg k)).toLinearMap =
      -(unshift (regular k n) 1 (-1)).toLinearMap := LinearMap.ext fun _ => rfl
  unfold negativeEH negativeHM
  refine ⟨HtpyData.shiftCone _ _ _ _ _ _ (-1) 1
    ((unshift (regular k n) 1 (-1)).trans (LinearEquiv.neg k))
    (unshift (soergel k n i) (-1) 1).symm ?_ ?_ ?_ ?_ ?_⟩
  · rw [hneg]
    exact (isBimodHom_unshift (regular k n) 1 (-1)).neg.congr_deg rfl (by norm_num)
  · exact isBimodHom_unshift_symm (soergel k n i) (-1) 1
  · intro m
    rw [h0, LinearMap.zero_apply, smul_zero, shift_d_eq_zero _ _ _ h0, LinearMap.zero_apply,
      map_zero]
  · exact fun m => unshift_symm_d (soergel k n i) (-1) 1 m
  · intro m
    simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_smul, one_smul, LinearEquiv.trans_apply, LinearEquiv.neg_apply]
    exact map_neg (unitMap k n i) _

end Letters

section Words

variable (k : Type) [CommRing k] (n : ℕ)

/-- In the normalisation of Hogancamp and Mellit, the complexes of a crossing and of its inverse
are inverse to each other: `F_i ⊗ F_i⁻¹ ≃ R`. -/
theorem htpyEquiv_positiveHM_tensor_negativeHM (i : Fin (n - 1)) :
    HtpyEquiv ((positiveHM k n i).tensor (negativeHM k n i)) (regular k n) :=
  ((((positiveEH_shift k n i).symm.tensor (negativeEH_shift k n i).symm).trans
    (HtpyEquiv.shift_tensor_shift _ _ 1 (-1) (-1) 1 (e := 0) (f := 0) (by norm_num)
      (by norm_num))).trans (HtpyEquiv.shift_zero _)).trans
    (htpyEquiv_positiveEH_tensor_negativeEH k n i)

/-- In the normalisation of Hogancamp and Mellit, the complexes of a crossing and of its inverse
are inverse to each other: `F_i⁻¹ ⊗ F_i ≃ R`. -/
theorem htpyEquiv_negativeHM_tensor_positiveHM (i : Fin (n - 1)) :
    HtpyEquiv ((negativeHM k n i).tensor (positiveHM k n i)) (regular k n) :=
  ((((negativeEH_shift k n i).symm.tensor (positiveEH_shift k n i).symm).trans
    (HtpyEquiv.shift_tensor_shift _ _ (-1) 1 1 (-1) (e := 0) (f := 0) (by norm_num)
      (by norm_num))).trans (HtpyEquiv.shift_zero _)).trans
    (htpyEquiv_negativeEH_tensor_positiveEH k n i)

/-- The tensor product of the complexes of two positive crossings in the normalisation of
Hogancamp and Mellit is the one of Elias and Hogancamp shifted by `Q² T⁻²`. -/
theorem htpyEquiv_positiveHM_tensor (i j : Fin (n - 1)) :
    HtpyEquiv ((positiveHM k n i).tensor (positiveHM k n j))
      (((positiveEH k n i).tensor (positiveEH k n j)).shift 2 (-2)) :=
  ((positiveEH_shift k n i).symm.tensor (positiveEH_shift k n j).symm).trans
    (HtpyEquiv.shift_tensor_shift _ _ 1 (-1) 1 (-1) (e := 2) (f := -2) (by norm_num)
      (by norm_num))

/-- The tensor product of the complexes of three positive crossings in the normalisation of
Hogancamp and Mellit is the one of Elias and Hogancamp shifted by `Q³ T⁻³`. -/
theorem htpyEquiv_positiveHM_tensor_tensor (i j l : Fin (n - 1)) :
    HtpyEquiv (((positiveHM k n i).tensor (positiveHM k n j)).tensor (positiveHM k n l))
      ((((positiveEH k n i).tensor (positiveEH k n j)).tensor (positiveEH k n l)).shift 3 (-3)) :=
  ((htpyEquiv_positiveHM_tensor k n i j).tensor (positiveEH_shift k n l).symm).trans
    (HtpyEquiv.shift_tensor_shift _ _ 2 (-2) 1 (-1) (e := 3) (f := -3) (by norm_num)
      (by norm_num))

/-- In the normalisation of Hogancamp and Mellit, the complexes of distant crossings commute:
`F_i ⊗ F_j ≃ F_j ⊗ F_i` for `i + 2 ≤ j`. -/
theorem htpyEquiv_positiveHM_tensor_comm (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    HtpyEquiv ((positiveHM k n i).tensor (positiveHM k n j))
      ((positiveHM k n j).tensor (positiveHM k n i)) :=
  ((htpyEquiv_positiveHM_tensor k n i j).trans
    ((htpyEquiv_positiveEH_tensor_comm k n i j hij).shift 2 (-2))).trans
    (htpyEquiv_positiveHM_tensor k n j i).symm

/-- In the normalisation of Hogancamp and Mellit, the complexes of adjacent crossings satisfy
the braid relation: `(F_i ⊗ F_j) ⊗ F_i ≃ (F_j ⊗ F_i) ⊗ F_j` for `j = i + 1`. -/
theorem htpyEquiv_positiveHM_tensor_braid (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    HtpyEquiv (((positiveHM k n i).tensor (positiveHM k n j)).tensor (positiveHM k n i))
      (((positiveHM k n j).tensor (positiveHM k n i)).tensor (positiveHM k n j)) :=
  ((htpyEquiv_positiveHM_tensor_tensor k n i j i).trans
    ((htpyEquiv_positiveEH_tensor_braid k n i j hij).shift 3 (-3))).trans
    (htpyEquiv_positiveHM_tensor_tensor k n j i j).symm

/-- The Rouquier complexes, in the normalisation of Hogancamp and Mellit, of two words that
represent the same braid are homotopy equivalent, over any commutative ring. -/
theorem rouquierHM_htpyEquiv_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    HtpyEquiv (rouquierHM k n w) (rouquierHM k n w') :=
  Braid.BraidGroup.foldr_rel_of_mk_eq (r := HtpyEquiv) (mul := BimoduleComplex.tensor)
    (one := regular k n) ⟨HtpyEquiv.refl, HtpyEquiv.symm, HtpyEquiv.trans⟩
    (fun _ _ _ _ h1 h2 => h1.tensor h2) HtpyEquiv.assoc HtpyEquiv.leftUnit HtpyEquiv.rightUnit
    (positiveHM k n) (negativeHM k n)
    (htpyEquiv_positiveHM_tensor_negativeHM k n) (htpyEquiv_negativeHM_tensor_positiveHM k n)
    (htpyEquiv_positiveHM_tensor_comm k n) (htpyEquiv_positiveHM_tensor_braid k n) h

/-- The Rouquier complexes, in the normalisation of Hogancamp and Mellit, of two words that
represent the same braid are homotopy equivalent, over any commutative ring. -/
theorem homotopyEquivalent_rouquierHM_of_mk_eq (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    (rouquierHM k n w).HomotopyEquivalent (rouquierHM k n w') :=
  (rouquierHM_htpyEquiv_of_mk_eq k n w w' h).homotopyEquivalent

/-- The two normalisations of the Rouquier complex of a braid word differ by a shift: the
complex of Hogancamp and Mellit is the complex of Elias and Hogancamp shifted by `(Q T⁻¹)^e`,
where `e` is the number of letters of the word that are generators minus the number of letters
that are inverses of generators. -/
theorem rouquierHM_htpyEquiv_shift_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierHM k n w)
      ((rouquierEH k n w).shift (w.map fun x => if x.2 then (1 : ℤ) else -1).sum
        (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)) := by
  induction w with
  | nil =>
    have h1 : rouquierHM k n [] = regular k n := rfl
    have h2 : rouquierEH k n [] = regular k n := rfl
    rw [List.map_nil, List.sum_nil, neg_zero, h1, h2]
    exact (HtpyEquiv.shift_zero _).symm
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    cases e
    · have h1 : rouquierHM k n ((i, false) :: w) =
          (negativeHM k n i).tensor (rouquierHM k n w) := rfl
      have h2 : rouquierEH k n ((i, false) :: w) =
          (negativeEH k n i).tensor (rouquierEH k n w) := rfl
      have h3 : (((i, false) :: w).map fun x => if x.2 then (1 : ℤ) else -1).sum =
          -1 + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum := rfl
      rw [h1, h2, h3]
      exact (HtpyEquiv.tensor (negativeEH_shift k n i).symm ih).trans
        (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (add_comm _ _) (by ring))
    · have h1 : rouquierHM k n ((i, true) :: w) =
          (positiveHM k n i).tensor (rouquierHM k n w) := rfl
      have h2 : rouquierEH k n ((i, true) :: w) =
          (positiveEH k n i).tensor (rouquierEH k n w) := rfl
      have h3 : (((i, true) :: w).map fun x => if x.2 then (1 : ℤ) else -1).sum =
          1 + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum := rfl
      rw [h1, h2, h3]
      exact (HtpyEquiv.tensor (positiveEH_shift k n i).symm ih).trans
        (HtpyEquiv.shift_tensor_shift _ _ _ _ _ _ (add_comm _ _) (by ring))

end Words

end Soergel
