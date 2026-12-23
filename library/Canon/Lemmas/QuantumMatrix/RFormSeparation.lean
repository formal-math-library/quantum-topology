import Canon.Lemmas.KazhdanWenzl.WordComodule
import Canon.Lemmas.QuantumMatrix.OqSLSeparation
import Canon.Lemmas.QuantumMatrix.RForm
import Canon.Lemmas.QuantumSchurWeyl.OperatorsCons

/-!
# The functionals of the r-form separate `O_q(SL_n)`

The r-form `r` of `O_q(SL_n)` gives the linear forms `r(-, x i j)` and `r(x i j, -)`.  On words they
act as the torus of quantum `sl_n` for `i = j` and as its raising and lowering operators, up to the
torus, for neighbouring letters.  So, if `q` is not a root of unity, they generate an algebra that
separates the elements of `O_q(SL_n)`, and a linear map of comodules is a map of comodules if it is
natural for the braidings with the vector comodule.

## Main definitions and results

* `QuantumGroup.OqSL.wordAct`: the action of linear forms on words.
* `QuantumGroup.OqSL.wordAct_rCoeff_succ`, `QuantumGroup.OqSL.wordAct_lCoeff_succ`: the raising and
  lowering operators.
* `QuantumGroup.OqSL.eq_zero_of_forall_mem_lAlgebra`: the separation.
* `QuantumGroup.OqSL.mem_homSubmodule_of_braidMap`: maps that slide through the braidings.
-/

open scoped TensorProduct

open HeckeAlgebraB.TensorRep (bas hom_ext_bas)
open QuantumSchurWeyl WithConv

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k]

section Coalgebra

variable [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The action of the convolution algebra of linear forms on a comodule. -/
noncomputable def actHom (M : FDComod k A) : WithConv (A →ₗ[k] k) →ₐ[k] Module.End k M :=
  AlgHom.ofLinearMap (actLin M ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap) (act_counit M)
    fun φ ψ => (act_comp_act φ.ofConv ψ.ofConv M).symm

/-- The value of the action. -/
theorem actHom_apply (M : FDComod k A) (φ : WithConv (A →ₗ[k] k)) : actHom M φ = act φ.ofConv M :=
  rfl

end Coalgebra

variable [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- A linear map of comodules that commutes with linear forms which generate a separating algebra is
a map of comodules. -/
theorem mem_homSubmodule_of_forall_mem {S : Set (WithConv (A →ₗ[k] k))}
    (hS : ∀ a : A, (∀ φ ∈ Algebra.adjoin k S, φ a = 0) → a = 0) {X Y : FDComod k A} {f : X →ₗ[k] Y}
    (hf : ∀ φ ∈ S, f ∘ₗ act φ.ofConv X = act φ.ofConv Y ∘ₗ f) : f ∈ homSubmodule X Y := by
  have h : ∀ φ ∈ Algebra.adjoin k S, ∀ v, f (actHom X φ v) = actHom Y φ (f v) := by
    intro φ hφ
    induction hφ using Algebra.adjoin_induction with
    | mem φ hφ => exact LinearMap.congr_fun (hf φ hφ)
    | algebraMap t =>
      intro v
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
        Module.algebraMap_end_apply]
    | add φ ψ _ _ hφ hψ =>
      intro v
      rw [map_add, map_add, LinearMap.add_apply, map_add, hφ, hψ, LinearMap.add_apply]
    | mul φ ψ _ _ hφ hψ =>
      intro v
      rw [map_mul, map_mul, Module.End.mul_apply, hφ, hψ, Module.End.mul_apply]
  rw [mem_homSubmodule]
  refine LinearMap.ext fun v => sub_eq_zero.1 ?_
  let b := Module.finBasis k Y
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hS _ fun φ hφ => ?_
  have e (t : Y ⊗[k] A) : φ (TensorProduct.equivFinsuppOfBasisLeft b t i) =
      b.repr (TensorProduct.rid k Y (φ.ofConv.lTensor Y t)) i := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y a => simp [mul_comm]
    | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]
  have e' (t : X ⊗[k] A) : TensorProduct.rid k Y (φ.ofConv.lTensor Y (f.rTensor A t)) =
      f (TensorProduct.rid k X (φ.ofConv.lTensor X t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y a => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [e, map_sub, map_sub, LinearMap.comp_apply, LinearMap.comp_apply, e']
  have := h φ hφ v
  rw [actHom_apply, actHom_apply, act_apply, act_apply] at this
  rw [this, sub_self, map_zero, Finsupp.zero_apply]

end FDComod

namespace QuantumGroup.OqSL

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} {c : k} (hc : c ^ n * (q : k) = 1)

variable (q n) in
/-- The action of the convolution algebra of linear forms on the words of one length, through the
comodule `QuantumGroup.OqSL.wordComodule`. -/
noncomputable def wordAct (m : ℕ) :
    WithConv ((OqSL k q n).1 →ₗ[k] k) →ₐ[k] Module.End k ((Fin m → Fin n) →₀ k) :=
  AlgHom.ofLinearMap
    { toFun := fun φ => Finsupp.linearCombination k fun J => ∑ I, φ (mono q n I J) • bas I
      map_add' := fun φ ψ => hom_ext_bas fun J => by simp [bas, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a φ => hom_ext_bas fun J => by simp [bas, mul_smul, Finset.smul_sum] }
    (hom_ext_bas fun J => by simp [bas, counit_mono, apply_ite])
    fun φ ψ => hom_ext_bas fun J => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, bas,
        Finsupp.linearCombination_single, one_smul, map_sum, map_smul, LinearMap.convMul_apply,
        comul_mono, TensorProduct.map_tmul, LinearMap.mul'_apply, Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [smul_smul, mul_comm]

/-- The action of a linear form on a word. -/
theorem wordAct_bas {m : ℕ} (φ : WithConv ((OqSL k q n).1 →ₗ[k] k)) (J : Fin m → Fin n) :
    wordAct q n m φ (bas J) = ∑ I, φ (mono q n I J) • bas I := by
  change Finsupp.linearCombination k _ (Finsupp.single J 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The action of a linear form on a word with a first letter. -/
theorem wordAct_prepend {m : ℕ} (φ : WithConv ((OqSL k q n).1 →ₗ[k] k)) (z : Fin n)
    (f : Fin m → Fin n) : wordAct q n (m + 1) φ (prepend z (bas f)) =
      ∑ y, prepend y (wordAct q n m (toConv (φ.ofConv ∘ₗ LinearMap.mulLeft k (x y z)))
        (bas f)) := by
  rw [prepend_bas, wordAct_bas, ← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [wordAct_bas, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, prepend_bas]
  exact congrArg (· • _) (congrArg φ (mono_cons q n y z I f))

/-- A functional `r(-, x i j)` on a word with a first letter. -/
theorem wordAct_rCoeff_prepend {m : ℕ} (i j z : Fin n) (f : Fin m → Fin n) :
    wordAct q n (m + 1) (toConv (rCoeff q hc i j)) (prepend z (bas f)) =
      (c * if i = z then (q : k) else 1) •
          prepend z (wordAct q n m (toConv (rCoeff q hc i j)) (bas f)) +
        if i = z then ∑ p ∈ Finset.Iio z, (c * ((q : k) - (q⁻¹ : kˣ))) •
          prepend p (wordAct q n m (toConv (rCoeff q hc p j)) (bas f)) else 0 := by
  have h (y : Fin n) : toConv (rCoeff q hc i j ∘ₗ LinearMap.mulLeft k (x y z)) =
      ∑ p, rMat q c y z i p • toConv (rCoeff q hc p j) := by
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    simp [rCoeff_apply, Matrix.mul_apply]
  rw [wordAct_prepend]
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [rMat_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single z (fun y _ hy => Finset.sum_eq_zero fun p _ => by simp [hy])
      (by simp), Finset.sum_eq_single i (fun p _ hp => by simp [hp.symm]) (by simp)]
    simp
  · rw [Finset.sum_comm]
    split_ifs with hi
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iio z)) fun p _ hp =>
        Finset.sum_eq_zero fun y _ => by
          rw [if_neg fun h' => hp (Finset.mem_Iio.2 h'.2), zero_smul]]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_eq_single p (fun y _ hy => by simp [hy]) (by simp)]
      simp [hi, Finset.mem_Iio.1 hp]
    · simp [hi]

/-- The functionals `r(-, x i j)` with `i < j` vanish. -/
theorem rCoeff_of_lt {i j : Fin n} (h : i < j) : rCoeff q hc i j = 0 :=
  LinearMap.ext fun a => rRep_apply_of_lt q hc a h

/-- The functional `r(-, x i i)` multiplies a word by a power of `q`. -/
theorem wordAct_rCoeff_self (i : Fin n) : ∀ m : ℕ,
    wordAct q n m (toConv (rCoeff q hc i i)) =
      diagonal fun f => c ^ m * (q : k) ^ letterCount f i
  | 0 => hom_ext_bas fun f => by
    rw [wordAct_bas, diagonal_bas]
    simp [rCoeff_apply, letterCount, Subsingleton.elim _ f]
  | m + 1 => hom_ext_bas fun f => by
    rw [← Fin.cons_self_tail f, ← prepend_bas, wordAct_rCoeff_prepend, wordAct_rCoeff_self i m,
      diagonal_bas, map_smul, prepend_bas, diagonal_bas, letterCount_cons]
    have h : (if i = f 0 then ∑ p ∈ Finset.Iio (f 0), (c * ((q : k) - (q⁻¹ : kˣ))) •
        prepend p (wordAct q n m (toConv (rCoeff q hc p i)) (bas (Fin.tail f))) else 0) = 0 := by
      split_ifs with hi
      · refine Finset.sum_eq_zero fun p hp => ?_
        rw [rCoeff_of_lt hc (hi ▸ Finset.mem_Iio.1 hp), toConv_zero, map_zero]
        simp
      · rfl
    rw [h, add_zero, smul_smul]
    congr 1
    by_cases hi : i = f 0
    · rw [if_pos hi, if_pos hi.symm]
      ring
    · rw [if_neg hi, if_neg (Ne.symm hi)]
      ring

/-- The functional `r(-, x b a)` raises the letters of a word. -/
theorem wordAct_rCoeff_succ {a b : Fin n} (hab : (b : ℕ) = a + 1) : ∀ m : ℕ,
    (q : k) • wordAct q n m (toConv (rCoeff q hc b a)) = ((q : k) - (q⁻¹ : kˣ)) •
      (raise (q : k) a b * wordAct q n m (toConv (rCoeff q hc b b)))
  | 0 => hom_ext_bas fun f => by
    have : a ≠ b := fun h => by simp [h] at hab
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply, wordAct_bas,
      wordAct_rCoeff_self, diagonal_bas, map_smul, raise_bas]
    simp [rCoeff_apply, this.symm]
  | m + 1 => hom_ext_bas fun f => by
    rw [← Fin.cons_self_tail f, ← prepend_bas]
    generalize f 0 = z
    generalize Fin.tail f = g
    have ih := congrArg (prepend z) (LinearMap.congr_fun (wordAct_rCoeff_succ hab m) (bas g))
    have hq : (q : k) ≠ 0 := q.ne_zero
    simp only [LinearMap.smul_apply, Module.End.mul_apply, wordAct_rCoeff_self, diagonal_bas,
      map_smul, prepend_bas, letterCount_cons] at ih ⊢
    rw [← prepend_bas, raise_prepend, wordAct_rCoeff_prepend]
    by_cases hz : b = z
    · subst hz
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, Finset.sum_eq_single a ?_ ?_,
        wordAct_rCoeff_self, diagonal_bas, map_smul, zpow_sub₀ hq, zpow_natCast, zpow_natCast]
      · rw [smul_add, smul_comm (q : k), ih]
        match_scalars <;> field_simp <;> ring
      · intro p hp hpa
        have hp' : p < a := lt_of_le_of_ne
          (Fin.le_def.2 (by have := Fin.lt_def.1 (Finset.mem_Iio.1 hp); omega)) hpa
        rw [rCoeff_of_lt hc hp', toConv_zero, map_zero, LinearMap.zero_apply, map_zero, smul_zero]
      · exact fun h => absurd (Finset.mem_Iio.2 (Fin.lt_def.2 (by omega))) h
    · rw [if_neg hz, if_neg hz, if_neg (Ne.symm hz), if_neg (Ne.symm hz), add_zero, zero_add,
        smul_comm (q : k), ih]
      module

/-- The functional `r(x i j, -)`. -/
noncomputable def lCoeff (i j : Fin n) : (OqSL k q n).1 →ₗ[k] k :=
  (rForm hc).form.flip (x i j)

/-- A functional `r(x i j, -)` on a word with a first letter. -/
theorem wordAct_lCoeff_prepend {m : ℕ} (i j z : Fin n) (f : Fin m → Fin n) :
    wordAct q n (m + 1) (toConv (lCoeff hc i j)) (prepend z (bas f)) =
      (c * if z = j then (q : k) else 1) •
          prepend z (wordAct q n m (toConv (lCoeff hc i j)) (bas f)) +
        if z < j then (c * ((q : k) - (q⁻¹ : kˣ))) •
          prepend j (wordAct q n m (toConv (lCoeff hc i z)) (bas f)) else 0 := by
  have h (y : Fin n) : toConv (lCoeff hc i j ∘ₗ LinearMap.mulLeft k (x y z)) =
      ∑ p, rMat q c p j y z • toConv (lCoeff hc i p) := by
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    have h' := (rForm hc).form_mul (c := x) ⟨coalgebra_comul_x, coalgebra_counit_x⟩ (x y z) a i j
    simp only [rForm_form_x hc y z, rCoeff_apply, rRep_x] at h'
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lCoeff,
      LinearMap.flip_apply, h', ofConv_sum, ofConv_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_comm]
  rw [wordAct_prepend]
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [rMat_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single z (fun y _ hy => Finset.sum_eq_zero fun p _ => by simp [hy])
      (by simp), Finset.sum_eq_single j (fun p _ hp => by simp [hp]) (by simp)]
    simp
  · rw [Finset.sum_eq_single j (fun y _ hy => Finset.sum_eq_zero fun p _ => by simp [hy])
      (by simp), Finset.sum_eq_single z (fun p _ hp => by simp [hp]) (by simp)]
    simp

/-- The functionals `r(x i j, -)` with `j < i` vanish on words. -/
theorem wordAct_lCoeff_of_lt {i j : Fin n} (h : j < i) : ∀ m : ℕ,
    wordAct q n m (toConv (lCoeff hc i j)) = 0
  | 0 => hom_ext_bas fun f => by
    rw [wordAct_bas]
    simp [lCoeff, FDComod.RForm.form_one, coalgebra_counit_x, h.ne']
  | m + 1 => hom_ext_bas fun f => by
    rw [← Fin.cons_self_tail f, ← prepend_bas, wordAct_lCoeff_prepend, wordAct_lCoeff_of_lt h m]
    by_cases h' : f 0 < j
    · rw [if_pos h', wordAct_lCoeff_of_lt (h'.trans h) m]
      simp
    · rw [if_neg h']
      simp

/-- The functional `r(x i i, -)` multiplies a word by a power of `q`. -/
theorem wordAct_lCoeff_self (i : Fin n) : ∀ m : ℕ,
    wordAct q n m (toConv (lCoeff hc i i)) =
      diagonal fun f => c ^ m * (q : k) ^ letterCount f i
  | 0 => hom_ext_bas fun f => by
    rw [wordAct_bas, diagonal_bas]
    simp [lCoeff, FDComod.RForm.form_one, coalgebra_counit_x, letterCount, Subsingleton.elim _ f]
  | m + 1 => hom_ext_bas fun f => by
    rw [← Fin.cons_self_tail f, ← prepend_bas, wordAct_lCoeff_prepend, wordAct_lCoeff_self i m,
      diagonal_bas, map_smul, prepend_bas, diagonal_bas, letterCount_cons]
    have h : (if f 0 < i then (c * ((q : k) - (q⁻¹ : kˣ))) •
        prepend i (wordAct q n m (toConv (lCoeff hc i (f 0))) (bas (Fin.tail f))) else 0) = 0 := by
      split_ifs with hi
      · rw [wordAct_lCoeff_of_lt hc hi]
        simp
      · rfl
    rw [h, add_zero, smul_smul]
    congr 1
    split_ifs <;> ring

/-- The functional `r(x a b, -)` lowers the letters of a word. -/
theorem wordAct_lCoeff_succ {a b : Fin n} (hab : (b : ℕ) = a + 1) : ∀ m : ℕ,
    (q : k) • wordAct q n m (toConv (lCoeff hc a b)) = ((q : k) - (q⁻¹ : kˣ)) •
      (lower (q : k) a b * wordAct q n m (toConv (lCoeff hc a a)))
  | 0 => hom_ext_bas fun f => by
    have : a ≠ b := fun h => by simp [h] at hab
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.End.mul_apply, wordAct_bas,
      wordAct_lCoeff_self, diagonal_bas, map_smul, lower_bas]
    simp [lCoeff, FDComod.RForm.form_one, coalgebra_counit_x, this]
  | m + 1 => hom_ext_bas fun f => by
    have hab' : a < b := Fin.lt_def.2 (by omega)
    rw [← Fin.cons_self_tail f, ← prepend_bas]
    generalize f 0 = z
    generalize Fin.tail f = g
    have ih := congrArg (prepend z) (LinearMap.congr_fun (wordAct_lCoeff_succ hab m) (bas g))
    have hq : (q : k) ≠ 0 := q.ne_zero
    simp only [LinearMap.smul_apply, Module.End.mul_apply, wordAct_lCoeff_self, diagonal_bas,
      map_smul, prepend_bas, letterCount_cons] at ih ⊢
    rw [← prepend_bas, lower_prepend hq, wordAct_lCoeff_prepend]
    by_cases hz : z = a
    · subst hz
      rw [if_neg hab'.ne, if_pos hab', if_pos rfl, if_pos rfl, if_neg hab'.ne,
        wordAct_lCoeff_self, diagonal_bas, map_smul, smul_add, smul_comm (q : k), ih, if_pos rfl,
        sub_zero, zpow_neg_one]
      match_scalars <;> field_simp <;> ring
    · have h0 : (if z < b then (c * ((q : k) - (q⁻¹ : kˣ))) •
          prepend b (wordAct q n m (toConv (lCoeff hc a z)) (bas g)) else 0) = 0 := by
        split_ifs with hz'
        · rw [wordAct_lCoeff_of_lt hc (lt_of_le_of_ne (Fin.le_def.2
            (by have := Fin.lt_def.1 hz'; omega)) hz)]
          simp
        · rfl
      rw [h0, if_neg hz, if_neg hz, if_neg hz, add_zero, zero_add, zero_add, smul_comm (q : k), ih]
      split_ifs
      · rw [zero_sub, neg_neg, zpow_one]
        module
      · rw [sub_zero, neg_zero, zpow_zero]
        module

/-- The algebra generated by the functionals `r(-, x i j)` and `r(x i j, -)`. -/
noncomputable def lAlgebra : Subalgebra k (WithConv ((OqSL k q n).1 →ₗ[k] k)) :=
  Algebra.adjoin k {φ | ∃ i j, φ = toConv (rCoeff q hc i j) ∨ φ = toConv (lCoeff hc i j)}

/-- The functionals `r(-, x i j)` belong to the algebra. -/
theorem rCoeff_mem (i j : Fin n) : toConv (rCoeff q hc i j) ∈ lAlgebra hc :=
  Algebra.subset_adjoin ⟨i, j, .inl rfl⟩

/-- The functionals `r(x i j, -)` belong to the algebra. -/
theorem lCoeff_mem (i j : Fin n) : toConv (lCoeff hc i j) ∈ lAlgebra hc :=
  Algebra.subset_adjoin ⟨i, j, .inr rfl⟩

/-- The algebra contains the inverse of each functional `r(-, x i i)`. -/
theorem exists_wordAct_eq_inv (i : Fin n) : ∃ φ ∈ lAlgebra hc, ∀ m,
    wordAct q n m φ = diagonal fun f => (c ^ m * (q : k) ^ letterCount f i)⁻¹ := by
  refine ⟨((Finset.univ.erase i).toList.map fun j => toConv (rCoeff q hc j j)).prod,
    Subalgebra.list_prod_mem _ fun φ hφ => ?_, fun m => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ
    exact rCoeff_mem hc j j
  · rw [map_list_prod, List.map_map]
    simp only [Function.comp_def, wordAct_rCoeff_self]
    rw [← Function.comp_def diagonal, ← List.map_map, ← map_list_prod, Finset.prod_map_toList]
    refine congrArg diagonal (funext fun f => ?_)
    rw [Finset.prod_apply]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [Finset.mul_prod_erase Finset.univ (fun j => c ^ m * (q : k) ^ letterCount f j)
      (Finset.mem_univ i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
    have h : ∑ j, letterCount f j = m := by
      simp only [letterCount]
      rw [← Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ (f x)]
      simp
    rw [h, ← pow_mul, mul_comm m, pow_mul, ← mul_pow, hc, one_pow]

include hc in
/-- The scalar of the r-form is not `0`. -/
theorem scale_ne_zero (i : Fin n) : c ≠ 0 := fun h => by
  rw [h, zero_pow i.pos.ne', zero_mul] at hc
  exact zero_ne_one hc

include hc in
/-- A diagonal functional is inverse to its inverse. -/
theorem diagonal_mul_inv (i : Fin n) (m : ℕ) :
    diagonal (fun f : Fin m → Fin n => c ^ m * (q : k) ^ letterCount f i) *
      diagonal (fun f => (c ^ m * (q : k) ^ letterCount f i)⁻¹) =
        (1 : Module.End k ((Fin m → Fin n) →₀ k)) := by
  rw [← map_mul, ← map_one diagonal]
  exact congrArg diagonal (funext fun f =>
    mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ (scale_ne_zero hc i)) (pow_ne_zero _ q.ne_zero)))

/-- The algebra contains the torus of `sl_n`. -/
theorem exists_wordAct_eq_diagonal (a b : Fin n) : ∃ φ ∈ lAlgebra hc, ∀ m, wordAct q n m φ =
    diagonal fun f => (q : k) ^ ((letterCount f a : ℤ) - letterCount f b) := by
  obtain ⟨y, hy, hy'⟩ := exists_wordAct_eq_inv hc b
  refine ⟨_, mul_mem (rCoeff_mem hc a a) hy, fun m => ?_⟩
  rw [map_mul, wordAct_rCoeff_self, hy', ← map_mul]
  refine congrArg diagonal (funext fun f => ?_)
  have := scale_ne_zero hc a
  have := q.ne_zero
  rw [Pi.mul_apply, zpow_sub₀ q.ne_zero, zpow_natCast, zpow_natCast]
  field_simp

variable {a b : Fin n} (hab : (b : ℕ) = a + 1) (hq : q ^ 2 ≠ 1)

include hq in
/-- The difference of `q` and its inverse is not `0`. -/
theorem sub_inv_ne_zero : (q : k) - (q⁻¹ : kˣ) ≠ 0 := fun h => hq <| by
  rw [sq, mul_eq_one_iff_eq_inv]
  exact Units.ext (sub_eq_zero.1 h)

include hab hq in
/-- The algebra contains the raising operators. -/
theorem exists_wordAct_eq_raise : ∃ φ ∈ lAlgebra hc, ∀ m,
    wordAct q n m φ = raise (q : k) a b := by
  obtain ⟨y, hy, hy'⟩ := exists_wordAct_eq_inv hc b
  refine ⟨((q : k) - (q⁻¹ : kˣ))⁻¹ • ((q : k) • toConv (rCoeff q hc b a)) * y,
    mul_mem (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (rCoeff_mem hc b a) _) _) hy,
    fun m => ?_⟩
  rw [map_mul, map_smul, map_smul, wordAct_rCoeff_succ hc hab, inv_smul_smul₀ (sub_inv_ne_zero hq),
    wordAct_rCoeff_self, hy', mul_assoc, diagonal_mul_inv hc, mul_one]

include hab hq in
/-- The algebra contains the lowering operators. -/
theorem exists_wordAct_eq_lower : ∃ φ ∈ lAlgebra hc, ∀ m,
    wordAct q n m φ = lower (q : k) a b := by
  obtain ⟨y, hy, hy'⟩ := exists_wordAct_eq_inv hc a
  refine ⟨((q : k) - (q⁻¹ : kˣ))⁻¹ • ((q : k) • toConv (lCoeff hc a b)) * y,
    mul_mem (Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (lCoeff_mem hc a b) _) _) hy,
    fun m => ?_⟩
  rw [map_mul, map_smul, map_smul, wordAct_lCoeff_succ hc hab, inv_smul_smul₀ (sub_inv_ne_zero hq),
    wordAct_lCoeff_self, hy', mul_assoc, diagonal_mul_inv hc, mul_one]

/-- **The functionals of the r-form separate `O_q(SL_n)`**: if `q` is not a root of unity, no
element other than `0` vanishes under the algebra generated by the functionals `r(-, x i j)` and
`r(x i j, -)`. -/
theorem eq_zero_of_forall_mem_lAlgebra (hroot : n ≠ 0 → ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {a : (OqSL k q n).1} (ha : ∀ φ ∈ lAlgebra hc, φ a = 0) : a = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : a ∈ Algebra.adjoin k
        (Set.range fun p : Fin 0 × Fin 0 => (x p.1 p.2 : (OqSL k q 0).1)) := by
      rw [adjoin_range_x]
      exact Algebra.mem_top
    rw [Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at h
    obtain ⟨t, rfl⟩ := h
    have := ha 1 (one_mem _)
    simp at this
    simp [this]
  have hq := hroot hn 2 two_pos
  let φ : (OqSL k q n).1 →ₗ[k] (lAlgebra hc →ₗ[k] k) :=
    LinearMap.flip ((WithConv.linearEquiv k ((OqSL k q n).1 →ₗ[k] k)).toLinearMap ∘ₗ
      (lAlgebra hc).val.toLinearMap)
  refine injective_iff_map_eq_zero φ |>.1 (injective_of_wordActions (Nat.pos_of_ne_zero hn)
    (hroot hn) (fun m => (wordAct q n m).comp (lAlgebra hc).val)
    (fun a b _ => let ⟨ψ, h, h'⟩ := exists_wordAct_eq_diagonal hc a b; ⟨⟨ψ, h⟩, h'⟩)
    (fun a b hab m => let ⟨ψ, h, h'⟩ := exists_wordAct_eq_raise hc hab hq; ⟨⟨ψ, h⟩, h' m⟩)
    (fun a b hab m => let ⟨ψ, h, h'⟩ := exists_wordAct_eq_lower hc hab hq; ⟨⟨ψ, h⟩, h' m⟩)
    φ fun m I J ψ => ?_) a (LinearMap.ext fun ψ => ha ψ ψ.2)
  change ψ.1 (mono q n I J) = wordAct q n m ψ.1 (bas J) I
  rw [wordAct_bas, Finsupp.finsetSum_apply, Finset.sum_eq_single I]
  · simp [bas]
  · intro I' _ hI
    simp [bas, hI]
  · simp

/-- The braiding of a comodule with the vector comodule, in terms of the functionals
`r(-, x i j)`. -/
theorem braidMap_vector_right (X : FDComod k (OqSL k q n).1) (v : X) (l : Fin n) :
    (rForm hc).braidMap X (vectorComodule q n) (v ⊗ₜ[k] (Pi.single l 1 : Fin n → k)) =
      ∑ i, (Pi.single i 1 : Fin n → k) ⊗ₜ[k] FDComod.act (rCoeff q hc i l) X v := by
  rw [FDComod.RForm.braidMap_tmul, vectorComodule_coact, vectorCoact_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.comp_apply, rForm_form_x]
  rfl

/-- The braiding of the vector comodule with a comodule, in terms of the functionals
`r(x i j, -)`. -/
theorem braidMap_vector_left (X : FDComod k (OqSL k q n).1) (v : X) (l : Fin n) :
    (rForm hc).braidMap (vectorComodule q n) X ((Pi.single l 1 : Fin n → k) ⊗ₜ[k] v) =
      ∑ i, FDComod.act (lCoeff hc i l) X v ⊗ₜ[k] (Pi.single i 1 : Fin n → k) := by
  rw [FDComod.RForm.braidMap_tmul]
  simp only [FDComod.act_apply]
  generalize X.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y a =>
    rw [LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.comp_apply, FDComod.actLin_apply,
      FDComod.act_apply, vectorComodule_coact, vectorCoact_single, map_sum, map_sum,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rfl
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hs, ht]

/-- **Maps that slide through the braiding**: if `q` is not a root of unity, a linear map of
comodules of `O_q(SL_n)` which is natural for the braidings with the vector comodule on either side
is a map of comodules. -/
theorem mem_homSubmodule_of_braidMap (hroot : n ≠ 0 → ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {X Y : FDComod k (OqSL k q n).1} {f : X →ₗ[k] Y}
    (hr : (rForm hc).braidMap Y (vectorComodule q n) ∘ₗ f.rTensor (vectorComodule q n) =
      f.lTensor (vectorComodule q n) ∘ₗ (rForm hc).braidMap X (vectorComodule q n))
    (hl : (rForm hc).braidMap (vectorComodule q n) Y ∘ₗ f.lTensor (vectorComodule q n) =
      f.rTensor (vectorComodule q n) ∘ₗ (rForm hc).braidMap (vectorComodule q n) X) :
    f ∈ FDComod.homSubmodule X Y := by
  refine FDComod.mem_homSubmodule_of_forall_mem
    (fun a => eq_zero_of_forall_mem_lAlgebra hc hroot) ?_
  rintro _ ⟨i, j, rfl | rfl⟩ <;> refine LinearMap.ext fun v => ?_
  · have h := LinearMap.congr_fun hr (v ⊗ₜ[k] (Pi.single j 1 : Fin n → k))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, braidMap_vector_right,
      braidMap_vector_right, map_sum] at h
    have h' := congrArg (fun t => TensorProduct.lid k Y
      ((LinearMap.proj i : (Fin n → k) →ₗ[k] k).rTensor Y t)) h
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      LinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h'
    exact h'.symm
  · have h := LinearMap.congr_fun hl ((Pi.single j 1 : Fin n → k) ⊗ₜ[k] v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, braidMap_vector_left,
      braidMap_vector_left, map_sum] at h
    have h' := congrArg (fun t => TensorProduct.rid k Y
      ((LinearMap.proj i : (Fin n → k) →ₗ[k] k).lTensor Y t)) h
    simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
      LinearMap.proj_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h'
    exact h'.symm

end QuantumGroup.OqSL
