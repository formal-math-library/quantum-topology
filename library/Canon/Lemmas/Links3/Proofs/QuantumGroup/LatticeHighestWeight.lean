import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumCharacter
import Canon.Lemmas.Links3.QuantumGroup.HadicHighestWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Highest weight representations by series of matrices

A `Canon.FormalQuantumGroup.LatticeRep` represents the quantum group by series of matrices, with
diagonal matrices for the `H_i`.  In finite type its condition `IsHighest` on a basis vector says
that this vector has the highest weight and that the representation is an official highest weight
module.

## Main results

* `Published3.Links.LatticeHighestWeight.mem_hadicWeightSpace_iff`: the weight spaces.
* `Published3.Links.LatticeHighestWeight.isHighest_iff`: the highest weight representations.
-/

noncomputable section

namespace Published3.Links.LatticeHighestWeight

open PowerSeries _root_.QuantumGroup Canon.FormalQuantumGroup
open Published3.QuantumGroup Published3.Links.FormalQuantumCharacter
open _root_.QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup (equiv equiv_H equiv_E equiv_F)

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {c : k}
  {d : I → kˣ} {n : ℕ} (hd : ∀ i, (d i : k) = C.d i) (Λ : LatticeRep C.toOther c d n)

/-- The generators `H_i` act on the basis vectors by their weights. -/
theorem map_H (i : I) (v : Fin n → k⟦X⟧) (a : Fin n) :
    representation hd Λ.toMatrixRep (UhB.H k C (halfParameter k) i) v a =
      (Λ.weight a i : k⟦X⟧) * v a := by
  rw [← equiv_H hd, representation_equiv, Λ.toHom_H, Matrix.toLin'_apply, Matrix.mulVec,
    dotProduct, Finset.sum_eq_single a]
  · simp [LatticeRep.matrixEntry_C]
  · intro b _ hb
    simp [LatticeRep.matrixEntry_C, Matrix.diagonal_apply_ne _ hb.symm]
  · simp

/-- The vectors of weight `μ` are the combinations of the basis vectors of this weight. -/
theorem mem_hadicWeightSpace_iff {μ : I → ℤ} {v : Fin n → k⟦X⟧} :
    v ∈ hadicWeightSpace (representation hd Λ.toMatrixRep) μ ↔
      ∀ a, v a ≠ 0 → Λ.weight a = μ := by
  have := algebraRat.charZero k
  have : CharZero k⟦X⟧ := charZero_of_injective_algebraMap (PowerSeries.C_injective (R := k))
  constructor
  · intro h a ha
    funext i
    have h1 := (map_H hd Λ i v a).symm.trans (congrFun (h i) a)
    exact Int.cast_injective (mul_right_cancel₀ ha h1)
  · intro h i
    funext a
    rw [map_H, Pi.smul_apply, smul_eq_mul]
    by_cases ha : v a = 0
    · rw [ha, mul_zero, mul_zero]
    · rw [h a ha]

/-- A word in the `F_i` at a basis vector. -/
theorem map_word (w : List I) (top a : Fin n) :
    representation hd Λ.toMatrixRep (w.map (UhB.F k C (halfParameter k))).prod (Pi.single top 1) a =
      matrixEntry a top (Λ.action (w.map freeF).prod) := by
  have h : (w.map (UhB.F k C (halfParameter k))).prod =
      equiv C d hd (mk C.toOther.a d (PowerSeries.C (w.map freeF).prod)) := by
    simp only [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    exact (equiv_F hd i).symm
  rw [h, representation_equiv, MatrixRep.toHom_mk, Canon.HAdic.extend_apply_C, Matrix.toLin'_apply,
    Matrix.mulVec_single_one]
  rfl

/-- The sum of the simple roots of a word is the image of the number of its letters. -/
theorem sum_simpleRoot (w : List I) :
    (w.map C.simpleRoot).sum =
      C.toOther.weightLattice.rootHom (w.map fun i => Finsupp.single i 1).sum := by
  rw [map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  exact ((C.toOther.weightLattice.rootHom_single i 1).trans (one_smul ℤ _)).symm

/-- The numbers of the letters of a word are not negative. -/
theorem letters_nonneg (w : List I) : 0 ≤ (w.map fun i => Finsupp.single i (1 : ℤ)).sum :=
  List.sum_nonneg (by simp +contextual)

variable {Λ}

section Highest

variable [Fintype I] (hC : C.IsFiniteType) {top : Fin n} {l : I → ℤ}
include hC

/-- A representation by series of matrices of highest weight `l` is an official highest weight
module. -/
theorem isHadicHighestWeightVector (h : Λ.IsHighest top l) :
    IsHadicHighestWeightVector (representation hd Λ.toMatrixRep) l (Pi.single top 1) where
  ne_zero := by simp
  mem_weightSpace := by
    rw [mem_hadicWeightSpace_iff]
    intro a ha
    obtain rfl : a = top := by
      by_contra hne
      exact ha (Pi.single_eq_of_ne hne _)
    exact h.weight_top
  map_E i := by
    have := algebraRat.charZero k
    rw [← equiv_E hd, representation_equiv, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext a
    refine h.entry_eq_zero_of_pos (C.isFiniteType_toOther hC) (u := E C.toOther.a d i)
      (γ := Finsupp.single i 1) (by simp) (by simp) (fun j => ?_) a
    rw [sub_eq_iff_eq_add']
    refine (constClass_H_mul_E j i).trans (congrArg₂ (· + ·) rfl ?_)
    simp only [Canon.CartanDatum.rootLattice, Finsupp.linearCombination_single, one_smul]
    rfl
  exists_map_eq v := by
    have hv : v ∈ Submodule.span k⟦X⟧ (Set.range fun w : List I =>
        fun a => matrixEntry a top (Λ.action (w.map freeF).prod)) := h.span_eq_top ▸ trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact ⟨_, funext fun a => map_word hd Λ w top a⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨r • a, by rw [map_smul, LinearMap.smul_apply, ha]⟩

/-- In an official highest weight module of highest weight `l` a basis vector of weight `l` is a
multiple of the highest weight vector, so the words in the `F_i` at this basis vector span. -/
theorem isHighest_of_vector {e : Fin n → k⟦X⟧}
    (he : IsHadicHighestWeightVector (representation hd Λ.toMatrixRep) l e)
    (htop : Λ.weight top = l) : Λ.IsHighest top l := by
  set ρ := representation hd Λ.toMatrixRep
  have : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) (Fin n → k⟦X⟧) := by
    rw [← PowerSeries.maximalIdeal_eq_span_X]
    exact .of_isLocalRing _ _ (Ideal.IsPrime.ne_top inferInstance)
  have hspan : HadicHighestWeight.words ρ e = ⊤ := HadicHighestWeight.span_words_eq_top ρ he
  have hfun (f : (Fin n → k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)
      (hf : ∀ w : List I, f (ρ (w.map (UhB.F k C (halfParameter k))).prod e) = 0) : f = 0 := by
    refine LinearMap.ker_eq_top.1 (top_le_iff.1 (hspan ▸ Submodule.span_le.2 ?_))
    rintro _ ⟨w, rfl⟩
    exact hf w
  have hword (w : List I) (a : Fin n) (h : ρ (w.map (UhB.F k C (halfParameter k))).prod e a ≠ 0) :
      Λ.weight a = l - (w.map C.simpleRoot).sum :=
    (mem_hadicWeightSpace_iff hd Λ).1 (HadicHighestWeight.map_word_mem ρ he.mem_weightSpace w) a h
  have hle (a : Fin n) : ∃ w : List I, ρ (w.map (UhB.F k C (halfParameter k))).prod e a ≠ 0 := by
    by_contra! h
    have h1 := LinearMap.congr_fun (hfun (LinearMap.proj a) h) (Pi.single a 1)
    simp at h1
  have hnil (w : List I) (hw : (w.map C.simpleRoot).sum = 0) : w = [] := by
    rw [sum_simpleRoot] at hw
    have h1 := (C.isFiniteType_toOther hC).eq_zero_of_rootHom_eq_zero hw
    cases w with
    | nil => rfl
    | cons i w =>
      have h2 := congrArg (fun x : I →₀ ℤ => x i) h1
      have h3 := letters_nonneg w i
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.coe_zero, Pi.zero_apply] at h2 h3
      omega
  have hval (w : List I) (a : Fin n) (ha : Λ.weight a = l) (hw : w ≠ []) :
      ρ (w.map (UhB.F k C (halfParameter k))).prod e a = 0 := by
    by_contra h
    exact hw (hnil w (sub_eq_self.1 ((hword w a h).symm.trans ha)))
  have huniq (a : Fin n) (ha : Λ.weight a = l) : a = top := by
    by_contra hne
    have h1 := hfun (e a • LinearMap.proj top - e top • LinearMap.proj a) fun w => by
      rcases eq_or_ne w [] with rfl | hw
      · simp [mul_comm]
      · simp [hval w a ha hw, hval w top htop hw]
    have h2 := LinearMap.congr_fun h1 (Pi.single top 1)
    obtain ⟨w, hw⟩ := hle a
    rcases eq_or_ne w [] with rfl | hw'
    · simp [Pi.single_eq_of_ne hne] at h2 hw
      exact hw h2
    · exact hw (hval w a ha hw')
  refine ⟨htop, huniq, fun a => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hle a
    exact ⟨(w.map fun i => Finsupp.single i 1).sum, letters_nonneg w, by
      rw [← sum_simpleRoot]; exact hword w a hw⟩
  · have h1 : e = e top • Pi.single top 1 := by
      funext a
      rcases eq_or_ne a top with rfl | ha
      · simp
      · by_contra h
        exact ha (huniq a ((mem_hadicWeightSpace_iff hd Λ).1 he.mem_weightSpace a fun h0 => h (by
          simp [h0, ha])))
    refine top_le_iff.1 (hspan ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl⟩
    change ρ (w.map (UhB.F k C (halfParameter k))).prod e ∈ _
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, funext fun a =>
      (map_word hd Λ w top a).symm⟩)

/-- **Highest weight representations agree**: the basis vector `top` has the highest weight `l` in
the sense of the proofs exactly when its weight is `l` and the representation is an official highest
weight module of highest weight `l`. -/
theorem isHighest_iff :
    Λ.IsHighest top l ↔ Λ.weight top = l ∧
      IsHadicHighestWeightModule (representation hd Λ.toMatrixRep) l :=
  ⟨fun h => ⟨h.weight_top, _, isHadicHighestWeightVector hd hC h⟩,
    fun ⟨htop, _, he⟩ => isHighest_of_vector hd hC he htop⟩

end Highest

end Published3.Links.LatticeHighestWeight
