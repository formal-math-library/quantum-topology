/-
The module `V(λ)` of a weight lattice: the two tori, weight spaces, uniqueness.
-/
import Canon.QuantumGroup.IntegrableModule
import Canon.Lemmas.QuantumGroup.IntegrableTorus
import Canon.Lemmas.QuantumGroup.IntegrableBridge
import Canon.Lemmas.Crystal.WeightLattice
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The module `V(λ)` of a weight lattice

Let `W` be a weight lattice on `P` for the Cartan datum `C` and `lam` a dominant weight.  The
module `QuantumGroup.IntegrableModule W lam hlam` is a module over the quantum group with the
torus `q ^ h`, `h` in `P* = Hom (P, ℤ)`, and over the quantum group of the root lattice datum.
This file carries the lemmas on the space `QuantumGroup.IntegrableModule.Carrier C n`, which are
stated for all lattice data, to this module.

## Main results

* `QuantumGroup.IntegrableModule.opTorus_eq_opTorus_apply`: the operators of the torus along a
  map of lattices.
* `QuantumGroup.WeightLattice.torusDatum_separates`: for a free abelian group `P`, the torus
  `P*` separates the sums of simple roots from `0`.
* `QuantumGroup.IntegrableModule.E_smul`, `F_smul`, `K_smul`, `K_smul_of_mem`: the operators of
  the generators.
* `QuantumGroup.IntegrableModule.rootLattice_E_smul`, `rootLattice_F_smul`,
  `rootLattice_K_smul`: the action of the quantum group of the root lattice datum is the
  restriction of the action of the quantum group with torus `P*` along `α_i ↦ d_i h_i`.
* `QuantumGroup.IntegrableModule.kashiwaraF_rootLattice`, `kashiwaraE_rootLattice`: the two
  module structures have the same Kashiwara operators.
* `QuantumGroup.IntegrableModule.weightSpace_le`, `weightSpace_eq`, `weightSpace_eq_of_free`,
  `weightSpace_eq_of_isFiniteType`: the part of degree `ν` and the weight space of
  `lam - ∑ ν_j α_j`.
* `QuantumGroup.IntegrableModule.isSimpleModule_torus`, `isHighestWeightVector_torus_vector`,
  `span_torus_vector`: `V(lam)` is a simple highest weight module of highest weight `lam`.
* `QuantumGroup.IntegrableModule.nonempty_linearEquiv_iff`: `V(lam)` and `V(mu)` are isomorphic
  exactly when `lam` and `mu` have the same pairings with `P*`.
* `QuantumGroup.IntegrableModule.nonempty_equiv_of_isHighestWeightVector_torus`,
  `nonempty_equiv_simpleModule_torus`: for a free abelian group `P`, `V(lam)` is the simple module
  of highest weight `lam`.
-/

namespace QuantumGroup

namespace IntegrableModule

section Lattices

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)

variable {Λ' : Type*} [AddCommGroup Λ'] (R' : LatticeDatum C Λ') (wt' : Λ' →+ ℤ)

/-- The operators of the torus along a map of lattices: if the additive map `f` carries the
pairings with the simple roots and the weight of the lattice datum `R'` to those of `R`, then
`K_μ` of `R'` acts on `V(λ)` as `K_(f μ)` of `R`. -/
theorem opTorus_eq_opTorus_apply (f : Λ' →+ Λ)
    (hp : ∀ j μ, R.pairing j (f μ) = R'.pairing j μ) (hw : ∀ μ, wt (f μ) = wt' μ) (μ : Λ') :
    opTorus C n R' wt' μ = opTorus C n R wt (f μ) := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [opTorus_of_mem C n R' wt' μ hx, opTorus_of_mem C n R wt (f μ) hx]
  simp only [torusExp, hp, hw]

end Lattices

end IntegrableModule

namespace WeightLattice

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)

/-- A nonempty sum of simple roots is not zero in a weight lattice. -/
theorem sum_map_root_ne_zero (w : List I) (hw : w ≠ []) : (w.map W.root).sum ≠ 0 := by
  classical
  obtain ⟨j, t, rfl⟩ := List.exists_cons_of_ne_nil hw
  intro h0
  have h1 := congrArg (fun x => W.form x (W.fundamental j)) h0
  simp only [map_zero, AddMonoidHom.zero_apply] at h1
  have h2 : ∀ l : List I, W.form (l.map W.root).sum (W.fundamental j) =
      (C.d j : ℚ) * (l.count j : ℚ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, map_add, AddMonoidHom.add_apply, ih,
        W.form_root_fundamental, List.count_cons]
      by_cases h : a = j
      · subst h
        simp
        ring
      · have h' : ¬ (a == j) = true := by simpa using h
        simp [h, h']
  rw [h2, List.count_cons_self] at h1
  have hd : (C.d j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos j).ne'
  rcases mul_eq_zero.mp h1 with h | h
  · exact hd h
  · have : ((t.count j + 1 : ℕ) : ℚ) = 0 := h
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) this

/-- The sums `∑ ν_j α_j` of simple roots with natural coefficients are different for different
coefficients: the simple roots of a weight lattice are linearly independent. -/
theorem sum_nsmul_root_injective :
    Function.Injective fun ν : I →₀ ℕ => ν.sum fun j k => k • W.root j := by
  classical
  intro ν ν' h
  have h1 : ∀ μ : I →₀ ℕ, (μ.sum fun j k => k • W.root j) =
      Finsupp.linearCombination ℤ W.root (μ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
    intro μ
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
      (h := fun j (a : ℤ) => a • W.root j) (fun j => zero_smul ℤ (W.root j))]
    exact Finsupp.sum_congr fun j _ => (natCast_zsmul _ _).symm
  have h2 := W.linearIndependent_root ((h1 ν).symm.trans (h.trans (h1 ν')))
  ext j
  have h3 := DFunLike.congr_fun h2 j
  rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply] at h3
  exact_mod_cast h3

/-- On a free abelian group the additive maps to `ℤ` separate the points. -/
theorem exists_apply_ne_zero [Module.Free ℤ P] {x : P} (hx : x ≠ 0) : ∃ h : P →+ ℤ, h x ≠ 0 := by
  let b := Module.Free.chooseBasis ℤ P
  have hb : b.repr x ≠ 0 := fun h => hx (b.repr.map_eq_zero_iff.mp h)
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hb
  exact ⟨(b.coord a).toAddMonoidHom, by simpa using ha⟩

/-- The pairing of `h` in `P*` with the weight of a word, for the lattice datum of a weight
lattice, is the value of `h` on the sum of the simple roots of the letters. -/
theorem sum_map_torusDatum_pairing (w : List I) (h : P →+ ℤ) :
    (w.map fun i => W.torusDatum.pairing i h).sum = h (w.map W.root).sum := by
  rw [map_list_sum, List.map_map]
  rfl

/-- For a weight lattice on a free abelian group `P`, the torus `P*` tells the weights `lam` and
`lam - ∑ α_{i_k}` apart: no nonempty sum of simple roots is killed by every `h` in `P*`. -/
theorem torusDatum_separates [Module.Free ℤ P] : W.torusDatum.Separates := fun w hw => by
  obtain ⟨h, hh⟩ := exists_apply_ne_zero (W.sum_map_root_ne_zero w hw)
  exact ⟨h, by rwa [sum_map_torusDatum_pairing]⟩

end WeightLattice

namespace IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]

variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-! ### The operators of the generators -/

/-- The generator `E_i` of the quantum group with torus `P*` acts on `V(lam)` by the operator
`E_i` of the space. -/
theorem E_smul (i : I) (x : IntegrableModule W lam hlam) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x =
      opE C (labels W lam) i x :=
  uqModule_E_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i x

/-- The generator `F_i` of the quantum group with torus `P*` acts on `V(lam)` as `θ_i`. -/
theorem F_smul (i : I) (x : IntegrableModule W lam hlam) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i • x =
      LusztigAlgebraB.theta C i • x :=
  uqModule_F_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) i x

/-- The generator `q ^ h` of the quantum group with torus `P*` acts on `V(lam)` by the operator
of the torus. -/
theorem K_smul (h : P →+ ℤ) (x : IntegrableModule W lam hlam) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum h • x =
      opTorus C (labels W lam) W.torusDatum (AddMonoidHom.eval lam) h x :=
  uqModule_K_smul C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) h x

/-- The weight `lam - ∑ ν_j α_j` of the lattice datum of the weight lattice, the additive map
`h ↦ ⟨h, lam⟩ - ∑ ν_j ⟨h, α_j⟩` on `P*`, is the evaluation at the element `lam - ∑ ν_j α_j` of
`P`. -/
theorem eval_sub_sum_pairing (ν : I →₀ ℕ) :
    AddMonoidHom.eval lam - ν.sum (fun j k => (k : ℤ) • W.torusDatum.pairing j) =
      AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j) := by
  refine AddMonoidHom.ext fun h => ?_
  rw [AddMonoidHom.eval_apply_apply, map_sub_sum_nsmul, AddMonoidHom.sub_apply,
    AddMonoidHom.eval_apply_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply, Finsupp.sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.smul_apply, smul_eq_mul]
    rfl)

/-- The generator `q ^ h` of the quantum group with torus `P*` multiplies the vectors of degree
`ν` of `V(lam)` by `q ^ ⟨h, lam - ∑ ν_j α_j⟩`. -/
theorem K_smul_of_mem (h : P →+ ℤ) {ν : I →₀ ℕ} {x : IntegrableModule W lam hlam}
    (hx : x ∈ Carrier.weightSpace C (labels W lam) ν) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum h • x =
      (RatFunc.X : RatFunc ℚ) ^ h (lam - ν.sum fun j k => k • W.root j) • x := by
  rw [map_sub_sum_nsmul]
  exact uqModule_K_smul_of_mem_weightSpace C (labels W lam) W.torusDatum
    (eval_torus_root W lam hlam) h hx

/-! ### The quantum group of the root lattice datum -/

/-- The generator `E_i` of the quantum group of the root lattice datum acts on `V(lam)` as the
generator `E_i` of the quantum group with torus `P*`. -/
theorem rootLattice_E_smul (i : I) (x : IntegrableModule W lam hlam) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x =
      Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        x := by
  rw [E_smul]
  exact DFunLike.congr_fun (rep_E C (labels W lam) (RootDatum.rootLattice C)
    (RootForm.rootWeight_root C (labels W lam)) i) x

/-- The generator `F_i` of the quantum group of the root lattice datum acts on `V(lam)` as the
generator `F_i` of the quantum group with torus `P*`. -/
theorem rootLattice_F_smul (i : I) (x : IntegrableModule W lam hlam) :
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x =
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum i •
        x := by
  rw [F_smul]
  exact (DFunLike.congr_fun (rep_F C (labels W lam) (RootDatum.rootLattice C)
    (RootForm.rootWeight_root C (labels W lam)) i) x).trans (opF_apply C (labels W lam) i x)

/-- The generator `K_μ` of the quantum group of the root lattice datum, for `μ = ∑ μ_i α_i` in
the root lattice, acts on `V(lam)` as the generator `q ^ h` of the quantum group with torus
`P*`, where `h = ∑ μ_i d_i h_i`. -/
theorem rootLattice_K_smul (μ : I →₀ ℤ) (x : IntegrableModule W lam hlam) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ • x =
      Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (μ.sum fun i m => m • C.d i • W.coroot i) • x := by
  have hf : ∀ ν : I →₀ ℤ, (ν.sum fun i m => m • C.d i • W.coroot i) =
      Finsupp.liftAddHom (fun i => zmultiplesHom (P →+ ℤ) (C.d i • W.coroot i)) ν :=
    fun ν => rfl
  have hp : ∀ (j : I) (ν : I →₀ ℤ), W.torusDatum.pairing j
      (Finsupp.liftAddHom (fun i => zmultiplesHom (P →+ ℤ) (C.d i • W.coroot i)) ν) =
      (RootDatum.rootLattice C).pairing j ν := by
    intro j ν
    induction ν using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single i m =>
      simp [RootDatum.rootLattice, WeightLattice.torusDatum, W.coroot_root]
  have hw : ∀ ν : I →₀ ℤ, AddMonoidHom.eval lam
      (Finsupp.liftAddHom (fun i => zmultiplesHom (P →+ ℤ) (C.d i • W.coroot i)) ν) =
      RootForm.rootWeight C (labels W lam) ν := by
    intro ν
    induction ν using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single i m =>
      have h1 := eval_torus_root W lam hlam i
      simp only [RootForm.rootWeight, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
        map_zsmul, smul_eq_mul]
      rw [← h1]
      rfl
  rw [K_smul, hf, ← opTorus_eq_opTorus_apply C (labels W lam) W.torusDatum (AddMonoidHom.eval lam)
    (RootDatum.rootLattice C) (RootForm.rootWeight C (labels W lam)) _ hp hw μ]
  exact DFunLike.congr_fun (rep_K C (labels W lam) (RootDatum.rootLattice C)
    (RootForm.rootWeight_root C (labels W lam)) μ) x

/-- Kashiwara's operator `f̃_i` of `V(lam)` for the quantum group of the root lattice datum is
that of the quantum group with torus `P*`. -/
theorem kashiwaraF_rootLattice (i : I) :
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule W lam hlam) i =
      Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i :=
  RootForm.kashiwaraF_uqModule_congr C (labels W lam) (RootDatum.rootLattice C) W.torusDatum
    (RootForm.rootWeight_root C (labels W lam)) (eval_torus_root W lam hlam) i

/-- Kashiwara's operator `ẽ_i` of `V(lam)` for the quantum group of the root lattice datum is
that of the quantum group with torus `P*`. -/
theorem kashiwaraE_rootLattice (i : I) :
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule W lam hlam) i =
      Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) i :=
  RootForm.kashiwaraE_uqModule_congr C (labels W lam) (RootDatum.rootLattice C) W.torusDatum
    (RootForm.rootWeight_root C (labels W lam)) (eval_torus_root W lam hlam) i

/-! ### Weight spaces -/

/-- The vectors of degree `ν` of `V(lam)` are weight vectors of weight `lam - ∑ ν_j α_j` for the
quantum group with torus `P*`. -/
theorem weightSpace_le (ν : I →₀ ℕ) :
    Carrier.weightSpace C (labels W lam) ν ≤
      QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j)) := by
  rw [← eval_sub_sum_pairing]
  exact weightSpace_le_uq_weightSpace C (labels W lam) W.torusDatum
    (eval_torus_root W lam hlam) ν

/-- The weight space of `V(lam)` for the weight `lam - ∑ ν_j α_j` is the part of degree `ν`, as
soon as `P*` tells this weight apart from the other weights `lam - ∑ ν'_j α_j`. -/
theorem weightSpace_eq (ν : I →₀ ℕ)
    (hsep : ∀ ν' : I →₀ ℕ, ν' ≠ ν → ∃ h : P →+ ℤ,
      h (ν'.sum fun j k => k • W.root j) ≠ h (ν.sum fun j k => k • W.root j)) :
    QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j)) =
      Carrier.weightSpace C (labels W lam) ν := by
  rw [← eval_sub_sum_pairing]
  refine uq_weightSpace_eq C (labels W lam) W.torusDatum (eval_torus_root W lam hlam) ν
    fun ν' hν' => ?_
  obtain ⟨h, hh⟩ := hsep ν' hν'
  refine ⟨h, fun heq => hh ?_⟩
  have e1 : ∀ ν'' : I →₀ ℕ, torusExp C W.torusDatum (AddMonoidHom.eval lam) h ν'' =
      h (lam - ν''.sum fun j k => k • W.root j) := fun ν'' => by
    rw [← sub_sum_pairing_apply, eval_sub_sum_pairing]
    rfl
  rw [e1, e1, map_sub, map_sub] at heq
  exact sub_right_injective heq

/-- For a weight lattice on a free abelian group `P`, the weight space of `V(lam)` for the
weight `lam - ∑ ν_j α_j` is the part of degree `ν`. -/
theorem weightSpace_eq_of_free [Module.Free ℤ P] (ν : I →₀ ℕ) :
    QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j)) =
      Carrier.weightSpace C (labels W lam) ν := by
  refine weightSpace_eq W lam hlam ν fun ν' hν' => ?_
  obtain ⟨h, hh⟩ := WeightLattice.exists_apply_ne_zero
    (sub_ne_zero.mpr fun heq => hν' (W.sum_nsmul_root_injective heq))
  exact ⟨h, fun heq => hh (by rw [map_sub, heq, sub_self])⟩

/-- For a Cartan datum of finite type, the weight space of `V(lam)` for the weight
`lam - ∑ ν_j α_j` is the part of degree `ν`. -/
theorem weightSpace_eq_of_isFiniteType [Fintype I] (hC : C.IsFiniteType) (ν : I →₀ ℕ) :
    QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam)
        (AddMonoidHom.eval (lam - ν.sum fun j k => k • W.root j)) =
      Carrier.weightSpace C (labels W lam) ν := by
  rw [← eval_sub_sum_pairing]
  exact uqModule_weightSpace_eq_of_isFiniteType C (labels W lam) W.torusDatum hC
    (eval_torus_root W lam hlam) ν

/-! ### The simple module of highest weight `lam` -/

/-- `V(lam)` is a simple module over the quantum group with torus `P*`, for every Cartan datum
and every weight lattice. -/
theorem isSimpleModule_torus :
    IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum) (IntegrableModule W lam hlam) :=
  RootForm.isSimpleModule_uqModule C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)

/-- The vector `u_lam` is a highest weight vector of weight `lam` for the quantum group with
torus `P*`: it is not zero, `q ^ h u_lam = q ^ ⟨h, lam⟩ u_lam` for every `h` in `P*`, and
`E_i u_lam = 0`. -/
theorem isHighestWeightVector_torus_vector :
    IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam) (AddMonoidHom.eval lam) (vector W lam hlam) :=
  isHighestWeightVector_vector C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)

/-- The vector `u_lam` generates `V(lam)` over the quantum group with torus `P*`. -/
theorem span_torus_vector :
    Submodule.span (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum) {vector W lam hlam} = ⊤ :=
  span_uq_vector C (labels W lam) W.torusDatum (eval_torus_root W lam hlam)

/-- `V(lam)` and `V(mu)` are isomorphic over the quantum group with torus `P*` exactly when
`lam` and `mu` have the same pairings with all of `P*`. -/
theorem nonempty_linearEquiv_iff {mu : P} (hmu : W.IsDominant mu) :
    Nonempty (IntegrableModule W lam hlam ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum]
      IntegrableModule W mu hmu) ↔ ∀ h : P →+ ℤ, h lam = h mu := by
  constructor
  · rintro ⟨e⟩ h
    have key := wt_eq_of_intertwines C W.torusDatum (n := labels W lam) (n' := labels W mu)
      (wt := AddMonoidHom.eval lam) (wt' := AddMonoidHom.eval mu)
      (e.toLinearMap.restrictScalars (RatFunc ℚ))
      (fun i x => (congrArg e (E_smul W lam hlam i x).symm).trans
        ((e.map_smul _ x).trans (E_smul W mu hmu i (e x))))
      (fun g x => (congrArg e (K_smul W lam hlam g x).symm).trans
        ((e.map_smul _ x).trans (K_smul W mu hmu g (e x))))
      (fun h0 => vector_ne_zero C (labels W lam)
        (e.injective (h0.trans (map_zero e).symm)))
    exact DFunLike.congr_fun key h
  · intro hh
    have hn : labels W lam = labels W mu := funext fun i => by
      unfold labels
      rw [hh (W.coroot i)]
    have hw : AddMonoidHom.eval lam = AddMonoidHom.eval mu := AddMonoidHom.ext hh
    exact uqModule_nonempty_linearEquiv_of_eq C W.torusDatum (eval_torus_root W lam hlam)
      (eval_torus_root W mu hmu) hn hw

/-- For a weight lattice on a free abelian group `P`, `V(lam)` is the simple module of highest
weight `lam` of the quantum group with torus `P*`: every simple module with a highest weight
vector of weight `lam` is isomorphic to `V(lam)`. -/
theorem nonempty_equiv_of_isHighestWeightVector_torus [Module.Free ℤ P]
    {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum) V]
    [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum) V]
    [IsSimpleModule (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum) V] {v : V}
    (hv : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      W.torusDatum V (AddMonoidHom.eval lam) v) :
    Nonempty (IntegrableModule W lam hlam ≃ₗ[Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum] V) :=
  uqModule_nonempty_equiv_of_isHighestWeightVector_of_separates C (labels W lam)
    W.torusDatum W.torusDatum_separates (eval_torus_root W lam hlam) hv

/-- For a weight lattice on a free abelian group `P`, `V(lam)` is isomorphic, as a module over
the quantum group with torus `P*`, to the simple quotient of the Verma module of highest weight
`lam`. -/
theorem nonempty_equiv_simpleModule_torus [Module.Free ℤ P] :
    Nonempty (IntegrableModule W lam hlam ≃ₗ[Uq (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum]
      SimpleModule (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (AddMonoidHom.eval lam)) :=
  uqModule_nonempty_equiv_simpleModule_of_separates C (labels W lam) W.torusDatum
    W.torusDatum_separates (eval_torus_root W lam hlam)

end IntegrableModule

end QuantumGroup
