/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingTransfer
import Canon.Lemmas.OblomkovRozansky.InvariantComap
import Canon.Lemmas.OblomkovRozansky.LocusCoefficients
import Canon.OblomkovRozansky.Convolution

/-!
# The degree in the middle copy of forms on three copies

The forms on an invariant subset of `𝒳_3` are graded by the number of roots in the middle copy.
The outer parts of the Chevalley–Eilenberg differential keep this degree, that of the middle copy
raises it by one, forms pulled back along `π₁₃` have degree zero.

## Main definitions

* `OblomkovRozansky.middleDegree`, `OblomkovRozansky.middleProj`, `OblomkovRozansky.middleGrade`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n : ℕ}

/-- The number of roots in the middle copy. -/
def middleDegree (T : Finset (Root n 3)) : ℕ :=
  (T.filter fun a => a.copy = 1).card

theorem middleDegree_eq_card_innerPart (T : Finset (Root n 3)) :
    middleDegree T = (Root.innerPart 1 T).card := by
  rw [middleDegree, ← Finset.card_map (Root.inner (n := n) (1 : Fin 3))
    (s := Root.innerPart 1 T)]
  congr 1
  ext a
  rcases Root.exists_outer_or_inner (1 : Fin 3) a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h : (Root.outer (1 : Fin 3) b).copy ≠ 1 := Fin.succAbove_ne 1 b.copy
    simp only [Finset.mem_filter, Finset.mem_map, h, and_false, false_iff, not_exists, not_and]
    exact fun c _ hc => Root.outer_ne_inner 1 b c hc.symm
  · simp [Root.innerPart]
    exact fun _ => rfl

theorem middleDegree_join (U : Finset (Root n 2)) (A : Finset (Root n 1)) :
    middleDegree (Root.join 1 U A) = A.card := by
  rw [middleDegree_eq_card_innerPart, Root.innerPart_join]

theorem middleDegree_le (T : Finset (Root n 3)) : middleDegree T ≤ Fintype.card (Root n 3) :=
  (Finset.card_filter_le _ _).trans (Finset.card_le_univ _)

theorem middleDegree_erase {T : Finset (Root n 3)} {a : Root n 3} (ha : a ∈ T) :
    middleDegree (T.erase a) + (if a.copy = 1 then 1 else 0) = middleDegree T := by
  rw [middleDegree, middleDegree, Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨ha, h⟩)
  · rw [Finset.erase_eq_of_notMem (s := T.filter fun a => a.copy = 1)
      fun e => h (Finset.mem_filter.1 e).2, add_zero]

theorem middleDegree_insert {T : Finset (Root n 3)} {a : Root n 3} (ha : a ∉ T) :
    middleDegree (insert a T) = middleDegree T + if a.copy = 1 then 1 else 0 := by
  have h := middleDegree_erase (Finset.mem_insert_self a T)
  rwa [Finset.erase_insert ha, eq_comm] at h

/-- The part of the differential of some copies raises the degree by the degree of their roots. -/
theorem ceOn_apply_eq_zero {K : Finset (Fin 3)} {e k : ℕ}
    (hK : ∀ i ∈ K, (if i = 1 then 1 else 0) = e)
    {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : ∀ T, middleDegree T = k → m T = 0) {T : Finset (Root n 3)}
    (hT : middleDegree T = k + e) (z : (configurationSpace n 3).Point) :
    (configurationSpace n 3).ceOn (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) K m T z =
      0 := by
  simp only [BorelSpace.ceOn, Finset.sum_apply, Pi.sub_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  have he : (if a.copy = 1 then 1 else 0) = e := hK _ (Finset.mem_filter.1 ha).2
  have h1 : Forms.ext a ((configurationSpace n 3).lieForm 1 a m) T z = 0 := by
    rw [Forms.ext_apply]
    split_ifs with h
    · have hd := middleDegree_erase h
      rw [BorelSpace.lieForm, hm _ (by omega), BorelSpace.lie_zero, Pi.zero_apply, smul_zero]
    · rfl
  rw [h1, zero_sub, neg_eq_zero]
  simp only [BorelSpace.bracketForm, Finset.sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [Forms.ext_apply, Forms.int]
  split_ifs with hb hb' hi <;> try simp
  have hd := middleDegree_erase hb
  have hd' := middleDegree_erase hb'
  have hd'' := middleDegree_insert hi
  simp only [he] at hd hd' hd''
  rw [hm _ (by omega)]
  simp

/-- The middle part of the differential at a degree depends on one degree of the form only. -/
theorem ceOn_middle_congr {k : ℕ}
    {m m' : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : m ∈ (configurationSpace n 3).cochains ℂ) (hm' : m' ∈ (configurationSpace n 3).cochains ℂ)
    (h : ∀ T, middleDegree T = k → m T = m' T) {T : Finset (Root n 3)}
    (hT : middleDegree T = k + 1) (z : (configurationSpace n 3).Point) :
    (configurationSpace n 3).ceOn
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m T z =
      (configurationSpace n 3).ceOn (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m'
        T z := by
  have h0 := ceOn_apply_eq_zero (K := {1}) (e := 1) (k := k) (m := m - m')
    (fun i hi => if_pos (Finset.mem_singleton.1 hi)) (fun T hT => by simp [h T hT]) hT z
  rw [BorelSpace.ceOn_sub isRationalRep_trivial hm hm'] at h0
  exact sub_eq_zero.1 h0

/-- The differential of the middle copy on a form of degree `k` has degree `k + 1`. -/
theorem ceOn_middle_apply_eq_zero {k : ℕ}
    {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : ∀ T, middleDegree T ≠ k → m T = 0) {T : Finset (Root n 3)}
    (hT : middleDegree T ≠ k + 1) (z : (configurationSpace n 3).Point) :
    (configurationSpace n 3).ceOn
      (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m T z = 0 := by
  rcases Nat.eq_zero_or_pos (middleDegree T) with h | h
  · rw [BorelSpace.ceOn]
    simp only [Finset.sum_apply, Pi.sub_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha1 : a.copy = 1 := Finset.mem_singleton.1 (Finset.mem_filter.1 ha).2
    have hnot : ∀ b : Root n 3, b.copy = 1 → b ∉ T := fun b hb hbT => by
      have := middleDegree_erase hbT
      rw [if_pos hb] at this
      omega
    rw [Forms.ext_apply, if_neg (hnot a ha1)]
    simp only [BorelSpace.bracketForm, Finset.sum_apply, Forms.ext_apply]
    rw [Finset.sum_eq_zero fun l _ => ?_, sub_zero]
    rw [if_neg]
    exact hnot _ ha1
  · exact ceOn_apply_eq_zero (e := 1) (k := middleDegree T - 1)
      (fun i hi => if_pos (Finset.mem_singleton.1 hi)) (fun U hU => hm U (by omega)) (by omega) z

/-- The differential is that of the outer copies and that of the middle one. -/
theorem ce_eq_middle_add (m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ) :
    (configurationSpace n 3).ce (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) m =
      (configurationSpace n 3).ceOn (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ)
        (Finset.univ.erase 1) m +
      (configurationSpace n 3).ceOn
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m :=
  (proj13 n).ceOn_univ_split _ m

/-- On the degree above the one of a form only the middle part of the differential acts. -/
theorem ce_apply_succ {k : ℕ} {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : ∀ T, middleDegree T ≠ k → m T = 0) {T : Finset (Root n 3)}
    (hT : middleDegree T = k + 1) (z : (configurationSpace n 3).Point) :
    (configurationSpace n 3).ce (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) m T z =
      (configurationSpace n 3).ceOn (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m
        T z := by
  rw [ce_eq_middle_add, Pi.add_apply, Pi.add_apply,
    ceOn_apply_eq_zero (K := Finset.univ.erase 1) (e := 0) (k := k + 1)
      (fun i hi => if_neg (Finset.mem_erase.1 hi).1) (fun U hU => hm U (by omega)) (by omega) z,
    zero_add]

/-- The differential of a form of degree `k` has degree `k` and `k + 1`. -/
theorem ce_apply_eq_zero {k : ℕ} {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : ∀ T, middleDegree T ≠ k → m T = 0) {T : Finset (Root n 3)}
    (hT : middleDegree T ≠ k) (hT' : middleDegree T ≠ k + 1) (z : (configurationSpace n 3).Point) :
    (configurationSpace n 3).ce (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) m T z =
      0 := by
  rw [ce_eq_middle_add, Pi.add_apply, Pi.add_apply,
    ceOn_apply_eq_zero (K := Finset.univ.erase 1) (e := 0) (k := middleDegree T)
      (fun i hi => if_neg (Finset.mem_erase.1 hi).1) (fun U hU => hm U (by omega)) rfl z, zero_add]
  exact ceOn_middle_apply_eq_zero hm hT' z

/-- The part of degree `k` of a form. -/
def middleProj (k : ℤ) :
    (configurationSpace n 3).InvariantForms →ₗ[ℂ] (configurationSpace n 3).InvariantForms where
  toFun x := ScalarForms.mk (fun T => if (middleDegree T : ℤ) = k then x.coeff T else 0) fun T => by
    show (if (middleDegree T : ℤ) = k then x.coeff T else 0) ∈ regularMaps _ ℂ
    split_ifs
    exacts [x.coeff_mem T, Submodule.zero_mem _]
  map_add' x y := ScalarForms.ext <| funext fun T => by
    show (if (middleDegree T : ℤ) = k then x.coeff T + y.coeff T else 0) =
      (if (middleDegree T : ℤ) = k then x.coeff T else 0) +
        if (middleDegree T : ℤ) = k then y.coeff T else 0
    split_ifs <;> simp
  map_smul' r x := ScalarForms.ext <| funext fun T => by
    show (if (middleDegree T : ℤ) = k then r • x.coeff T else 0) =
      r • if (middleDegree T : ℤ) = k then x.coeff T else 0
    split_ifs <;> simp

theorem coeff_middleProj (k : ℤ) (x : (configurationSpace n 3).InvariantForms)
    (T : Finset (Root n 3)) :
    (middleProj k x).coeff T = if (middleDegree T : ℤ) = k then x.coeff T else 0 :=
  rfl

/-- The degree parts commute with the torus and the parity. -/
theorem middleProj_invariantAction (k : ℤ) (s : ScaledTorus n 3 × ℤˣ)
    (x : (configurationSpace n 3).InvariantForms) :
    middleProj k ((configurationSpace n 3).invariantAction s x) =
      (configurationSpace n 3).invariantAction s (middleProj k x) := by
  obtain ⟨s, u⟩ := s
  refine ScalarForms.ext (funext fun T => funext fun z => ?_)
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [coeff_middleProj, invariantAction_one_right, coeff_invariantTorusAction,
      formsAction_apply, Pi.smul_apply, BorelSpace.mapRep_apply]
    split_ifs <;> simp
  · simp only [coeff_middleProj, invariantAction_neg_one, coeff_invariantTorusAction,
      formsAction_apply, Pi.smul_apply, BorelSpace.mapRep_apply, ScalarForms.coeff_parity,
      Forms.totalSign]
    by_cases h : (middleDegree T : ℤ) = k <;> simp [h]; rfl

/-- Pulled back forms have no roots in the middle copy. -/
theorem coeff_invariantComap_eq_zero (α : (configurationSpace n 2).InvariantForms)
    {T : Finset (Root n 3)} (hT : middleDegree T ≠ 0) :
    ((proj13 n).toMorphism.invariantComap α).coeff T = 0 := by
  refine Forms.comap_apply_of_forall_ne _ _ fun U hU => hT ?_
  subst hU
  show middleDegree (U.map (Root.outer (1 : Fin 3))) = 0
  rw [show U.map (Root.outer (1 : Fin 3)) = Root.join 1 U ∅ by simp [Root.join], middleDegree_join,
    Finset.card_empty]

/-- A pulled back form at a monomial of the outer copies. -/
theorem coeff_invariantComap_join (α : (configurationSpace n 2).InvariantForms)
    (U : Finset (Root n 2)) (z : (configurationSpace n 3).Point) :
    ((proj13 n).toMorphism.invariantComap α).coeff (Root.join 1 U ∅) z =
      α.coeff U ((proj13 n).toMorphism.toFun z) := by
  rw [show Root.join (1 : Fin 3) U ∅ = U.map (Root.mapCopy (proj13 n).toMorphism.copies) by
    simp [Root.join]; rfl]
  exact congrFun (Forms.comap_apply_map _ _ U) z

variable (F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point)

/-- The class of `1` with values in `ℂ`. -/
abbrev locusOne : (configurationSpace n 3).LocusForms F ℂ :=
  (configurationSpace n 3).toLocus F ℂ ((1 : (configurationSpace n 3).InvariantForms) ⊗ₜ 1)

theorem exists_smul_locusOne (y : (configurationSpace n 3).LocusForms F ℂ) :
    ∃ ω : (configurationSpace n 3).InvariantForms, y = ω • locusOne F := by
  obtain ⟨x, rfl⟩ := ((configurationSpace n 3).vanishingForms F ℂ).mkQ_surjective y
  refine ⟨TensorProduct.rid ℂ _ x, ?_⟩
  rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
  exact congrArg _ ((TensorProduct.rid ℂ _).symm_apply_apply x).symm

theorem locusEval_smul_locusOne (ω : (configurationSpace n 3).InvariantForms)
    (T : Finset (Root n 3)) (z : F) :
    (configurationSpace n 3).locusEval F ℂ (ω • locusOne F) T z = ω.coeff T z.1 := by
  rw [locusEval_smul_of_single (locusEval_one_tmul (1 : ℂ))]
  exact mul_one _

/-- The part of degree `k` of a form on `F`. -/
def middleGrade (k : ℤ) : Module.End ℂ ((configurationSpace n 3).LocusForms F ℂ) :=
  locusMap ((middleProj k).rTensor ℂ) fun x hx T z hz => by
    have h : ∀ y : (configurationSpace n 3).InvariantForms ⊗[ℂ] ℂ,
        tensorToForms (Root n 3) (configurationSpace n 3).leftInvariants ℂ
          ((middleProj k).rTensor ℂ y) T z = if (middleDegree T : ℤ) = k then
            tensorToForms (Root n 3) (configurationSpace n 3).leftInvariants ℂ y T z else 0 :=
      fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | tmul ω v =>
          simp only [LinearMap.rTensor_tmul, tensorToForms_tmul, coeff_middleProj]
          split_ifs <;> simp
        | add a b ha hb =>
          simp only [map_add, Pi.add_apply, ha, hb]
          split_ifs <;> simp
    rw [h, hx T z hz]
    simp

variable {F}

theorem middleGrade_smul_locusOne (k : ℤ) (ω : (configurationSpace n 3).InvariantForms) :
    middleGrade F k (ω • locusOne F) = middleProj k ω • locusOne F := by
  rw [locusOne, ← map_smul, ← map_smul, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  rfl

theorem locusEval_middleGrade (k : ℤ) (y : (configurationSpace n 3).LocusForms F ℂ)
    (T : Finset (Root n 3)) (z : F) :
    (configurationSpace n 3).locusEval F ℂ (middleGrade F k y) T z =
      if (middleDegree T : ℤ) = k then (configurationSpace n 3).locusEval F ℂ y T z else 0 := by
  obtain ⟨ω, rfl⟩ := exists_smul_locusOne F y
  rw [middleGrade_smul_locusOne, locusEval_smul_locusOne, locusEval_smul_locusOne,
    coeff_middleProj]
  split_ifs <;> rfl

/-- A multiple of a form by one of degree zero keeps the degree. -/
theorem middleGrade_smul {α : (configurationSpace n 3).InvariantForms}
    (hα : ∀ T, middleDegree T ≠ 0 → α.coeff T = 0) (k : ℤ)
    (y : (configurationSpace n 3).LocusForms F ℂ) :
    middleGrade F k (α • y) = α • middleGrade F k y := by
  refine ext_locusEval fun T z => ?_
  rw [locusEval_middleGrade, locusEval_smul, locusEval_smul]
  simp only [Forms.mul]
  rw [show ∀ (p : Prop) [Decidable p] (v : ℂ), (if p then v else 0) = (if p then (1 : ℂ) else 0) * v
    from fun p _ v => by split_ifs <;> simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  by_cases h0 : middleDegree U = 0
  · have hd : middleDegree (T \ U) = middleDegree T := by
      have hTU := Finset.mem_powerset.1 hU
      have := congrArg Finset.card (Finset.filter_union (fun a : Root n 3 => a.copy = 1) U (T \ U))
      rw [Finset.union_sdiff_of_subset hTU, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter Finset.disjoint_sdiff)] at this
      simp only [middleDegree] at h0 ⊢
      omega
    rw [locusEval_middleGrade, hd]
    split_ifs <;> simp
  · simp [hα U h0]

/-- The degree parts commute with the actions. -/
theorem middleGrade_locusAction (k : ℤ) (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ)
    (s : ScaledTorus n 3 × ℤˣ) (y : (configurationSpace n 3).LocusForms F ℂ) :
    middleGrade F k ((configurationSpace n 3).locusAction F ρ s y) =
      (configurationSpace n 3).locusAction F ρ s (middleGrade F k y) := by
  obtain ⟨ω, rfl⟩ := exists_smul_locusOne F y
  have h1 : (configurationSpace n 3).locusAction F ρ s (locusOne F) = ρ s 1 • locusOne F := by
    rw [locusOne, locusAction_toLocus, tensorAction_tmul, invariantAction_one,
      ← LinearMap.map_smul_of_tower, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
  rw [middleGrade_smul_locusOne, locusAction_smul, locusAction_smul, h1, smul_comm, map_smul,
    middleGrade_smul_locusOne, middleProj_invariantAction, smul_comm]

end OblomkovRozansky
