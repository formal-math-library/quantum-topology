/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InvariantCoordinates
import Canon.Lemmas.OblomkovRozansky.Potential

/-!
# The equations of the unit and of the crossings among the invariant functions

The equations of the unit and of a crossing, among the functions on `𝒳_2` invariant under `GL_n`,
form weakly regular sequences, and their ideals contain the potential.

## Main results

* `OblomkovRozansky.isWeaklyRegular_unitRow`, `OblomkovRozansky.exists_isWeaklyRegular_crossingRow`.
* `OblomkovRozansky.potential_mem_span_unitRow`, `potential_mem_span_crossingRow`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial RingTheory.Sequence

namespace OblomkovRozansky

variable {n : ℕ}

attribute [local instance] invariantAlgebra

theorem potential_mem_leftInvariants (n : ℕ) :
    potential n ∈ (configurationSpace n 2).leftInvariants :=
  BorelSpace.mem_leftInvariants.2
    ⟨potential_mem n, fun g z => (potential_smul _ z).trans (by simp)⟩

theorem unitRow_mem (a : Root n 2) : unitRow a ∈ (configurationSpace n 2).leftInvariants := by
  by_cases h : a.copy = 0
  · rw [show unitRow a = fun z => framedX z a.col a.row from _root_.funext fun z => if_pos h]
    exact framedX_mem _ _
  · rw [show unitRow a = fun z => transition z a.col a.row from _root_.funext fun z => if_neg h]
    exact transition_mem _ _

theorem crossingRow_crossingRoot (i : Fin (n - 1)) :
    crossingRow i (crossingRoot i) = fun z =>
      transition z (leftStrand i) (leftStrand i) *
          (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) +
        transition z (rightStrand i) (leftStrand i) * framedX z (leftStrand i) (rightStrand i) :=
  _root_.funext fun _ => if_pos rfl

theorem crossingRow_of_ne (i : Fin (n - 1)) {a : Root n 2} (h : a ≠ crossingRoot i) :
    crossingRow i a = unitRow a :=
  _root_.funext fun _ => if_neg h

theorem crossingRow_mem (i : Fin (n - 1)) (a : Root n 2) :
    crossingRow i a ∈ (configurationSpace n 2).leftInvariants := by
  by_cases h : a = crossingRoot i
  · subst h
    rw [crossingRow_crossingRoot]
    exact add_mem (mul_mem (transition_mem _ _) (sub_mem (framedX_mem _ _) (framedX_mem _ _)))
      (mul_mem (transition_mem _ _) (framedX_mem _ _))
  · rw [crossingRow_of_ne i h]
    exact unitRow_mem a

/-- The variable of an equation of the unit. -/
def unitVar (a : Root n 2) : InvariantVar n :=
  if a.copy = 0 then xVar a.col a.row else uVar a.col a.row

theorem unitVar_injective : Function.Injective (unitVar (n := n)) := by
  intro a b h
  unfold unitVar at h
  split_ifs at h with ha hb hb
  · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact Root.ext' (ha.trans hb.symm) h.2 h.1
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
    exact Root.ext' (Fin.ext (by omega)) h.2 h.1

theorem invariantHom_unitVar (a : Root n 2) :
    invariantHom n (X (unitVar a)) = ⟨unitRow a, unitRow_mem a⟩ := by
  refine Subtype.ext ((invariantHom_X _).trans (_root_.funext fun z => ?_))
  unfold unitVar unitRow
  split_ifs <;> rfl

/-- The equations of the unit form a weakly regular sequence. -/
theorem isWeaklyRegular_unitRow (n : ℕ) :
    IsWeaklyRegular (configurationSpace n 2).leftInvariants
      (((Finset.univ : Finset (Root n 2)).toList).map fun a =>
        (⟨unitRow a, unitRow_mem a⟩ : (configurationSpace n 2).leftInvariants)) := by
  have := isLocalization_leftInvariants n
  set L := ((Finset.univ : Finset (Root n 2)).toList).map unitVar
  have hL : L.Nodup := (Finset.nodup_toList _).map unitVar_injective
  have hreg := isWeaklyRegular_map_of_pow (D := (varMatrix ℂ (uVar (n := n))).det)
    (configurationSpace n 2).leftInvariants (L.map X ++ [])
    (exists_pow_mul_mem_of_variables hL fun i hi => absurd hi (by simp))
  rw [List.append_nil, List.map_map, List.map_map] at hreg
  convert hreg using 2
  funext a
  exact (invariantHom_unitVar a).symm

theorem leftStrand_lt_rightStrand (i : Fin (n - 1)) : leftStrand i < rightStrand i :=
  Fin.mk_lt_mk.2 (Nat.lt_succ_self _)

/-- The strands of a crossing are neighbours. -/
theorem leftStrand_covBy_rightStrand (i : Fin (n - 1)) : leftStrand i ⋖ rightStrand i := by
  refine ⟨leftStrand_lt_rightStrand i, fun c h h' => ?_⟩
  rw [Fin.lt_def] at h h'
  simp only [leftStrand, rightStrand] at h h'
  omega

/-- The equations of a crossing, the own one last, form a weakly regular sequence. -/
theorem exists_isWeaklyRegular_crossingRow (i : Fin (n - 1)) :
    ∃ l : List (Root n 2), l.Nodup ∧ (∀ a, a ∈ l) ∧
      IsWeaklyRegular (configurationSpace n 2).leftInvariants
        (l.map fun a => (⟨crossingRow i a, crossingRow_mem i a⟩ :
          (configurationSpace n 2).leftInvariants)) := by
  classical
  have := isLocalization_leftInvariants n
  set l₀ := ((Finset.univ : Finset (Root n 2)).erase (crossingRoot i)).toList with hl₀
  have hmem : ∀ a, a ∈ l₀ ↔ a ≠ crossingRoot i := fun a => by simp [hl₀]
  refine ⟨l₀ ++ [crossingRoot i], ?_, fun a => ?_, ?_⟩
  · exact List.nodup_append.2 ⟨Finset.nodup_toList _, List.nodup_singleton _,
      fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact (hmem a).1 ha⟩
  · by_cases h : a = crossingRoot i
    · simp [h]
    · simp [(hmem a).2 h]
  set lo := leftStrand i
  set hi := rightStrand i
  have hlt : lo < hi := leftStrand_lt_rightStrand i
  have hnotmem : ∀ v : InvariantVar n, (∀ a : Root n 2, unitVar a ≠ v) → v ∉ l₀.map unitVar :=
    fun v hv h => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
      exact hv a rfl
  have hdiag : ∀ p q : Fin n, p ≤ q → ∀ a : Root n 2, unitVar a ≠ xVar p q := fun p q hpq a h => by
    unfold unitVar at h
    split_ifs at h
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (not_lt.2 hpq) a.row_lt_col
  have hreg := isWeaklyRegular_crossing (B := ℂ) (uVar (n := n))
    (configurationSpace n 2).leftInvariants dvd_rfl (i := lo) (i' := hi) (u := xVar lo lo)
    (u' := xVar hi hi) (w := xVar lo hi) (L := l₀.map unitVar)
    ((Finset.nodup_toList _).map unitVar_injective) (fun _ => 0) (fun _ _ _ _ => zero_mem _)
    (fun k l hlk hne => ⟨List.mem_map.2 ⟨⟨1, l, k, hlk⟩, (hmem _).2 fun e => hne ?_, ?_⟩, rfl⟩)
    (hnotmem _ (hdiag lo lo le_rfl)) (hnotmem _ (hdiag lo hi hlt.le))
    (by simp [hlt.ne']) (by simp [hlt.ne']) (by simp [hlt.ne'])
    (fun _ _ => by simp) (fun _ _ => by simp)
  · rw [List.map_append, List.map_map] at hreg
    rw [List.map_append]
    convert hreg using 2
    · rw [List.map_map]
      refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp_apply, add_zero, RingHom.algebraMap_toAlgebra]
      exact (Subtype.ext (crossingRow_of_ne i ((hmem a).1 ha))).trans (invariantHom_unitVar a).symm
    · simp only [List.map_cons, List.map_nil, RingHom.algebraMap_toAlgebra, List.cons.injEq,
        and_true]
      refine Subtype.ext (_root_.funext fun z => ?_)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [invariantHom_apply, crossingRow_crossingRoot]
      simp [invariantValue]
      rfl
  · obtain ⟨-, h1, h2⟩ := (Root.ext_iff).1 e
    exact Prod.ext h2 h1
  · simp [unitVar]

/-- The trace of a product with a strictly upper triangular factor lies in an ideal containing
the entries of the other below the diagonal. -/
theorem trace_mul_mem {A : Type*} [CommRing A] {I : Ideal A} {X Y : Matrix (Fin n) (Fin n) A}
    (hX : ∀ k l, l < k → X k l ∈ I) (hY : ∀ k l, l ≤ k → Y k l = 0) : (X * Y).trace ∈ I := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Ideal.sum_mem _ fun k _ => Ideal.sum_mem _ fun l _ => ?_
  rcases le_or_gt k l with h | h
  · simp [hY l k h]
  · exact Ideal.mul_mem_right _ _ (hX k l h)

/-- The potential vanishes on upper triangular matrices. -/
theorem trace_eq_zero_of_triangular {A : Type*} [CommRing A] {X a a' Y : Matrix (Fin n) (Fin n) A}
    (hX : ∀ k l, l < k → X k l = 0) (ha : ∀ k l, l < k → a k l = 0)
    (hY : ∀ k l, l ≤ k → Y k l = 0) (haa : a' * a = 1) : (X * a * Y * a').trace = 0 := by
  have : Invertible a := invertibleOfLeftInverse a a' haa
  have hXb : X.BlockTriangular id := fun k l h => hX k l h
  have hab : a.BlockTriangular id := fun k l h => ha k l h
  have ha'b : a'.BlockTriangular id := by
    have := blockTriangular_inv_of_blockTriangular hab
    rwa [Matrix.inv_eq_left_inv haa] at this
  exact trace_eq_zero_of_upper hY fun k l h => ((ha'b.mul hXb).mul hab) h

/-- The potential lies in an ideal containing the entries below the diagonal of both matrices. -/
theorem trace_mem_of_upper {A : Type*} [CommRing A] {I : Ideal A}
    {X a a' Y : Matrix (Fin n) (Fin n) A} (hX : ∀ k l, l < k → X k l ∈ I)
    (ha : ∀ k l, l < k → a k l ∈ I) (hY : ∀ k l, l ≤ k → Y k l = 0) (haa : a' * a = 1) :
    (X * a * Y * a').trace ∈ I :=
  trace_mem_of_map_eq_zero <| trace_eq_zero_of_triangular
    (fun k l h => Ideal.Quotient.eq_zero_iff_mem.2 (hX k l h))
    (fun k l h => Ideal.Quotient.eq_zero_iff_mem.2 (ha k l h))
    (fun k l h => by simp [hY k l h])
    (by rw [← Matrix.map_mul, haa, Matrix.map_one _ (map_zero _) (map_one _)])

variable (n) in
/-- The matrices of `X̃`, `u`, `u⁻¹` and `Y_k` over the invariant functions. -/
theorem exists_invariant_matrices :
    ∃ X a a' Y₀ Y₁ : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants,
      (∀ z k l, (X k l).1 z = framedX z k l) ∧ (∀ z k l, (a k l).1 z = transition z k l) ∧
      a' * a = 1 ∧ (∀ k l, l ≤ k → Y₀ k l = 0) ∧ (∀ k l, l ≤ k → Y₁ k l = 0) ∧
      (⟨potential n, potential_mem_leftInvariants n⟩ : (configurationSpace n 2).leftInvariants) =
        (X * Y₀).trace - (X * a * Y₁ * a').trace := by
  let R := (configurationSpace n 2).leftInvariants
  have hinv : ∀ i j, (fun z => ((z : ConfigPoint n 2).g 1)⁻¹.val i j) ∈ configRing n 2 :=
    gInv_mem_configRing 1
  have ha' : ∀ i j, (fun z => (((z.g 1)⁻¹ * z.g 0 : GL (Fin n) ℂ)).val i j) ∈ R := fun i j => by
    refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
    · show (fun z : ConfigPoint n 2 => ((z.g 1)⁻¹ * z.g 0 : GL (Fin n) ℂ).val i j) ∈
        configRing n 2
      simpa using matrixMul_mem hinv (g_mem_configRing 0) i j
    · have hg : ∀ k, (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z).g k = g * z.g k :=
        fun k => (smul_g _ z k).trans (by simp)
      simp only [hg, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  let X : Matrix (Fin n) (Fin n) R := .of fun k l => ⟨_, framedX_mem k l⟩
  let a : Matrix (Fin n) (Fin n) R := .of fun k l => ⟨_, transition_mem k l⟩
  let a' : Matrix (Fin n) (Fin n) R := .of fun k l => ⟨_, ha' k l⟩
  let Y₀ : Matrix (Fin n) (Fin n) R := .of fun k l => ⟨_, Y_mem 0 k l⟩
  let Y₁ : Matrix (Fin n) (Fin n) R := .of fun k l => ⟨_, Y_mem 1 k l⟩
  refine ⟨X, a, a', Y₀, Y₁, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun k l h => ?_,
    fun k l h => ?_, ?_⟩
  · refine Matrix.ext fun k l => Subtype.ext (_root_.funext fun z => ?_)
    have h : ∀ p q r s : Fin n, ((a' p q * a r s : R) : _ → ℂ) z =
        ((z.g 1)⁻¹ * z.g 0 : GL (Fin n) ℂ).val p q * transition z r s := fun _ _ _ _ => rfl
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    simp only [h, ← Matrix.mul_apply]
    rw [transition, ← Units.val_mul, show (z.g 1)⁻¹ * z.g 0 * ((z.g 0)⁻¹ * z.g 1) = 1 by group,
      Units.val_one]
    by_cases hkl : k = l <;> simp [hkl, Matrix.one_apply]
  · exact Subtype.ext (_root_.funext fun z => ConfigPoint.Y_strict z 0 k l h)
  · exact Subtype.ext (_root_.funext fun z => ConfigPoint.Y_strict z 1 k l h)
  · refine Subtype.ext (_root_.funext fun z => ?_)
    let ev : R →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) z).comp R.val.toRingHom
    show potential n z = ev ((X * Y₀).trace - (X * a * Y₁ * a').trace)
    have e : ∀ M : Matrix (Fin n) (Fin n) R, ev M.trace = (M.map ev).trace := fun M =>
      AddMonoidHom.map_trace ev.toAddMonoidHom M
    rw [map_sub, e, e]
    simp only [Matrix.map_mul]
    have h1 : X.map ev = framedX z := rfl
    have h2 : Y₀.map ev = ConfigPoint.Y z 0 := rfl
    have h3 : a.map ev = transition z := rfl
    have h4 : Y₁.map ev = ConfigPoint.Y z 1 := rfl
    have h5 : a'.map ev = ((z.g 1)⁻¹ * z.g 0 : GL (Fin n) ℂ).val := rfl
    rw [h1, h2, h3, h4, h5, potential, Matrix.mul_sub, Matrix.trace_sub]
    simp only [framedX, transition, Units.val_mul, Matrix.mul_assoc,
      Units.mul_inv_cancel_left]
    congr 1
    · rw [Matrix.trace_mul_comm ((z.g 0)⁻¹).val]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm ((z.g 0)⁻¹).val]
      simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The potential lies in the ideal of the equations of the unit. -/
theorem potential_mem_span_unitRow (n : ℕ) :
    (⟨potential n, potential_mem_leftInvariants n⟩ : (configurationSpace n 2).leftInvariants) ∈
      Ideal.span (Set.range fun a =>
        (⟨unitRow a, unitRow_mem a⟩ : (configurationSpace n 2).leftInvariants)) := by
  obtain ⟨X, a, a', Y₀, Y₁, hX, ha, haa, hY₀, hY₁, hW⟩ := exists_invariant_matrices n
  set I := Ideal.span (Set.range fun a =>
    (⟨unitRow a, unitRow_mem a⟩ : (configurationSpace n 2).leftInvariants))
  have hXI : ∀ k l, l < k → X k l ∈ I := fun k l h =>
    Ideal.subset_span ⟨⟨0, l, k, h⟩, Subtype.ext (_root_.funext fun z => by
      simp [hX, unitRow])⟩
  have haI : ∀ k l, l < k → a k l ∈ I := fun k l h =>
    Ideal.subset_span ⟨⟨1, l, k, h⟩, Subtype.ext (_root_.funext fun z => by
      simp [ha, unitRow])⟩
  rw [hW]
  exact sub_mem (trace_mul_mem hXI hY₀) (trace_mem_of_upper hXI haI hY₁ haa)

/-- The potential lies in the ideal of the equations of a crossing. -/
theorem potential_mem_span_crossingRow (i : Fin (n - 1)) :
    (⟨potential n, potential_mem_leftInvariants n⟩ : (configurationSpace n 2).leftInvariants) ∈
      Ideal.span (Set.range fun a =>
        (⟨crossingRow i a, crossingRow_mem i a⟩ : (configurationSpace n 2).leftInvariants)) := by
  obtain ⟨X, a, a', Y₀, Y₁, hX, ha, haa, hY₀, hY₁, hW⟩ := exists_invariant_matrices n
  set I := Ideal.span (Set.range fun a =>
    (⟨crossingRow i a, crossingRow_mem i a⟩ : (configurationSpace n 2).leftInvariants))
  have hne : ∀ k l (h : l < k), (⟨0, l, k, h⟩ : Root n 2) ≠ crossingRoot i := fun k l h e =>
    absurd (congrArg Root.copy e) (by simp [crossingRoot])
  have hXI : ∀ k l, l < k → X k l ∈ I := fun k l h =>
    Ideal.subset_span ⟨⟨0, l, k, h⟩, Subtype.ext (_root_.funext fun z => by
      simp [crossingRow_of_ne i (hne k l h), hX, unitRow])⟩
  rw [hW]
  refine sub_mem (trace_mul_mem hXI hY₀) (trace_mem_of_crossing
    (leftStrand_covBy_rightStrand i) hXI
    (fun k l h => by rw [hY₁ k l h]; exact zero_mem I) haa (fun k l h hkl => ?_) ?_)
  · refine Ideal.subset_span ⟨⟨1, l, k, h⟩, Subtype.ext (_root_.funext fun z => ?_)⟩
    have hne' : (⟨1, l, k, h⟩ : Root n 2) ≠ crossingRoot i := fun e => hkl (by
      obtain ⟨-, h1, h2⟩ := (Root.ext_iff).1 e
      exact Prod.ext h2 h1)
    simp [crossingRow_of_ne i hne', ha, unitRow]
  · refine Ideal.subset_span ⟨crossingRoot i, Subtype.ext (_root_.funext fun z => ?_)⟩
    simp [crossingRow_crossingRoot, hX, ha]

end OblomkovRozansky
