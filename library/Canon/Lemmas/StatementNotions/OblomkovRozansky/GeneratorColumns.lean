/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ExactColumns

/-!
# Second columns of the Koszul matrices of the unit and of the crossings

With `A = Y₁ - u Y₂ u⁻¹`, the potential is `tr (X̃ A)`.  Its part at the entries of `X̃` below the
diagonal gives their second column, the entries of `A`; the rest lies in the ideal of the
equations in `u`, and for a crossing its coefficient at the own equation can be taken to be
`u_ji y_ij` times the minor of `u⁻¹` of the two strands.  In two strands this is `u₂₁ y₁₂ / det u`.

## Main results

* `OblomkovRozansky.exists_unit_columns`, `OblomkovRozansky.exists_crossing_columns`.
* `OblomkovRozansky.exists_unit_koszulMatrix`, `OblomkovRozansky.exists_crossing_koszulMatrix`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

section Algebra

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The potential of two matrices that are triangular but for one neighbouring pair, as a multiple
of the equation of that pair. -/
theorem trace_eq_of_adjacent {X a a' Y : Matrix (Fin n) (Fin n) A} {lo hi : Fin n}
    (hc : lo ⋖ hi) (hX : ∀ k l, l < k → X k l = 0)
    (ha : ∀ k l, l < k → (k, l) ≠ (hi, lo) → a k l = 0) (hY : ∀ k l, l ≤ k → Y k l = 0)
    (haa : a' * a = 1) :
    (X * a * Y * a').trace =
      -(a hi lo * Y lo hi * (a' lo lo * a' hi hi - a' lo hi * a' hi lo) *
        (a lo lo * (X lo lo - X hi hi) + a hi lo * X lo hi)) := by
  classical
  let b : Fin n → Fin n := fun k => if k = hi then lo else k
  have hb : Monotone b := fun k l hkl => by
    simp only [b]
    split_ifs with h h' h'
    · exact le_rfl
    · exact hc.1.le.trans (h ▸ hkl)
    · subst h'
      rcases hkl.lt_or_eq with h1 | h1
      · exact not_lt.1 fun h2 => hc.2 h2 h1
      · exact absurd h1 h
    · exact hkl
  have hab : a.BlockTriangular b := fun k l h => by
    refine ha k l (not_le.1 fun h' => not_lt.2 (hb h') h) fun e => ?_
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    simp [b] at h
  have hXb : X.BlockTriangular b := fun k l h => hX k l (not_le.1 fun h' => not_lt.2 (hb h') h)
  have : Invertible a := invertibleOfLeftInverse a a' haa
  have ha'b : a'.BlockTriangular b := by
    have := blockTriangular_inv_of_blockTriangular hab
    rwa [Matrix.inv_eq_left_inv haa] at this
  have hlo : b lo = lo := if_neg hc.1.ne
  have hhi : b hi = lo := if_pos rfl
  have hout : ∀ q, q ≠ lo → q ≠ hi → q < lo ∨ hi < q := fun q h1 h2 =>
    (lt_or_gt_of_ne h1).imp id fun h => (lt_or_gt_of_ne h2).resolve_left (hc.2 h)
  have hsum : ∀ (M N : Matrix (Fin n) (Fin n) A) (p r : Fin n), M.BlockTriangular b →
      N.BlockTriangular b → b p = lo → b r = lo →
      (M * N) p r = M p lo * N lo r + M p hi * N hi r := fun M N p r hM hN hp hr => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_add_of_mem lo hi (Finset.mem_univ _) (Finset.mem_univ _) hc.1.ne
      fun q _ hq => ?_
    rcases hout q hq.1 hq.2 with h | h
    · have hbq : b q = q := if_neg fun e => absurd (hc.1.trans_le e.ge) (not_lt.2 h.le)
      rw [hM (show b q < b p by rwa [hbq, hp]), zero_mul]
    · have hbq : b q = q := if_neg h.ne'
      rw [hN (show b r < b q by rw [hbq, hr]; exact hc.1.trans h), mul_zero]
  have hM := (ha'b.mul hXb).mul hab
  have htr : (X * a * Y * a').trace = (a' * X * a) hi lo * Y lo hi := by
    rw [Matrix.trace_mul_comm, show a' * (X * a * Y) = (a' * X * a) * Y by
      simp only [Matrix.mul_assoc], Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply (M := a' * X * a)]
    rw [Finset.sum_eq_single hi, Finset.sum_eq_single lo]
    · intro l _ hl
      rcases le_or_gt hi l with h | h
      · rw [hY l hi h, mul_zero]
      · have h' : l < lo := (lt_or_gt_of_ne hl).resolve_right fun h' => hc.2 h' h
        rw [hM (show b l < b hi by rwa [hhi, show b l = l from if_neg h.ne]), zero_mul]
    · exact fun h => absurd (Finset.mem_univ lo) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases le_or_gt k l with h | h
      · rw [hY l k h, mul_zero]
      · rw [hM (show b l < b k from ?_), zero_mul]
        have hbk : b k = k := if_neg hk
        rw [hbk]
        simp only [b]
        split_ifs with hl
        · exact hc.1.trans (hl ▸ h)
        · exact h
    · exact fun h => absurd (Finset.mem_univ hi) h
  have hXa := hXb.mul hab
  rw [htr, Matrix.mul_assoc a', hsum _ _ _ _ ha'b hXa hhi hlo,
    hsum _ _ _ _ hXb hab hlo hlo, hsum _ _ _ _ hXb hab hhi hlo, hX hi lo hc.1]
  have e : ∀ p r, b p = lo → b r = lo → a' p lo * a lo r + a' p hi * a hi r =
      if p = r then 1 else 0 := fun p r hp hr => by
    rw [← hsum a' a p r ha'b hab hp hr, haa, Matrix.one_apply]
  have e1 := e hi lo hhi hlo
  have e2 := e lo lo hlo hlo
  rw [if_neg hc.1.ne'] at e1
  rw [if_pos rfl] at e2
  linear_combination
    Y lo hi * (X lo lo * a lo lo + X lo hi * a hi lo) * (a' lo lo * e1 - a' hi lo * e2) +
      Y lo hi * X hi hi * a hi lo * (a' lo hi * e1 - a' hi hi * e2)

/-- The same modulo an ideal. -/
theorem trace_add_crossing_mem {I : Ideal A} {X a a' Y : Matrix (Fin n) (Fin n) A}
    {lo hi : Fin n} (hc : lo ⋖ hi) (hX : ∀ k l, l < k → X k l = 0)
    (ha : ∀ k l, l < k → (k, l) ≠ (hi, lo) → a k l ∈ I) (hY : ∀ k l, l ≤ k → Y k l = 0)
    (haa : a' * a = 1) :
    (X * a * Y * a').trace + a hi lo * Y lo hi * (a' lo lo * a' hi hi - a' lo hi * a' hi lo) *
      (a lo lo * (X lo lo - X hi hi) + a hi lo * X lo hi) ∈ I := by
  let q := Ideal.Quotient.mk I
  have h := trace_eq_of_adjacent (X := X.map q) (a := a.map q) (a' := a'.map q) (Y := Y.map q) hc
    (fun k l h => by simp [hX k l h])
    (fun k l h h' => Ideal.Quotient.eq_zero_iff_mem.2 (ha k l h h'))
    (fun k l h => by simp [hY k l h])
    (by rw [← Matrix.map_mul, haa, Matrix.map_one _ (map_zero _) (map_one _)])
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul] at h
  refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
  rw [map_add, show Ideal.Quotient.mk I (X * a * Y * a').trace =
    ((X * a * Y * a').map q).trace from AddMonoidHom.map_trace q.toAddMonoidHom _, h]
  simp [q]

end Algebra

variable {n : ℕ}

/-- The matrix `u⁻¹ = g₂⁻¹ g₁`. -/
def inverseTransition (z : (configurationSpace n 2).Point) : Matrix (Fin n) (Fin n) ℂ :=
  ((z.g 1)⁻¹ * z.g 0).val

/-- The coefficient `(Y₁ - u Y₂ u⁻¹)_pq` of the entry `(q, p)` of `X̃` in the potential. -/
def framedColumn (p q : Fin n) (z : (configurationSpace n 2).Point) : ℂ :=
  (z.Y 0 - transition z * z.Y 1 * inverseTransition z) p q

/-- The coefficient of the own equation of a crossing: `u_ji y_ij` times the minor of `u⁻¹` of the
two strands. -/
def crossingColumn (i : Fin (n - 1)) (z : (configurationSpace n 2).Point) : ℂ :=
  let v := inverseTransition z
  transition z (rightStrand i) (leftStrand i) * z.Y 1 (leftStrand i) (rightStrand i) *
    (v (leftStrand i) (leftStrand i) * v (rightStrand i) (rightStrand i) -
      v (leftStrand i) (rightStrand i) * v (rightStrand i) (leftStrand i))

theorem inverseTransition_mul (z : (configurationSpace n 2).Point) :
    inverseTransition z * transition z = 1 := by
  rw [inverseTransition, transition, ← Units.val_mul,
    show (z.g 1)⁻¹ * z.g 0 * ((z.g 0)⁻¹ * z.g 1) = 1 by group, Units.val_one]

theorem inverseTransition_translate (g : GL (Fin n) ℂ) (z : (configurationSpace n 2).Point) :
    inverseTransition (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = inverseTransition z := by
  have hg : ∀ k, (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z).g k = g * z.g k :=
    fun k => (smul_g _ z k).trans (by simp)
  simp only [inverseTransition, hg, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem inverseTransition_mem (k l : Fin n) :
    (fun z => inverseTransition z k l) ∈ (configurationSpace n 2).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => by rw [inverseTransition_translate]⟩
  show (fun z : ConfigPoint n 2 => ((z.g 1)⁻¹ * z.g 0).val k l) ∈ configRing n 2
  simpa using matrixMul_mem (gInv_mem_configRing 1) (g_mem_configRing 0) k l

theorem inverseTransition_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) (k l : Fin n) :
    inverseTransition (strongIncl _ n 2 s • z) k l =
      ((s.2.1 1 k * (s.2.1 0 l)⁻¹ : ℂˣ) : ℂ) * inverseTransition z k l := by
  have hg : ∀ j, (strongIncl _ n 2 s • z).g j = s.1 * z.g j * (borelDiag (s.2.1 j) :
      GL (Fin n) ℂ)⁻¹ := smul_g _ z
  simp only [inverseTransition, hg, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc ((z.g 1)⁻¹), Units.val_mul, Units.val_mul]
  rw [← Matrix.mul_assoc]
  simp only [coe_borelDiag, coe_inv_borelDiag, mul_diagonal, diagonal_mul, Units.val_mul]
  ring

theorem Y_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) (c : Fin 2) (k l : Fin n) :
    (strongIncl _ n 2 s • z).Y c k l =
      ((s.2.2.1 ^ 2 * s.2.2.2 ^ 2 * (s.2.1 c k * (s.2.1 c l)⁻¹) : ℂˣ) : ℂ) * z.Y c k l := by
  refine (congrFun (congrFun (smul_Y (strongIncl _ n 2 s) z c) k) l).trans ?_
  simp only [strongIncl, MonoidHom.coe_mk, OneHom.coe_mk, coe_borelDiag, coe_inv_borelDiag,
    Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, Units.val_mul]
  ring

theorem framedColumn_mem (p q : Fin n) :
    framedColumn p q ∈ (configurationSpace n 2).leftInvariants :=
  sub_mem (Y_mem 0 p q)
    (matrixMul_mem (matrixMul_mem transition_mem (Y_mem 1)) inverseTransition_mem p q)

theorem hasWeight_framedColumn (a : Root n 2) (ha : a.copy = 0) :
    (configurationSpace n 2).HasWeight (muCharacter _ n 2 * unitRowCharacter a)
      (framedColumn a.row a.col) := by
  intro s z
  simp only [framedColumn, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul, mul_sub,
    Finset.mul_sum, Y_strongIncl, transition_strongIncl, inverseTransition_strongIncl]
  simp only [unitRowCharacter, if_pos ha, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.pow_apply, muCharacter_apply, scaleCharacter_apply, torusEntry_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    field_simp

theorem crossingColumn_mem (i : Fin (n - 1)) :
    crossingColumn i ∈ (configurationSpace n 2).leftInvariants :=
  mul_mem (mul_mem (transition_mem _ _) (Y_mem 1 _ _))
    (sub_mem (mul_mem (inverseTransition_mem _ _) (inverseTransition_mem _ _))
      (mul_mem (inverseTransition_mem _ _) (inverseTransition_mem _ _)))

theorem hasWeight_crossingColumn (i : Fin (n - 1)) :
    (configurationSpace n 2).HasWeight
      (muCharacter _ n 2 * crossingRowCharacter i (crossingRoot i)) (crossingColumn i) := by
  intro s z
  simp only [crossingColumn, transition_strongIncl, inverseTransition_strongIncl, Y_strongIncl]
  simp only [crossingRowCharacter, if_true, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.pow_apply, muCharacter_apply, scaleCharacter_apply, torusEntry_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  field_simp

variable (n) in
/-- The upper triangular part of `X̃` among the invariant functions. -/
def upperFramed : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => if k ≤ l then ⟨_, framedX_mem k l⟩ else 0

variable (n) in
/-- The matrix `u` among the invariant functions. -/
def transitionMatrix : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => ⟨_, transition_mem k l⟩

variable (n) in
/-- The matrix `u⁻¹` among the invariant functions. -/
def inverseMatrix : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => ⟨_, inverseTransition_mem k l⟩

variable (n) in
/-- The matrix `Y₂` among the invariant functions. -/
def secondY : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => ⟨_, Y_mem 1 k l⟩

theorem inverseMatrix_mul : inverseMatrix n * transitionMatrix n = 1 := by
  refine Matrix.ext fun k l => Subtype.ext (funext fun z => ?_)
  have e := congrFun (congrFun (inverseTransition_mul z) k) l
  simp only [Matrix.mul_apply, Matrix.one_apply] at e ⊢
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · split_ifs <;> rfl

variable (n) in
/-- The part of the potential without the entries of `X̃` below the diagonal. -/
def upperPart : (configurationSpace n 2).leftInvariants :=
  -(upperFramed n * transitionMatrix n * secondY n * inverseMatrix n).trace

theorem upperPart_apply (z : (configurationSpace n 2).Point) :
    (upperPart n).1 z = -∑ p, ∑ q, (if q ≤ p then framedX z q p else 0) *
      (transition z * z.Y 1 * inverseTransition z) p q := by
  let ev : (configurationSpace n 2).leftInvariants →+* ℂ :=
    (Pi.evalRingHom (fun _ => ℂ) z).comp (configurationSpace n 2).leftInvariants.val.toRingHom
  show ev (upperPart n) = _
  rw [upperPart, map_neg, show ev (upperFramed n * transitionMatrix n * secondY n *
    inverseMatrix n).trace = ((upperFramed n * transitionMatrix n * secondY n *
      inverseMatrix n).map ev).trace from AddMonoidHom.map_trace ev.toAddMonoidHom _]
  simp only [Matrix.map_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ ev) (Matrix.map _ ev)
    (Matrix.map _ ev), Matrix.trace]
  congr 1
  simp only [Matrix.diag_apply, Matrix.mul_apply (M := (upperFramed n).map ev)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  simp only [upperFramed, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [ev]

/-- The potential is the pairing of the entries of `X̃` below the diagonal with their column, and
the upper part. -/
theorem potential_eq (z : (configurationSpace n 2).Point) :
    potential n z = (∑ p, ∑ q, if p < q then framedX z q p * framedColumn p q z else 0) +
      (upperPart n).1 z := by
  have h0 : potential n z =
      ((z.Y 0 - transition z * z.Y 1 * inverseTransition z) * framedX z).trace := by
    rw [Matrix.trace_mul_comm, potential, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub]
    simp only [framedX, transition, inverseTransition, Units.val_mul, Matrix.mul_assoc,
      Units.mul_inv_cancel_left]
    congr 1
    · rw [Matrix.trace_mul_comm ((z.g 0)⁻¹).val]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.trace_mul_comm ((z.g 0)⁻¹).val]
      simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [h0, upperPart_apply, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases lt_or_ge p q with h | h
  · rw [if_pos h, if_neg (not_le.2 h), zero_mul, sub_zero, mul_comm, framedColumn]
  · rw [if_neg (not_lt.2 h), if_pos h, Matrix.sub_apply, z.Y_strict 0 p q h]
    ring

theorem hasWeight_upperPart :
    (configurationSpace n 2).HasWeight (muCharacter _ n 2 ^ 2) (upperPart n).1 := by
  intro s z
  simp only [upperPart_apply, mul_neg, Finset.mul_sum, neg_inj, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl
    fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · simp only [framedX_strongIncl, transition_strongIncl, inverseTransition_strongIncl,
      Y_strongIncl, MonoidHom.pow_apply, muCharacter_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  · simp

/-- A sum over the roots of two copies, the first spelt out by rows and columns. -/
theorem sum_root_two {M : Type*} [AddCommMonoid M] (f : Root n 2 → M) :
    ∑ a, f a = (∑ p, ∑ q, if h : p < q then f ⟨0, p, q, h⟩ else 0) +
      ∑ a ∈ Finset.univ.filter (fun a : Root n 2 => a.copy = 1), f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Root n 2 => a.copy = 0)]
  congr 1
  · rw [← Finset.sum_product']
    refine (Finset.sum_bij_ne_zero (fun a _ _ => (a.row, a.col)) (fun _ _ _ => by simp)
      (fun a ha _ b hb _ e => ?_) (fun pq _ h => ?_) fun a ha _ => ?_)
    · simp only [Finset.mem_filter] at ha hb
      simp only [Prod.mk.injEq] at e
      exact Root.ext (ha.2.trans hb.2.symm) e.1 e.2
    · split_ifs at h with hlt
      · exact ⟨⟨0, pq.1, pq.2, hlt⟩, by simp, h, rfl⟩
      · exact absurd rfl h
    · simp only [Finset.mem_filter] at ha
      rw [dif_pos a.row_lt_col]
      exact congrArg f (Root.ext ha.2 rfl rfl)
  · refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
    rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with h | h <;> simp [h]

/-- A semi-invariant element of the ideal of semi-invariant functions is a combination of them
with semi-invariant coefficients. -/
theorem exists_hasWeight_coefficients {ι : Type} (t : Finset ι)
    {row : ι → (configurationSpace n 2).Point → ℂ}
    {w : ι → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hrow : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants)
    (hw : ∀ a, (configurationSpace n 2).HasWeight (w a) (row a))
    {θ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} {θ' : ι → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hθ : ∀ g, θ (g, 1, 1) = 1) (hθ' : ∀ a g, θ' a (g, 1, 1) = 1) (hww : ∀ a, w a * θ' a = θ)
    {G : (configurationSpace n 2).leftInvariants} (hG : (configurationSpace n 2).HasWeight θ G.1)
    (hmem : G ∈ Ideal.span ((fun a =>
      (⟨row a, hrow a⟩ : (configurationSpace n 2).leftInvariants)) '' ↑t)) :
    ∃ c : ι → (configurationSpace n 2).Point → ℂ,
      (∀ a, c a ∈ (configurationSpace n 2).leftInvariants) ∧
      (∀ a, (configurationSpace n 2).HasWeight (θ' a) (c a)) ∧
      ∀ z, ∑ a ∈ t, row a z * c a z = G.1 z := by
  classical
  obtain ⟨C, hC⟩ := (Submodule.mem_span_image_finset_iff_exists_fun _).1 hmem
  let S := configurationSpace n 2
  let hU := BorelSpace.iSup_weightVectors_invariantTranslate (S := S)
  let P := fun χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ =>
    weightProjection hU (toCharacter (BorelSpace.translateCharacter χ))
  let C' : ι → Subalgebra.toSubmodule S.leftInvariants := fun a =>
    P (θ' a) (if h : a ∈ t then ⟨(C ⟨a, h⟩).1, (C ⟨a, h⟩).2⟩ else 0)
  refine ⟨fun a => (C' a).1, fun a => (C' a).2, fun a =>
    (BorelSpace.hasWeight_iff (hθ' a) _).2 (weightProjection_mem _ _ _), fun z => ?_⟩
  let G' : Subalgebra.toSubmodule S.leftInvariants := ⟨G.1, G.2⟩
  have hfix : P θ G' = G' :=
    weightProjection_of_mem hU ((BorelSpace.hasWeight_iff hθ G').1 hG)
  have hsplit : G' = ∑ a ∈ t, BorelSpace.invariantMulLeft ⟨row a, hrow a⟩
      (if h : a ∈ t then ⟨(C ⟨a, h⟩).1, (C ⟨a, h⟩).2⟩ else 0) := by
    refine Subtype.ext ?_
    show G.1 = _
    rw [← hC, Submodule.coe_sum, ← Finset.sum_coe_sort t]
    simp only [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [BorelSpace.invariantMulLeft, a.2, mul_comm]
  have hterm : ∀ a v, P θ (BorelSpace.invariantMulLeft ⟨row a, hrow a⟩ v) =
      BorelSpace.invariantMulLeft ⟨row a, hrow a⟩ (P (θ' a) v) := fun a v => by
    have h := (BorelSpace.intertwinesUpTo_invariantMulLeft ⟨row a, hrow a⟩
      (hw a)).map_weightProjection hU hU (toCharacter (BorelSpace.translateCharacter (θ' a))) v
    rw [← toCharacter_mul] at h
    have hχ : BorelSpace.translateCharacter (w a) * BorelSpace.translateCharacter (θ' a) =
        BorelSpace.translateCharacter θ := by
      rw [← hww a]
      refine MonoidHom.ext fun s => ?_
      simp [BorelSpace.translateCharacter, mul_comm]
    rw [hχ] at h
    exact h.symm
  have h := congrFun (congrArg Subtype.val hfix) z
  conv_lhs at h => rw [hsplit, map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
  rw [hterm a]
  rfl

/-- Semi-invariant second columns of the unit: at the entries of `X̃` those of `Y₁ - u Y₂ u⁻¹`. -/
theorem exists_unit_columns (n : ℕ) :
    ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
      (∀ a, col a ∈ (configurationSpace n 2).leftInvariants) ∧
      (∀ a, (configurationSpace n 2).HasWeight (muCharacter _ n 2 * unitRowCharacter a) (col a)) ∧
      (∀ z, ∑ a, unitRow a z * col a z = potential n z) ∧
      ∀ a : Root n 2, a.copy = 0 → col a = framedColumn a.row a.col := by
  classical
  have hne : ∀ k l : Fin n, l < k → (upperFramed n) k l = 0 := fun k l h => if_neg (not_le.2 h)
  obtain ⟨c, hc, hcw, hsum⟩ := exists_hasWeight_coefficients (n := n)
    (Finset.univ.filter fun a : Root n 2 => a.copy = 1) (fun a => unitRow_mem a)
    hasWeight_unitRow (θ := muCharacter _ n 2 ^ 2)
    (θ' := fun a => muCharacter _ n 2 * unitRowCharacter a) (by simp)
    (fun a g => by simp [(unitRowCharacter_mem a).1 g])
    (fun a => MonoidHom.ext fun s => by simp [pow_two, mul_comm, mul_left_comm])
    hasWeight_upperPart (by
      refine neg_mem (trace_mem_of_upper (fun k l h => by rw [hne k l h]; exact zero_mem _)
        (fun k l h => ?_) (fun k l h => Subtype.ext (funext fun z => z.Y_strict 1 k l h)) ?_)
      · refine Ideal.subset_span ⟨⟨1, l, k, h⟩, by simp, Subtype.ext (funext fun z => ?_)⟩
        simp [unitRow, transitionMatrix]
      · exact inverseMatrix_mul)
  refine ⟨fun a => if a.copy = 0 then framedColumn a.row a.col else c a, fun a => ?_, fun a => ?_,
    fun z => ?_, fun a ha => if_pos ha⟩
  · dsimp only
    split_ifs
    exacts [framedColumn_mem _ _, hc a]
  · dsimp only
    split_ifs with h
    exacts [hasWeight_framedColumn a h, hcw a]
  rw [sum_root_two, potential_eq, ← hsum z]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [unitRow]
  · refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter] at ha
    dsimp only
    rw [if_neg (by simp [ha.2])]

/-- Semi-invariant second columns of a crossing: at the entries of `X̃` those of `Y₁ - u Y₂ u⁻¹`,
at the own equation `OblomkovRozansky.crossingColumn`. -/
theorem exists_crossing_columns (i : Fin (n - 1)) :
    ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
      (∀ a, col a ∈ (configurationSpace n 2).leftInvariants) ∧
      (∀ a, (configurationSpace n 2).HasWeight
        (muCharacter _ n 2 * crossingRowCharacter i a) (col a)) ∧
      (∀ z, ∑ a, crossingRow i a z * col a z = potential n z) ∧
      (∀ a : Root n 2, a.copy = 0 → col a = framedColumn a.row a.col) ∧
      col (crossingRoot i) = crossingColumn i := by
  classical
  set lo := leftStrand i
  set hi := rightStrand i
  have hcopy : (crossingRoot i).copy = 1 := rfl
  set t := (Finset.univ.filter fun a : Root n 2 => a.copy = 1).erase (crossingRoot i)
  have hne : ∀ k l : Fin n, l < k → (upperFramed n) k l = 0 := fun k l h => if_neg (not_le.2 h)
  have hcw' : (configurationSpace n 2).HasWeight (muCharacter _ n 2 ^ 2)
      ((upperPart n).1 - crossingRow i (crossingRoot i) * crossingColumn i) := fun s z => by
    simp only [Pi.sub_apply, Pi.mul_apply, hasWeight_upperPart s z,
      hasWeight_crossingRow i (crossingRoot i) s z, hasWeight_crossingColumn i s z]
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  obtain ⟨c, hc, hcw, hsum⟩ := exists_hasWeight_coefficients (n := n) t
    (fun a => unitRow_mem a) hasWeight_unitRow (θ := muCharacter _ n 2 ^ 2)
    (θ' := fun a => muCharacter _ n 2 * unitRowCharacter a) (by simp)
    (fun a g => by simp [(unitRowCharacter_mem a).1 g])
    (fun a => MonoidHom.ext fun s => by simp [pow_two, mul_comm, mul_left_comm])
    (G := ⟨_, sub_mem (upperPart n).2
      (mul_mem (crossingRow_mem i (crossingRoot i)) (crossingColumn_mem i))⟩) hcw' (by
      have h := trace_add_crossing_mem
        (I := Ideal.span ((fun a => (⟨unitRow a, unitRow_mem a⟩ :
          (configurationSpace n 2).leftInvariants)) '' ↑t))
        (X := upperFramed n) (a := transitionMatrix n) (a' := inverseMatrix n)
        (Y := secondY n) (leftStrand_covBy_rightStrand i) hne
        (fun k l h hkl => by
          refine Ideal.subset_span ⟨⟨1, l, k, h⟩, ?_, Subtype.ext (funext fun z => ?_)⟩
          · simp only [t, Finset.coe_erase, Set.mem_sdiff, Finset.coe_filter, Set.mem_ofPred_eq,
              Finset.mem_univ, true_and, Set.mem_singleton_iff]
            intro e
            obtain ⟨-, h1, h2⟩ := (Root.ext_iff).1 e
            exact hkl (Prod.ext h2 h1)
          · simp [unitRow, transitionMatrix])
        (fun k l h => Subtype.ext (funext fun z => z.Y_strict 1 k l h)) inverseMatrix_mul
      convert neg_mem h using 1
      refine Subtype.ext (funext fun z => ?_)
      have hm : upperPart n = -(upperFramed n * transitionMatrix n * secondY n *
        inverseMatrix n).trace := rfl
      simp only [hm, crossingRow_crossingRoot, crossingColumn, AddSubgroupClass.coe_sub,
        NegMemClass.coe_neg, Subalgebra.coe_add, Subalgebra.coe_mul, Pi.neg_apply, Pi.add_apply,
        Pi.sub_apply, Pi.mul_apply]
      simp only [upperFramed, transitionMatrix, inverseMatrix, secondY, Matrix.of_apply,
        if_pos le_rfl, if_pos (leftStrand_lt_rightStrand i).le]
      ring)
  refine ⟨fun a => if a.copy = 0 then framedColumn a.row a.col
      else if a = crossingRoot i then crossingColumn i else c a,
    fun a => ?_, fun a => ?_, fun z => ?_, fun a ha => if_pos ha, by simp [hcopy]⟩
  · dsimp only
    split_ifs
    exacts [framedColumn_mem _ _, crossingColumn_mem i, hc a]
  · dsimp only
    split_ifs with h h'
    · rw [show crossingRowCharacter i a = unitRowCharacter a from
        if_neg fun e => by simp [e, hcopy] at h]
      exact hasWeight_framedColumn a h
    · subst h'
      exact hasWeight_crossingColumn i
    · rw [show crossingRowCharacter i a = unitRowCharacter a from if_neg h']
      exact hcw a
  rw [sum_root_two, potential_eq]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [crossingRow_of_ne i (fun e => by simpa [hcopy] using congrArg Root.copy e)]
      simp [unitRow]
    · rfl
  · rw [← Finset.add_sum_erase _ _ (show crossingRoot i ∈ _ by simp [hcopy])]
    have h := hsum z
    simp only [Pi.sub_apply, Pi.mul_apply] at h
    dsimp only
    rw [if_neg (by simp [hcopy]), if_pos rfl, show (upperPart n).1 z =
      crossingRow i (crossingRoot i) z * crossingColumn i z + ∑ a ∈ t, unitRow a z * c a z by
        rw [h]; ring]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [t, Finset.mem_erase, Finset.mem_filter] at ha
    rw [crossingRow_of_ne i ha.1, if_neg (by simp [ha.2.2]), if_neg ha.1]

/-- The Koszul matrix of the unit, completed by corrections with forms. -/
theorem exists_unit_koszulMatrix (n : ℕ) :
    ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
      (∀ z, ∑ a, unitRow a z * col a z = potential n z) ∧
      (∀ a : Root n 2, a.copy = 0 → col a = framedColumn a.row a.col) ∧
      ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      ∃ e : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
        (∀ h A, X.rep h (e A) = ((unitBottom (strongProj _ n 2 h) *
          ∏ a ∈ A, unitRowWeight a (strongProj _ n 2 h) : ℂˣ) : ℂ) • e A) ∧
        (∀ A, X.sign (e A) = (-1 : ℂ) ^ (lowerCount n + A.card) • e A) ∧
        (∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
          koszulCoeff unitRow z A A' + koszulCoeff col z A' A) ∧
        ∃ c : Root n 2 → Root n 2 → Root n 2 → (configurationSpace n 2).Point → ℂ,
          (∀ r z A A', A'.card ≤ A.card → e.repr (X.diff {r} z (e A)) A' =
            Forms.extInt (c r) (fun C _ => (Pi.single A 1 : Finset (Root n 2) → ℂ) C) A' z) ∧
          ∀ T, 1 < T.card → ∀ z A A', A'.card ≤ A.card → e.repr (X.diff T z (e A)) A' = 0 := by
  obtain ⟨col, hcol, hcolw, hsum, hx⟩ := exists_unit_columns n
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := unitRow
      char := unitRowCharacter
      bottom := unitBottomCharacter n
      p₀ := lowerCount n
      row_mem := unitRow_mem
      row_weight := hasWeight_unitRow
      char_left := fun a => (unitRowCharacter_mem a).1
      bottom_left := unitBottomCharacter_mem.1
      char_regular := fun a => (unitRowCharacter_mem a).2.1
      bottom_regular := unitBottomCharacter_mem.2.1
      order := (Finset.univ : Finset (Root n 2)).toList
      order_nodup := Finset.nodup_toList _
      mem_order := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
      regular := isWeaklyRegular_unitRow n
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := potential_mem_span_unitRow n
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := rootLevel
      lie_row := exists_lie_unitRow }
  obtain ⟨X, e, he, hs, hd, hT⟩ := K.exists_isKoszulStabilisation_wedge col hcol hcolw hsum
  refine ⟨col, hsum, hx, X, e, fun h A => ?_, hs, hd, hT⟩
  simp only [← coe_unitBottomCharacter,
    ← fun a => congrFun (coe_unitRowCharacter a) (strongProj _ n 2 h)]
  exact he h A

/-- The Koszul matrix of a crossing, completed by corrections with forms, with a character
`χ₀` of the bottom generator among those of the two crossings. -/
theorem exists_crossing_koszulMatrix (i : Fin (n - 1))
    (χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ)
    (hχ₀ : χ₀ ∈ regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2) :
    ∃ col : Root n 2 → (configurationSpace n 2).Point → ℂ,
      (∀ z, ∑ a, crossingRow i a z * col a z = potential n z) ∧
      (∀ a : Root n 2, a.copy = 0 → col a = framedColumn a.row a.col) ∧
      col (crossingRoot i) = crossingColumn i ∧
      ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      ∃ e : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
        (∀ h A, X.rep h (e A) = ((χ₀ (strongProj _ n 2 h) *
          ∏ a ∈ A, crossingRowWeight i a (strongProj _ n 2 h) : ℂˣ) : ℂ) • e A) ∧
        (∀ A, X.sign (e A) = (-1 : ℂ) ^ (lowerCount n + 1 + A.card) • e A) ∧
        (∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
          koszulCoeff (crossingRow i) z A A' + koszulCoeff col z A' A) ∧
        ∃ c : Root n 2 → Root n 2 → Root n 2 → (configurationSpace n 2).Point → ℂ,
          (∀ r z A A', A'.card ≤ A.card → e.repr (X.diff {r} z (e A)) A' =
            Forms.extInt (c r) (fun C _ => (Pi.single A 1 : Finset (Root n 2) → ℂ) C) A' z) ∧
          ∀ T, 1 < T.card → ∀ z A A', A'.card ≤ A.card → e.repr (X.diff T z (e A)) A' = 0 := by
  obtain ⟨order, hnd, hmem, hreg⟩ := exists_isWeaklyRegular_crossingRow i
  obtain ⟨col, hcol, hcolw, hsum, hx, hown⟩ := exists_crossing_columns i
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := crossingRow i
      char := crossingRowCharacter i
      bottom := χ₀
      p₀ := lowerCount n + 1
      row_mem := crossingRow_mem i
      row_weight := hasWeight_crossingRow i
      char_left := fun a => (crossingRowCharacter_mem i a).1
      bottom_left := hχ₀.1
      char_regular := fun a => (crossingRowCharacter_mem i a).2.1
      bottom_regular := hχ₀.2.1
      order := order
      order_nodup := hnd
      mem_order := hmem
      regular := hreg
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := potential_mem_span_crossingRow i
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := crossingLevel i
      lie_row := exists_lie_crossingRow i }
  obtain ⟨X, e, he, hs, hd, hT⟩ := K.exists_isKoszulStabilisation_wedge col hcol hcolw hsum
  refine ⟨col, hsum, hx, hown, X, e, fun h A => ?_, hs, hd, hT⟩
  simp only [← fun a => congrFun (coe_crossingRowCharacter i a) (strongProj _ n 2 h)]
  exact he h A

end OblomkovRozansky
