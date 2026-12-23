/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ComplexConnection.SparseRow
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.ComplexScaled

/-!
# Flat fields from sparse rows

A scaled connection is presented by the rows of its transfer matrix `S D`, with the edges named by
natural numbers. The presentation of a product is computed from those of the factors, so nothing
has to be tabulated for products; the intertwining equations of a field given by rows are a
finite test, one combined row for each edge of the target.

## Main definitions

* `SmallIndexSubfactors.SparseRow.Presents`: rows for `S D` of a scaled connection.
* `SmallIndexSubfactors.SparseRow.compRow`: the rows of a product.
* `SmallIndexSubfactors.SparseRow.fieldRow`, `supportCheck`: the intertwining equations and the
  support of a field.
* `SmallIndexSubfactors.SparseRow.rowField`: the field of rows.

## Main results

* `SmallIndexSubfactors.SparseRow.Presents.comp`
* `SmallIndexSubfactors.SparseRow.rowField_mem_flat`
-/

open Subfactor
open scoped ComplexOrder

namespace SmallIndexSubfactors

namespace SparseRow

variable {C : Type} {val : C → ℂ} {K L M : StringGraph} {νK : K.V → ℝ} {νL : L.V → ℝ}
  {νM : M.V → ℝ}

/-- Rows for the matrix `S D` of a scaled connection: edge `e` has the number `key e`, its ends
are the numbers `ends (key e)`, and its row is `T (key e)`. -/
structure Presents (val : C → ℂ) {γ : Connection K L}
    (σ : ComplexScaling (RingHom.id ℂ) νK νL γ) (iK : K.V → ℕ) (iL : L.V → ℕ) (key : γ.E → ℕ)
    (ends : ℕ → ℕ × ℕ) (T : ℕ → List (ℕ × C)) (κ : C) : Prop where
  /-- The numbers tell the edges apart. -/
  key_inj : Function.Injective key
  /-- The numbers of the ends. -/
  ends_eq : ∀ e, ends (key e) = (iK (γ.s e), iL (γ.t e))
  /-- The columns are edges. -/
  mem_key : ∀ e, ∀ p ∈ T (key e), ∃ e', key e' = p.1
  /-- The values. -/
  entry_eq : ∀ e e', entry val (T (key e)) (key e') = σ.S e e' * σ.D e'
  /-- The constant. -/
  κ_eq : val κ = σ.κ

/-- The edges `i`, `g` of two factors form the edge `i * m + g` of the product. -/
def pairKey (m i g : ℕ) : ℕ :=
  i * m + g

/-- The ends of a pair. -/
def compEnds (m : ℕ) (ends ends' : ℕ → ℕ × ℕ) (q : ℕ) : ℕ × ℕ :=
  ((ends (q / m)).1, (ends' (q % m)).2)

/-- The row of a pair: the composable pairs of entries of the rows of the factors. -/
noncomputable def compRow [Mul C] (m : ℕ) (ends ends' : ℕ → ℕ × ℕ) (T T' : ℕ → List (ℕ × C))
    (q : ℕ) : List (ℕ × C) :=
  bindEval (fun a => mapEval (fun b => (pairKey m a.1 b.1, a.2 * b.2))
    (filterEval (fun b => Nat.beq (ends a.1).2 (ends' b.1).1) (T' (q % m)))) (T (q / m))

section Comp

variable [Zero C] [Add C] [Mul C] {γ : Connection K L} {δ : Connection L M}
  {σ : ComplexScaling (RingHom.id ℂ) νK νL γ} {τ : ComplexScaling (RingHom.id ℂ) νL νM δ}
  {iK : K.V → ℕ} {iL : L.V → ℕ} {iM : M.V → ℕ} {key : γ.E → ℕ} {key' : δ.E → ℕ}
  {ends ends' : ℕ → ℕ × ℕ} {T T' : ℕ → List (ℕ × C)} {κ κ' : C}

/-- **The presentation of a product.** -/
theorem Presents.comp (hval : IsValuation val) (P : Presents val σ iK iL key ends T κ)
    (P' : Presents val τ iL iM key' ends' T' κ') (hiL : Function.Injective iL)
    (hνK : ∀ a, 0 < νK a) (hνL : ∀ b, 0 < νL b) {m : ℕ} (hm : ∀ f, key' f < m) :
    Presents val (σ.comp hνK hνL τ) iK iM (fun p => pairKey m (key p.1.1) (key' p.1.2))
      (compEnds m ends ends') (compRow m ends ends' T T') (κ * κ') := by
  have hdec : ∀ (e : γ.E) (f : δ.E),
      pairKey m (key e) (key' f) / m = key e ∧ pairKey m (key e) (key' f) % m = key' f := by
    intro e f
    have hm' := hm f
    rw [pairKey, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hm',
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm']
    exact ⟨rfl, rfl⟩
  have hinj : ∀ e f e' f', pairKey m (key e) (key' f) = pairKey m (key e') (key' f') →
      e = e' ∧ f = f' := by
    intro e f e' f' h
    refine ⟨P.key_inj ?_, P'.key_inj ?_⟩
    · rw [← (hdec e f).1, h, (hdec e' f').1]
    · rw [← (hdec e f).2, h, (hdec e' f').2]
  refine ⟨fun p q h => Subtype.ext (Prod.ext (hinj _ _ _ _ h).1 (hinj _ _ _ _ h).2), fun p => ?_,
    fun p q hq => ?_, fun p q => ?_, by rw [hval.map_mul, P.κ_eq, P'.κ_eq]; rfl⟩
  · rw [compEnds, (hdec _ _).1, (hdec _ _).2, P.ends_eq, P'.ends_eq]
  · simp only [compRow, bindEval_eq, mapEval_eq, filterEval_eq, (hdec _ _).1, (hdec _ _).2,
      List.mem_flatMap, List.mem_map, List.mem_filter, Nat.beq_eq] at hq
    obtain ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩ := hq
    obtain ⟨e, he⟩ := P.mem_key _ a ha
    obtain ⟨f, hf⟩ := P'.mem_key _ b hb
    rw [← he, ← hf, P.ends_eq, P'.ends_eq] at hab
    exact ⟨⟨(e, f), hiL hab⟩, by rw [← he, ← hf]⟩
  · simp only [compRow, bindEval_eq, mapEval_eq, filterEval_eq, (hdec _ _).1, (hdec _ _).2,
      entry_flatMap]
    have hinner : ∀ a ∈ T (key p.1.1),
        entry val (((T' (key' p.1.2)).filter fun b =>
          Nat.beq (ends a.1).2 (ends' b.1).1).map fun b => (pairKey m a.1 b.1, a.2 * b.2))
          (pairKey m (key q.1.1) (key' q.1.2)) =
          val a.2 * (if a.1 = key q.1.1 then entry val (T' (key' p.1.2)) (key' q.1.2) else 0) := by
      intro a ha
      obtain ⟨e, he⟩ := P.mem_key _ a ha
      have hrow : ∀ l : List (ℕ × C), (∀ b ∈ l, ∃ f, key' f = b.1) →
          entry val ((l.filter fun b => Nat.beq (ends a.1).2 (ends' b.1).1).map fun b =>
            (pairKey m a.1 b.1, a.2 * b.2)) (pairKey m (key q.1.1) (key' q.1.2)) =
          val a.2 * (if a.1 = key q.1.1 then entry val l (key' q.1.2) else 0) := by
        intro l hl
        induction l with
        | nil => simp [entry]
        | cons b l ih =>
          rw [List.forall_mem_cons] at hl
          obtain ⟨f, hf⟩ := hl.1
          rw [List.filter_cons]
          split_ifs with hc hq hq
          · rw [List.map_cons, entry_cons, ih hl.2, if_pos hq, entry_cons, hval.map_mul]
            by_cases hb : b.1 = key' q.1.2
            · rw [if_pos (by rw [hq, hb]), if_pos hb]; ring
            · rw [if_neg fun h => hb ?_, if_neg hb]; ring
              rw [← he, ← hf] at h
              rw [← hf, (hinj _ _ _ _ h).2]
          · rw [List.map_cons, entry_cons, ih hl.2, if_neg hq, if_neg fun h => hq ?_, zero_add]
            rw [← he, ← hf] at h
            rw [← he, (hinj _ _ _ _ h).1]
          · rw [ih hl.2, if_pos hq, entry_cons, if_neg fun hb => hc ?_, zero_add]
            rw [Nat.beq_eq, hq, hb, P.ends_eq, P'.ends_eq]
            exact congrArg iL q.2
          · rw [ih hl.2, if_neg hq]
      exact hrow _ (P'.mem_key p.1.2)
    rw [List.map_congr_left hinner]
    rw [show (fun a : ℕ × C => val a.2 * (if a.1 = key q.1.1 then
        entry val (T' (key' p.1.2)) (key' q.1.2) else 0)) = fun a => val a.2 *
        (fun i => if i = key q.1.1 then entry val (T' (key' p.1.2)) (key' q.1.2) else 0) a.1
      from rfl, sum_entry_mul (val := val) P.key_inj (P.mem_key p.1.1)
        (fun i => if i = key q.1.1 then entry val (T' (key' p.1.2)) (key' q.1.2) else 0)]
    rw [Finset.sum_eq_single q.1.1 (fun e _ he => by
        rw [if_neg fun h => he (P.key_inj h), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, P.entry_eq, P'.entry_eq]
    change σ.S p.1.1 q.1.1 * σ.D q.1.1 * (τ.S p.1.2 q.1.2 * τ.D q.1.2) =
      σ.S p.1.1 q.1.1 * τ.S p.1.2 q.1.2 * (σ.D q.1.1 * τ.D q.1.2)
    ring

end Comp

variable [Zero C] [Add C] [Mul C]

/-- The two sides of the intertwining equations in the row of one target edge, the second with
the negative constant. -/
noncomputable def fieldRow (T T' c : ℕ → List (ℕ × C)) (κ' negκ : C) (f : ℕ) : List (ℕ × C) :=
  appendEval
    (bindEval (fun a =>
      let u := κ' * a.2
      mapEval (fun b => (b.1, u * b.2)) (T a.1)) (c f))
    (bindEval (fun a =>
      let u := negκ * a.2
      mapEval (fun b => (b.1, u * b.2)) (c a.1)) (T' f))

/-- On each target edge in `edges` the field is supported on parallel edges among those of
`isEdge`. -/
noncomputable def supportCheck (ends ends' : ℕ → ℕ × ℕ) (c : ℕ → List (ℕ × C)) (isEdge : ℕ → Bool)
    (edges : List ℕ) : Bool :=
  allEval (fun f => allEval (fun a => isEdge a.1 && (Nat.beq (ends a.1).1 (ends' f).1 &&
    Nat.beq (ends a.1).2 (ends' f).2)) (c f)) edges

/-- The field with the given rows, in the unscaled gauge. -/
noncomputable def rowField (val : C → ℂ) {γ γ' : Connection K L}
    (σ : ComplexScaling (RingHom.id ℂ) νK νL γ) (σ' : ComplexScaling (RingHom.id ℂ) νK νL γ')
    (key : γ.E → ℕ) (key' : γ'.E → ℕ) (c : ℕ → List (ℕ × C)) : Matrix γ'.E γ.E ℂ :=
  Matrix.of fun f e => entry val (c (key' f)) (key e) *
    ((Real.sqrt (σ'.D f).re / Real.sqrt (σ.D e).re : ℝ) : ℂ)

omit [Zero C] [Add C] [Mul C] in
/-- An entry of the field vanishes exactly when the entry of its row does. -/
theorem rowField_eq_zero_iff {γ γ' : Connection K L}
    {σ : ComplexScaling (RingHom.id ℂ) νK νL γ} {σ' : ComplexScaling (RingHom.id ℂ) νK νL γ'}
    {key : γ.E → ℕ} {key' : γ'.E → ℕ} {c : ℕ → List (ℕ × C)} (f : γ'.E) (e : γ.E) :
    rowField val σ σ' key key' c f e = 0 ↔ entry val (c (key' f)) (key e) = 0 := by
  have h := (div_pos (Real.sqrt_pos.2 (re_pos_of_pos _ (σ'.D_pos f)))
    (Real.sqrt_pos.2 (re_pos_of_pos _ (σ.D_pos e)))).ne'
  simp only [RingHom.id_apply] at h
  rw [rowField, Matrix.of_apply, mul_eq_zero, or_iff_left]
  exact Complex.ofReal_ne_zero.2 h

/-- **Parallel rows that satisfy the equations give a flat field.** -/
theorem rowField_mem_flat (hval : IsValuation val) {γ γ' : Connection K L}
    {σ : ComplexScaling (RingHom.id ℂ) νK νL γ} {σ' : ComplexScaling (RingHom.id ℂ) νK νL γ'}
    {iK : K.V → ℕ} {iL : L.V → ℕ} {key : γ.E → ℕ} {key' : γ'.E → ℕ} {ends ends' : ℕ → ℕ × ℕ}
    {T T' : ℕ → List (ℕ × C)} {κ κ' : C} (P : Presents val σ iK iL key ends T κ)
    (P' : Presents val σ' iK iL key' ends' T' κ') (hiK : Function.Injective iK)
    (hiL : Function.Injective iL) {c : ℕ → List (ℕ × C)} {negκ : C} (hneg : κ + negκ = 0)
    {isEdge : ℕ → Bool} (hedge : ∀ q, isEdge q = true → ∃ e, key e = q) {edges : List ℕ}
    (hedges : ∀ f, key' f ∈ edges)
    (hsupp : supportCheck ends ends' c isEdge edges = true)
    (hzero : ∀ f ∈ edges, ∀ q, entry val (fieldRow T T' c κ' negκ f) q = 0) :
    rowField val σ σ' key key' c ∈ Connection.Flat γ γ' := by
  have hrow : ∀ f, ∀ a ∈ c (key' f), ∃ e, key e = a.1 ∧
      (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) := by
    intro f a ha
    simp only [supportCheck, allEval_eq, List.all_eq_true, Bool.and_eq_true, Nat.beq_eq] at hsupp
    have hf := hsupp _ (hedges f) a ha
    obtain ⟨he, h₁, h₂⟩ := hf
    have hends : ends a.1 = ends' (key' f) := Prod.ext h₁ h₂
    obtain ⟨e, he⟩ := hedge _ he
    rw [← he, P.ends_eq, P'.ends_eq, Prod.ext_iff] at hends
    exact ⟨e, he, (hiK hends.1).symm, (hiL hends.2).symm⟩
  have hκ : val negκ = -σ.κ := by
    rw [← P.κ_eq, eq_neg_iff_add_eq_zero, add_comm, ← hval.map_add, hneg, hval.map_zero]
  refine flat_of_complexScaling (RingHom.id ℂ) σ σ' (fun f e => entry val (c (key' f)) (key e))
    (fun f e hfe => entry_eq_zero fun a ha h0 => ?_) fun f e' => ?_
  · obtain ⟨e₁, he₁, hp⟩ := hrow f a ha
    exact hfe (P.key_inj (he₁.trans h0) ▸ hp)
  have h0 := hzero _ (hedges f) (key e')
  simp only [fieldRow, appendEval_eq, bindEval_eq, mapEval_eq, entry_append, entry_flatMap,
    entry_map_mul hval, hval.map_mul] at h0
  rw [show (fun a : ℕ × C => val κ' * val a.2 * entry val (T a.1) (key e')) = fun a =>
      val a.2 * (fun i => val κ' * entry val (T i) (key e')) a.1 from funext fun a => by ring,
    show (fun a : ℕ × C => val negκ * val a.2 * entry val (c a.1) (key e')) = fun a =>
      val a.2 * (fun i => val negκ * entry val (c i) (key e')) a.1 from funext fun a => by ring,
    sum_entry_mul (val := val) P.key_inj (fun a ha => (hrow f a ha).imp fun _ => And.left)
      (fun i => val κ' * entry val (T i) (key e')),
    sum_entry_mul (val := val) P'.key_inj (P'.mem_key f)
      (fun i => val negκ * entry val (c i) (key e'))] at h0
  simp only [P.entry_eq, P'.entry_eq, hκ, P'.κ_eq] at h0
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← sub_eq_zero, ← h0, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

end SparseRow

end SmallIndexSubfactors
