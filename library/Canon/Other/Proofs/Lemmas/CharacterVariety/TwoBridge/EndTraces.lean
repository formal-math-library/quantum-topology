import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceIdentities
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.EndTraces
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.KnotGroup
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Traces at the ends of a rational tangle

For two matrices of determinant one with one trace `x` and product of trace `y`, the traces of
products of the meridians at the ends of a rational tangle are its trace polynomials at `x²` and
`y`. Where the first of them is two, the meridians at the two left ends are inverse to each other
unless all four have a common eigenvector.

## Main results

* `Canon.CharacterVariety.traces_pairEnds`
* `Canon.CharacterVariety.twoBridgeRelation_of_trace_eq_two`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R]

theorem trace_mul_comm_sl (a b : SL(2, R)) : (a * b).1.trace = (b * a).1.trace := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]

theorem trace_inv_sl (a : SL(2, R)) : (a⁻¹).1.trace = a.1.trace := by
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, add_comm]

theorem trace_conj_sl (a b : SL(2, R)) : (b * a * b⁻¹).1.trace = a.1.trace := by
  rw [trace_mul_comm_sl, inv_mul_cancel_left]

theorem trace_mul_inv_sl (a b : SL(2, R)) : (a * b⁻¹).1.trace = a.1.trace * b.1.trace -
    (a * b).1.trace := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The traces of the products of four ends at `03`, `01` and `02`. -/
def endsTrace (e : Fin 4 → SL(2, R)) : R × R × R :=
  ((e 0 * e 3).1.trace, (e 0 * e 1).1.trace, (e 0 * e 2).1.trace)

/-- Four ends that multiply to one with one trace. -/
structure IsEndTuple (x : R) (e : Fin 4 → SL(2, R)) : Prop where
  trace_eq : ∀ i, (e i).1.trace = x
  prod : e 3 * e 2 * e 1 * e 0 = 1

namespace IsEndTuple

variable {x : R} {e : Fin 4 → SL(2, R)}

theorem mul_eq (h : IsEndTuple x e) : e 2 * e 1 = (e 3)⁻¹ * (e 0)⁻¹ := by
  have := h.prod
  rw [mul_assoc, mul_assoc, ← eq_inv_iff_mul_eq_one] at this
  rw [this]
  group

theorem trace_one_two (h : IsEndTuple x e) : (e 1 * e 2).1.trace = (e 0 * e 3).1.trace := by
  rw [trace_mul_comm_sl, h.mul_eq, ← _root_.mul_inv_rev, trace_inv_sl]

theorem trace_mul_two_one (h : IsEndTuple x e) : (e 0 * (e 2 * e 1)).1.trace = x := by
  rw [h.mul_eq, ← mul_assoc, trace_conj_sl, trace_inv_sl, h.trace_eq]

theorem trace_one_three (h : IsEndTuple x e) :
    (e 1 * e 3).1.trace = 2 * (x * x) - (e 0 * e 3).1.trace * (e 0 * e 1).1.trace -
        (e 0 * e 2).1.trace := by
  have h3 : e 3 = (e 0)⁻¹ * (e 1)⁻¹ * (e 2)⁻¹ := by
    rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc, ← mul_assoc]
    exact h.prod
  have h210 : (e 2 * e 1 * e 0).1.trace = x := by
    rw [trace_mul_comm_sl, h.trace_mul_two_one]
  calc (e 1 * e 3).1.trace = (e 1 * (e 0)⁻¹ * (e 1)⁻¹ * (e 2)⁻¹).1.trace := by
        rw [h3]; simp only [mul_assoc]
    _ = x * x - ((e 1)⁻¹ * e 2 * e 1 * (e 0)⁻¹).1.trace := by
        rw [trace_mul_inv_sl, trace_conj_sl, trace_inv_sl, h.trace_eq, h.trace_eq,
          show e 1 * (e 0)⁻¹ * (e 1)⁻¹ * e 2 = (e 1 * (e 0)⁻¹) * ((e 1)⁻¹ * e 2) by group,
          trace_mul_comm_sl, show (e 1)⁻¹ * e 2 * (e 1 * (e 0)⁻¹) =
            (e 1)⁻¹ * e 2 * e 1 * (e 0)⁻¹ by group]
    _ = (e 2 * e 1 * e 0 * (e 1)⁻¹).1.trace := by
        rw [trace_mul_inv_sl, show ((e 1)⁻¹ * e 2 * e 1).1.trace = x by
            simpa using (trace_conj_sl (e 2) (e 1)⁻¹).trans (h.trace_eq 2),
          h.trace_eq, trace_mul_comm_sl (e 2 * e 1 * e 0),
          show (e 1)⁻¹ * e 2 * e 1 * e 0 = (e 1)⁻¹ * (e 2 * e 1 * e 0) by group]
        ring
    _ = x * x - (e 1 * e 2 * (e 1 * e 0)).1.trace := by
        rw [trace_mul_inv_sl, h210, h.trace_eq, trace_mul_comm_sl _ (e 1)]
        simp only [mul_assoc]
    _ = _ := by
        have h2 := trace_mul_inv_sl (e 1 * e 2) (e 1 * e 0)
        rw [h.trace_one_two, trace_mul_comm_sl (e 1) (e 0),
          show e 1 * e 2 * (e 1 * e 0)⁻¹ = e 1 * (e 2 * (e 0)⁻¹) * (e 1)⁻¹ by group,
          trace_conj_sl, trace_mul_inv_sl, trace_mul_comm_sl (e 2) (e 0), h.trace_eq,
          h.trace_eq] at h2
        linear_combination -h2

theorem turn (h : IsEndTuple x e) :
    IsEndTuple x (e ∘ (· + 1)) ∧ endsTrace (e ∘ (· + 1)) = turnTraces (x * x) (endsTrace e) := by
  refine ⟨⟨fun i => h.trace_eq _, ?_⟩, ?_⟩
  · show e 0 * e 3 * e 2 * e 1 = 1
    have := h.prod
    rw [mul_eq_one_comm] at this
    simpa only [mul_assoc] using this
  · show ((e 1 * e 0).1.trace, (e 1 * e 2).1.trace, (e 1 * e 3).1.trace) = _
    rw [h.trace_one_two, h.trace_one_three, trace_mul_comm_sl (e 1)]
    rfl

theorem turnBack (h : IsEndTuple x e) :
    IsEndTuple x (e ∘ (· - 1)) ∧ endsTrace (e ∘ (· - 1)) = turnTraces (x * x) (endsTrace e) := by
  refine ⟨⟨fun i => h.trace_eq _, ?_⟩, ?_⟩
  · show e 2 * e 1 * e 0 * e 3 = 1
    have := h.prod
    rw [mul_assoc (e 3), mul_assoc (e 3), mul_eq_one_comm] at this
    exact this
  · show ((e 3 * e 2).1.trace, (e 3 * e 0).1.trace, (e 3 * e 1).1.trace) = _
    rw [trace_mul_comm_sl (e 3) (e 0), trace_mul_comm_sl (e 3) (e 1), h.trace_one_three,
      show (e 3 * e 2).1.trace = (e 0 * e 1).1.trace by
        have : e 3 * e 2 = (e 1 * e 0)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← mul_assoc]; exact h.prod
        rw [this, trace_inv_sl, trace_mul_comm_sl]]
    rfl

theorem twist (h : IsEndTuple x e) :
    IsEndTuple x ![e 0, e 2, e 2 * e 1 * (e 2)⁻¹, e 3] ∧
      endsTrace ![e 0, e 2, e 2 * e 1 * (e 2)⁻¹, e 3] =
        ((e 0 * e 3).1.trace, twistTraces (x * x) ((e 0 * e 3).1.trace) ((e 0 * e 1).1.trace,
            (e 0 * e 2).1.trace)) := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i
    exacts [h.trace_eq 0, h.trace_eq 2, (trace_conj_sl _ _).trans (h.trace_eq 1), h.trace_eq 3]
  · show e 3 * (e 2 * e 1 * (e 2)⁻¹) * e 2 * e 0 = 1
    rw [← h.prod]
    group
  · refine Prod.ext rfl (Prod.ext rfl ?_)
    show (e 0 * (e 2 * e 1 * (e 2)⁻¹)).1.trace = _
    have h2 := trace_mul_inv_sl (e 0 * e 2) (e 1 * e 2)
    rw [h.trace_one_two, show e 0 * e 2 * (e 1 * e 2)⁻¹ = e 0 * (e 1)⁻¹ by group,
      trace_mul_inv_sl, h.trace_eq, h.trace_eq] at h2
    rw [← mul_assoc, ← mul_assoc, trace_mul_inv_sl, mul_assoc (e 0) (e 2) (e 1),
      h.trace_mul_two_one, h.trace_eq,
      show e 0 * (e 2 * e 1) * e 2 = e 0 * e 2 * (e 1 * e 2) by group]
    simp only [twistTraces, Equiv.coe_fn_mk]
    linear_combination -h2

theorem addBand (h : IsEndTuple x e) (a : ℤ) :
    IsEndTuple x (addBand a e) ∧ endsTrace (addBand a e) = addBandTraces (x * x) a
        (endsTrace e) := by
  set s := (e 0 * e 3).1.trace
  have key : ∀ k : ℤ,
      IsEndTuple x ![e 0, ((halfTwist ^ k) (e 1, e 2)).1, ((halfTwist ^ k) (e 1, e 2)).2, e 3] ∧
      endsTrace ![e 0, ((halfTwist ^ k) (e 1, e 2)).1, ((halfTwist ^ k) (e 1, e 2)).2, e 3] =
        (s, (twistTraces (x * x) s ^ k) ((e 0 * e 1).1.trace, (e 0 * e 2).1.trace)) := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      rw [zpow_zero, zpow_zero, show ![e 0, ((1 : Equiv.Perm (SL(2, R) × SL(2, R))) (e 1, e 2)).1,
        ((1 : Equiv.Perm (SL(2, R) × SL(2, R))) (e 1, e 2)).2, e 3] = e from
          funext fun i => by fin_cases i <;> rfl]
      exact ⟨h, rfl⟩
    | succ i ih =>
      obtain ⟨h₁, h₂⟩ := ih.1.twist
      rw [add_comm (i : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply]
      refine ⟨h₁, h₂.trans (Prod.ext rfl ?_)⟩
      exact congrArg (twistTraces (x * x) s) (congrArg Prod.snd ih.2)
    | pred i ih =>
      rw [sub_eq_neg_add (-(i : ℤ)), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      generalize (halfTwist ^ (-(i : ℤ))) (e 1, e 2) = u at ih
      have h₀ : IsEndTuple x ![e 0, u.1⁻¹ * u.2 * u.1, u.1, e 3] := by
        refine ⟨fun j => ?_, ?_⟩
        · fin_cases j
          · exact h.trace_eq 0
          · simpa using (trace_conj_sl u.2 u.1⁻¹).trans (ih.1.trace_eq 2)
          · exact ih.1.trace_eq 1
          · exact h.trace_eq 3
        · show e 3 * u.1 * (u.1⁻¹ * u.2 * u.1) * e 0 = 1
          rw [show e 3 * u.1 * (u.1⁻¹ * u.2 * u.1) * e 0 = e 3 * u.2 * u.1 * e 0 by group]
          exact ih.1.prod
      refine ⟨h₀, Prod.ext rfl ?_⟩
      have h₁ := h₀.twist.2
      have he : (![e 0, u.1, u.1 * (u.1⁻¹ * u.2 * u.1) * u.1⁻¹, e 3] : Fin 4 → SL(2, R)) =
          ![e 0, u.1, u.2, e 3] := by
        funext j; fin_cases j <;> simp [mul_assoc]
      have h₂ := congrArg Prod.snd ((congrArg endsTrace he.symm).trans h₁)
      refine ((twistTraces (x * x) s).eq_symm_apply).2 ?_
      exact h₂.symm.trans (congrArg Prod.snd ih.2)
  exact key (-a)

end IsEndTuple

/-- The traces at the ends of a rational tangle. -/
theorem traces_pairEnds {x : R} {u v : SL(2, R)} (hu : u.1.trace = x) (hv : v.1.trace = x) :
    ∀ (h : Bool) (l : List ℤ), IsEndTuple x (pairEnds h l (u, v)) ∧
      endsTrace (pairEnds h l (u, v)) = endTraces (x * x) ((u * v).1.trace) h l
  | true, [] => by
    refine ⟨⟨fun i => ?_, pairEnds_prod _ _ _⟩, ?_⟩
    · fin_cases i
      exacts [hu, hv, (trace_inv_sl v).trans hv, (trace_inv_sl u).trans hu]
    · simp only [endsTrace, pairEnds, endTraces, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_inv_cancel, trace_mul_inv_sl, hu, hv]
      simp [Matrix.trace_one]
  | false, [] => by
    refine ⟨⟨fun i => ?_, pairEnds_prod _ _ _⟩, ?_⟩
    · fin_cases i
      exacts [hu, (trace_inv_sl u).trans hu, hv, (trace_inv_sl v).trans hv]
    · simp only [endsTrace, pairEnds, endTraces, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_inv_cancel, trace_mul_inv_sl, hu, hv]
      simp [Matrix.trace_one]
  | true, a :: l => by
    obtain ⟨h₁, h₂⟩ := traces_pairEnds hu hv false l
    simp only [pairEnds, endTraces, ← h₂]
    exact h₁.addBand a
  | false, a :: l => by
    obtain ⟨h₁, h₂⟩ := traces_pairEnds hu hv true l
    obtain ⟨h₃, h₄⟩ := h₁.turn
    obtain ⟨h₅, h₆⟩ := h₃.addBand (-a)
    obtain ⟨h₇, h₈⟩ := h₅.turnBack
    refine ⟨h₇, ?_⟩
    simp only [pairEnds, endTraces, ← h₂, ← h₄, ← h₆]
    exact h₈

/-- Four ends that generate a group generated by two elements generate it: a subgroup with the
values at the ends of a rational tangle has the pair. -/
theorem mem_of_pairEnds_mem {G : Type*} [Group G] (H : Subgroup G) :
    ∀ (h : Bool) (l : List ℤ) (u v : G), (∀ i, pairEnds h l (u, v) i ∈ H) → u ∈ H ∧ v ∈ H := by
  have hband : ∀ (a : ℤ) (e : Fin 4 → G), (∀ i, UnorientedVirtualTangleDiagram.addBand a e i ∈ H) →
      ∀ i, e i ∈ H := fun a e he i => by
    have h := map_addBand H.subtype (-a) fun i => ⟨_, he i⟩
    rw [show H.subtype ∘ (fun i => (⟨_, he i⟩ : H)) = UnorientedVirtualTangleDiagram.addBand a e
      from rfl, addBand_addBand, neg_add_cancel, addBand_zero] at h
    rw [← congrFun h i]
    exact Subtype.coe_prop _
  intro h l
  induction l generalizing h with
  | nil =>
    intro u v hi
    cases h
    · exact ⟨hi 0, hi 2⟩
    · exact ⟨hi 0, hi 1⟩
  | cons a l ih =>
    intro u v hi
    cases h
    · refine ih true u v fun i => ?_
      simpa using hband (-a) (pairEnds true l (u, v) ∘ (· + 1))
        (fun j => by simpa [pairEnds] using hi (j + 1)) (i - 1)
    · exact ih false u v (hband a _ hi)

section Field

variable {K : Type*} [Field K]

theorem mulVec_inv_sl {g : SL(2, K)} {w : Fin 2 → K} (hw : w ≠ 0) {c : K}
    (hg : g.1 *ᵥ w = c • w) : c ≠ 0 ∧ g⁻¹.1 *ᵥ w = c⁻¹ • w := by
  have h1 : w = c • (g⁻¹.1 *ᵥ w) := by
    rw [← Matrix.mulVec_smul, ← hg, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hc : c ≠ 0 := fun hc => hw (by rw [h1, hc, zero_smul])
  exact ⟨hc, by rw [eq_inv_smul_iff₀ hc]; exact h1.symm⟩

/-- Two elements with an eigenvector in common have a commutator of trace two. -/
theorem trace_eq_of_common_eigenvector {u v : SL(2, K)} {x : K} (hu : u.1.trace = x)
    (hv : v.1.trace = x)
    {w : Fin 2 → K} (hw : w ≠ 0) {a b : K} (ha : u.1 *ᵥ w = a • w) (hb : v.1 *ᵥ w = b • w) :
    (u * v).1.trace = 2 ∨ (u * v).1.trace = x * x - 2 := by
  have key : ∀ (g : SL(2, K)) {c : K}, g.1 *ᵥ w = c • w → g.1.trace = c + c⁻¹ := fun g c hg => by
    obtain ⟨hc, -⟩ := mulVec_inv_sl hw hg
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [Matrix.mulVec, Matrix.vec2_dotProduct] at h0 h1
    rw [Matrix.trace_fin_two]
    suffices c * c - (g.1 0 0 + g.1 1 1) * c + 1 = 0 by
      field_simp
      linear_combination -this
    rcases not_forall.1 (fun h : ∀ i, w i = 0 => hw (funext h)) with ⟨i, hi⟩
    fin_cases i <;> refine mul_left_cancel₀ hi ?_ <;> simp only [Fin.zero_eta, Fin.mk_one, mul_zero]
    · linear_combination (g.1 1 1 - c) * h0 - g.1 0 1 * h1 - (w 0) * hd
    · linear_combination (g.1 0 0 - c) * h1 - g.1 1 0 * h0 - (w 1) * hd
  have huv : (u * v).1 *ᵥ w = (a * b) • w := by
    rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul,
      mul_comm]
  rw [key _ huv]
  rw [← hu, key _ ha] at hv ⊢
  have ha0 := (mulVec_inv_sl hw ha).1
  have hb0 := (mulVec_inv_sl hw hb).1
  rw [key _ hb] at hv
  have : (b - a) * (a * b - 1) = 0 := by field_simp at hv; linear_combination hv
  rcases mul_eq_zero.1 this with h | h
  · right; rw [sub_eq_zero.1 h]; field_simp; ring
  · left; rw [sub_eq_zero.1 h]; simp; norm_num

/-- For two factors with equal traces whose product has trace two, a line fixed by the product
that is the image of what moves is one of each factor. -/
theorem exists_smul_eq_of_trace_mul_eq_two {g g' : SL(2, K)} (hgg : g.1.trace = g'.1.trace)
    (h₂ : (g * g').1.trace = 2) {z : Fin 2 → K} (hz : z ≠ 0) {w' : Fin 2 → K}
    (hw' : ((g * g').1 - 1) *ᵥ w' = z) (hz0 : ((g * g').1 - 1) *ᵥ z = 0) :
    ∃ c : K, g.1 *ᵥ z = c • z := by
  set W := g'.1 - g⁻¹.1
  have hW : (g * g').1 - 1 = g.1 * W := by
    rw [mul_sub, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one]
  have hcancel : ∀ q, g⁻¹.1 *ᵥ (g.1 *ᵥ q) = q := fun q => by
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  rw [hW, ← Matrix.mulVec_mulVec] at hw' hz0
  have hWz : W *ᵥ z = 0 := by rw [← hcancel (W *ᵥ z), hz0, Matrix.mulVec_zero]
  have hWw : W *ᵥ w' = g⁻¹.1 *ᵥ z := by rw [← hw', hcancel]
  have htr : W.trace = 0 := by rw [Matrix.trace_sub, trace_inv_sl, hgg, sub_self]
  have hdet : W.det = 0 := by
    have h0 : (g.1 * W).det = 0 := by
      have hd := (g * g').2
      rw [← hW, Matrix.det_fin_two] at *
      rw [Matrix.trace_fin_two] at h₂
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
        Matrix.one_apply_ne, sub_zero]
      linear_combination hd - h₂
    rwa [Matrix.det_mul, g.2, one_mul] at h0
  have hWW : W * W = 0 := by
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.trace_fin_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (W 0 0) * htr - hdet
    · linear_combination (W 0 1) * htr
    · linear_combination (W 1 0) * htr
    · linear_combination (W 1 1) * htr - hdet
  set q := g⁻¹.1 *ᵥ z
  have hWq : W *ᵥ q = 0 := by
    rw [← hWw, Matrix.mulVec_mulVec, hWW, Matrix.zero_mulVec]
  have hW0 : W ≠ 0 := fun h => hz (by
    rw [← hw', h, Matrix.zero_mulVec, Matrix.mulVec_zero])
  -- two vectors killed by a non-zero matrix are parallel
  have hpar : z 0 * q 1 - z 1 * q 0 = 0 := by
    by_contra hne
    refine hW0 (Matrix.ext fun i j => ?_)
    have h1 := congrFun hWz i
    have h3 := congrFun hWq i
    simp [Matrix.mulVec, Matrix.vec2_dotProduct] at h1 h3
    refine mul_left_cancel₀ hne ?_
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.zero_apply, mul_zero]
    · linear_combination q 1 * h1 - z 1 * h3
    · linear_combination z 0 * h3 - q 0 * h1
  obtain ⟨c, hc⟩ : ∃ c, q = c • z := by
    rcases not_forall.1 (fun h : ∀ i, z i = 0 => hz (funext h)) with ⟨i, hi⟩
    fin_cases i
    · refine ⟨q 0 / z 0, funext fun j => ?_⟩
      fin_cases j <;> simp at hi ⊢ <;> field_simp
      linear_combination hpar
    · refine ⟨q 1 / z 1, funext fun j => ?_⟩
      fin_cases j <;> simp at hi ⊢ <;> field_simp
      linear_combination -hpar
  have hgz : g.1 *ᵥ q = z := by
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hc0 : c ≠ 0 := fun h => hz (by rw [← hgz, hc, h, zero_smul, Matrix.mulVec_zero])
  refine ⟨c⁻¹, ?_⟩
  rw [hc, Matrix.mulVec_smul] at hgz
  rw [eq_inv_smul_iff₀ hc0]
  exact hgz

/-- Where the first trace at the ends is two the left ends are inverse, unless the pair has a
commutator of trace two. -/
theorem twoBridgeRelation_of_trace_eq_two {l : List ℤ} {x : K} {u v : SL(2, K)} (hu : u.1.trace = x)
    (hv : v.1.trace = x) (h₂ : (endTraces (x * x) ((u * v).1.trace) true l).1 = 2)
    (hy : (u * v).1.trace ≠ 2) (hy' : (u * v).1.trace ≠ x * x - 2) : 
    TwoBridgeRelation l (u, v) := by
  obtain ⟨he, ht⟩ := traces_pairEnds hu hv true l
  rw [← ht] at h₂
  change (pairEnds true l (u, v) 0 * pairEnds true l (u, v) 3).1.trace = 2 at h₂
  set e := pairEnds true l (u, v) with he'
  refine eq_inv_of_mul_eq_one_right (not_not.1 fun hN => ?_)
  set N := (e 0 * e 3).1
  have hN1 : N ≠ 1 := fun h => hN (Subtype.ext h)
  have hsq : (N - 1) * (N - 1) = 0 := by
    have h := mul_self_eq_trace_smul_sub_one (e 0 * e 3).2
    rw [h₂, two_smul] at h
    calc (N - 1) * (N - 1) = N * N - N - N + 1 := by noncomm_ring
      _ = 0 := by rw [h]; noncomm_ring
  obtain ⟨w, hw⟩ : ∃ w, (N - 1) *ᵥ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact sub_ne_zero.2 hN1 (Matrix.toLin'.injective (LinearMap.ext fun w => by
      rw [Matrix.toLin'_apply, hcon, map_zero, LinearMap.zero_apply]))
  set z := (N - 1) *ᵥ w
  have hzN : (N - 1) *ᵥ z = 0 := by rw [Matrix.mulVec_mulVec, hsq, Matrix.zero_mulVec]
  have hz : z ≠ 0 := hw
  let H : Subgroup SL(2, K) :=
    { carrier := {g | ∃ c : K, g.1 *ᵥ z = c • z}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro g g' ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c * c', by rw [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hc',
          Matrix.mulVec_smul, hc, smul_smul, mul_comm]⟩
      inv_mem' := by
        rintro g ⟨c, hc⟩
        exact ⟨c⁻¹, (mulVec_inv_sl hz hc).2⟩ }
  have h0 : e 0 ∈ H :=
    exists_smul_eq_of_trace_mul_eq_two (by rw [he.trace_eq, he.trace_eq]) h₂ hz (w' := w) rfl hzN
  have hN' : ((e 0 * e 3).1) *ᵥ z = (1 : K) • z := by
    rw [one_smul, ← sub_eq_zero, ← hzN, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h03 : e 0 * e 3 ∈ H := ⟨1, hN'⟩
  have h3 : e 3 ∈ H := by simpa using H.mul_mem (H.inv_mem h0) h03
  have hneg : (((e 2 * e 1).1) - 1) = -(N - 1) := by
    have hinv : (e 2 * e 1).1 = (1 : Matrix (Fin 2) (Fin 2) K) + 1 - N := by
      rw [he.mul_eq, ← _root_.mul_inv_rev, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      rw [Matrix.trace_fin_two] at h₂
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N]
      · linear_combination h₂
      · linear_combination h₂
    rw [hinv]
    abel
  have h2 : e 2 ∈ H := by
    refine exists_smul_eq_of_trace_mul_eq_two (g' := e 1) (by rw [he.trace_eq, he.trace_eq]) ?_ hz
      (w' := -w) ?_ ?_
    · rw [trace_mul_comm_sl, he.trace_one_two]; exact h₂
    · rw [hneg, Matrix.neg_mulVec_neg]
    · rw [hneg, Matrix.neg_mulVec, hzN, neg_zero]
  have h1 : e 1 ∈ H := by
    have : e 2 * e 1 ∈ H := by
      rw [he.mul_eq]; exact H.mul_mem (H.inv_mem h3) (H.inv_mem h0)
    simpa using H.mul_mem (H.inv_mem h2) this
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_of_pairEnds_mem H true l u v fun i => by
    fin_cases i
    exacts [h0, h1, h2, h3]
  rcases trace_eq_of_common_eigenvector hu hv hz ha hb with h | h
  exacts [hy h, hy' h]

end Field

end Canon.CharacterVariety

end
