import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Operators
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The group of tangential automorphisms

The exponential of tangential derivations is injective, so tangential derivations form a group
under the Campbell–Hausdorff product, in which `exp` turns products into composites. Products
respect congruences modulo the degree filtration and are additive to first order.

## Main definitions

* `Canon.TangentialAut`: the group, with `log` its underlying tangential derivation.
* `Canon.TangentialAut.map`: the simplicial and coproduct maps as homomorphisms.
* `Canon.TangentialAut.filtrationSubgroup`: the normal subgroups given by the degree filtration.
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- Operators congruent modulo maps raising the degree by `k` evaluate a series without constant
and linear terms to operators congruent modulo maps raising the degree by `k + 1`. -/
theorem evalOperators_sub_mem_degreeGE {T T' : Y → Module.End R (FreeSeries R X)}
    (hT : ∀ y, RaisesDegree (T y)) (hT' : ∀ y, RaisesDegree (T' y)) {k : ℕ}
    (h : ∀ y j s, s ∈ degreeGE j → (T y - T' y) s ∈ degreeGE (j + k)) {φ : FreeSeries R Y}
    (hφ : φ ∈ degreeGE 2) {j : ℕ} {s : FreeSeries R X} (hs : s ∈ degreeGE j) :
    evalOperators T φ s - evalOperators T' φ s ∈ degreeGE (j + (k + 1)) := by
  have key : ∀ (w : List Y) (j : ℕ) (s : FreeSeries R X), s ∈ degreeGE j → 1 ≤ w.length →
      (FreeAlgebra.lift R T (wordProd w) - FreeAlgebra.lift R T' (wordProd w)) s ∈
        degreeGE (j + (k + w.length - 1)) := by
    intro w
    induction w with
    | nil => intro j s _ h1; simp at h1
    | cons y l ih =>
      intro j s hs _
      have hx : (wordProd (y :: l) : FreeAlgebra R Y) = FreeAlgebra.ι R y * wordProd l := by
        simp [wordProd]
      have h1 := h y (j + l.length) _ (lift_apply_mem_degreeGE hT (wordProd_mem l) hs)
      rw [hx, map_mul, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      rcases Nat.eq_zero_or_pos l.length with hl | hl
      · obtain rfl := List.eq_nil_of_length_eq_zero hl
        simpa [wordProd] using h y j s hs
      · have h2 := hT' y _ _ (ih j s hs hl)
        rw [show j + (k + l.length - 1) + 1 = j + (k + (y :: l).length - 1) by simp; omega] at h2
        rw [show j + l.length + k = j + (k + (y :: l).length - 1) by simp; omega] at h1
        simpa [sub_mul, mul_sub] using add_mem h1 h2
  intro m hm
  rw [map_sub, evalOperators_apply, evalOperators_apply, seriesSum, seriesSum, component_mk,
    component_mk, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← map_sub, ← LinearMap.sub_apply]
  rcases lt_or_ge i 2 with hi | hi
  · simp [hφ i hi]
  · have hc := component_mem i φ
    rw [freeGrading_eq_span] at hc
    revert hc
    generalize component i φ = a
    intro ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      exact key w j s hs (by omega) m (by omega)
    | zero => simp
    | add y z _ _ hy hz =>
      simp only [map_add, map_sub, LinearMap.sub_apply, LinearMap.add_apply] at hy hz ⊢
      rw [add_sub_add_comm, hy, hz, add_zero]
    | smul r y _ hy =>
      simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply] at hy ⊢
      rw [← smul_sub, hy, smul_zero]

variable [Algebra ℚ R]

theorem FreeSeries.bch_sub_linear_mem :
    bch R - (var 0 + var 1) ∈ degreeGE 2 := by
  intro m hm
  rw [map_sub, map_add, bch, log_eq_evalSeries, component_evalSeries]
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · simp [component_var]
  · simp [sum_range_succ, component_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      component_one, GradedCompletion.exp, component_evalSeries, component_var, add_comm]

namespace TangentialDerivation

variable {n : ℕ}

theorem exp_toLinearMap (u : TangentialDerivation R n) :
    u.exp.toLinearMap = evalOperator u.toEnd (PowerSeries.exp R) :=
  LinearMap.ext u.exp_apply

theorem exp_toLinearMap_eq_evalOperators {T : Y → Module.End R (FreeSeries R (Fin n))}
    (hT : ∀ y, RaisesDegree (T y)) (x : FreeSeries R Y) (hx : component 0 x = 0)
    {u : TangentialDerivation R n} (h : evalOperators T x = u.toEnd) :
    u.exp.toLinearMap = evalOperators T (GradedCompletion.exp x hx) := by
  rw [exp_toLinearMap, GradedCompletion.exp, evalOperators_evalSeries hT, h]

/-- The derivation is the logarithm of its exponential. -/
theorem toEnd_eq_evalOperator_log (u : TangentialDerivation R n) :
    u.toEnd = evalOperator (u.exp.toLinearMap - 1) (PowerSeries.log R) := by
  have hT : ∀ _ : Unit, RaisesDegree u.toEnd := fun _ => u.raisesDegree_toEnd
  have hx := component_zero_var (R := R) (X := Unit) ()
  have h0 : component 0 (GradedCompletion.exp (var () : FreeSeries R Unit) hx - 1) = 0 := by
    simp [map_sub, component_zero_exp, component_one]
  have h := congrArg (evalOperators (fun _ : Unit => u.toEnd)) (log_exp (var ()) hx)
  rw [log_eq_evalSeries, evalOperators_evalSeries hT _ h0, evalOperators_var hT] at h
  have e : evalOperators (fun _ : Unit => u.toEnd)
      (GradedCompletion.exp (var () : FreeSeries R Unit) hx - 1) = u.exp.toLinearMap - 1 := by
    rw [← evalOperatorsHom_apply _ hT, map_sub, map_one, evalOperatorsHom_apply,
      exp_toLinearMap_eq_evalOperators hT _ hx (evalOperators_var hT ())]
  rw [← h, e]

theorem exp_injective :
    Function.Injective
      (exp : TangentialDerivation R n → FreeSeries R (Fin n) →ₐ[R] FreeSeries R (Fin n)) :=
  fun u v h => toEnd_injective <| by
    rw [u.toEnd_eq_evalOperator_log, v.toEnd_eq_evalOperator_log, h]

theorem exp_zero : (0 : TangentialDerivation R n).exp = AlgHom.id R _ :=
  AlgHom.ext fun s => by
    rw [exp_apply, evalOperator_of_apply_eq_zero (by simp)]
    simp

theorem exp_neg_comp (u : TangentialDerivation R n) : (-u).exp.comp u.exp = AlgHom.id R _ :=
  AlgHom.ext fun s => by
    rw [AlgHom.comp_apply, exp_apply, exp_apply, toEnd_neg, ← neg_one_smul R u.toEnd,
      evalOperator_smul, ← evalOperator_mul u.raisesDegree_toEnd]
    have h := PowerSeries.exp_mul_exp_eq_exp_add (-1 : R) 1
    rw [PowerSeries.rescale_one, RingHom.id_apply, neg_add_cancel] at h
    rw [h, PowerSeries.rescale_zero_apply]
    simp [evalOperator_one]

theorem exp_lieEval_bch (u v : TangentialDerivation R n) :
    (lieEval ![u, v] (bch R)).exp = u.exp.comp v.exp := by
  have hT := raisesDegree_family (R := R) ![u, v]
  refine AlgHom.toLinearMap_injective ?_
  rw [exp_toLinearMap_eq_evalOperators hT (bch R) (component_zero_bch R)
    (toEnd_lieEval _ bch_mem_lieSeries).symm,
    show GradedCompletion.exp (bch R) (component_zero_bch R) =
      GradedCompletion.exp (var 0) (component_zero_var 0) *
        GradedCompletion.exp (var 1) (component_zero_var 1) from exp_log _ _,
    evalOperators_mul hT,
    ← exp_toLinearMap_eq_evalOperators hT (var 0) _ (evalOperators_var hT 0),
    ← exp_toLinearMap_eq_evalOperators hT (var 1) _ (evalOperators_var hT 1)]
  rfl

theorem exp_comp_of_lie_eq_zero {u v : TangentialDerivation R n} (h : ⁅u, v⁆ = 0) :
    u.exp.comp v.exp = v.exp.comp u.exp := by
  have hu : ∀ _ : Unit, RaisesDegree u.toEnd := fun _ => u.raisesDegree_toEnd
  have hv : ∀ _ : Unit, RaisesDegree v.toEnd := fun _ => v.raisesDegree_toEnd
  have hx := component_zero_var (R := R) (X := Unit) ()
  have hc : ∀ s, v.toEnd (u.toEnd s) = u.toEnd (v.toEnd s) := fun s => by
    have e := congrArg (fun D => D s) ((toEnd_lie u v).symm.trans (by rw [h, toEnd_zero]))
    exact (sub_eq_zero.mp (by simpa using e)).symm
  have eu := exp_toLinearMap_eq_evalOperators hu _ hx (evalOperators_var hu ())
  have ev := exp_toLinearMap_eq_evalOperators hv _ hx (evalOperators_var hv ())
  have h1 : ∀ s, v.toEnd (u.exp s) = u.exp (v.toEnd s) := fun s => by
    rw [← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply u.exp (v.toEnd s), eu]
    exact evalOperators_intertwine hu hu v.toEnd (v.toEnd_mem_degreeGE_self)
      (fun _ => hc) _ s
  refine AlgHom.ext fun s => ?_
  simp only [AlgHom.comp_apply]
  rw [← AlgHom.toLinearMap_apply v.exp s, ← AlgHom.toLinearMap_apply v.exp (u.exp s), ev]
  exact evalOperators_intertwine hv hv u.exp.toLinearMap
    (fun k t ht => by
      rw [exp_toLinearMap]
      exact evalOperator_mem_degreeGE u.raisesDegree_toEnd _ ht)
    (fun _ t => (h1 t).symm) _ s

end TangentialDerivation

/-- The group of tangential automorphisms, each given by its logarithm. -/
@[ext]
structure TangentialAut (R : Type*) [CommRing R] (n : ℕ) where
  /-- The tangential derivation whose exponential the automorphism is. -/
  log : TangentialDerivation R n

namespace TangentialAut

open TangentialDerivation (filtration)

variable {m n : ℕ}

instance : One (TangentialAut R n) := ⟨⟨0⟩⟩

instance : Mul (TangentialAut R n) :=
  ⟨fun g h => ⟨TangentialDerivation.lieEval ![g.log, h.log] (bch R)⟩⟩

instance : Inv (TangentialAut R n) := ⟨fun g => ⟨-g.log⟩⟩

omit [Algebra ℚ R] in
@[simp] theorem log_one : (1 : TangentialAut R n).log = 0 := rfl

omit [Algebra ℚ R] in
@[simp] theorem log_inv (g : TangentialAut R n) : g⁻¹.log = -g.log := rfl

theorem log_mul (g h : TangentialAut R n) :
    (g * h).log = TangentialDerivation.lieEval ![g.log, h.log] (bch R) := rfl

theorem exp_log_mul (g h : TangentialAut R n) :
    (g * h).log.exp = g.log.exp.comp h.log.exp :=
  TangentialDerivation.exp_lieEval_bch _ _

theorem ext_exp {g h : TangentialAut R n} (e : g.log.exp = h.log.exp) : g = h :=
  TangentialAut.ext (TangentialDerivation.exp_injective e)

theorem exp_log_one : (1 : TangentialAut R n).log.exp = AlgHom.id R _ :=
  TangentialDerivation.exp_zero

theorem exp_log_inv_comp (g : TangentialAut R n) :
    g⁻¹.log.exp.comp g.log.exp = AlgHom.id R _ :=
  TangentialDerivation.exp_neg_comp g.log

protected theorem mul_assoc' (a b c : TangentialAut R n) : a * b * c = a * (b * c) :=
  ext_exp (by rw [exp_log_mul, exp_log_mul, exp_log_mul, exp_log_mul, AlgHom.comp_assoc])

protected theorem one_mul' (a : TangentialAut R n) : 1 * a = a :=
  ext_exp (by rw [exp_log_mul, exp_log_one, AlgHom.id_comp])

protected theorem inv_mul_cancel' (a : TangentialAut R n) : a⁻¹ * a = 1 :=
  ext_exp (by rw [exp_log_mul, exp_log_inv_comp, exp_log_one])

instance : Group (TangentialAut R n) :=
  Group.ofLeftAxioms TangentialAut.mul_assoc' TangentialAut.one_mul'
    TangentialAut.inv_mul_cancel'

theorem commute_of_lie_eq_zero {g h : TangentialAut R n} (hc : ⁅g.log, h.log⁆ = 0) :
    Commute g h :=
  ext_exp <| by
    rw [exp_log_mul, exp_log_mul]
    exact TangentialDerivation.exp_comp_of_lie_eq_zero hc

/-- A simplicial or coproduct map, as a homomorphism of groups. -/
def map (f : Fin m → Option (Fin n)) : TangentialAut R n →* TangentialAut R m where
  toFun g := ⟨g.log.pullback f⟩
  map_one' := TangentialAut.ext <| by
    simpa using map_zero (TangentialDerivation.pullbackHom (R := R) f)
  map_mul' g h := TangentialAut.ext <| by
    show (g * h).log.pullback f = _
    rw [log_mul, log_mul, TangentialDerivation.pullback_lieEval _ f bch_mem_lieSeries]
    congr 1
    funext i
    fin_cases i <;> rfl

@[simp]
theorem log_map (f : Fin m → Option (Fin n)) (g : TangentialAut R n) :
    (map f g).log = g.log.pullback f := rfl

/-! ### Congruences modulo the filtration -/

/-- A product is additive in a change of its factors, to first order. -/
theorem log_mul_sub_log_mul_mem {k : ℕ} {g g' h h' : TangentialAut R n}
    (hg : g.log - g'.log ∈ filtration k) (hh : h.log - h'.log ∈ filtration k) :
    (g * h).log - (g' * h').log - ((g.log - g'.log) + (h.log - h'.log)) ∈
      filtration (k + 1) := by
  have hlie : bch R - (var 0 + var 1) ∈ lieSeries R (Fin 2) :=
    sub_mem bch_mem_lieSeries (add_mem (var_mem_lieSeries 0) (var_mem_lieSeries 1))
  have e : ∀ U : Fin 2 → TangentialDerivation R n,
      TangentialDerivation.lieEval U (bch R) =
        TangentialDerivation.lieEval U (bch R - (var 0 + var 1)) + (U 0 + U 1) := fun U => by
    rw [← TangentialDerivation.lieEval_var U 0, ← TangentialDerivation.lieEval_var U 1,
      ← TangentialDerivation.lieEval_add U (var_mem_lieSeries 0) (var_mem_lieSeries 1),
      ← TangentialDerivation.lieEval_add U hlie
        (add_mem (var_mem_lieSeries 0) (var_mem_lieSeries 1)), sub_add_cancel]
  have h1 : TangentialDerivation.lieEval ![g.log, h.log] (bch R - (var 0 + var 1)) -
      TangentialDerivation.lieEval ![g'.log, h'.log] (bch R - (var 0 + var 1)) ∈
        filtration (k + 1) :=
    TangentialDerivation.mem_filtration_of_toEnd fun i => by
      rw [TangentialDerivation.toEnd_sub, TangentialDerivation.toEnd_lieEval _ hlie,
        TangentialDerivation.toEnd_lieEval _ hlie, LinearMap.sub_apply, add_comm (k + 1) 1]
      refine evalOperators_sub_mem_degreeGE (TangentialDerivation.raisesDegree_family _)
        (TangentialDerivation.raisesDegree_family _) (fun y j s hs => ?_) bch_sub_linear_mem
        (mem_degreeGE_one.mpr (component_zero_var i))
      rw [← TangentialDerivation.toEnd_sub]
      refine TangentialDerivation.toEnd_mem_degreeGE ?_ hs
      fin_cases y <;> assumption
  simp only [log_mul, e, Matrix.cons_val_zero, Matrix.cons_val_one]
  convert h1 using 1
  abel

theorem log_mul_sub_log_mul_mem_self {k : ℕ} {g g' h h' : TangentialAut R n}
    (hg : g.log - g'.log ∈ filtration k) (hh : h.log - h'.log ∈ filtration k) :
    (g * h).log - (g' * h').log ∈ filtration k := by
  simpa using add_mem (TangentialDerivation.filtration_antitone k.le_succ
    (log_mul_sub_log_mul_mem hg hh)) (add_mem hg hh)

/-- The automorphisms congruent to the identity modulo degree `k`. -/
def filtrationSubgroup (k : ℕ) : Subgroup (TangentialAut R n) where
  carrier := {g | g.log ∈ filtration k}
  one_mem' := by simp
  inv_mem' {g} hg := (filtration k).neg_mem hg
  mul_mem' {g h} hg hh := by
    simpa using log_mul_sub_log_mul_mem_self (g := g) (g' := 1) (h := h) (h' := 1)
      (by simpa using hg) (by simpa using hh)

@[simp]
theorem mem_filtrationSubgroup {k : ℕ} {g : TangentialAut R n} :
    g ∈ filtrationSubgroup k ↔ g.log ∈ filtration k := by
  rfl

instance (k : ℕ) : (filtrationSubgroup (R := R) (n := n) k).Normal where
  conj_mem h hh g := by
    have h1 := log_mul_sub_log_mul_mem_self (k := k) (g := g) (g' := g) (h := h) (h' := 1)
      (by simp) (by simpa using hh)
    have h2 := log_mul_sub_log_mul_mem_self (k := k) (g := g * h) (g' := g * 1) (h := g⁻¹)
      (h' := g⁻¹) h1 (by simp)
    simpa using h2

/-- Congruence modulo the filtration is congruence in the group. -/
theorem inv_mul_mem_filtrationSubgroup_iff {k : ℕ} {g h : TangentialAut R n} :
    g⁻¹ * h ∈ filtrationSubgroup k ↔ h.log - g.log ∈ filtration k := by
  constructor
  · intro hm
    simpa using log_mul_sub_log_mul_mem_self (k := k) (g := g) (g' := g) (h := g⁻¹ * h)
      (h' := 1) (by simp) (by simpa using hm)
  · intro hm
    simpa using log_mul_sub_log_mul_mem_self (k := k) (g := g⁻¹) (g' := g⁻¹) (h := h)
      (h' := g) (by simp) hm

theorem mk_eq_mk_iff {k : ℕ} {g h : TangentialAut R n} :
    (g : TangentialAut R n ⧸ filtrationSubgroup k) = h ↔ h.log - g.log ∈ filtration k :=
  QuotientGroup.eq.trans inv_mul_mem_filtrationSubgroup_iff

end TangentialAut

end

end Canon
