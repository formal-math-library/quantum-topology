import Canon.Lemmas.StatementNotions.Supercohomology.Closed
import Canon.Lemmas.StatementNotions.Supercohomology.Expand

/-!
# Extension of twisted supercohomology cocycles

Cocycles that are given on some of the tuples of vertices of a simplex extend to the simplex if the
cochains of each layer do.  This is always so in the case of a horn.
-/

namespace StatementNotions.Cochain

/-- In `ℤ/2` signs do not matter. -/
theorem neg_eq_self (z : ZMod 2) : -z = z := by
  revert z
  decide

/-- A tuple is the list of its values. -/
theorem eta_six {V : Type*} (v : Fin 6 → V) : v = ![v 0, v 1, v 2, v 3, v 4, v 5] := by
  funext i; fin_cases i <;> rfl

/-- A tuple is the list of its values. -/
theorem eta_seven {V : Type*} (v : Fin 7 → V) : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by
  funext i; fin_cases i <;> rfl

end StatementNotions.Cochain

namespace StatementNotions.Supersimplex

open Supercocycle Cochain

variable {V : Type}

/-- The twisted square of the Majorana layer is a cocycle. -/
theorem fermionCoboundary_closed {t n : V → V → V → ZMod 2}
    (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0) (a b c d e f : V) :
    fermionCoboundary t n b c d e f + fermionCoboundary t n a c d e f +
      fermionCoboundary t n a b d e f + fermionCoboundary t n a b c e f +
      fermionCoboundary t n a b c d f + fermionCoboundary t n a b c d e = 0 := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  simp only [fermionCoboundary]
  linear_combination (ht a b c d + hn a b c d) * n d e f + (t a b c + n a b c) * hn c d e f -
    h2 ((t a b c + n a b c) * n d e f)

/-- A family of cocycles on the tuples of vertices with a property, compatible with reindexing. -/
structure Family (P : (m : ℕ) → (Fin m → V) → Prop) where
  /-- The cocycle on a tuple. -/
  val {m : ℕ} (v : Fin m → V) (hv : P m v) : Supersimplex (Fin m)
  /-- Reindexing keeps the property. -/
  comp {m l : ℕ} {v : Fin m → V} (hv : P m v) (φ : Fin l → Fin m) : P l (v ∘ φ)
  /-- The cocycles are compatible with reindexing. -/
  val_comp {m l : ℕ} (v : Fin m → V) (hv : P m v) (φ : Fin l → Fin m) :
    val (v ∘ φ) (comp hv φ) = pullback φ (val v hv)

namespace Family

variable {P : (m : ℕ) → (Fin m → V) → Prop} (R : Family P) {A : Type}

open scoped Classical in
/-- The value on a tuple of a function of cocycles, and zero where no cocycle is given. -/
noncomputable def eval [Zero A] {m : ℕ} (e : Supersimplex (Fin m) → A) (v : Fin m → V) : A :=
  if h : P m v then e (R.val v h) else 0

/-- The value on a reindexed tuple is the value of the pullback. -/
theorem eval_comp [Zero A] {m l : ℕ} (e : Supersimplex (Fin l) → A) {v : Fin m → V}
    (hv : P m v) (φ : Fin l → Fin m) : R.eval e (v ∘ φ) = e (pullback φ (R.val v hv)) := by
  rw [eval, dif_pos (R.comp hv φ), R.val_comp v hv]

/-- The coboundary of the values on a tuple is the sum of the values of the faces. -/
theorem coboundary_eval [AddCommGroup A] {m : ℕ} (e : Supersimplex (Fin m) → A)
    {v : Fin (m + 1) → V} (hv : P (m + 1) v) : coboundary (R.eval e) v =
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • e (pullback i.succAbove (R.val v hv)) :=
  Finset.sum_congr rfl fun i _ => congrArg _ (R.eval_comp e hv i.succAbove)

/-- The trivialisation of the twist, extended by zero. -/
noncomputable def parity (a b : V) : ZMod 2 := R.eval (fun x => x.parity 0 1) ![a, b]

/-- The trivialisation on a tuple where a cocycle is given. -/
theorem parity_apply {m : ℕ} {v : Fin m → V} (hv : P m v) (a b : Fin m) :
    R.parity (v a) (v b) = (R.val v hv).parity a b := by
  have h : ![v a, v b] = v ∘ ![a, b] := by funext i; fin_cases i <;> rfl
  exact (congrArg _ h).trans (R.eval_comp _ hv _)

/-- The coboundary of the Majorana layer vanishes where a cocycle is given. -/
theorem coboundary_majorana {v : Fin 4 → V} (hv : P 4 v) :
    coboundary (R.eval fun x => x.majorana 0 1 2) v = 0 := by
  rw [R.coboundary_eval _ hv, Fin.sum_univ_four]
  change (1 : ℤ) • (R.val v hv).majorana 1 2 3 + (-1 : ℤ) • (R.val v hv).majorana 0 2 3 +
    (1 : ℤ) • (R.val v hv).majorana 0 1 3 + (-1 : ℤ) • (R.val v hv).majorana 0 1 2 = 0
  simp only [one_smul, neg_smul, neg_eq_self]
  exact (R.val v hv).majorana_coboundary 0 1 2 3

/-- An extension of the Majorana layer to all tuples. -/
structure MajoranaExtension where
  /-- The cochain. -/
  val : (Fin 3 → V) → ZMod 2
  /-- It extends the given values. -/
  extends_eval {v : Fin 3 → V} (hv : P 3 v) : val v = R.eval (fun x => x.majorana 0 1 2) v
  /-- It is a cocycle. -/
  closed (v : Fin 4 → V) : coboundary val v = 0

namespace MajoranaExtension

variable {R} (γ : R.MajoranaExtension)

/-- The extension as a function of three vertices. -/
def fn (a b c : V) : ZMod 2 := γ.val ![a, b, c]

/-- The extension on a tuple where a cocycle is given. -/
theorem fn_apply {m : ℕ} {v : Fin m → V} (hv : P m v) (a b c : Fin m) :
    γ.fn (v a) (v b) (v c) = (R.val v hv).majorana a b c := by
  have h : ![v a, v b, v c] = v ∘ ![a, b, c] := by funext i; fin_cases i <;> rfl
  exact (congrArg _ h).trans ((γ.extends_eval (R.comp hv _)).trans (R.eval_comp _ hv _))

/-- The extension is a cocycle. -/
theorem fn_closed (a b c d : V) : γ.fn b c d + γ.fn a c d + γ.fn a b d + γ.fn a b c = 0 := by
  have h := (coboundary_two γ.val a b c d).symm.trans (γ.closed _)
  simpa only [sub_eq_add_neg, neg_eq_self] using! h

/-- The coboundary that is prescribed for the fermion layer. -/
noncomputable def square (v : Fin 5 → V) : ZMod 2 :=
  fermionCoboundary (twist R.parity) γ.fn (v 0) (v 1) (v 2) (v 3) (v 4)

/-- The coboundary prescribed for the fermion layer is a cocycle. -/
theorem square_closed (v : Fin 6 → V) : coboundary γ.square v = 0 := by
  rw [eta_six v, coboundary_four]
  simpa only [sub_eq_add_neg, neg_eq_self] using!
    fermionCoboundary_closed (twist_closed R.parity) γ.fn_closed (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

/-- The coboundary of the fermion layer where a cocycle is given. -/
theorem coboundary_fermion {v : Fin 5 → V} (hv : P 5 v) :
    coboundary (R.eval fun x => x.fermion 0 1 2 3) v = γ.square v := by
  rw [R.coboundary_eval _ hv, Fin.sum_univ_five]
  change (1 : ℤ) • (R.val v hv).fermion 1 2 3 4 + (-1 : ℤ) • (R.val v hv).fermion 0 2 3 4 +
    (1 : ℤ) • (R.val v hv).fermion 0 1 3 4 + (-1 : ℤ) • (R.val v hv).fermion 0 1 2 4 +
    (1 : ℤ) • (R.val v hv).fermion 0 1 2 3 = _
  simp only [one_smul, neg_smul, neg_eq_self, square, fermionCoboundary, twist, R.parity_apply hv,
    γ.fn_apply hv]
  exact (R.val v hv).coboundary_fermion 0 1 2 3 4

end MajoranaExtension

/-- An extension of the fermion layer to all tuples, over one of the Majorana layer. -/
structure FermionExtension (γ : R.MajoranaExtension) where
  /-- The cochain. -/
  val : (Fin 4 → V) → ZMod 2
  /-- It extends the given values. -/
  extends_eval {v : Fin 4 → V} (hv : P 4 v) : val v = R.eval (fun x => x.fermion 0 1 2 3) v
  /-- It has the prescribed coboundary. -/
  bounds (v : Fin 5 → V) : coboundary val v = γ.square v

namespace FermionExtension

variable {R} {γ : R.MajoranaExtension} (β : R.FermionExtension γ)

/-- The extension as a function of four vertices. -/
def fn (a b c d : V) : ZMod 2 := β.val ![a, b, c, d]

/-- The extension on a tuple where a cocycle is given. -/
theorem fn_apply {m : ℕ} {v : Fin m → V} (hv : P m v) (a b c d : Fin m) :
    β.fn (v a) (v b) (v c) (v d) = (R.val v hv).fermion a b c d := by
  have h : ![v a, v b, v c, v d] = v ∘ ![a, b, c, d] := by funext i; fin_cases i <;> rfl
  exact (congrArg _ h).trans ((β.extends_eval (R.comp hv _)).trans (R.eval_comp _ hv _))

/-- The coboundary of the extension. -/
theorem fn_bounds (a b c d e : V) :
    β.fn b c d e + β.fn a c d e + β.fn a b d e + β.fn a b c e + β.fn a b c d =
      fermionCoboundary (twist R.parity) γ.fn a b c d e := by
  have h : _ = fermionCoboundary (twist R.parity) γ.fn a b c d e :=
    (coboundary_three β.val a b c d e).symm.trans (β.bounds _)
  simpa only [sub_eq_add_neg, neg_eq_self] using! h

/-- The coboundary that is prescribed for the phases. -/
noncomputable def square (v : Fin 6 → V) : Additive ℂˣ :=
  .ofMul (phaseCoboundary (twist R.parity) β.fn (fermionCoboundary (twist R.parity) γ.fn)
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))

/-- The coboundary prescribed for the phases is a cocycle. -/
theorem square_closed (v : Fin 7 → V) : coboundary β.square v = 0 := by
  rw [eta_seven v, coboundary_five]
  exact phaseCoboundary_closed (twist_closed R.parity) γ.fn_closed β.fn_bounds
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

/-- The coboundary of the phases where a cocycle is given. -/
theorem coboundary_phase {v : Fin 6 → V} (hv : P 6 v) :
    coboundary (R.eval fun x => Additive.ofMul (x.phase 0 1 2 3 4)) v = β.square v := by
  rw [R.coboundary_eval _ hv, Fin.sum_univ_six]
  have h : phaseCoboundary (twist R.parity) β.fn (fermionCoboundary (twist R.parity) γ.fn)
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) =
      phaseCoboundary (twist (R.val v hv).parity) (R.val v hv).fermion
        (fermionCoboundary (twist (R.val v hv).parity) (R.val v hv).majorana) 0 1 2 3 4 5 := by
    simp only [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary, twist, R.parity_apply hv,
      γ.fn_apply hv, β.fn_apply hv]
  rw [square, h, ← (R.val v hv).coboundary_phase 0 1 2 3 4 5]
  change (1 : ℤ) • Additive.ofMul ((R.val v hv).phase 1 2 3 4 5) +
    (-1 : ℤ) • Additive.ofMul ((R.val v hv).phase 0 2 3 4 5) +
    (1 : ℤ) • Additive.ofMul ((R.val v hv).phase 0 1 3 4 5) +
    (-1 : ℤ) • Additive.ofMul ((R.val v hv).phase 0 1 2 4 5) +
    (1 : ℤ) • Additive.ofMul ((R.val v hv).phase 0 1 2 3 5) +
    (-1 : ℤ) • Additive.ofMul ((R.val v hv).phase 0 1 2 3 4) = _
  simp only [one_smul, neg_smul, ← sub_eq_add_neg]
  rfl

/-- Extensions of all layers form a cocycle on the simplex that extends the given ones. -/
theorem exists_cocycle (α : (Fin 5 → V) → Additive ℂˣ)
    (hα : ∀ v, P 5 v → α v = R.eval (fun x => Additive.ofMul (x.phase 0 1 2 3 4)) v)
    (hα' : ∀ v, coboundary α v = β.square v) :
    ∃ x : Supersimplex V, x.majorana = γ.fn ∧ x.fermion = β.fn ∧
      (x.phase = fun a b c d e => (α ![a, b, c, d, e]).toMul) ∧
      ∀ {m : ℕ} (v : Fin m → V) (hv : P m v), pullback v x = R.val v hv := by
  refine ⟨{
    parity := R.parity
    twistCocycle := _
    twist_coboundary := twist_closed _
    twistCocycle_eq := rfl
    majorana := γ.fn
    fermion := β.fn
    phase := fun a b c d e => (α ![a, b, c, d, e]).toMul
    majorana_coboundary := γ.fn_closed
    fermion_coboundary := β.fn_bounds
    phase_coboundary := fun a b c d e f =>
      (coboundary_four α a b c d e f).symm.trans (hα' _) }, rfl, rfl, rfl, fun {m} v hv => ?_⟩
  refine Supersimplex.ext (funext fun a => funext fun b => R.parity_apply hv a b)
    (funext fun a => funext fun b => funext fun c => γ.fn_apply hv a b c)
    (funext fun a => funext fun b => funext fun c => funext fun d => β.fn_apply hv a b c d) ?_
  funext a b c d e
  have h : ![v a, v b, v c, v d, v e] = v ∘ ![a, b, c, d, e] := by
    funext i; fin_cases i <;> rfl
  exact (congrArg _ h).trans ((hα _ (R.comp hv _)).trans (R.eval_comp _ hv _))

end FermionExtension

/-- A compatible family of cocycles on a horn extends to a cocycle on the simplex. -/
theorem exists_extension_horn {k : V} (R : Family fun m (v : Fin m → V) => InHorn k v) :
    ∃ x : Supersimplex V,
      ∀ {m : ℕ} (v : Fin m → V) (hv : InHorn k v), pullback v x = R.val v hv := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_extension k (R.eval fun x => x.majorana 0 1 2) 0
    (fun v => coboundary_eq_zero fun _ => rfl) fun v hv => R.coboundary_majorana hv
  let γ' : R.MajoranaExtension := ⟨γ, hγ _, hγ'⟩
  obtain ⟨β, hβ, hβ'⟩ := exists_extension k (R.eval fun x => x.fermion 0 1 2 3) γ'.square
    γ'.square_closed fun v hv => γ'.coboundary_fermion hv
  let β' : R.FermionExtension γ' := ⟨β, hβ _, hβ'⟩
  obtain ⟨α, hα, hα'⟩ := exists_extension k (R.eval fun x => Additive.ofMul (x.phase 0 1 2 3 4))
    β'.square β'.square_closed fun v hv => β'.coboundary_phase hv
  obtain ⟨x, -, -, -, hx⟩ := β'.exists_cocycle α hα hα'
  exact ⟨x, hx⟩

end Family

end StatementNotions.Supersimplex
