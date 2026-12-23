import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.Pairing
import Canon.Lemmas.Subfactor.TensorPower
import Canon.Subfactor.PrincipalGraph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The irreducible bimodules with the whole algebra on the right, for a twisted corner

For a twisted corner of `N` in `M` a vector `η` of a tensor power of degree `j` with `η p = η`
generates a simple `N`-`M` bimodule. Restricted to `N` on the right it is the sum of the simple
bimodules of degrees `j` and `j + 1`, and it is determined up to isomorphism by `j`.

## Main results

* `SmallIndexSubfactors.TwistedCorner.IsRung.isSimpleModule_span`
* `SmallIndexSubfactors.TwistedCorner.IsRung.finrank_restrictRight_linearMap`
* `SmallIndexSubfactors.TwistedCorner.IsRung.nonempty_linearEquiv`
* `SmallIndexSubfactors.TwistedCorner.IsRung.eq_of_linearEquiv`
-/

open scoped TensorProduct
open MulOpposite Subfactor

namespace SmallIndexSubfactors

namespace TwistedCorner

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M} {k l : ℕ}

/-- Right multiplication of a tensor power by an element of the algebra. -/
noncomputable def rMul (z : TensorPowerSucc N k) (m : M) : TensorPowerSucc N k :=
  ((1 : M) ⊗ₜ[ℂ] op m) • z

theorem lAct_eq (a : N) (z : TensorPowerSucc N k) :
    lAct a z = ((a : M) ⊗ₜ[ℂ] op (1 : M)) • z := rfl

theorem rAct_eq_rMul (z : TensorPowerSucc N k) (a : N) : rAct z a = rMul z (a : M) := rfl

theorem rMul_add (z : TensorPowerSucc N k) (m m' : M) :
    rMul z (m + m') = rMul z m + rMul z m' := by
  rw [rMul, rMul, rMul, ← add_smul, op_add, TensorProduct.tmul_add]

theorem add_rMul (z z' : TensorPowerSucc N k) (m : M) :
    rMul (z + z') m = rMul z m + rMul z' m :=
  smul_add _ _ _

@[simp] theorem rMul_one (z : TensorPowerSucc N k) : rMul z 1 = z := one_smul (M ⊗[ℂ] Mᵐᵒᵖ) z

@[simp] theorem rMul_zero (z : TensorPowerSucc N k) : rMul z 0 = 0 := by
  rw [rMul, op_zero, TensorProduct.tmul_zero]; exact zero_smul (M ⊗[ℂ] Mᵐᵒᵖ) z

@[simp] theorem zero_rMul (m : M) : rMul (0 : TensorPowerSucc N k) m = 0 := smul_zero _

theorem rMul_rMul (z : TensorPowerSucc N k) (m m' : M) :
    rMul (rMul z m) m' = rMul z (m * m') := by
  rw [rMul, rMul, rMul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← op_mul]

theorem rMul_lAct (a : N) (z : TensorPowerSucc N k) (m : M) :
    rMul (lAct a z) m = lAct a (rMul z m) := by
  rw [lAct_eq, lAct_eq, rMul, rMul, smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, ← op_mul]
  simp

theorem rAct_rMul (z : TensorPowerSucc N k) (m : M) (a : N) :
    rAct (rMul z m) a = rMul z (m * a) :=
  rMul_rMul z m a

theorem rMul_rAct (z : TensorPowerSucc N k) (a : N) (m : M) :
    rMul (rAct z a) m = rMul z ((a : M) * m) :=
  rMul_rMul z a m

theorem tmul_op_smul_top (a : N) (m : (⊤ : Subalgebra ℂ M)) (z : TensorPowerSucc N k) :
    (a ⊗ₜ[ℂ] op m : ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • z = lAct a (rMul z (m : M)) := by
  rw [TensorPowerSucc.subalgebra_tmul_smul, lAct_eq, rMul, smul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
  simp

theorem rMul_mem {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k)}
    {z : TensorPowerSucc N k} (hz : z ∈ S) (m : M) : rMul z m ∈ S :=
  TensorPowerSucc.tmul_smul_mem N N ⊤ S N.one_mem Algebra.mem_top hz

theorem lAct_mem {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k)}
    {z : TensorPowerSucc N k} (hz : z ∈ S) (a : N) : lAct a z ∈ S :=
  TensorPowerSucc.tmul_smul_mem N N ⊤ S a.2 Algebra.mem_top hz

/-- The bimodule generated over `N` by a vector lies in every sub-bimodule with `M` on the right
that contains the vector. -/
theorem span_le_of_mem {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k)}
    {ξ z : TensorPowerSucc N k} (hξ : ξ ∈ S)
    (hz : z ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {ξ}) : z ∈ S := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact smul_mem_of_lAct_of_rAct (C := (· ∈ S)) S.zero_mem (fun _ _ => S.add_mem)
    (fun a _ h => lAct_mem h a) (fun a _ h => rMul_mem h (a : M)) c hξ

theorem rMul_coe_mem {U : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)}
    {z : TensorPowerSucc N k} (hz : z ∈ U) (a : N) : rMul z (a : M) ∈ U :=
  TensorPowerSucc.tmul_smul_mem N N N U N.one_mem a.2 hz

/-- A class of vectors fixed by `p`, as by any right multiplication that commutes with `N`, is
kept by both actions. -/
theorem rMul_eq_self_of_mem_span {w : M} (hw : ∀ a : N, (a : M) * w = w * (a : M))
    {ξ z : TensorPowerSucc N k} (hξ : rMul ξ w = ξ)
    (hz : z ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {ξ}) : rMul z w = z := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact smul_mem_of_lAct_of_rAct (C := fun x => rMul x w = x) (zero_rMul w)
    (fun x y hx hy => by rw [add_rMul, hx, hy]) (fun a x hx => by rw [rMul_lAct, hx])
    (fun a x hx => by rw [rMul_rAct, hw, ← rAct_rMul, hx]) c hξ

variable (N) in
/-- Multiplication of a tensor power by the algebra, as a pairing. -/
noncomputable def mulPairing (k : ℕ) :
    Pairing N (TensorPowerSucc N k) (TensorPowerSucc N k) where
  toFun := rMul
  add_right := rMul_add
  left := rMul_lAct
  balanced := rMul_rAct
  right z m a := (rAct_rMul z m a).symm

variable (D : TwistedCorner N)

/-- A vector of degree `j` that is fixed by `p` on the right. -/
def IsRung (j : ℤ) (η : TensorPowerSucc N k) : Prop :=
  D.HasDegree j η ∧ rMul η D.p = η

theorem one_sub_p_comm (a : N) : (a : M) * (1 - D.p) = (1 - D.p) * (a : M) := by
  rw [mul_sub, sub_mul, D.p_comm, one_mul, mul_one]

theorem decomp_mul_p (a b c d : N) :
    ((a : M) * D.p + (b : M) * D.v + D.vs * (c : M) + (d : M) * (1 - D.p)) * D.p =
      D.p * (a : M) + D.vs * (c : M) := by
  rw [add_mul, add_mul, add_mul, mul_assoc (a : M), D.p_idem, mul_assoc (b : M), D.v_p, mul_zero,
    add_zero, mul_assoc D.vs, D.p_comm c, ← mul_assoc D.vs, D.vs_p, mul_assoc (d : M), sub_mul,
    one_mul, D.p_idem, sub_self, mul_zero, add_zero, D.p_comm]

theorem decomp_mul_one_sub (a b c d : N) :
    ((a : M) * D.p + (b : M) * D.v + D.vs * (c : M) + (d : M) * (1 - D.p)) * (1 - D.p) =
      D.p * (b : M) * D.v + (1 - D.p) * (d : M) := by
  have hp : D.p * (1 - D.p) = 0 := by rw [mul_sub, mul_one, D.p_idem, sub_self]
  have hq : (1 - D.p) * (1 - D.p) = 1 - D.p := by rw [sub_mul, one_mul, hp, sub_zero]
  have hs : D.vs * (1 - D.p) = 0 := by rw [mul_sub, mul_one, D.vs_p, sub_self]
  rw [add_mul, add_mul, add_mul, mul_assoc (a : M), hp, mul_zero, zero_add, mul_assoc (b : M),
    D.v_eq_mul_one_sub, mul_assoc D.vs, D.one_sub_p_comm c, ← mul_assoc D.vs, hs, zero_mul,
    add_zero, mul_assoc (d : M), hq, D.one_sub_p_comm, ← D.p_comm, mul_assoc (b : M), D.p_v]

variable {D} {j : ℤ} {η : TensorPowerSucc N k}

theorem IsRung.rMul_one_sub (h : D.IsRung j η) : rMul η (1 - D.p) = 0 := by
  conv_lhs => rw [← h.2]
  rw [rMul_rMul, mul_sub, mul_one, D.p_idem, sub_self, rMul_zero]

theorem IsRung.rMul_v_ne_zero (h : D.IsRung j η) : rMul η D.v ≠ 0 := by
  intro h0
  have h1 : rAct η (D.e 1) = 0 := by
    conv_lhs => rw [← h.2]
    rw [rAct_rMul, ← D.p_comm, D.e_one, ← D.v_vs, ← rMul_rMul, h0, zero_rMul]
  cases j with
  | ofNat n =>
    rw [h.1.2.2, ← D.e_succ] at h1
    have := (h.1.orbit_eq_zero_iff (n := Int.ofNat n) _).1 h1
    exact D.e_ne_zero (n + 1) (by rwa [cut, D.e_succ_mul_e] at this)
  | negSucc n =>
    have := (h.1.orbit_eq_zero_iff (n := Int.negSucc n) _).1 h1
    exact D.e_ne_zero (n + 1) (by rwa [cut, D.e_succ_mul_e_one] at this)

theorem IsRung.hasDegree_v (h : D.IsRung j η) : D.HasDegree (j + 1) (rMul η D.v) :=
  (mulPairing N k).hasDegree_v h.1 h.rMul_v_ne_zero

theorem IsRung.ne_zero (h : D.IsRung j η) : η ≠ 0 :=
  h.1.ne_zero

/-- The two halves of the bimodule generated by a rung. -/
theorem IsRung.rMul_mem_span (h : D.IsRung j η) {z : TensorPowerSucc N k}
    (hz : z ∈ Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}) :
    rMul z D.p ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η} ∧
      rMul z (1 - D.p) ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {rMul η D.v} := by
  let A := Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}
  let B := Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {rMul η D.v}
  have hA : ∀ (a : N) z, z ∈ A → rMul z (a : M) ∈ A := fun a z h => rMul_coe_mem h a
  have hB : ∀ (a : N) z, z ∈ B → rMul z (a : M) ∈ B := fun a z h => rMul_coe_mem h a
  have hAB : ∀ z ∈ A, rMul z D.v ∈ B := fun z hz => by
    obtain ⟨a, rfl⟩ := h.1.mem_span_iff.1 hz
    exact (mulPairing N k).mem_span_v h.1 a
  have hBA : ∀ z ∈ B, ∀ a : N, rMul z ((a : M) * D.vs) ∈ A := fun z hz => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine smul_mem_of_lAct_of_rAct (C := fun x => ∀ a : N, rMul x ((a : M) * D.vs) ∈ A) ?_ ?_ ?_
      ?_ c ?_
    · intro a; rw [zero_rMul]; exact A.zero_mem
    · intro x y hx hy a; rw [add_rMul]; exact A.add_mem (hx a) (hy a)
    · intro b x hx a; rw [rMul_lAct]; exact A.smul_mem _ (hx a)
    · intro b x hx a; rw [rMul_rAct, ← mul_assoc, ← MulMemClass.coe_mul]; exact hx _
    · intro a
      rw [rMul_rMul, ← mul_assoc, D.v_mul, mul_assoc, D.v_vs, ← mul_assoc,
        ← MulMemClass.coe_mul, D.p_comm, ← rMul_rMul, h.2]
      exact hA _ _ (Submodule.mem_span_singleton_self η)
  let C : TensorPowerSucc N k → Prop := fun z => rMul z D.p ∈ A ∧ rMul z (1 - D.p) ∈ B
  have hright : ∀ z m, C z → C (rMul z m) := by
    rintro z m ⟨hp, hq⟩
    obtain ⟨a, b, c, d, rfl⟩ := D.decomp m
    refine ⟨?_, ?_⟩
    · rw [rMul_rMul, D.decomp_mul_p, rMul_add]
      refine A.add_mem ?_ ?_
      · rw [← rMul_rMul]; exact hA a _ hp
      · have hvs := hBA _ hq 1
        rw [OneMemClass.coe_one, one_mul, rMul_rMul, D.one_sub_mul_vs] at hvs
        rw [← rMul_rMul]
        exact hA c _ hvs
    · rw [rMul_rMul, D.decomp_mul_one_sub, rMul_add]
      refine B.add_mem ?_ ?_
      · rw [← rMul_rMul, ← rMul_rMul]; exact hAB _ (hA b _ hp)
      · rw [← rMul_rMul]; exact hB d _ hq
  have hleft : ∀ (a : N) z, C z → C (lAct a z) := fun a z hz => by
    refine ⟨?_, ?_⟩ <;> rw [rMul_lAct]
    · exact A.smul_mem _ hz.1
    · exact B.smul_mem _ hz.2
  obtain ⟨e, rfl⟩ := Submodule.mem_span_singleton.1 hz
  show C (e • η)
  induction e using TensorProduct.induction_on with
  | zero =>
    have h0 : (0 : ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • η = 0 :=
      zero_smul (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) η
    simp [C, h0]
  | tmul a m =>
    obtain ⟨m, rfl⟩ := op_surjective m
    rw [tmul_op_smul_top]
    refine hleft a _ (hright η m ⟨?_, ?_⟩)
    · rw [h.2]; exact Submodule.mem_span_singleton_self η
    · rw [h.rMul_one_sub]; exact B.zero_mem
  | add x y hx hy =>
    have hx' := hx (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self η))
    have hy' := hy (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self η))
    simp only [C, add_smul, add_rMul] at hx' hy' ⊢
    exact ⟨A.add_mem hx'.1 hy'.1, B.add_mem hx'.2 hy'.2⟩

theorem rMul_add_rMul_one_sub (z : TensorPowerSucc N k) :
    rMul z D.p + rMul z (1 - D.p) = z := by
  rw [← rMul_add, add_sub_cancel, rMul_one]

theorem rMul_one_sub_eq (z : TensorPowerSucc N k) :
    rMul (rMul z D.vs) D.v = rMul z (1 - D.p) := by
  rw [rMul_rMul, D.vs_v]

/-- **A rung generates a simple `N`-`M` bimodule.** -/
theorem IsRung.isSimpleModule_span (h : D.IsRung j η) :
    IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h0 => h.ne_zero (Submodule.span_singleton_eq_bot.1 h0), fun U hU => ?_⟩
  by_contra hU0
  obtain ⟨z, hz, hz0⟩ := U.exists_mem_ne_zero_of_ne_bot hU0
  refine hU.not_ge ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  have key : ∀ w ∈ U, rMul w D.p = w → w ≠ 0 → η ∈ U := fun w hw hwp hw0 => by
    have hwA := (h.rMul_mem_span (hU.le hw)).1
    rw [hwp] at hwA
    have hat := isSimpleModule_iff_isAtom.1 (TwistedCorner.isSimpleModule_span h.1)
    have hle : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {w} ≤
        Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η} :=
      (Submodule.span_singleton_le_iff_mem _ _).2 hwA
    have heq := (hat.le_iff.1 hle).resolve_left fun h0 =>
      hw0 (Submodule.span_singleton_eq_bot.1 h0)
    exact span_le_of_mem hw (heq ▸ Submodule.mem_span_singleton_self η)
  by_cases hp : rMul z D.p = 0
  · refine key _ (rMul_mem hz D.vs) (by rw [rMul_rMul, D.vs_p]) fun h0 => hz0 ?_
    rw [← rMul_add_rMul_one_sub (D := D) z, hp, ← rMul_one_sub_eq, h0, zero_rMul, add_zero]
  · exact key _ (rMul_mem hz D.p) (by rw [rMul_rMul, D.p_idem]) hp

/-- A simple `N`-`M` bimodule is generated by each of its rungs. -/
theorem IsRung.eq_span {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k)}
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) (h : D.IsRung j η) (hη : η ∈ S) :
    S = Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η} :=
  (((isSimpleModule_iff_isAtom.1 hS).le_iff.1
    ((Submodule.span_singleton_le_iff_mem _ _).2 hη)).resolve_left
      fun h0 => h.ne_zero (Submodule.span_singleton_eq_bot.1 h0)).symm

open Classical in
/-- **The edges at a rung**: restricted to `N`, the bimodule of a rung of degree `j` maps onto
the simple bimodules of the degrees `j` and `j + 1`, once each, and onto no others. -/
theorem IsRung.finrank_restrictRight_linearMap {k l : ℕ+}
    {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N k)}
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S)
    {η : TensorPower N k} (h : D.IsRung j η) (hη : η ∈ S)
    {T : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPower N l)}
    (hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) T) {n : ℤ} {ζ : TensorPower N l}
    (hζ : D.HasDegree n ζ) (hζT : ζ ∈ T) :
    Module.finrank ℂ (restrictRight N N S →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) =
      (if n = j then 1 else 0) + if n = j + 1 then 1 else 0 := by
  have hspan := h.eq_span hS hη
  set A := Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}
  set B := Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {rMul η D.v}
  have hAS : A ≤ restrictRight N N S := (Submodule.span_singleton_le_iff_mem _ _).2 hη
  have hBS : B ≤ restrictRight N N S :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (rMul_mem hη D.v)
  have hA : ∀ z ∈ A, rMul z D.p = z := fun z => rMul_eq_self_of_mem_span D.p_comm h.2
  have hB : ∀ z ∈ B, rMul z D.p = 0 := fun z hz => by
    have hz' := rMul_eq_self_of_mem_span D.one_sub_p_comm
      (by rw [rMul_rMul, D.v_eq_mul_one_sub]) hz
    rw [← hz', rMul_rMul, sub_mul, one_mul, D.p_idem, sub_self, rMul_zero]
  let φ : A × B →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] restrictRight N N S :=
    (Submodule.inclusion hAS).coprod (Submodule.inclusion hBS)
  have hφ : Function.Bijective φ := by
    refine ⟨?_, fun z => ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      have h1 : (a : TensorPower N k) + (b : TensorPower N k) = (a' : TensorPower N k) + b' :=
        congrArg Subtype.val hab
      have ha : (a : TensorPower N k) = a' := by
        have h2 := congrArg (fun x => rMul x D.p) h1
        simpa only [add_rMul, hA _ a.2, hA _ a'.2, hB _ b.2, hB _ b'.2, add_zero] using h2
      rw [ha, add_right_inj] at h1
      exact Prod.ext (Subtype.ext ha) (Subtype.ext h1)
    · obtain ⟨hp, hq⟩ := h.rMul_mem_span (z := z.1) (by rw [← hspan]; exact z.2)
      exact ⟨(⟨_, hp⟩, ⟨_, hq⟩), Subtype.ext (rMul_add_rMul_one_sub (D := D) z.1)⟩
  have hsA := TwistedCorner.isSimpleModule_span h.1
  have hsB := TwistedCorner.isSimpleModule_span h.hasDegree_v
  have hdA : D.HasDegree j (⟨η, Submodule.mem_span_singleton_self η⟩ : A) :=
    hasDegree_coe.1 h.1
  have hdB : D.HasDegree (j + 1)
      (⟨rMul η D.v, Submodule.mem_span_singleton_self _⟩ : B) :=
    hasDegree_coe.1 h.hasDegree_v
  have hdT : D.HasDegree n (⟨ζ, hζT⟩ : T) := hasDegree_coe.1 hζ
  have rA := finrank_linearMap_eq hdA hdT
  have rB := finrank_linearMap_eq hdB hdT
  have := hT
  have hfA : Module.Finite ℂ (A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) :=
    finite_linearMap hdA hdT
  have hfB : Module.Finite ℂ (B →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) :=
    finite_linearMap hdB hdT
  let : AddCommGroup (A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) :=
    @LinearMap.addCommGroup _ _ _ _ _ _ _ T.addCommGroup _ _ _
  let : AddCommGroup (B →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) :=
    @LinearMap.addCommGroup _ _ _ _ _ _ _ T.addCommGroup _ _ _
  have : Module.Free ℂ (A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) :=
    Module.Free.of_divisionRing (K := ℂ) (V := A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T)
  have : Module.Free ℂ (B →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T) :=
    Module.Free.of_divisionRing (K := ℂ) (V := B →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] T)
  rw [LinearEquiv.finrank_eq
    ((LinearEquiv.congrLeft T ℂ (LinearEquiv.ofBijective φ hφ)).symm.trans
      (LinearMap.coprodEquiv ℂ).symm), Module.finrank_prod, rA, rB]
  simp only [eq_comm]

theorem IsRung.rMul_vs_mem_span (h : D.IsRung j η) {z : TensorPowerSucc N k}
    (hz : z ∈ Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}) :
    rMul z D.vs ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η} := by
  have := (h.rMul_mem_span (rMul_mem hz D.vs)).1
  rwa [rMul_rMul, D.vs_p] at this

theorem map_lAct_coe {A : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (f : A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N l) (a : N) (x : A) :
    f (lAct a x) = lAct a (f x) :=
  f.map_smul _ x

theorem map_rAct_coe {A : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (f : A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N l) (x : A) (a : N) :
    f (rAct x a) = rMul (f x) (a : M) :=
  f.map_smul _ x

/-- Right multiplication by `w` with `w p = w`, of `f x + (f y) v` for `x = z p` and `y = z vs`, is
computed through `f`. -/
theorem rMul_map_add {A : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (f : A →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N l) (hf : ∀ a, rMul (f a) D.p = f a)
    {z : TensorPowerSucc N k} (hp : rMul z D.p ∈ A) (hs : rMul z D.vs ∈ A) {w : M}
    (hwp : w * D.p = w) (hw : rMul z w ∈ A) :
    rMul (f ⟨_, hp⟩ + rMul (f ⟨_, hs⟩) D.v) w = f ⟨_, hw⟩ := by
  obtain ⟨a, b, c, d, hdec⟩ := D.decomp w
  obtain rfl : w = D.p * (a : M) + D.vs * (c : M) := by rw [← hwp, hdec, D.decomp_mul_p]
  have e1 : rMul (f ⟨_, hp⟩) (a : M) = f (rAct (⟨_, hp⟩ : A) a) :=
    (map_rAct_coe f _ a).symm
  have e2 : rMul (f ⟨_, hs⟩) ((D.θ 1 : M) * (c : M)) = f (rAct (⟨_, hs⟩ : A) (D.θ 1 * c)) := by
    rw [map_rAct_coe, MulMemClass.coe_mul]
  have g1 : rMul (f ⟨_, hp⟩) (D.vs * (c : M)) = 0 := by
    rw [← hf, rMul_rMul, ← mul_assoc, D.p_vs, zero_mul, rMul_zero]
  have g2 : rMul (rMul (f ⟨_, hs⟩) D.v) (D.p * (a : M) + D.vs * (c : M)) =
      rMul (f ⟨_, hs⟩) ((D.θ 1 : M) * (c : M)) := by
    rw [rMul_rMul, mul_add, ← mul_assoc, ← mul_assoc, D.v_p, zero_mul, zero_add, D.v_vs,
      D.p_comm, mul_assoc, ← rMul_rMul, hf]
  rw [add_rMul, g2, rMul_add, g1, add_zero, ← rMul_rMul, hf, e1, e2, ← map_add]
  refine congrArg f (Subtype.ext ?_)
  show rAct (rMul z D.p) a + rAct (rMul z D.vs) (D.θ 1 * c) = _
  rw [rAct_rMul, rAct_rMul, MulMemClass.coe_mul, ← mul_assoc, D.vs_one, ← rMul_add]

/-- A map on the first half of the bimodule of a rung extends to the bimodule. -/
theorem IsRung.exists_extension (h : D.IsRung j η)
    (f : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η} →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N l)
    (hf : ∀ a, rMul (f a) D.p = f a) :
    ∃ G : Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}
        →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc N l,
      ∀ z, G z = f ⟨_, (h.rMul_mem_span z.2).1⟩ +
        rMul (f ⟨_, h.rMul_vs_mem_span z.2⟩) D.v := by
  let W := Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}
  let F : W → TensorPowerSucc N l := fun z =>
    f ⟨_, (h.rMul_mem_span z.2).1⟩ + rMul (f ⟨_, h.rMul_vs_mem_span z.2⟩) D.v
  have hFadd : ∀ x y : W, F (x + y) = F x + F y := fun x y => by
    simp only [F]
    rw [show (⟨_, (h.rMul_mem_span (x + y).2).1⟩ : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}) =
        ⟨_, (h.rMul_mem_span x.2).1⟩ + ⟨_, (h.rMul_mem_span y.2).1⟩ from
        Subtype.ext (add_rMul x.1 y.1 D.p),
      show (⟨_, h.rMul_vs_mem_span (x + y).2⟩ : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}) =
        ⟨_, h.rMul_vs_mem_span x.2⟩ + ⟨_, h.rMul_vs_mem_span y.2⟩ from
        Subtype.ext (add_rMul x.1 y.1 D.vs), map_add, map_add, add_rMul]
    abel
  have hFl : ∀ (a : N) (z : W), F ⟨lAct a z, lAct_mem z.2 a⟩ = lAct a (F z) := fun a z => by
    simp only [F]
    rw [show (⟨_, (h.rMul_mem_span (lAct_mem z.2 a)).1⟩ : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}) =
        lAct a ⟨_, (h.rMul_mem_span z.2).1⟩ from Subtype.ext (rMul_lAct a z.1 D.p),
      show (⟨_, h.rMul_vs_mem_span (lAct_mem z.2 a)⟩ : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}) =
        lAct a ⟨_, h.rMul_vs_mem_span z.2⟩ from Subtype.ext (rMul_lAct a z.1 D.vs),
      map_lAct_coe, map_lAct_coe, rMul_lAct]
    exact (smul_add _ _ _).symm
  have hFm : ∀ (z : W) (m : M), F ⟨rMul z m, rMul_mem z.2 m⟩ = rMul (F z) m := fun z m => by
    have h1 := (h.rMul_mem_span (rMul_mem z.2 m)).1
    have h2 := h.rMul_vs_mem_span (rMul_mem z.2 m)
    rw [rMul_rMul] at h1 h2
    have k1 := rMul_map_add f hf (h.rMul_mem_span z.2).1 (h.rMul_vs_mem_span z.2)
      (w := m * D.p) (by rw [mul_assoc, D.p_idem]) h1
    have k2 := rMul_map_add f hf (h.rMul_mem_span z.2).1 (h.rMul_vs_mem_span z.2)
      (w := m * D.vs) (by rw [mul_assoc, D.vs_p]) h2
    calc F ⟨rMul z m, rMul_mem z.2 m⟩
        = f ⟨_, h1⟩ + rMul (f ⟨_, h2⟩) D.v := by simp only [F, rMul_rMul]
      _ = rMul (F z) (m * D.p) + rMul (rMul (F z) (m * D.vs)) D.v := by rw [← k1, ← k2]
      _ = rMul (F z) m := by
        rw [rMul_rMul, mul_assoc, D.vs_v, ← rMul_add, mul_sub, mul_one, add_sub_cancel]
  refine ⟨{ toFun := F, map_add' := hFadd, map_smul' := fun e z => ?_ }, fun z => rfl⟩
  show F (e • z) = e • F z
  induction e using TensorProduct.induction_on with
  | zero =>
    rw [show (0 : ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • z = 0 from
        zero_smul (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) z,
      show (0 : ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • F z = 0 from
        zero_smul (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (F z)]
    have := hFadd 0 0
    rw [add_zero] at this
    simpa using this
  | tmul a m =>
    obtain ⟨m, rfl⟩ := op_surjective m
    rw [tmul_op_smul_top, ← hFm z m, ← hFl a ⟨_, rMul_mem z.2 m⟩]
    exact congrArg F (Subtype.ext (tmul_op_smul_top a m _))
  | add x y hx hy => rw [add_smul, add_smul, hFadd, hx, hy]

/-- **Rungs of the same degree generate isomorphic simple bimodules.** -/
theorem IsRung.nonempty_linearEquiv
    {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k)}
    {S' : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N l)}
    (hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S)
    (hS' : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S')
    (h : D.IsRung j η) (hη : η ∈ S) {η' : TensorPowerSucc N l} (h' : D.IsRung j η')
    (hη' : η' ∈ S') : Nonempty (S ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] S') := by
  obtain rfl := h.eq_span hS hη
  have := TwistedCorner.isSimpleModule_span h.1
  have := TwistedCorner.isSimpleModule_span h'.1
  obtain ⟨g⟩ := TwistedCorner.nonempty_linearEquiv
    (hasDegree_coe.1 h.1 : D.HasDegree j (⟨η, Submodule.mem_span_singleton_self η⟩ :
      Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η}))
    (hasDegree_coe.1 h'.1 : D.HasDegree j (⟨η', Submodule.mem_span_singleton_self η'⟩ :
      Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η'}))
  have hfix : ∀ a, rMul (g a : TensorPowerSucc N l) D.p = g a := fun a =>
    rMul_eq_self_of_mem_span D.p_comm h'.2 (g a).2
  obtain ⟨G, hG⟩ := h.exists_extension
    ((Submodule.subtype _).comp g.toLinearMap) hfix
  have hGmem : ∀ z, G z ∈ S' := fun z => by
    rw [hG]
    exact S'.add_mem (span_le_of_mem hη' (g _).2) (rMul_mem (span_le_of_mem hη' (g _).2) D.v)
  have hGη : G ⟨η, Submodule.mem_span_singleton_self η⟩ ≠ 0 := fun h1 => by
    have h2 := congrArg (fun x => rMul x D.p) h1
    simp only [hG, LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe, add_rMul,
      rMul_rMul, D.v_p, rMul_zero, add_zero, zero_rMul] at h2
    rw [hfix, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h2
    exact h.ne_zero (by rw [← h.2]; exact congrArg Subtype.val h2)
  have hker : LinearMap.ker G = ⊥ := by
    have hle := Submodule.map_subtype_le _ (LinearMap.ker G)
    rcases (isSimpleModule_iff_isAtom.1 hS).le_iff.1 hle with h0 | h0
    · exact Submodule.map_injective_of_injective (Submodule.injective_subtype _)
        (h0.trans (Submodule.map_bot _).symm)
    · have hη' : η ∈ Submodule.map (Submodule.subtype _) (LinearMap.ker G) := by
        rw [h0]; exact hη
      obtain ⟨z, hz, hzη⟩ := hη'
      refine absurd ?_ hGη
      rw [show (⟨η, Submodule.mem_span_singleton_self η⟩ :
        Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η}) = z from Subtype.ext hzη.symm]
      exact hz
  have hran : LinearMap.range G = S' := by
    refine ((isSimpleModule_iff_isAtom.1 hS').le_iff.1 (?_ : LinearMap.range G ≤ S')).resolve_left
      fun h0 => hGη ((Submodule.mem_bot _).1 (h0 ▸ LinearMap.mem_range_self G _))
    rintro _ ⟨z, rfl⟩
    exact hGmem z
  have hinj : Function.Injective G := fun x y hxy => by
    let d : Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) {η} :=
      ⟨x.1 - y.1, sub_mem x.2 y.2⟩
    have hsum : d + y = x := Subtype.ext (sub_add_cancel x.1 y.1)
    have h1 : G d + G y = G y := by rw [← map_add, hsum, hxy]
    have h2 : d ∈ LinearMap.ker G := add_eq_right.1 h1
    rw [hker, Submodule.mem_bot] at h2
    exact Subtype.ext (sub_eq_zero.1 (congrArg Subtype.val h2))
  exact ⟨(LinearEquiv.ofInjective G hinj).trans
    (LinearEquiv.ofEq _ _ hran)⟩

/-- **The degree of a rung is an invariant of the bimodule.** -/
theorem IsRung.eq_of_linearEquiv
    {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k)}
    {S' : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N l)}
    (hS' : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S')
    (g : S ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] S')
    (h : D.IsRung j η) (hη : η ∈ S) {j' : ℤ} {η' : TensorPowerSucc N l} (h' : D.IsRung j' η')
    (hη' : η' ∈ S') : j = j' := by
  set ζ : TensorPowerSucc N l := (g ⟨η, hη⟩ : TensorPowerSucc N l)
  have hsmul : ∀ (a : N) (m : M), (g ⟨lAct a (rMul η m), lAct_mem (rMul_mem hη m) a⟩ :
      TensorPowerSucc N l) = lAct a (rMul ζ m) := fun a m => by
    rw [← tmul_op_smul_top a ⟨m, Algebra.mem_top⟩ ζ]
    refine Eq.trans ?_ (congrArg Subtype.val
      (map_smul g (a ⊗ₜ[ℂ] op (⟨m, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M))) ⟨η, hη⟩))
    exact congrArg (fun z : S => (g z : TensorPowerSucc N l))
      (Subtype.ext (tmul_op_smul_top a ⟨m, Algebra.mem_top⟩ η).symm)
  have hr : ∀ m, (g ⟨rMul η m, rMul_mem hη m⟩ : TensorPowerSucc N l) = rMul ζ m := fun m => by
    simpa using hsmul 1 m
  have hl : ∀ a : N, (g ⟨lAct a η, lAct_mem hη a⟩ : TensorPowerSucc N l) = lAct a ζ := fun a => by
    simpa using hsmul a 1
  have hne : ζ ≠ 0 := fun h0 => h.ne_zero (congrArg Subtype.val
    (g.map_eq_zero_iff.1 (Subtype.ext h0) : (⟨η, hη⟩ : S) = 0))
  have hζ : D.IsRung j ζ := by
    refine ⟨?_, ?_⟩
    · cases j with
      | ofNat n =>
        refine ⟨hne, ?_, fun a => ?_⟩
        · rw [← hl]; simp only [h.1.2.1]; rfl
        · rw [rAct_eq_rMul, ← hr, ← hl]; simp only [← rAct_eq_rMul, h.1.2.2]
      | negSucc n =>
        refine ⟨hne, ?_, fun a => ?_⟩
        · rw [rAct_eq_rMul, ← hr]; simp only [← rAct_eq_rMul, h.1.2.1]; rfl
        · rw [rAct_eq_rMul, ← hr, ← hl]; simp only [← rAct_eq_rMul, h.1.2.2]
    · rw [← hr]; simp only [h.2]; rfl
  have hspan := h'.eq_span hS' hη'
  have hζA := (h'.rMul_mem_span (z := ζ) (by rw [← hspan]; exact (g ⟨η, hη⟩).2)).1
  rw [hζ.2] at hζA
  have := TwistedCorner.isSimpleModule_span h'.1
  exact degree_unique
    (hasDegree_coe.1 hζ.1 : D.HasDegree j
      (⟨ζ, hζA⟩ : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η'}))
    (hasDegree_coe.1 h'.1 : D.HasDegree j'
      (⟨η', Submodule.mem_span_singleton_self η'⟩ : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {η'}))

end TwistedCorner

end SmallIndexSubfactors
