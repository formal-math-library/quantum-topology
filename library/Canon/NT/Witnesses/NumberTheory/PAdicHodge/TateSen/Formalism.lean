import Canon.NumberTheory.PAdicHodge.TateSen.Formalism
import Canon.NumberTheory.PAdicHodge.TateSen.Formalism.Sanity

open Filter Topology Pointwise TateSen

namespace NT.Witnesses.NumberTheory.PAdicHodge.TateSen.Formalism

attribute [local instance] TateSen.shiftAction

/-- The constant functions `ℚ_3 ⊆ ℚ_3^{ℤ/3}`, as a `ℤ_3`-subalgebra. -/
def constSubalgebra : Subalgebra ℤ_[3] (ZMod 3 → ℚ_[3]) where
  carrier := {f | ∀ i, f i = f 0}
  mul_mem' {a b} ha hb i := by
    show a i * b i = a 0 * b 0
    rw [ha i, hb i]
  add_mem' {a b} ha hb i := by
    show a i + b i = a 0 + b 0
    rw [ha i, hb i]
  algebraMap_mem' _ _ := rfl

/-- Membership in the constants. -/
theorem mem_constSubalgebra (f : ZMod 3 → ℚ_[3]) : f ∈ constSubalgebra ↔ ∀ i, f i = f 0 :=
  Iff.rfl

/-- The normalized trace `R(f) = 3⁻¹ Σ_i f(i)` of `ℚ_3^{ℤ/3}/ℚ_3`, a constant. -/
noncomputable def avgThree (f : ZMod 3 → ℚ_[3]) : ZMod 3 → ℚ_[3] :=
  fun _ => (3 : ℚ_[3])⁻¹ * ∑ i, f i

/-- `R(f)` is constant. -/
theorem avgThree_mem (f : ZMod 3 → ℚ_[3]) : avgThree f ∈ constSubalgebra := fun _ => rfl

/-- `R` is a section: `R(a) = a` for `a` constant. -/
theorem avgThree_of_mem {a : ZMod 3 → ℚ_[3]} (ha : a ∈ constSubalgebra) : avgThree a = a := by
  funext i
  have hs : ∑ j, a j = 3 * a 0 := by
    rw [Finset.sum_congr rfl fun j _ => ha j, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    norm_num
  rw [avgThree, hs, ha i, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

/-- `R` is linear over the constants. -/
theorem avgThree_linear {a : ZMod 3 → ℚ_[3]} (ha : a ∈ constSubalgebra)
    (x y : ZMod 3 → ℚ_[3]) : avgThree (a * x + y) = a * avgThree x + avgThree y := by
  funext i
  have hs : ∑ j, a j * x j = a 0 * ∑ j, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ha j]
  simp only [avgThree, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib, hs, ha i]
  ring

/-- `g(R f) = R(g f)`. -/
theorem smul_avgThree (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) :
    g • avgThree f = avgThree (g • f) := by
  funext i
  rw [shiftAction_apply]
  simp only [avgThree, shiftAction_apply]
  congr 1
  exact (Equiv.sum_comp (Equiv.subRight (PadicInt.toZMod (Multiplicative.toAdd g))) f).symm

/-- `g(Λ_{H,0}) = Λ_{H,0}`: the constants are stable under the shift. -/
theorem smul_mem_constSubalgebra_iff (g : Multiplicative ℤ_[3]) (f : ZMod 3 → ℚ_[3]) :
    g • f ∈ constSubalgebra ↔ f ∈ constSubalgebra := by
  set c := PadicInt.toZMod (Multiplicative.toAdd g)
  simp only [mem_constSubalgebra, shiftAction_apply]
  constructor
  · intro h i
    have h1 := h (i + c)
    have h2 := h c
    rw [add_sub_cancel_right] at h1
    rw [sub_self] at h2
    rw [h1, h2]
  · intro h i
    exact (h _).trans (h _).symm

/-- The constants are fixed by `G₀`. -/
theorem smul_eq_of_mem_constSubalgebra {f : ZMod 3 → ℚ_[3]} (hf : f ∈ constSubalgebra)
    (g : Multiplicative ℤ_[3]) : g • f = f := by
  funext i
  rw [shiftAction_apply, hf, hf i]

/-- A sum has valuation at least the least valuation of its terms. -/
theorem le_padicV_sum {c : WithTop ℝ} (f : ZMod 3 → ℚ_[3]) (h : ∀ i, c ≤ padicV 3 (f i)) :
    c ≤ padicV 3 (∑ i, f i) := by
  let _ := trivialAction 3
  induction (Finset.univ : Finset (ZMod 3)) using Finset.induction_on with
  | empty =>
    simp [padicV]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (le_min (h j) ih).trans ((padicValuedAlgebra 3).v_add _ _)

/-- `v_3(3) = 1`. -/
theorem padicV_three : padicV 3 ((3 : ℕ) : ℚ_[3]) = 1 := by
  rw [padicV_of_ne 3 (by norm_num), Padic.valuation_p]
  simp

/-- (TS2)(4) for `R`: `v(R f) ≥ v(f) - 1`. -/
theorem shiftV_le_avgThree (f : ZMod 3 → ℚ_[3]) : shiftV f ≤ shiftV (avgThree f) + 1 := by
  let _ := trivialAction 3
  have h1 := le_padicV_sum f (shiftV_le f)
  have e : ∑ i, f i = ((3 : ℕ) : ℚ_[3]) * ((3 : ℚ_[3])⁻¹ * ∑ i, f i) := by
    rw [← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  have hp3 : ∀ x : ℚ_[3], padicV 3 (((3 : ℕ) : ℚ_[3]) * x) =
      padicV 3 ((3 : ℕ) : ℚ_[3]) + padicV 3 x := (padicValuedAlgebra 3).v_p.2
  rw [e, hp3, padicV_three] at h1
  rw [show avgThree f = fun _ => (3 : ℚ_[3])⁻¹ * ∑ i, f i from rfl, shiftV_const, add_comm]
  exact h1

/-- An element of valuation `≥ C` for every `C` is `0`. -/
theorem eq_zero_of_forall_le_padicV {x : ℚ_[3]} (h : ∀ C : ℝ, (C : WithTop ℝ) ≤ padicV 3 x) :
    x = 0 := by
  let _ := trivialAction 3
  refine ((padicValuedAlgebra 3).v_eq_top_iff x).1 ?_
  change padicV 3 x = ⊤
  generalize padicV 3 x = w at h
  induction w with
  | top => rfl
  | coe r => exact absurd (WithTop.coe_le_coe.1 (h (r + 1))) (by linarith)

/-- The constants are `v`-closed in `ℚ_3^{ℤ/3}`. -/
theorem mem_constSubalgebra_of_approx {x : ZMod 3 → ℚ_[3]}
    (hx : ∀ C : ℝ, ∃ y ∈ constSubalgebra, (C : WithTop ℝ) ≤ shiftV (x - y)) :
    x ∈ constSubalgebra := by
  let _ := trivialAction 3
  intro i
  refine sub_eq_zero.1 (eq_zero_of_forall_le_padicV fun C => ?_)
  obtain ⟨y, hy, hC⟩ := hx C
  have e : x i - x 0 = (x - y) i + -((x - y) 0) := by
    simp only [Pi.sub_apply, hy i]
    ring
  rw [e]
  refine le_trans ?_ ((padicValuedAlgebra 3).v_add _ _)
  rw [(padicValuedAlgebra 3).v_neg]
  exact le_min (hC.trans (shiftV_le _ i)) (hC.trans (shiftV_le _ 0))

/-- Tate's normalized traces for the split `ℤ/3`-extension `Λ̃ = ℚ_3^{ℤ/3}` of `ℚ_3`, on which
`Γ ≅ ℤ_3` acts through `Γ/Γ_1 = ℤ/3` by cyclic shift (`valuedAlgebraShiftThree`): `c₂ = 1`,
`n(H) = 0`; `Λ_{H,0} = ℚ_3 = Λ̃^{Γ}` (the constants) with `R_{H,0} = 3⁻¹ Tr_{Λ̃/ℚ_3}` (the average
of the coordinates, `v(R x) ≥ v(x) - 1`); and for `n ≥ 1`, where `Γ_n = 3^n ℤ_3` acts trivially,
`Λ_{H,n} = Λ̃^H` with `R_{H,n} = id` — the finite-level form `R_n = p^{-(m-n)} Tr_{L_m/L_n}` of
Tate's traces (Brinon–Conrad §14.1, pp. 237–238), with `L_0 = ℚ_3`, `L_n = Λ̃` for `n ≥ 1`. Not the
identity traces: `X_{⊥,0} = {f : Σ_i f(i) = 0} ≠ 0` (`tateTracesThree_ker_ne`). It satisfies (TS2)
(`tateTracesThree_isTS2`), its Remark 14.1.8 form and (TS3) (`tateTracesThree_ts3`).
Catalogue: nt-def-tate-sen-axiom-ts2. -/
noncomputable def tateTracesThree :
    NormalizedTraces (Multiplicative ℤ_[3]) ℤ_[3] (ZMod 3 → ℚ_[3]) where
  c₂ := 1
  threshold _ := 0
  level H n := if n = 0 then constSubalgebra else fixedSubalgebra H
  trace _ n := if n = 0 then avgThree else id

/-- `R_{H,0}` is the average of the coordinates. -/
theorem tateTracesThree_trace_zero (H : Subgroup (Multiplicative ℤ_[3])) :
    tateTracesThree.trace H 0 = avgThree :=
  rfl

/-- `R_{⊥,0}` is not the identity: `R(δ_0) = 1/3 ≠ δ_0`, so `X_{⊥,0} ∋ δ_0 - δ_1` is non-zero.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem tateTracesThree_ker_ne :
    (Pi.single 0 1 - Pi.single 1 1 : ZMod 3 → ℚ_[3]) ∈ tateTracesThree.ker ⊥ 0 ∧
      (Pi.single 0 1 - Pi.single 1 1 : ZMod 3 → ℚ_[3]) ≠ 0 := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩
  · rw [show h = 1 from Subtype.ext (Subgroup.mem_bot.1 h.2)]
    exact one_smul _ _
  · rw [tateTracesThree_trace_zero]
    funext i
    simp [avgThree, Finset.sum_sub_distrib]
  · have := congr_fun h 0
    simp at this

/-- `tateTracesThree` satisfies the laws of (TS2) for every admissible class.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem tateTracesThree_laws (adm : Subgroup (Multiplicative ℤ_[3]) → Prop) :
    tateTracesThree.Laws valuedAlgebraShiftThree adm := by
  have hid := idTraces_laws (A := ℤ_[3]) valuedAlgebraShiftThree adm
  refine ⟨one_pos, fun H hH => ⟨fun m _ n _ hmn => ?_, fun x _ C => ?_, fun n _ => ?_⟩⟩
  · change (if m = 0 then constSubalgebra else fixedSubalgebra H) ≤
      (if n = 0 then constSubalgebra else fixedSubalgebra H)
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · rw [if_pos hm, if_pos hn]
      · rw [if_pos hm, if_neg hn]
        exact fun f hf h => smul_eq_of_mem_constSubalgebra hf h
    · rw [if_neg hm, if_neg (by omega)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change (C : WithTop ℝ) ≤ shiftV ((if n = 0 then avgThree else id) x - x)
    rw [if_neg (by omega), id, sub_self, le_shiftV_iff]
    intro i
    simp [padicV]
  by_cases hn : n = 0
  · subst hn
    change (constSubalgebra : Set (ZMod 3 → ℚ_[3])) ⊆ _ ∧ _
    refine ⟨fun f hf h => smul_eq_of_mem_constSubalgebra hf h, fun x hx =>
      mem_constSubalgebra_of_approx hx, fun H₂ _ _ _ => ⟨le_rfl, fun _ _ => rfl⟩,
      fun x _ => ⟨avgThree_mem x, shiftV_le_avgThree x⟩, fun a ha => avgThree_of_mem ha,
      fun a ha x _ y _ => avgThree_linear ha x y⟩
  · have hl : ∀ H', tateTracesThree.level H' n = (idTraces (A := ℤ_[3])).level H' n :=
      fun _ => if_neg hn
    have ht : ∀ H', tateTracesThree.trace H' n = (idTraces (A := ℤ_[3])).trace H' n :=
      fun _ => if_neg hn
    simp only [hl, ht]
    exact (hid.2 H hH).2.2 n (Nat.zero_le n)

/-- `tateTracesThree` satisfies (TS2)(3) in the conjugation form of Remark 14.1.8.
Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem tateTracesThree_isEquivariantConj (adm : Subgroup (Multiplicative ℤ_[3]) → Prop) :
    tateTracesThree.IsEquivariantConj adm := by
  intro H _ g n _ x
  by_cases hn : n = 0
  · subst hn
    exact ⟨smul_mem_constSubalgebra_iff g x, fun _ => smul_avgThree g x⟩
  · change (g • x ∈ (if n = 0 then constSubalgebra else fixedSubalgebra _) ↔
      x ∈ (if n = 0 then constSubalgebra else fixedSubalgebra H)) ∧
      (_ → g • (if n = 0 then avgThree else id) x = (if n = 0 then avgThree else id) (g • x))
    rw [if_neg hn, if_neg hn, if_neg hn]
    exact ⟨smul_mem_fixedPoints_conj_iff g H x, fun _ => rfl⟩

/-- `tateTracesThree` satisfies (TS2) in the form of Remark 14.1.8, for every Input 1 on
`(ℤ_3, ℤ_3)`. Catalogue: nt-def-generalized-form-of-axiom-ts2-3-for-non-normal-h-g. -/
theorem tateTracesThree_isTS2Gen (D : GroupData 3 (Multiplicative ℤ_[3]) ℤ_[3]) :
    tateTracesThree.IsTS2Gen D valuedAlgebraShiftThree :=
  ⟨tateTracesThree_laws _, tateTracesThree_isEquivariantConj _⟩

/-- `tateTracesThree` satisfies Axiom (TS2) over the cyclotomic Input 1 `groupDataThree` and the
shift Input 2 `valuedAlgebraShiftThree`.
Catalogue: nt-def-tate-sen-axiom-ts2. -/
theorem tateTracesThree_isTS2 :
    tateTracesThree.IsTS2 groupDataThree valuedAlgebraShiftThree :=
  (tateTracesThree_isTS2Gen groupDataThree).isTS2

/-- `tateTracesThree` satisfies Axiom (TS3) (`n(G) ≥ 1`, where `X_{H,n} = 0`).
Catalogue: nt-def-tate-sen-axiom-ts3. -/
theorem tateTracesThree_ts3 (D : GroupData 3 (Multiplicative ℤ_[3]) ℤ_[3]) :
    tateTracesThree.TS3 D valuedAlgebraShiftThree := by
  refine ⟨1, one_pos, fun G _ _ =>
    ⟨max (D.n₁ G) 1, max_le (le_max_left _ _) (Nat.zero_le _), fun n hn γ _ => ?_⟩⟩
  have hn0 : n ≠ 0 := by have := le_max_right (D.n₁ G) 1; omega
  have hker : tateTracesThree.ker (G ⊓ D.H₀) n = {0} := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      change (if n = 0 then avgThree else id) x = 0 at hx
      rwa [if_neg hn0] at hx
    · rintro rfl
      exact ⟨fun _ => smul_zero _, by
        change (if n = 0 then avgThree else id) 0 = 0
        rw [if_neg hn0]; rfl⟩
  rw [hker]
  refine ⟨⟨fun x hx => ?_, fun x hx y hy _ => ?_, fun y hy => ⟨0, rfl, ?_⟩⟩, fun x hx => ?_⟩
  · rw [Set.mem_singleton_iff.1 hx]
    simp
  · rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy]
  · rw [Set.mem_singleton_iff.1 hy]
    simp
  · rw [Set.mem_singleton_iff.1 hx, smul_zero, sub_zero,
      ((valuedAlgebraShiftThree).v_eq_top_iff 0).2 rfl]
    exact le_top

end NT.Witnesses.NumberTheory.PAdicHodge.TateSen.Formalism
