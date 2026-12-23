/-
Transitivity of the twist flows on the irreducible tuples with one product of commutators.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.HandleTransitive

/-!
# Twist flows join the irreducible tuples with one product of commutators

The flows along the curves joining two consecutive handles move the commutators of the handles:
when both commutators are not `1` the first one can be moved to any element, the product being
kept.  A tuple with two non-commuting entries is joined to one all of whose handles have
commutators other than `1`.  With the transitivity on single handles this joins any two tuples
with non-commuting entries and the same product of commutators.

## Main statements

* `SU2Rep.exists_twistReach_handle_eq`: the commutator of a handle can be moved to any element.
* `SU2Rep.exists_twistReach_forall_handle_ne_one`: all commutators can be made different from `1`.
* `SU2Rep.twistReach_of_relator_eq`: the twist flows are transitive.
-/

open Matrix WittenVolume
open scoped ComplexConjugate

noncomputable section

namespace SU2Rep

variable {g : ℕ}

/-- For every `c` and every `δ` which is not `±1` some `b` has, with `c b`, trace zero, and
neither `b` commutes with `δ`. -/
theorem exists_halfTrace_eq_zero_not_commute (c : (specialUnitaryGroup (Fin 2) ℂ))
    {δ : (specialUnitaryGroup (Fin 2) ℂ)} (hδ : δ.1 ≠ 1 ∧ δ.1 ≠ -1) :
    (∃ b : (specialUnitaryGroup (Fin 2) ℂ), halfTrace b = 0 ∧ halfTrace (c * b) = 0 ∧ ¬ Commute b
    δ) ∧
      ∃ b : (specialUnitaryGroup (Fin 2) ℂ), halfTrace b = 0 ∧ halfTrace (c * b) = 0 ∧ ¬ Commute
      (c * b) δ := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag c
  set w := upperEigenvalue c
  set u₁ := su2Mk 0 1 (by simp)
  set u₂ := su2Mk 0 Complex.I (by simp)
  have hc : c = k⁻¹ * su2Diag w (normSq_upperEigenvalue c) * k := by rw [← hk]; group
  have hmul : ∀ u : (specialUnitaryGroup (Fin 2) ℂ), c * (k⁻¹ * u * k) =
      k⁻¹ * (su2Diag w (normSq_upperEigenvalue c) * u) * k := fun u =>
    (congrArg (· * (k⁻¹ * u * k)) hc).trans (by group)
  have hz : ∀ u : (specialUnitaryGroup (Fin 2) ℂ), u.1 0 0 = 0 →
      halfTrace (k⁻¹ * u * k) = 0 ∧ halfTrace (c * (k⁻¹ * u * k)) = 0 := fun u hu => by
    refine ⟨?_, ?_⟩
    · have := halfTrace_conj k⁻¹ u
      rw [inv_inv] at this
      rw [this, halfTrace, hu, Complex.zero_re]
    · have := halfTrace_conj k⁻¹ (su2Diag w (normSq_upperEigenvalue c) * u)
      rw [inv_inv] at this
      rw [hmul, this, halfTrace_su2Diag_mul, hu, Complex.zero_re, Complex.zero_im, mul_zero,
        mul_zero, sub_zero]
  have hnc : ∀ A B : (specialUnitaryGroup (Fin 2) ℂ), ¬ Commute A B → ¬ Commute (k⁻¹ * A * k)
    (k⁻¹ * B * k) := by
    intro A B h hh
    apply h
    rw [commute_iff_eq] at hh ⊢
    calc A * B = k * (k⁻¹ * A * k * (k⁻¹ * B * k)) * k⁻¹ := by group
      _ = k * (k⁻¹ * B * k * (k⁻¹ * A * k)) * k⁻¹ := by rw [hh]
      _ = B * A := by group
  have h12 : ¬ Commute u₁ u₂ := fun h => by
    have h00 := congrFun (congrFun (congrArg Subtype.val h.eq) 0) 0
    simp [u₁, u₂, su2Mk, Complex.ext_iff] at h00
    norm_num at h00
  have h12' : ¬ Commute (su2Diag w (normSq_upperEigenvalue c) * u₁)
      (su2Diag w (normSq_upperEigenvalue c) * u₂) := fun h => by
    have h00 := congrFun (congrFun (congrArg Subtype.val h.eq) 0) 0
    have hw : w * conj w = 1 := by
      rw [Complex.mul_conj, normSq_upperEigenvalue, Complex.ofReal_one]
    simp [u₁, u₂, su2Mk, su2Diag] at h00
    have h2 : (2 * Complex.I : ℂ) = 0 := by
      linear_combination h00 - (2 * Complex.I) * hw
    simp at h2
  constructor
  · by_contra hcon
    push Not at hcon
    have e₁ := hcon _ (hz u₁ (by simp [u₁, su2Mk])).1 (hz u₁ (by simp [u₁, su2Mk])).2
    have e₂ := hcon _ (hz u₂ (by simp [u₂, su2Mk])).1 (hz u₂ (by simp [u₂, su2Mk])).2
    exact hnc _ _ h12 (commute_of_commute_noncentral hδ e₁ e₂)
  · by_contra hcon
    push Not at hcon
    have e₁ := hcon _ (hz u₁ (by simp [u₁, su2Mk])).1 (hz u₁ (by simp [u₁, su2Mk])).2
    have e₂ := hcon _ (hz u₂ (by simp [u₂, su2Mk])).1 (hz u₂ (by simp [u₂, su2Mk])).2
    rw [hmul] at e₁ e₂
    exact hnc _ _ h12' (commute_of_commute_noncentral hδ e₁ e₂)

/-- If `γ` and `b` do not commute, the conjugates of `b` by the centraliser of `γ` avoid `b` and
any other given element. -/
theorem exists_commute_conj_ne {γ b : (specialUnitaryGroup (Fin 2) ℂ)} (h : ¬ Commute γ b)
    (v : (specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ u : (specialUnitaryGroup (Fin 2) ℂ), Commute u γ ∧ u * b * u⁻¹ ≠ b ∧ u * b * u⁻¹ ≠ v := by
  have hγ := noncentral_of_not_commute h
  obtain ⟨τ, hτ⟩ := exists_twistPower_eq hγ (Commute.refl γ)
  set r := twistPower (τ / 2) γ
  have hr : Commute r γ := commute_twistPower _ _
  have hrr : r * r = γ := by rw [← twistPower_add, add_halves, hτ]
  have key : ∀ u : (specialUnitaryGroup (Fin 2) ℂ), u.1 ≠ 1 ∧ u.1 ≠ -1 → Commute u γ → ¬ Commute u
    b := fun u hu huγ hub =>
    h (commute_of_commute_noncentral hu huγ.symm hub.symm)
  have hrn : r.1 ≠ 1 ∧ r.1 ≠ -1 := by
    have e : γ.1 = r.1 * r.1 := congrArg Subtype.val hrr.symm
    constructor <;> intro he <;> exact hγ.1 (by rw [e, he]; simp)
  have h1 : γ * b * γ⁻¹ ≠ b := fun e =>
    h (by rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]; exact e)
  have h2 : r * b * r⁻¹ ≠ b := fun e =>
    key r hrn hr (by rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]; exact e)
  have h3 : γ * b * γ⁻¹ ≠ r * b * r⁻¹ := fun e => by
    refine key r hrn hr ?_
    rw [commute_iff_eq]
    calc r * b = r⁻¹ * (r * r * b * (r * r)⁻¹) * r * r := by group
      _ = r⁻¹ * (r * b * r⁻¹) * r * r := by rw [hrr, e]
      _ = b * r := by group
  by_cases hv : γ * b * γ⁻¹ = v
  · exact ⟨r, hr, h2, fun e => h3 (hv.trans e.symm)⟩
  · exact ⟨γ, Commute.refl γ, h1, hv⟩

/-- The commutator of the first handle of a joining curve after a twist along it. -/
theorem handle_twistMove_fst {i j : Fin g} (hij : (j : ℕ) = i + 1)
    (h : (specialUnitaryGroup (Fin 2) ℂ))
    (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) :
    handle (twistMove (.mix i j hij) h x) i =
      x (i, 0) * x (i, 1) * (x (i, 0))⁻¹ * (h * (x (i, 1))⁻¹ * h⁻¹) := by
  have hne : i ≠ j := TwistCurve.ne_of_mix hij
  simp only [handle, twistMove, Function.update_apply, Prod.mk.injEq, hne,
    and_false, and_true, if_false, if_true, zero_ne_one, one_ne_zero]
  group

/-- The two commutators of a joining curve after a twist by an element commuting with it. -/
theorem handle_twistMove_snd {i j : Fin g} (hij : (j : ℕ) = i + 1)
    {h : (specialUnitaryGroup (Fin 2) ℂ)}
    {x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)} (hc : Commute h (mixValue i j x)) :
    handle (twistMove (.mix i j hij) h x) j =
      (handle (twistMove (.mix i j hij) h x) i)⁻¹ * (handle x i * handle x j) := by
  rw [← handle_mul_handle_twistMove hij hc, inv_mul_cancel_left]

/-- A twist along a joining curve changes no entry outside its two handles. -/
theorem twistMove_mix_apply {i j : Fin g} (hij : (j : ℕ) = i + 1)
    (h : (specialUnitaryGroup (Fin 2) ℂ))
    (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) {k : Fin g} (hki : k ≠ i) (hkj : k ≠ j)
    (r : Fin 2) :
    twistMove (.mix i j hij) h x (k, r) = x (k, r) := by
  simp [twistMove, hki, hkj]

/-- A replaced handle leaves the other entries. -/
theorem setHandle_apply_of_ne (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) {i k : Fin g}
    (a b : (specialUnitaryGroup (Fin 2) ℂ)) (h : k ≠ i)
    (r : Fin 2) : setHandle x i a b (k, r) = x (k, r) := by
  simp [setHandle, h]

/-- When two consecutive commutators are not `1`, the first can be moved to any element, with
their product and the other commutators kept. -/
theorem exists_twistReach_handle_eq (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ))
    {i j : Fin g}
    (hij : (j : ℕ) = i + 1) (hi : handle x i ≠ 1) (hj : handle x j ≠ 1)
    (c' : (specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ y, TwistReach x y ∧ handle y i = c' ∧ handle y j = c'⁻¹ * (handle x i * handle x j) ∧
      ∀ k, k ≠ i → k ≠ j → handle y k = handle x k := by
  rcases eq_or_ne c' (handle x i) with rfl | hne
  · exact ⟨x, TwistReach.refl x, rfl, by group, fun _ _ _ => rfl⟩
  have hij' : i ≠ j := TwistCurve.ne_of_mix hij
  set c := handle x i
  set c₂ := handle x j
  obtain ⟨b, hb, hcb, heb⟩ := exists_halfTrace_eq_zero c (c'⁻¹ * c)
  obtain ⟨a, ha⟩ := exists_conj_eq_of_halfTrace_eq (hb.trans hcb.symm)
  have he' : halfTrace b⁻¹ = halfTrace ((c * b)⁻¹ * c') := by
    rw [halfTrace_inv, hb, ← halfTrace_inv ((c * b)⁻¹ * c'), ← heb]
    exact congrArg halfTrace (by group)
  obtain ⟨h₀, hh₀⟩ := exists_conj_eq_of_halfTrace_eq he'
  obtain ⟨k, hk, hkt⟩ := exists_commute_halfTrace_eq b (c₂⁻¹ * b * h₀) (b * h₀)
  set h := h₀ * k with hh
  set B := b * h with hB
  have hkt' : halfTrace (c₂⁻¹ * B) = halfTrace B := by
    rw [show c₂⁻¹ * B = c₂⁻¹ * b * h₀ * k by rw [hB, hh]; group, hkt, hB, hh, mul_assoc]
  obtain ⟨a₂, ha₂⟩ := exists_conj_eq_of_halfTrace_eq hkt'
  have hconj : h * b⁻¹ * h⁻¹ = (c * b)⁻¹ * c' := by
    calc h * b⁻¹ * h⁻¹ = h₀ * (k * b⁻¹ * k⁻¹) * h₀⁻¹ := by rw [hh]; group
      _ = h₀ * b⁻¹ * h₀⁻¹ := by rw [hk.inv_right.eq, mul_inv_cancel_right]
      _ = _ := hh₀
  set x₁ := setHandle x i a b
  set x₂ := setHandle x₁ j a₂ (c₂⁻¹ * B)
  have r₁ : TwistReach x x₁ := twistReach_setHandle x i hi (by rw [ha]; simp only [c]; group)
  have hc₂ : handle x₁ j = c₂ := handle_setHandle_of_ne x a b hij'.symm
  have r₂ : TwistReach x₁ x₂ :=
    twistReach_setHandle x₁ j (hc₂.symm ▸ hj) (by rw [hc₂, ha₂]; group)
  have e00 : x₂ (i, 0) = a := by simp [x₂, x₁, setHandle, hij']
  have e01 : x₂ (i, 1) = b := by simp [x₂, x₁, setHandle, hij']
  have e10 : x₂ (j, 0) = a₂ := by simp [x₂, setHandle]
  have e11 : x₂ (j, 1) = c₂⁻¹ * B := by simp [x₂, setHandle]
  have hγ : mixValue i j x₂ = h := by
    rw [mixValue, e01, e10, e11, ha₂, hB, inv_mul_cancel_left]
  have hn : h.1 ≠ 1 ∧ h.1 ≠ -1 := by
    by_contra hn
    apply hne
    rw [(commute_of_central hn b⁻¹).eq, mul_inv_cancel_right, eq_inv_mul_iff_mul_eq,
      mul_inv_cancel_right] at hconj
    exact hconj.symm
  have hγn : (curveValue (.mix i j hij) x₂).1 ≠ 1 ∧ (curveValue (.mix i j hij) x₂).1 ≠ -1 := by
    show (mixValue i j x₂).1 ≠ 1 ∧ (mixValue i j x₂).1 ≠ -1
    rwa [hγ]
  have hcm : Commute h (mixValue i j x₂) := by rw [hγ]
  have h1 : handle x₂ i = c := by
    show x₂ (i, 0) * x₂ (i, 1) * (x₂ (i, 0))⁻¹ * (x₂ (i, 1))⁻¹ = c
    rw [e00, e01, ha]
    group
  have h2 : handle x₂ j = c₂ := by
    show x₂ (j, 0) * x₂ (j, 1) * (x₂ (j, 0))⁻¹ * (x₂ (j, 1))⁻¹ = c₂
    rw [e10, e11, ha₂]
    group
  have hy : handle (twistMove (.mix i j hij) h x₂) i = c' := by
    rw [handle_twistMove_fst, e00, e01, ha, hconj, mul_inv_cancel_left]
  refine ⟨twistMove (.mix i j hij) h x₂,
    (r₁.trans r₂).trans (twistReach_twistMove _ hγn hcm), hy, ?_, ?_⟩
  · rw [handle_twistMove_snd hij hcm, hy, h1, h2]
  · intro m hmi hmj
    rw [handle_twistMove_of_ne hij h x₂ hmi hmj, handle_setHandle_of_ne x₁ _ _ hmj,
      handle_setHandle_of_ne x _ _ hmi]

/-- Twisting a commuting handle along its first curve makes its second entry differ from `±1`,
as soon as one of its entries does, and keeps all commutators. -/
theorem exists_twistReach_second_noncentral (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ))
    (i : Fin g)
    (hi : handle x i = 1) {r : Fin 2} (hr : (x (i, r)).1 ≠ 1 ∧ (x (i, r)).1 ≠ -1) :
    ∃ y, TwistReach x y ∧ handle y = handle x ∧ (∀ k, k ≠ i → ∀ s, y (k, s) = x (k, s)) ∧
      ((y (i, 1)).1 ≠ 1 ∧ (y (i, 1)).1 ≠ -1) ∧ Commute (y (i, 1)) (x (i, r)) := by
  have hc : Commute (x (i, 0)) (x (i, 1)) := commutator_eq_one_iff.1 hi
  by_cases hb : (x (i, 1)).1 ≠ 1 ∧ (x (i, 1)).1 ≠ -1
  · refine ⟨x, TwistReach.refl x, rfl, fun _ _ _ => rfl, hb, ?_⟩
    fin_cases r
    · exact hc.symm
    · exact Commute.refl _
  · fin_cases r
    swap
    · exact absurd hr hb
    set a := x (i, 0)
    have e : twistMove (.first i) a x = setHandle x i a (x (i, 1) * a⁻¹) := twistMove_first_eq x i _
    have hca : Commute (x (i, 1) * a⁻¹) a := hc.symm.mul_left (Commute.inv_left (Commute.refl a))
    refine ⟨twistMove (.first i) a x, twistReach_twistMove _ hr (Commute.refl a), ?_, ?_, ?_, ?_⟩
    · funext k
      rw [e]
      rcases eq_or_ne k i with rfl | hk
      · rw [handle_setHandle_self, hi]
        exact commutator_eq_one_iff.2 hca.symm
      · exact handle_setHandle_of_ne x _ _ hk
    · intro k hk s
      rw [e, setHandle_apply_of_ne x _ _ hk]
    · rw [e]
      simp only [setHandle, Function.update_self]
      by_contra hcen
      have hq : ∀ δ, Commute a δ := fun δ => by
        have h1 := (commute_of_central hcen δ).inv_left.mul_left (commute_of_central hb δ)
        rwa [show (x (i, 1) * a⁻¹)⁻¹ * x (i, 1) = a by group] at h1
      obtain ⟨⟨b, -, -, hbn⟩, -⟩ := exists_halfTrace_eq_zero_not_commute 1 hr
      exact hbn (hq b).symm
    · rw [e]
      simp only [setHandle, Function.update_self]
      exact hca

/-- If exactly one of two consecutive commutators is `1`, both can be made different from `1`,
keeping the other commutators. -/
theorem exists_twistReach_adjacent (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ))
    {i j : Fin g}
    (hij : (j : ℕ) = i + 1) (h : handle x i = 1 ↔ handle x j ≠ 1) :
    ∃ y, TwistReach x y ∧ handle y i ≠ 1 ∧ handle y j ≠ 1 ∧
      ∀ k, k ≠ i → k ≠ j → handle y k = handle x k := by
  have hij' : i ≠ j := TwistCurve.ne_of_mix hij
  rcases eq_or_ne (handle x j) 1 with hj | hj
  · -- the first commutator is not `1`, the second one is
    have hi : handle x i ≠ 1 := fun e => h.1 e hj
    clear h
    -- make one entry of the second handle differ from `±1`
    obtain ⟨x₁, r₁, hx₁i, hx₁j, hx₁, hn⟩ : ∃ x₁, TwistReach x x₁ ∧ handle x₁ i = handle x i ∧
        handle x₁ j = 1 ∧ (∀ k, k ≠ i → k ≠ j → handle x₁ k = handle x k) ∧
          ∃ r, (x₁ (j, r)).1 ≠ 1 ∧ (x₁ (j, r)).1 ≠ -1 := by
      by_cases hn : ∃ r, (x (j, r)).1 ≠ 1 ∧ (x (j, r)).1 ≠ -1
      · exact ⟨x, TwistReach.refl x, rfl, hj, fun _ _ _ => rfl, hn⟩
      simp only [not_exists] at hn
      have hb : ¬ Commute (x (i, 0)) (x (i, 1)) := fun e => hi (commutator_eq_one_iff.2 e)
      have hbn := noncentral_of_not_commute (fun e : Commute (x (i, 1)) _ => hb e.symm)
      have hB : x (j, 0) * x (j, 1) * (x (j, 0))⁻¹ = x (j, 1) := by
        rw [(commute_of_central (hn 0) _).eq, mul_inv_cancel_right]
      have hγ : mixValue i j x = (x (i, 1))⁻¹ * x (j, 1) := by rw [mixValue, hB]
      have hcm : Commute (x (i, 1)) (mixValue i j x) := by
        rw [hγ]
        exact (Commute.inv_right (Commute.refl _)).mul_right (commute_of_central (hn 1) _).symm
      have hγn : (mixValue i j x).1 ≠ 1 ∧ (mixValue i j x).1 ≠ -1 := by
        by_contra hcen
        apply hb
        have h1 := ((commute_of_central hcen (x (i, 0))).mul_left
          (commute_of_central (hn 1) (x (i, 0))).inv_left)
        rw [hγ, mul_inv_cancel_right] at h1
        exact (Commute.inv_left_iff.1 h1).symm
      set y := twistMove (.mix i j hij) (x (i, 1)) x with hy
      have hyi : handle y i = handle x i := by
        rw [hy, handle_twistMove_fst, handle]
        group
      refine ⟨y, twistReach_twistMove _ hγn hcm, hyi, ?_,
        fun k hki hkj => handle_twistMove_of_ne hij _ x hki hkj, 0, ?_⟩
      · rw [hy, handle_twistMove_snd hij hcm, ← hy, hyi, hj, mul_one, inv_mul_cancel]
      · have : y (j, 0) = x (i, 1) * x (j, 0) := by simp [hy, twistMove]
        rw [this]
        by_contra hcen
        apply hb
        have h1 := (commute_of_central hcen (x (i, 0))).mul_left
          (commute_of_central (hn 0) (x (i, 0))).inv_left
        rw [mul_inv_cancel_right] at h1
        exact h1.symm
    obtain ⟨r, hr⟩ := hn
    obtain ⟨x₂, r₂, hx₂, -, hbj, -⟩ := exists_twistReach_second_noncentral x₁ j hx₁j hr
    -- a suitable pair in the first handle
    set c := handle x i
    have hci : handle x₂ i = c := by rw [hx₂, hx₁i]
    obtain ⟨⟨b, hb, hcb, hbn⟩, -⟩ := exists_halfTrace_eq_zero_not_commute c hbj
    obtain ⟨a, ha⟩ := exists_conj_eq_of_halfTrace_eq (hb.trans hcb.symm)
    set x₃ := setHandle x₂ i a b
    have r₃ : TwistReach x₂ x₃ :=
      twistReach_setHandle x₂ i (hci.symm ▸ hi) (by rw [hci, ha]; group)
    have e00 : x₃ (i, 0) = a := by simp [x₃, setHandle]
    have e01 : x₃ (i, 1) = b := by simp [x₃, setHandle]
    have e1 : ∀ s, x₃ (j, s) = x₂ (j, s) := fun s => setHandle_apply_of_ne x₂ a b hij'.symm s
    have hB : x₃ (j, 0) * x₃ (j, 1) * (x₃ (j, 0))⁻¹ = x₃ (j, 1) := by
      have : Commute (x₂ (j, 0)) (x₂ (j, 1)) :=
        commutator_eq_one_iff.1 (show handle x₂ j = 1 by rw [hx₂, hx₁j])
      rw [e1, e1, this.eq, mul_inv_cancel_right]
    have hγ : mixValue i j x₃ = b⁻¹ * x₂ (j, 1) := by rw [mixValue, hB, e01, e1]
    have hnc : ¬ Commute (mixValue i j x₃) b⁻¹ := fun e => hbn <| by
      have h1 := (Commute.refl b).mul_left (Commute.inv_right_iff.1 e)
      rw [hγ, mul_inv_cancel_left] at h1
      exact h1.symm
    obtain ⟨u, hu, hu₁, hu₂⟩ := exists_commute_conj_ne hnc (c * b)⁻¹
    set y := twistMove (.mix i j hij) u x₃ with hy
    have hyi : handle y i = c * b * (u * b⁻¹ * u⁻¹) := by
      rw [hy, handle_twistMove_fst, e00, e01, ha]
    have hyk : ∀ k, k ≠ i → k ≠ j → handle y k = handle x k := fun k hki hkj => by
      rw [handle_twistMove_of_ne hij u x₃ hki hkj, handle_setHandle_of_ne x₂ _ _ hki, hx₂,
        hx₁ k hki hkj]
    refine ⟨y, ((r₁.trans r₂).trans r₃).trans (twistReach_twistMove _
      (noncentral_of_not_commute hnc) hu), ?_, ?_, hyk⟩
    · rw [hyi]
      exact fun e => hu₂ (eq_inv_of_mul_eq_one_right e)
    · rw [hy, handle_twistMove_snd hij hu, ← hy, hyi, Ne, mul_eq_one_iff_eq_inv, _root_.inv_inj,
        show handle x₃ i * handle x₃ j = c by
          rw [handle_setHandle_self, handle_setHandle_of_ne x₂ _ _ hij'.symm, hx₂, hx₁j, ha]
          group]
      intro e
      apply hu₁
      rw [mul_assoc, mul_eq_left] at e
      exact (eq_inv_of_mul_eq_one_right e)
  · -- the first commutator is `1`, the second one is not
    have hi : handle x i = 1 := h.2 hj
    clear h
    have hb : ¬ Commute (x (j, 0)) (x (j, 1)) := fun e => hj (commutator_eq_one_iff.2 e)
    have hBn : (x (j, 0) * x (j, 1) * (x (j, 0))⁻¹).1 ≠ 1 ∧
        (x (j, 0) * x (j, 1) * (x (j, 0))⁻¹).1 ≠ -1 := by
      refine noncentral_of_not_commute (δ := x (j, 0)) fun e => hb ?_
      rw [commute_iff_eq, inv_mul_cancel_right, ← mul_assoc, ← mul_assoc] at e
      rw [commute_iff_eq]
      have e' := congrArg (fun z => (x (j, 0))⁻¹ * z * x (j, 0)) e
      simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at e'
      exact e'.symm
    obtain ⟨x₁, r₁, hx₁i, hx₁j, hx₁, hn⟩ : ∃ x₁, TwistReach x x₁ ∧ handle x₁ i = 1 ∧
        handle x₁ j = handle x j ∧ (∀ k, k ≠ i → k ≠ j → handle x₁ k = handle x k) ∧
          ∃ r, (x₁ (i, r)).1 ≠ 1 ∧ (x₁ (i, r)).1 ≠ -1 := by
      by_cases hn : ∃ r, (x (i, r)).1 ≠ 1 ∧ (x (i, r)).1 ≠ -1
      · exact ⟨x, TwistReach.refl x, hi, rfl, fun _ _ _ => rfl, hn⟩
      simp only [not_exists] at hn
      set γ := mixValue i j x
      have hγn : γ.1 ≠ 1 ∧ γ.1 ≠ -1 := by
        by_contra hcen
        have hall : ∀ δ, Commute (x (j, 0) * x (j, 1) * (x (j, 0))⁻¹) δ := fun δ => by
          have h1 := (commute_of_central (hn 1) δ).mul_left (commute_of_central hcen δ)
          simpa [γ, mixValue] using h1
        obtain ⟨⟨b, -, -, hbn⟩, -⟩ := exists_halfTrace_eq_zero_not_commute 1 hBn
        exact hbn (hall b).symm
      set y := twistMove (.mix i j hij) γ x with hy
      have hb1 : γ * (x (i, 1))⁻¹ * γ⁻¹ = (x (i, 1))⁻¹ := by
        rw [(commute_of_central (hn 1) γ).inv_left.symm.eq, mul_inv_cancel_right]
      have hyi : handle y i = 1 := by
        rw [hy, handle_twistMove_fst, hb1]
        exact hi
      refine ⟨y, twistReach_twistMove _ hγn (Commute.refl γ), hyi, ?_,
        fun k hki hkj => handle_twistMove_of_ne hij _ x hki hkj, 0, ?_⟩
      · rw [hy, handle_twistMove_snd hij (Commute.refl γ), ← hy, hyi, hi]
        simp
      · have : y (i, 0) = x (i, 0) * γ⁻¹ := by simp [hy, twistMove, hij']
        rw [this]
        by_contra hcen
        obtain ⟨⟨b, -, -, hbn⟩, -⟩ := exists_halfTrace_eq_zero_not_commute 1 hγn
        have h1 := (commute_of_central hcen b).inv_left.mul_left (commute_of_central (hn 0) b)
        rw [show (x (i, 0) * γ⁻¹)⁻¹ * x (i, 0) = γ by group] at h1
        exact hbn h1.symm
    obtain ⟨r, hr⟩ := hn
    obtain ⟨x₂, r₂, hx₂, -, hbi, -⟩ := exists_twistReach_second_noncentral x₁ i hx₁i hr
    set c := handle x j
    have hcj : handle x₂ j = c := by rw [hx₂, hx₁j]
    obtain ⟨-, b, hb', hcb, hbn⟩ := exists_halfTrace_eq_zero_not_commute c hbi
    obtain ⟨a, ha⟩ := exists_conj_eq_of_halfTrace_eq (hb'.trans hcb.symm)
    set x₃ := setHandle x₂ j a b
    have r₃ : TwistReach x₂ x₃ :=
      twistReach_setHandle x₂ j (hcj.symm ▸ hj) (by rw [hcj, ha]; group)
    have e10 : x₃ (j, 0) = a := by simp [x₃, setHandle]
    have e11 : x₃ (j, 1) = b := by simp [x₃, setHandle]
    have e0 : ∀ s, x₃ (i, s) = x₂ (i, s) := fun s => setHandle_apply_of_ne x₂ a b hij' s
    have hγ : mixValue i j x₃ = (x₂ (i, 1))⁻¹ * (c * b) := by
      rw [mixValue, e10, e11, ha, e0]
    have hnc : ¬ Commute (mixValue i j x₃) (x₂ (i, 1))⁻¹ := fun e => hbn <| by
      have h1 := (Commute.refl (x₂ (i, 1))).mul_left (Commute.inv_right_iff.1 e)
      rwa [hγ, mul_inv_cancel_left] at h1
    obtain ⟨u, hu, hu₁, hu₂⟩ := exists_commute_conj_ne hnc ((x₂ (i, 1))⁻¹ * c)
    have hA : Commute (x₂ (i, 0)) (x₂ (i, 1)) :=
      commutator_eq_one_iff.1 (show handle x₂ i = 1 by rw [hx₂, hx₁i])
    set y := twistMove (.mix i j hij) u x₃ with hy
    have hyi : handle y i = x₂ (i, 1) * (u * (x₂ (i, 1))⁻¹ * u⁻¹) := by
      rw [hy, handle_twistMove_fst, e0, e0, hA.eq, mul_inv_cancel_right]
    have hyk : ∀ k, k ≠ i → k ≠ j → handle y k = handle x k := fun k hki hkj => by
      rw [handle_twistMove_of_ne hij u x₃ hki hkj, handle_setHandle_of_ne x₂ _ _ hkj, hx₂,
        hx₁ k hki hkj]
    refine ⟨y, ((r₁.trans r₂).trans r₃).trans (twistReach_twistMove _
      (noncentral_of_not_commute hnc) hu), ?_, ?_, hyk⟩
    · rw [hyi]
      exact fun e => hu₁ (eq_inv_of_mul_eq_one_right e)
    · rw [hy, handle_twistMove_snd hij hu, ← hy, hyi, Ne, mul_eq_one_iff_eq_inv, _root_.inv_inj,
        show handle x₃ i * handle x₃ j = c by
          rw [handle_setHandle_of_ne x₂ _ _ hij', handle_setHandle_self, hx₂, hx₁i, ha]
          group]
      intro e
      exact hu₂ (eq_inv_mul_iff_mul_eq.2 e)

/-- If all commutators are `1` but two entries do not commute, some commutator can be made
different from `1`. -/
theorem exists_twistReach_handle_ne_one :
    ∀ (d : ℕ) (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)), (∀ k, handle x k = 1) → ∀
    (i k : Fin g),
      (k : ℕ) = i + d → ∀ (r s : Fin 2), ¬ Commute (x (i, r)) (x (k, s)) →
        ∃ y, TwistReach x y ∧ ∃ m, handle y m ≠ 1 := by
  intro d
  induction d using Nat.strong_induction_on with | _ d ih => ?_
  intro x hall i k hd r s hnc
  have hik : i ≠ k := by
    rintro rfl
    have hc : Commute (x (i, 0)) (x (i, 1)) := commutator_eq_one_iff.1 (hall i)
    apply hnc
    fin_cases r <;> fin_cases s
    exacts [Commute.refl _, hc, hc.symm, Commute.refl _]
  have hikval : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
  -- the second entry of the first handle may be taken
  obtain ⟨x₁, r₁, hx₁, hx₁k, hb, hbr⟩ := exists_twistReach_second_noncentral x i (hall i)
    (noncentral_of_not_commute hnc)
  have hall₁ : ∀ m, handle x₁ m = 1 := fun m => by rw [hx₁]; exact hall m
  have hnc₁ : ¬ Commute (x₁ (i, 1)) (x₁ (k, s)) := fun e => hnc <| by
    rw [hx₁k k hik.symm] at e
    exact commute_of_commute_noncentral hb hbr.symm e.symm
  have hig : (i : ℕ) + 1 < g := lt_of_le_of_lt (by omega) k.isLt
  set m : Fin g := ⟨i + 1, hig⟩
  have hmi : (m : ℕ) = i + 1 := rfl
  by_cases hmk : m = k
  · -- consecutive handles
    subst hmk
    obtain ⟨x₂, r₂, hx₂, hx₂i, hb₂, hbs⟩ := exists_twistReach_second_noncentral x₁ m (hall₁ m)
      (noncentral_of_not_commute (fun e : Commute (x₁ (m, s)) _ => hnc₁ e.symm))
    have hall₂ : ∀ q, handle x₂ q = 1 := fun q => by rw [hx₂]; exact hall₁ q
    have hnc₂ : ¬ Commute (x₂ (i, 1)) (x₂ (m, 1)) := fun e => hnc₁ <| by
      rw [hx₂i i hik] at e
      exact commute_of_commute_noncentral hb₂ e hbs.symm
    have hA : Commute (x₂ (m, 0)) (x₂ (m, 1)) := commutator_eq_one_iff.1 (hall₂ m)
    have hγ : mixValue i m x₂ = (x₂ (i, 1))⁻¹ * x₂ (m, 1) := by
      rw [mixValue, hA.eq, mul_inv_cancel_right]
    have hn : ¬ Commute (mixValue i m x₂) (x₂ (i, 1)) := fun e => hnc₂ <| by
      have h1 := (Commute.refl (x₂ (i, 1))).mul_left e
      rw [hγ, mul_inv_cancel_left] at h1
      exact h1.symm
    refine ⟨twistMove (.mix i m hmi) (mixValue i m x₂) x₂, (r₁.trans r₂).trans
      (twistReach_twistMove _ (noncentral_of_not_commute hn) (Commute.refl _)), i, ?_⟩
    rw [handle_twistMove_fst]
    have hAi : Commute (x₂ (i, 0)) (x₂ (i, 1)) := commutator_eq_one_iff.1 (hall₂ i)
    rw [hAi.eq, mul_inv_cancel_right]
    intro e
    apply hn
    have e' : x₂ (i, 1) * mixValue i m x₂ * (x₂ (i, 1))⁻¹ * (mixValue i m x₂)⁻¹ = 1 := by
      rw [← e]; group
    exact (commutator_eq_one_iff.1 e').symm
  · have hmk' : (m : ℕ) < k := lt_of_le_of_ne (by omega) fun e => hmk (Fin.ext e)
    by_cases hn : ∃ q, (x₁ (m, q)).1 ≠ 1 ∧ (x₁ (m, q)).1 ≠ -1
    · obtain ⟨q, hq⟩ := hn
      by_cases hc : Commute (x₁ (i, 1)) (x₁ (m, q))
      · obtain ⟨y, hy, hy'⟩ := ih (k - m) (by omega) x₁ hall₁ m k (by omega) q s
          (fun e => hnc₁ (commute_of_commute_noncentral hq hc e.symm))
        exact ⟨y, r₁.trans hy, hy'⟩
      · obtain ⟨y, hy, hy'⟩ := ih 1 (by omega) x₁ hall₁ i m hmi 1 q hc
        exact ⟨y, r₁.trans hy, hy'⟩
    · simp only [not_exists] at hn
      have hA : Commute (x₁ (m, 0)) (x₁ (m, 1)) := commutator_eq_one_iff.1 (hall₁ m)
      have hγ : mixValue i m x₁ = (x₁ (i, 1))⁻¹ * x₁ (m, 1) := by
        rw [mixValue, hA.eq, mul_inv_cancel_right]
      have hcm : Commute (x₁ (i, 1)) (mixValue i m x₁) := by
        rw [hγ]
        exact (Commute.inv_right (Commute.refl _)).mul_right (commute_of_central (hn 1) _).symm
      have hγn : (mixValue i m x₁).1 ≠ 1 ∧ (mixValue i m x₁).1 ≠ -1 := by
        by_contra hcen
        apply hnc₁
        have h1 := (commute_of_central hcen (x₁ (k, s))).mul_left
          (commute_of_central (hn 1) (x₁ (k, s))).inv_left
        rw [hγ, mul_inv_cancel_right] at h1
        exact Commute.inv_left_iff.1 h1
      set y := twistMove (.mix i m hmi) (x₁ (i, 1)) x₁ with hy
      have hyi : handle y i = 1 := by
        rw [hy, handle_twistMove_fst, mul_inv_cancel, one_mul]
        exact hall₁ i
      have hym : handle y m = 1 := by
        rw [hy, handle_twistMove_snd hmi hcm, ← hy, hyi, hall₁, hall₁]
        simp
      have hally : ∀ q, handle y q = 1 := fun q => by
        rcases eq_or_ne q i with rfl | hqi
        · exact hyi
        rcases eq_or_ne q m with rfl | hqm
        · exact hym
        rw [hy, handle_twistMove_of_ne hmi _ x₁ hqi hqm, hall₁]
      have hyk : y (k, s) = x₁ (k, s) :=
        twistMove_mix_apply hmi _ x₁ hik.symm (Ne.symm hmk) s
      have hy0 : y (m, 0) = x₁ (i, 1) * x₁ (m, 0) := by simp [hy, twistMove]
      have hnc' : ¬ Commute (y (m, 0)) (y (k, s)) := fun e => hnc₁ <| by
        rw [hyk, hy0] at e
        simpa using e.mul_left (commute_of_central (hn 0) (x₁ (k, s))).inv_left
      obtain ⟨z, hz, hz'⟩ := ih (k - m) (by omega) y hally m k (by omega) 0 s hnc'
      exact ⟨z, (r₁.trans (twistReach_twistMove (.mix i m hmi) hγn hcm)).trans hz, hz'⟩

/-- A tuple with two entries that do not commute is joined to one whose commutators all differ
from `1`. -/
theorem exists_twistReach_forall_handle_ne_one (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ))
    (hx : ∃ p q, ¬ Commute (x p) (x q)) :
    ∃ y, TwistReach x y ∧ ∀ k, handle y k ≠ 1 := by
  classical
  obtain ⟨x₁, r₁, m, hm⟩ : ∃ y, TwistReach x y ∧ ∃ m, handle y m ≠ 1 := by
    by_cases hall : ∀ k, handle x k = 1
    · obtain ⟨⟨i, r⟩, ⟨k, s⟩, hnc⟩ := hx
      rcases le_total (i : ℕ) k with hle | hle
      · exact exists_twistReach_handle_ne_one (k - i) x hall i k (by omega) r s hnc
      · exact exists_twistReach_handle_ne_one (i - k) x hall k i (by omega) s r
          fun e => hnc e.symm
    · simp only [not_forall] at hall
      exact ⟨x, TwistReach.refl x, hall⟩
  have main : ∀ (n : ℕ) (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)),
      (Finset.univ.filter fun k => handle x k = 1).card ≤ n → (∃ m, handle x m ≠ 1) →
        ∃ y, TwistReach x y ∧ ∀ k, handle y k ≠ 1 := by
    intro n
    induction n with
    | zero =>
      intro x hcard _
      refine ⟨x, TwistReach.refl x, fun k hk => ?_⟩
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      exact hcard (Finset.mem_univ k) hk
    | succ n ih =>
      intro x hcard hm
      by_cases hgood : ∀ k, handle x k ≠ 1
      · exact ⟨x, TwistReach.refl x, hgood⟩
      obtain ⟨i, j, hij, hxor⟩ : ∃ i j : Fin g, ∃ _ : (j : ℕ) = i + 1,
          (handle x i = 1 ↔ handle x j ≠ 1) := by
        by_contra hcon
        simp only [not_exists] at hcon
        have hsame : ∀ (d : ℕ) (i k : Fin g), (k : ℕ) = i + d →
            (handle x i = 1 ↔ handle x k = 1) := by
          intro d
          induction d with
          | zero => intro i k hk; rw [Fin.ext (a := k) (b := i) (by simpa using hk)]
          | succ d ih' =>
            intro i k hk
            have hg : (i : ℕ) + d < g := by have := k.isLt; omega
            have h2 := hcon ⟨i + d, hg⟩ k (show (k : ℕ) = i + d + 1 by omega)
            exact (ih' i ⟨i + d, hg⟩ rfl).trans (not_iff_not.1 (not_iff.1 h2))
        obtain ⟨m, hm⟩ := hm
        simp only [not_forall, not_not] at hgood
        obtain ⟨k, hk⟩ := hgood
        rcases le_total (m : ℕ) k with hle | hle
        · exact hm ((hsame (k - m) m k (by omega)).2 hk)
        · exact hm ((hsame (m - k) k m (by omega)).1 hk)
      obtain ⟨y, ry, hyi, hyj, hyk⟩ := exists_twistReach_adjacent x hij hxor
      have hlt : (Finset.univ.filter fun k => handle y k = 1).card <
          (Finset.univ.filter fun k => handle x k = 1).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ?_)
        · intro k hk
          rw [Finset.mem_filter] at hk ⊢
          refine ⟨hk.1, ?_⟩
          rw [← hyk k (fun e => hyi (e ▸ hk.2)) (fun e => hyj (e ▸ hk.2))]
          exact hk.2
        · by_cases hi : handle x i = 1
          · exact ⟨i, by simp [hi], by simp [hyi]⟩
          · exact ⟨j, by simpa using not_not.1 fun e => hi (hxor.2 e), by simp [hyj]⟩
      obtain ⟨z, rz, hz⟩ := ih y (by omega) ⟨i, hyi⟩
      exact ⟨z, ry.trans rz, hz⟩
  obtain ⟨y, ry, hy⟩ := main _ x₁ le_rfl ⟨m, hm⟩
  exact ⟨y, r₁.trans ry, hy⟩

/-- Equal commutators of the first handles give equal products. -/
theorem relator_congr {x y : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)} :
    ∀ n ≤ g, (∀ k : Fin g, (k : ℕ) < n → handle x k = handle y k) → relator x n = relator y n := by
  intro n
  induction n with
  | zero => intro _ _; rw [relator_zero, relator_zero]
  | succ n ih =>
    intro hn h
    have := h ⟨n, hn⟩ (Nat.lt_succ_self n)
    rw [show n + 1 = ((⟨n, hn⟩ : Fin g) : ℕ) + 1 from rfl, relator_succ, relator_succ, this,
      ih (by omega) fun k hk => h k (by omega)]

/-- An element avoiding three given ones, the first being `1`. -/
theorem exists_ne_one_ne_ne (p q : (specialUnitaryGroup (Fin 2) ℂ)) : ∃ u :
    (specialUnitaryGroup (Fin 2) ℂ), u ≠ 1 ∧ u ≠ p ∧ u ≠ q := by
  set u₁ := su2Diag Complex.I (by simp)
  set u₂ := su2Diag (-1) (by simp)
  set u₃ := su2Diag (-Complex.I) (by simp)
  have hval : ∀ {z w : ℂ} {hz hw}, z ≠ w → su2Diag z hz ≠ su2Diag w hw := fun h e => h <| by
    have := congrFun (congrFun (congrArg Subtype.val e) 0) 0
    simpa [su2Diag, su2Mk] using this
  have h12 : u₁ ≠ u₂ := hval (by simp [Complex.ext_iff])
  have h13 : u₁ ≠ u₃ := hval (by norm_num [Complex.ext_iff])
  have h23 : u₂ ≠ u₃ := hval (by simp [Complex.ext_iff])
  have hone : ∀ {z : ℂ} {hz}, z ≠ 1 → su2Diag z hz ≠ 1 := fun h e =>
    hval (hw := Complex.normSq_one) h (e.trans (su2Diag_one _).symm)
  by_cases h : u₁ ≠ p ∧ u₁ ≠ q
  · exact ⟨u₁, hone (by simp [Complex.ext_iff]), h⟩
  by_cases h' : u₂ ≠ p ∧ u₂ ≠ q
  · exact ⟨u₂, hone (by norm_num [Complex.ext_iff]), h'⟩
  refine ⟨u₃, hone (by simp [Complex.ext_iff]), ?_, ?_⟩ <;> intro e <;> simp only [Ne] at h h' <;>
    grind

/-- The twist flows join any two tuples with non-commuting entries and the same product of
commutators. -/
theorem twistReach_of_relator_eq {x y : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)}
    (hrel : relator x g = relator y g) (hx : ∃ p q, ¬ Commute (x p) (x q))
    (hy : ∃ p q, ¬ Commute (y p) (y q)) : TwistReach x y := by
  obtain ⟨x₀, rx, hx₀⟩ := exists_twistReach_forall_handle_ne_one x hx
  obtain ⟨y₀, ry, hy₀⟩ := exists_twistReach_forall_handle_ne_one y hy
  have hrel₀ : relator x₀ g = relator y₀ g := by rw [rx.relator_eq, ry.relator_eq, hrel]
  -- the same commutators
  have hstep : ∀ n ≤ g, ∃ x', TwistReach x₀ x' ∧ (∀ k, handle x' k ≠ 1) ∧
      ∀ k : Fin g, (k : ℕ) < n → handle x' k = handle y₀ k := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨x₀, TwistReach.refl x₀, hx₀, fun k hk => absurd hk (by omega)⟩
    | succ n ih =>
      intro hn
      obtain ⟨x', rx', hne, heq⟩ := ih (by omega)
      set i : Fin g := ⟨n, hn⟩
      have hi : (i : ℕ) = n := rfl
      rcases Nat.lt_or_ge (n + 1) g with hlt | hge
      swap
      · refine ⟨x', rx', hne, fun k hk => ?_⟩
        rcases Nat.lt_or_ge (k : ℕ) n with hk' | hk'
        · exact heq k hk'
        · have hki : k = i := Fin.ext (by omega)
          subst hki
          have h1 : relator x' ((i : ℕ) + 1) = relator y₀ ((i : ℕ) + 1) := by
            rw [show (i : ℕ) + 1 = g by omega, rx'.relator_eq, hrel₀]
          have h3 := relator_congr n (by omega) heq
          rw [relator_succ, relator_succ, hi, h3] at h1
          exact mul_left_cancel h1
      set j : Fin g := ⟨n + 1, hlt⟩
      have hij : (j : ℕ) = i + 1 := rfl
      -- make the product of the two commutators differ from the wanted one
      obtain ⟨x'', rx'', hne'', heq'', hbad⟩ : ∃ x'', TwistReach x' x'' ∧
          (∀ k, handle x'' k ≠ 1) ∧ (∀ k : Fin g, (k : ℕ) < n → handle x'' k = handle y₀ k) ∧
            handle x'' i * handle x'' j ≠ handle y₀ i := by
        by_cases hb : handle x' i * handle x' j = handle y₀ i
        swap
        · exact ⟨x', TwistReach.refl x', hne, heq, hb⟩
        rcases Nat.lt_or_ge (n + 2) g with hlt' | hge'
        · set l : Fin g := ⟨n + 2, hlt'⟩
          obtain ⟨u, hu1, hu2, hu3⟩ :=
            exists_ne_one_ne_ne (handle x' j) (handle x' j * handle x' l)
          obtain ⟨x'', rx'', hj'', hl'', hk''⟩ :=
            exists_twistReach_handle_eq x' (i := j) (j := l) rfl (hne j) (hne l) u
          refine ⟨x'', rx'', fun k => ?_, fun k hk => ?_, ?_⟩
          · rcases eq_or_ne k j with rfl | hkj
            · rw [hj'']; exact hu1
            rcases eq_or_ne k l with rfl | hkl
            · rw [hl'', Ne, inv_mul_eq_one]; exact hu3
            rw [hk'' k hkj hkl]; exact hne k
          · rw [hk'' k (fun e => by simp [e, j] at hk)
              (fun e => by simp [e, l] at hk), heq k hk]
          · rw [hj'', hk'' i (fun e => by simp [i, j, Fin.ext_iff] at e)
              (fun e => by simp [i, l, Fin.ext_iff] at e), ← hb, Ne, mul_right_inj]
            exact hu2
        · exfalso
          have h1 : relator x' ((j : ℕ) + 1) = relator y₀ ((j : ℕ) + 1) := by
            rw [show (j : ℕ) + 1 = g by omega, rx'.relator_eq, hrel₀]
          have h3 := relator_congr n (by omega) heq
          rw [relator_succ, relator_succ, hij, relator_succ, relator_succ, hi, h3, mul_assoc, mul_assoc, mul_right_inj, hb] at h1
          exact hy₀ j (mul_eq_left.1 h1.symm)
      obtain ⟨z, rz, hzi, hzj, hzk⟩ :=
        exists_twistReach_handle_eq x'' hij (hne'' i) (hne'' j) (handle y₀ i)
      refine ⟨z, (rx'.trans rx'').trans rz, fun k => ?_, fun k hk => ?_⟩
      · rcases eq_or_ne k i with rfl | hki
        · rw [hzi]; exact hy₀ i
        rcases eq_or_ne k j with rfl | hkj
        · rw [hzj, Ne, inv_mul_eq_one]; exact hbad.symm
        rw [hzk k hki hkj]; exact hne'' k
      · rcases Nat.lt_or_ge (k : ℕ) n with hk' | hk'
        · rw [hzk k (fun e => by simp [e, i] at hk') (fun e => by simp [e, j] at hk'),
            heq'' k hk']
        · rw [show k = i from Fin.ext (by omega), hzi]
  obtain ⟨x', rx', hne, heq⟩ := hstep g le_rfl
  -- the same entries
  have hfill : ∀ n ≤ g, ∃ z, TwistReach x' z ∧ (∀ k, handle z k = handle y₀ k) ∧
      ∀ k : Fin g, (k : ℕ) < n → ∀ s, z (k, s) = y₀ (k, s) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨x', TwistReach.refl x', fun k => heq k k.isLt,
        fun k hk => absurd hk (by omega)⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, rz, hz, hzs⟩ := ih (by omega)
      set i : Fin g := ⟨n, hn⟩
      refine ⟨setHandle z i (y₀ (i, 0)) (y₀ (i, 1)), rz.trans (twistReach_setHandle z i
        (hz i ▸ hy₀ i) (hz i).symm), fun k => ?_, fun k hk s => ?_⟩
      · rcases eq_or_ne k i with rfl | hki
        · rw [handle_setHandle_self]; rfl
        · rw [handle_setHandle_of_ne _ _ _ hki, hz k]
      · rcases eq_or_ne k i with rfl | hki
        · fin_cases s <;> simp [setHandle]
        · rw [setHandle_apply_of_ne _ _ _ hki]
          exact hzs k (by rcases Nat.lt_or_ge (k : ℕ) n with h | h
                          · exact h
                          · exact absurd (Fin.ext (show (k : ℕ) = i by simp [i]; omega)) hki) s
  obtain ⟨z, rz, -, hz⟩ := hfill g le_rfl
  have : z = y₀ := funext fun p => hz p.1 p.1.isLt p.2
  exact ((rx.trans rx').trans (this ▸ rz)).trans ry.symm

end SU2Rep
