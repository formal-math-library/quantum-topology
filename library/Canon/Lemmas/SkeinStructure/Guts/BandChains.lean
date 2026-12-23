/-
A band inside a finite family of squares glued along their vertical sides.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Bands in families of squares

Let finitely many embedded squares meet only in whole vertical sides, the height kept, and let
each vertical side lie on a second square.  Walking from square to square, never straight back,
leads round a cycle, and this is an embedded band of vertical lines, in which each square of the
cycle covers an arc of the circle affinely in the angle.

## Main results

* `SkeinStructure.Guts.exists_band_of_squares`
-/

open Set Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- An end of the unit interval. -/
def endPoint (b : Bool) : I :=
  if b then 1 else 0

variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] [Nonempty ι]

/-- **A family of squares in which every vertical side is shared holds a band.** -/
theorem exists_band_of_squares (R : ι → C(I × I, X)) (hR : ∀ i, Function.Injective (R i))
    (hmeet : ∀ i j p p', R i p = R j p' → (i = j ∧ p = p') ∨
      ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) ∧ p'.2 = p.2 ∧
        ∀ u, R j (p'.1, u) = R i (p.1, u)))
    (hnext : ∀ i b, ∃ j b', j ≠ i ∧ ∀ u, R j (endPoint b', u) = R i (endPoint b, u)) :
    ∃ β : C(Circle × I, X), Function.Injective β ∧
      ∀ z, ∃ (i : ι) (θ θ' : ℝ), θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
        (∃ a : I, Circle.exp (θ + a * (θ' - θ)) = z) ∧
        ∀ a u : I, β (Circle.exp (θ + a * (θ' - θ)), u) = R i (a, u) := by
  classical
  have := Fintype.ofFinite ι
  choose nx nb hne hside using hnext
  -- the walk, by the square and the end through which it is entered
  let step : ι × Bool → ι × Bool := fun s => (nx s.1 (!s.2), nb s.1 (!s.2))
  let st : ℕ → ι × Bool := fun n => step^[n] (Classical.arbitrary ι, false)
  let L : ℕ → I → X := fun n u => R (st n).1 (endPoint (st n).2, u)
  have hst : ∀ n, st (n + 1) = step (st n) := fun n => Function.iterate_succ_apply' _ _ _
  have hL : ∀ n u, L (n + 1) u = R (st n).1 (endPoint (!(st n).2), u) := fun n u => by
    simp only [L, hst, step]
    exact hside _ _ u
  have hrep : ∃ n, ∃ m < n, L m = L n := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite st
    rcases hab.lt_or_gt with h' | h'
    · exact ⟨b, a, h', funext fun u => by simp only [L, h]⟩
    · exact ⟨a, b, h', funext fun u => by simp only [L, h]⟩
  obtain ⟨m, hm, hLm⟩ := Nat.find_spec hrep
  set n := Nat.find hrep with hn
  have hdist : ∀ a b, a < b → b < n → L a ≠ L b := fun a b hab hb h =>
    Nat.find_min hrep hb ⟨a, hab, h⟩
  have hLinj : ∀ a b, a < n → b < n → L a = L b → a = b := fun a b ha hb h => by
    rcases lt_trichotomy a b with h' | h' | h'
    exacts [absurd h (hdist a b h' hb), h', absurd h.symm (hdist b a h' ha)]
  have hends : ∀ a, L a ≠ L (a + 1) := fun a h => by
    have := congrFun h 0
    rw [hL] at this
    have := congrArg Prod.fst (hR _ this)
    cases hb : (st a).2 <;> simp [hb, endPoint] at this
  obtain ⟨k, hk⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  have hk2 : 2 ≤ k := by
    by_contra! h
    obtain rfl : k = 1 := by omega
    exact hends m (hLm.trans (by rw [hk]))
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- the squares of the cycle differ
  have hPdist : ∀ a b, m ≤ a → a < b → b < n → (st a).1 ≠ (st b).1 := by
    intro a b ha hab hb h
    have hcase : L b = L a ∨ L b = L (a + 1) := by
      by_cases h2 : (st b).2 = (st a).2
      · exact Or.inl (funext fun u => by simp only [L, h, h2])
      · refine Or.inr (funext fun u => ?_)
        rw [hL]
        simp only [L, h]
        rw [show (st b).2 = !(st a).2 by revert h2; cases (st a).2 <;> cases (st b).2 <;> simp]
    rcases hcase with h1 | h1
    · exact hdist a b hab hb h1.symm
    · rcases (show a + 1 ≤ b from hab).lt_or_eq with h2 | h2
      · exact hdist (a + 1) b h2 hb h1.symm
      · have h' : (st (a + 1)).1 = nx (st a).1 (!(st a).2) := congrArg Prod.fst (hst a)
        rw [h2] at h'
        exact hne _ _ (h'.symm.trans h.symm)
  let f : Fin k × I × I → X := fun x =>
    R (st (m + x.1)).1 (if (st (m + x.1)).2 then σ x.2.1 else x.2.1, x.2.2)
  let wind : Fin k × I × I → Circle × I := fun x =>
    (Circle.exp (2 * π * ((x.1 : ℕ) + (x.2.1 : ℝ)) / k), x.2.2)
  have hf : Continuous f := by
    refine continuous_prod_of_discrete_left.2 fun a => ?_
    simp only [f]
    split_ifs <;> fun_prop
  have hwind : Continuous wind := by
    simp only [wind]
    refine continuous_prod_of_discrete_left.2 fun a => ?_
    fun_prop
  have hf0 : ∀ (a : Fin k) u, f (a, 0, u) = L (m + a) u := fun a u => by
    cases h : (st (m + a)).2 <;> simp [f, L, h, endPoint]
  have hf1 : ∀ (a : Fin k) u, f (a, 1, u) = L (m + a + 1) u := fun a u => by
    rw [hL]
    cases h : (st (m + a)).2 <;> simp [f, h, endPoint]
  have hwrap : ∀ a : Fin k, L (m + a + 1) = L (m + ((a : ℕ) + 1) % k) := fun a => by
    rcases (show (a : ℕ) + 1 ≤ k from a.isLt).lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h, add_assoc]
    · rw [h, Nat.mod_self, add_zero, hLm, hk, add_assoc, h]
  -- both maps have the same fibres
  have hpi : ∀ x y : Fin k × I × I, wind x = wind y → f x = f y := by
    rintro ⟨a, s, u⟩ ⟨b, t, v⟩ h
    simp only [wind, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h
    have hz' : ((a : ℕ) : ℝ) + s = (b : ℕ) + t + z * k := by
      field_simp at hz
      nlinarith [Real.pi_pos, hz]
    have ha := a.isLt
    have hb := b.isLt
    have hsI := s.2
    have htI := t.2
    have hdz : |(((a : ℕ) : ℤ) - (b : ℕ) - z * k : ℤ)| ≤ 1 := by
      rw [← Int.cast_le (R := ℝ)]
      push_cast
      rw [abs_le]
      constructor <;> linarith [hsI.1, hsI.2, htI.1, htI.2]
    obtain ⟨hd1, hd2⟩ := abs_le.1 hdz
    have hd : (((a : ℕ) : ℤ) - (b : ℕ) - z * k) = -1 ∨ (((a : ℕ) : ℤ) - (b : ℕ) - z * k) = 0 ∨
        (((a : ℕ) : ℤ) - (b : ℕ) - z * k) = 1 := by omega
    have hcast : (t : ℝ) - s = (((a : ℕ) : ℤ) - (b : ℕ) - z * k : ℤ) := by
      push_cast
      linarith
    rcases hd with h' | h' | h' <;> rw [h'] at hcast <;> push_cast at hcast
    · obtain rfl : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith [hsI.2, htI.1])
      obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [hsI.2, htI.1])
      rw [hf1, hf0, hwrap]
      congr 2
      have : (((a : ℕ) + 1 : ℕ) : ℤ) % k = (b : ℕ) % (k : ℤ) := by
        rw [show (((a : ℕ) + 1 : ℕ) : ℤ) = (b : ℕ) + z * k by push_cast; omega]
        simp
      rw [Int.emod_eq_of_lt (a := ((b : ℕ) : ℤ)) (by omega) (by omega)] at this
      omega
    · obtain rfl : s = t := Subtype.ext (by linarith)
      obtain rfl : a = b := by
        have : z = 0 := by nlinarith
        exact Fin.ext (by subst this; omega)
      rfl
    · obtain rfl : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [hsI.1, htI.2])
      obtain rfl : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [hsI.1, htI.2])
      rw [hf1, hf0, hwrap]
      congr 2
      have : (((b : ℕ) + 1 : ℕ) : ℤ) % k = (a : ℕ) % (k : ℤ) := by
        rw [show (((b : ℕ) + 1 : ℕ) : ℤ) = (a : ℕ) + (-z) * k by push_cast; linarith]
        simp
      rw [Int.emod_eq_of_lt (a := ((a : ℕ) : ℤ)) (by omega) (by omega)] at this
      omega
  have hfi : ∀ x y : Fin k × I × I, f x = f y → wind x = wind y := by
    rintro ⟨a, s, u⟩ ⟨b, t, v⟩ h
    rcases hmeet _ _ _ _ h with ⟨hab, hp⟩ | ⟨hs, ht, hv, hline⟩
    · obtain rfl : a = b := by
        by_contra hne'
        rcases Ne.lt_or_gt hne' with h' | h'
        · exact hPdist (m + a) (m + b) (by omega) (by exact Nat.add_lt_add_left h' m)
            (by omega) hab
        · exact hPdist (m + b) (m + a) (by omega) (by exact Nat.add_lt_add_left h' m)
            (by omega) hab.symm
      simp only [Prod.mk.injEq] at hp
      obtain ⟨hp, rfl⟩ := hp
      split_ifs at hp
      · rw [unitInterval.symm_inj.1 hp]
      · rw [hp]
    · dsimp only at hv hs ht hline
      obtain rfl := hv
      have hidx : ∀ (a : Fin k) (s : I), (if (st (m + a)).2 then σ s else s) = 0 ∨
          (if (st (m + a)).2 then σ s else s) = 1 → ∃ c < k, (∀ w, f (a, s, w) = L (m + c) w) ∧
            ∀ w, wind (a, s, w) = (Circle.exp (2 * π * (c : ℕ) / k), w) := by
        intro a s hs
        have hs01 : s = 0 ∨ s = 1 := by
          split_ifs at hs
          · rcases hs with h | h
            exacts [Or.inr (unitInterval.symm_eq_zero.1 h), Or.inl (unitInterval.symm_eq_one.1 h)]
          · exact hs
        rcases hs01 with rfl | rfl
        · exact ⟨a, a.isLt, hf0 a, fun w => by simp [wind]⟩
        · refine ⟨((a : ℕ) + 1) % k, Nat.mod_lt _ (by omega),
            fun w => (hf1 a w).trans (congrFun (hwrap a) w), fun w => ?_⟩
          simp only [wind, Prod.mk.injEq, and_true]
          refine Circle.exp_eq_exp.2 ⟨(((a : ℕ) + 1) / k : ℕ), ?_⟩
          have hdm := Nat.div_add_mod ((a : ℕ) + 1) k
          have : ((a : ℕ) : ℝ) + 1 = k * ((((a : ℕ) + 1) / k : ℕ) : ℝ) +
              ((((a : ℕ) + 1) % k : ℕ) : ℝ) := by exact_mod_cast hdm.symm
          generalize (((a : ℕ) + 1) / k) = d at this ⊢
          push_cast
          field_simp
          linarith [this]
      obtain ⟨c, hc, hfc, hwindc⟩ := hidx a s hs
      obtain ⟨d, hd, hfd, hwindd⟩ := hidx b t ht
      have hcd : L (m + c) = L (m + d) := funext fun w => by
        rw [← hfc, ← hfd]
        exact (hline w).symm
      obtain rfl : c = d := by have := hLinj (m + c) (m + d) (by omega) (by omega) hcd; omega
      rw [hwindc, hwindd]
  have hwinds : Function.Surjective wind := by
    rintro ⟨w, u⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    set x : ℝ := toIcoMod Real.two_pi_pos 0 θ * k / (2 * π)
    have hx : 0 ≤ x ∧ x < k := by
      obtain ⟨h0, h1⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      rw [zero_add] at h1
      refine ⟨div_nonneg (mul_nonneg h0 hkpos.le) Real.two_pi_pos.le, ?_⟩
      rw [div_lt_iff₀ Real.two_pi_pos]
      nlinarith
    have hfl : ⌊x⌋₊ < k := (Nat.floor_lt hx.1).2 hx.2
    refine ⟨(⟨⌊x⌋₊, hfl⟩, ⟨x - ⌊x⌋₊, sub_nonneg.2 (Nat.floor_le hx.1),
      by linarith [Nat.lt_floor_add_one x]⟩, u), ?_⟩
    simp only [wind, add_sub_cancel, Prod.mk.injEq, and_true]
    refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
    rw [show 2 * Real.pi * x / k = toIcoMod Real.two_pi_pos 0 θ by
      simp only [x]; field_simp, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  have hq : IsQuotientMap wind := hwind.isClosedMap.isQuotientMap hwind hwinds
  let β : Circle × I → X := f ∘ Function.surjInv hwinds
  have hβ : β ∘ wind = f := funext fun x => hpi _ _ (Function.surjInv_eq hwinds (wind x))
  refine ⟨⟨β, hq.continuous_iff.2 (hβ ▸ hf)⟩, fun w w' h => ?_, fun z => ?_⟩
  · rw [← Function.surjInv_eq hwinds w, ← Function.surjInv_eq hwinds w']
    exact hfi _ _ h
  · obtain ⟨⟨a, s, w⟩, hx⟩ := hwinds (z, 0)
    have hz : Circle.exp (2 * π * ((a : ℕ) + (s : ℝ)) / k) = z := congrArg Prod.fst hx
    have key : ∀ (x t u : I), (if (st (m + a)).2 then σ t else t) = x →
        β (Circle.exp (2 * π * ((a : ℕ) + (t : ℝ)) / k), u) = R (st (m + a)).1 (x, u) :=
      fun x t u h => h ▸ congrFun hβ (a, t, u)
    have hk1 : 2 * π / k < 2 * π := by
      rw [div_lt_iff₀ hkpos]
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith [Real.pi_pos]
    have hk0 : 0 < 2 * π / k := div_pos Real.two_pi_pos hkpos
    cases hflag : (st (m + a)).2
    · refine ⟨(st (m + a)).1, 2 * π * (a : ℕ) / k, 2 * π * ((a : ℕ) + 1) / k, ?_, ?_, ⟨s, ?_⟩,
        fun x u => ?_⟩
      · intro h
        field_simp at h
        linarith
      · rw [← sub_div, show 2 * π * (((a : ℕ) : ℝ) + 1) - 2 * π * (a : ℕ) = 2 * π by ring,
          abs_of_pos hk0]
        exact hk1
      · rw [← hz]
        congr 1
        field_simp
        ring
      · rw [← key x x u (by simp [hflag])]
        refine congrArg (fun t : ℝ => β (Circle.exp t, u)) ?_
        field_simp
        ring
    · refine ⟨(st (m + a)).1, 2 * π * ((a : ℕ) + 1) / k, 2 * π * (a : ℕ) / k, ?_, ?_, ⟨σ s, ?_⟩,
        fun x u => ?_⟩
      · intro h
        field_simp at h
        linarith
      · rw [abs_sub_comm, ← sub_div,
          show 2 * π * (((a : ℕ) : ℝ) + 1) - 2 * π * (a : ℕ) = 2 * π by ring, abs_of_pos hk0]
        exact hk1
      · rw [← hz]
        congr 1
        simp only [unitInterval.coe_symm_eq]
        field_simp
        ring
      · rw [← key x (σ x) u (by simp [hflag])]
        refine congrArg (fun t : ℝ => β (Circle.exp t, u)) ?_
        simp only [unitInterval.coe_symm_eq]
        field_simp
        ring

end SkeinStructure.Guts

end
