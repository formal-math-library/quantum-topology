/-
Exact cocycles modulo a number and integral cocycles.
-/
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integral cocycles and a modulus with exact cocycles

When the edge cocycles modulo some `p ≥ 2` are exact, every integral cocycle is `p` times one up
to a coboundary.  By Nakayama's lemma a multiple that is prime to `p` of each is a coboundary, and
the quotients of the potential then show that the cocycle itself is one.

## Main results

* `NormalSurfaces.Haken.isExactCocycle_int_of_modulus`: integral cocycles are exact.
-/

namespace NormalSurfaces.Haken

open TetrahedralGluing

variable {τ : Type} {g : TetrahedralGluing τ}

/-- An integral cocycle with a non-zero multiple that is exact is exact. -/
theorem isExactCocycle_of_smul {c : τ → Fin 4 → Fin 4 → ℤ} {r : ℤ} (hr : r ≠ 0)
    (h : IsExactCocycle g (r • c)) : IsExactCocycle g c := by
  obtain ⟨u, hu, hd⟩ := h
  refine ⟨fun t i => u t i / r, fun f i hi => by simp only [hu f i hi], fun t i j => ?_⟩
  have e : u t j = u t i + r * c t i j := by
    have := hd t i j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  simp only [e, Int.add_mul_ediv_left _ _ hr]
  ring

/-- **A modulus with exact cocycles makes the integral cocycles exact.** -/
theorem isExactCocycle_int_of_modulus [Finite τ] {p : ℕ} (hp : 2 ≤ p)
    (hex : ∀ c : τ → Fin 4 → Fin 4 → ZMod p, IsEdgeCocycle g c → IsExactCocycle g c)
    {c : τ → Fin 4 → Fin 4 → ℤ} (hc : IsEdgeCocycle g c) : IsExactCocycle g c := by
  -- cocycles and coboundaries as submodules of the cochains
  let Z : Submodule ℤ (τ → Fin 4 → Fin 4 → ℤ) :=
    { carrier := {d | IsEdgeCocycle g d}
      add_mem' := fun {a b} ha hb =>
        ⟨fun t i j k => by simp only [Pi.add_apply, ← ha.add t i j k, ← hb.add t i j k]; ring,
          fun f i j hi hj => by
            simp only [Pi.add_apply, ha.glued f i j hi hj, hb.glued f i j hi hj]⟩
      zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
      smul_mem' := fun m a ha =>
        ⟨fun t i j k => by simp only [Pi.smul_apply, smul_eq_mul, ← ha.add t i j k]; ring,
          fun f i j hi hj => by simp only [Pi.smul_apply, ha.glued f i j hi hj]⟩ }
  let B : Submodule ℤ (τ → Fin 4 → Fin 4 → ℤ) :=
    { carrier := {d | IsExactCocycle g d}
      add_mem' := by
        rintro a b ⟨u, hu, ha⟩ ⟨v, hv, hb⟩
        exact ⟨u + v, fun f i hi => by simp only [Pi.add_apply, hu f i hi, hv f i hi],
          fun t i j => by simp only [Pi.add_apply, ha, hb]; ring⟩
      zero_mem' := ⟨0, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
      smul_mem' := by
        rintro m a ⟨u, hu, ha⟩
        exact ⟨m • u, fun f i hi => by simp only [Pi.smul_apply, hu f i hi],
          fun t i j => by simp only [Pi.smul_apply, smul_eq_mul, ha]; ring⟩ }
  have : NeZero p := ⟨by omega⟩
  -- modulo coboundaries every cocycle is `p` times another
  have hstep : ∀ d ∈ Z, ∃ d' ∈ Z, d - (p : ℤ) • d' ∈ B := by
    intro d hd
    obtain ⟨u, hu, hud⟩ := hex (fun t i j => (d t i j : ZMod p))
      ⟨fun t i j k => by rw [← Int.cast_add, hd.add],
        fun f i j hi hj => by rw [hd.glued f i j hi hj]⟩
    have hdvd : ∀ t i j, (p : ℤ) ∣ d t i j - ((u t j).val - (u t i).val : ℤ) := fun t i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp [hud])
    choose d' hd' using hdvd
    have hp0 : (p : ℤ) ≠ 0 := by omega
    refine ⟨d', ⟨fun t i j k => mul_left_cancel₀ hp0 ?_, fun f i j hi hj =>
      mul_left_cancel₀ hp0 ?_⟩, fun t i => (u t i).val, fun f i hi => by simp only [hu f i hi],
      fun t i j => ?_⟩
    · rw [mul_add, ← hd', ← hd', ← hd', ← hd.add t i j k]
      ring
    · rw [← hd', ← hd', hd.glued f i j hi hj, hu f i hi, hu f j hj]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hd']
      ring
  have hle : Z.map B.mkQ ≤ Ideal.span {(p : ℤ)} • Z.map B.mkQ := by
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨d', hd', hB⟩ := hstep d hd
    rw [Submodule.mkQ_apply, (Submodule.Quotient.eq B).2 hB, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨d', hd', rfl⟩
  obtain ⟨r, hr, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(p : ℤ)}) (Z.map B.mkQ) ((IsNoetherian.noetherian Z).map _) hle
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.1 hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hdvd : (p : ℤ) ∣ 1 := ⟨-k, by linarith⟩
    have := Int.le_of_dvd one_pos hdvd
    omega
  refine isExactCocycle_of_smul hr0 ?_
  have := hkill _ ⟨c, hc, rfl⟩
  rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

end NormalSurfaces.Haken
