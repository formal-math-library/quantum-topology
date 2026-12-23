import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Other.Proofs.Lemmas.Category.Ising.Braiding
import Canon.Other.Proofs.Lemmas.Category.TambaraYamagami.Bases
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ising categories with a given twist

In bases of an Ising category with a braiding the hexagon equations and the trace of the
self-braiding of the non-invertible object determine the sign in the datum and all the scalars of
the braiding from the twist `θ` of that object.
-/

open CategoryTheory MonoidalCategory Canon.Test.Ising

namespace Canon.IsingSymbols

open TambaraYamagamiDatum (fusion)

/-- A datum is determined by its sign. -/
theorem datum_ext {D D' : TambaraYamagamiDatum ℂ (Multiplicative (ZMod 2))} (h : D.tau = D'.tau) :
    D = D' := by
  refine TambaraYamagamiDatum.ext (MonoidHom.ext fun a => MonoidHom.ext fun b => ?_) h
  rcases eq_one_or_psi a with rfl | rfl <;> rcases eq_one_or_psi b with rfl | rfl <;>
    simp [Units.ext_iff, chi_psi]

/-- There is a datum with each square root of one half as its sign. -/
theorem exists_datum {τ : ℂ} (hτ : τ * τ = 1 / 2) :
    ∃ D : TambaraYamagamiDatum ℂ (Multiplicative (ZMod 2)), D.tau = τ := by
  let c : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ :=
    fun a b => if a = 1 ∨ b = 1 then 1 else -1
  have hmul : ∀ a b b', c a (b * b') = c a b * c a b' := fun a b b' => by
    rcases eq_one_or_psi a with rfl | rfl <;> rcases eq_one_or_psi b with rfl | rfl <;>
      rcases eq_one_or_psi b' with rfl | rfl <;> simp [c, psi_mul_psi]
  have hsymm : ∀ a b, c a b = c b a := fun a b => by simp [c, or_comm]
  exact ⟨{ chi := MonoidHom.mk' (fun a => MonoidHom.mk' (c a) (hmul a)) fun a a' =>
             MonoidHom.ext fun b => by simp [hsymm _ b, hmul]
           chi_symm := hsymm
           chi_nondegenerate := fun a b h => by
             have hv : c a psi = c b psi := DFunLike.congr_fun h _
             rcases eq_one_or_psi a with rfl | rfl <;> rcases eq_one_or_psi b with rfl | rfl <;>
               simp [c, Units.ext_iff] at hv ⊢ <;> norm_num at hv
           tau := τ
           tau_sq := by
             rw [Fintype.card_multiplicative, ZMod.card, pow_two, hτ]
             norm_num }, rfl⟩

section Bases

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  {B : FusionBases ℂ C (fusion (A := Multiplicative (ZMod 2))) (some 1)}
  {R : Option (Multiplicative (ZMod 2)) → Option (Multiplicative (ZMod 2)) →
    Option (Multiplicative (ZMod 2)) → ℂˣ}
  {D : TambaraYamagamiDatum ℂ (Multiplicative (ZMod 2))}

/-- In standard bases the scalars on `σ ⊗ σ` determine the sign and the other scalars. -/
theorem relations (hR : B.HasBraiding R)
    (hD : ∀ x y z w p q, B.symbol x y z w p q = D.symbols x y z w p q) :
    (∀ x, R (some 1) x x = 1 ∧ R x (some 1) x = 1) ∧ R (some psi) (some psi) (some 1) = -1 ∧
      ((R none (some psi) none : ℂ) ^ 2 = -1) ∧
      R (some psi) none none = R none (some psi) none ∧
      (R none none (some 1) : ℂ) = R none (some psi) none * R none none (some psi) ∧
      (R none none (some psi) : ℂ) * R none none (some 1) =
        D.tau * (1 - R none (some psi) none) ∧
      (R none none (some 1) : ℂ) ^ 2 = D.tau * (1 + R none (some psi) none) := by
  have hex := hR.hexagon (S := D.fusionSymbols) rfl hD
  have hexi := hR.hexagon_inv (S := D.fusionSymbols) rfl hD
  have hτ := D.tau_ne_zero
  have hl : ∀ x, R (some 1) x x = 1 ∧ R x (some 1) x = 1 := fun x => by
    have h₁ := hex x (some 1) (some 1) x x x
    have h₂ := hexi x (some 1) (some 1) x x x
    rcases x with _ | a <;>
      simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols]
        at h₁ h₂ <;> exact ⟨Units.ext (by simpa using h₂), Units.ext (by simpa using h₁)⟩
  obtain ⟨hl1, hr1⟩ := hl none
  obtain ⟨hlp, hrp⟩ := hl (some psi)
  set u : ℂ := ↑(R (some psi) none none)
  set v : ℂ := ↑(R none (some psi) none)
  set s : ℂ := ↑(R (some psi) (some psi) (some 1))
  set a : ℂ := ↑(R none none (some 1))
  set b : ℂ := ↑(R none none (some psi))
  have hs : s = -1 := by
    have h := hex (some psi) none (some psi) none none (some 1)
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols,
      psi_mul_psi, chi_psi] at h
    refine mul_left_cancel₀ (Units.ne_zero (R (some psi) none none)) ?_
    linear_combination -h
  have hu : u * u = -1 := by
    have h := hex (some psi) none none (some 1) none none
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols,
      psi_ne_one.symm, psi_mul_psi, sum_two] at h
    linear_combination -h + hs
  have hab : a = v * b := by
    have h := hex none (some psi) none (some 1) none (some psi)
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols,
      psi_mul_psi] at h
    linear_combination h
  have huv : u = v := by
    have h := hexi none (some psi) none (some 1) none (some psi)
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols,
      psi_mul_psi] at h
    refine mul_right_cancel₀ (Units.ne_zero (R none none (some psi))) (Eq.trans ?_ hab)
    field_simp at h
    linear_combination h
  refine ⟨hl, Units.ext (hs.trans (by simp)), by rw [sq, ← huv, hu], Units.ext huv, hab, ?_, ?_⟩
  · have h := hex none none none none (some 1) (some psi)
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols, chi_psi,
      sum_two, hr1] at h
    refine mul_left_cancel₀ hτ ?_
    linear_combination -h
  · have h := hex none none none none (some 1) (some 1)
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, TambaraYamagamiDatum.symbols,
      sum_two, hr1] at h
    refine mul_left_cancel₀ hτ ?_
    linear_combination -h

/-- A root for the scalars on `σ ⊗ σ` of a category in which `σ` has twist `θ`. -/
theorem exists_root {θ : ℂ} (hθ : θ ^ 8 = -1) (hD : D.tau = θ ^ 2 / (1 + θ ^ 4)) :
    ∃ r : ℂˣ, (r : ℂ) ^ 2 = θ ^ 2 ∧ (r : ℂ) ^ 2 = (1 + θ ^ 4) * D.tau ∧
      (r⁻¹ : ℂˣ) + (r : ℂ) ^ 3 = θ * ((Real.sqrt 2 : ℝ) : ℂ) := by
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hs : s * s = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h0 : θ ≠ 0 := fun h => by simp [h] at hθ
  have h1 : 1 + θ ^ 4 ≠ 0 := fun h => by
    have : θ ^ 8 = 1 := by linear_combination (θ ^ 4 - 1) * h
    norm_num [hθ] at this
  let r : ℂˣ := Units.mk0 ((1 + θ ^ 4) / (θ * s)) (div_ne_zero h1 (mul_ne_zero h0 hs0))
  have h2 : (r : ℂ) ^ 2 = θ ^ 2 := by
    show ((1 + θ ^ 4) / (θ * s)) ^ 2 = θ ^ 2
    field_simp
    linear_combination hθ - θ ^ 4 * hs
  refine ⟨r, h2, by rw [h2, hD]; field_simp, ?_⟩
  rw [Units.val_inv_eq_inv_val, pow_succ, h2]
  show ((1 + θ ^ 4) / (θ * s))⁻¹ + θ ^ 2 * ((1 + θ ^ 4) / (θ * s)) = θ * s
  field_simp
  linear_combination hθ - θ ^ 4 * hs

/-- Bases of an Ising category in which the self-braiding of `σ` has trace `θ √2` can be rescaled
to have the symbols of the datum with sign `θ ² / (1 + θ ⁴)` and the scalars of its root. -/
theorem exists_bases (hR : B.HasBraiding R) {θ : ℂ}
    (htr : (R none none (some 1) : ℂ) + R none none (some psi) = θ * ((Real.sqrt 2 : ℝ) : ℂ))
    (hD : D.tau = θ ^ 2 / (1 + θ ^ 4)) :
    θ ^ 8 = -1 ∧ ∀ j r : ℂˣ, (j : ℂ) = θ ^ 4 → (r : ℂ) ^ 2 = (1 + θ ^ 4) * D.tau →
      (r⁻¹ : ℂˣ) + (r : ℂ) ^ 3 = θ * ((Real.sqrt 2 : ℝ) : ℂ) →
      ∃ B' : FusionBases ℂ C (fusion (A := Multiplicative (ZMod 2))) (some 1), B'.obj = B.obj ∧
        (∀ x y z w p q, B'.symbol x y z w p q = D.symbols x y z w p q) ∧
        B'.HasBraiding (braidingScalar D j r) := by
  obtain ⟨B', D', hobj, hs'⟩ := TambaraYamagamiDatum.exists_rescale_symbol_eq B
  obtain ⟨R', hR'⟩ := B'.exists_hasBraiding
  have hinv : ∀ c, R' none none (some c) = R none none (some c) := fun c =>
    hR.eq_of_iso hR' (fun x => eqToIso (congrFun hobj x).symm) (by simp [fusion])
  obtain ⟨hl, hs, hv, huv, hab, hne, haa⟩ := relations hR' hs'
  rw [← hinv, ← hinv] at htr
  set v : ℂ := ↑(R' none (some psi) none)
  set a : ℂ := ↑(R' none none (some 1))
  set b : ℂ := ↑(R' none none (some psi))
  have hτ : D'.tau * D'.tau = 1 / 2 := tau_mul_tau D'
  have hv1 : 1 + v ≠ 0 := fun h => by
    have : v ^ 2 = 1 := by linear_combination (v - 1) * h
    norm_num [hv] at this
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hθ2 : θ ^ 2 = D'.tau * (1 - v) := by
    have hsum : θ * s = (1 + v) * b := by rw [← htr, hab]; ring
    have hb : (b : ℂ) * b = -(D'.tau * (1 + v)) := by
      linear_combination (-v) * hne + v * b * hab + (b * b + D'.tau) * hv
    have h2 : θ ^ 2 * (s * s) = (1 + v) ^ 2 * (b * b) := by
      linear_combination (θ * s + (1 + v) * b) * hsum
    rw [hs2, hb] at h2
    linear_combination h2 / 2 - D'.tau / 2 * (v + 3) * hv
  have hθ4 : θ ^ 4 = -v := by
    linear_combination (θ ^ 2 + D'.tau * (1 - v)) * hθ2 + (1 - v) ^ 2 * hτ + hv / 2
  have hθ8 : θ ^ 8 = -1 := by linear_combination (θ ^ 4 - v) * hθ4 + hv
  obtain rfl : D' = D := datum_ext <| by
    rw [hD, eq_div_iff (by rw [hθ4]; intro h; exact hv1 (by linear_combination v * h + hv))]
    linear_combination -hθ2 + D'.tau * hθ4
  refine ⟨hθ8, fun j r hj hr htr' => ⟨B', hobj, hs', fun x y z hz => ?_⟩⟩
  have hjv : j = -R' none (some psi) none := Units.ext (by rw [hj, hθ4, Units.val_neg])
  have hr4 : ((r : ℂ) ^ 3) * v = ((r⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [hθ4] at hr
    linear_combination v * ((r : ℂ) ^ 2 + (1 - v) * D'.tau) * hr + v * (1 - v) ^ 2 * hτ +
      (v / 2 - 1) * hv
  have hb : R' none none (some psi) = r ^ 3 := Units.ext <| by
    refine mul_left_cancel₀ hv1 ?_
    rw [Units.val_pow_eq_pow_val]
    linear_combination htr - htr' - hab - hr4
  have ha : R' none none (some 1) = r⁻¹ := Units.ext <| by
    rw [← hr4]
    refine hab.trans ?_
    rw [show b = (r : ℂ) ^ 3 from congrArg Units.val hb]
    ring
  refine (hR' x y z hz).trans ?_
  congr 2
  have hχ : D'.chi psi psi = -1 := Units.ext (by simp [chi_psi])
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;> simp [fusion] at hz <;>
    (try rcases eq_one_or_psi x with rfl | rfl) <;> (try rcases eq_one_or_psi y with rfl | rfl) <;>
    (try rcases eq_one_or_psi z with rfl | rfl) <;>
    (try simp [psi_ne_one.symm, psi_mul_psi] at hz) <;>
    simp [braidingScalar, hs, hχ, hb, ha, huv, hjv, (hl none).1, (hl none).2,
      (hl (some 1)).1, (hl (some psi)).1, (hl (some psi)).2]

end Bases

end Canon.IsingSymbols
