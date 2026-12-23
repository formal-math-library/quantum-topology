import Canon.Lemmas.LowRank.HardCoreFiveCyclicRule
import Canon.Lemmas.LowRank.HardCoreFiveThreeNumbers

/-!
# The fusion rule of modular data of rank five with the `S`-matrix of `PSU(3)` at level `4`

* `ModularData.IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_S`: modular data on five labels
  whose `S`-matrix has the entries of the root lattice objects of `SU(3)` at level `4`, written
  with a root `c` of `X ^ 3 - 2 X ^ 2 - X + 1` and the two roots of `X ^ 2 + X + 2`, have the
  fusion rule `ModularData.psu3FourRule`.
-/

namespace ModularData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Modular data on the five labels `one`, `x`, `y`, `u`, `v` whose `S`-matrix has the rows
`(1, c² - c, c² - 1, c, c)`, `(c² - c, c² - 1, -1, -c, -c)`, `(c² - 1, -1, -(c² - c), c, c)`,
`(c, -c, c, X c, X' c)` and `(c, -c, c, X' c, X c)`, for a root `c` of `X ^ 3 - 2 X ^ 2 - X + 1`
and the two roots `X`, `X'` of `X ^ 2 + X + 2`, have the fusion rule of the root lattice objects
of `SU(3)` at level `4`.  The rows divided by their first entries are the five characters of
that rule. -/
theorem IsCongruenceData.fusionRuleEquiv_psu3FourRule_of_S
    (h : IsCongruenceData N dual one S d θ D γ) {x y u v : I}
    (hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v)
    (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y)
    (hv1 : v ≠ one) (hvx : v ≠ x) (hvy : v ≠ y) (huv : u ≠ v)
    {c X X' : ℂ} (hc : c ^ 3 = 2 * c ^ 2 + c - 1) (h1 : X + X' = -1) (h2 : X * X' = 2)
    (hdx : d x = c ^ 2 - c) (hdy : d y = c ^ 2 - 1) (hdu : d u = c) (hdv : d v = c)
    (hxx : S x x = c ^ 2 - 1) (hxy' : S x y = -1) (hxu : S x u = -c) (hxv : S x v = -c)
    (hyy : S y y = -(c ^ 2 - c)) (hyu : S y u = c) (hyv : S y v = c)
    (huu : S u u = X * c) (huv' : S u v = X' * c) (hvv : S v v = X * c) :
    FusionRuleEquiv N psu3FourRule := by
  have hp := h.pre
  have hc0 : c ≠ 0 := hdu ▸ hp.hd u
  have hcx : c ^ 2 - c ≠ 0 := hdx ▸ hp.hd x
  have hcy : c ^ 2 - 1 ≠ 0 := hdy ▸ hp.hd y
  -- the relabelling
  set g : Fin 5 → I := ![one, y, u, v, x] with hg
  have hginj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [hg, hx, hy, hxy, hu1, hux, huy, hv1, hvx, hvy, huv, hx.symm, hy.symm, hxy.symm,
        hu1.symm, hux.symm, huy.symm, hv1.symm, hvx.symm, hvy.symm, huv.symm] at hab ⊢
  have hgsurj : Function.Surjective g := by
    intro w
    rcases hmem w with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨4, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  set e : I ≃ Fin 5 := (Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm with he
  have heg : ∀ k, e (g k) = k := fun k => by
    rw [he]
    exact (Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm_apply_apply k
  -- the entries of the `S`-matrix
  have hS1 : ∀ w, S one w = d w := fun w => by rw [hp.hsymm, hp.hone]
  have eyx : S y x = -1 := by rw [hp.hsymm, hxy']
  have eux : S u x = -c := by rw [hp.hsymm, hxu]
  have evx : S v x = -c := by rw [hp.hsymm, hxv]
  have euy : S u y = c := by rw [hp.hsymm, hyu]
  have evy : S v y = c := by rw [hp.hsymm, hyv]
  have evu : S v u = X' * c := by rw [hp.hsymm, huv']
  -- the two other roots of the cubic
  have hc1 : 1 - c ≠ 0 := by
    intro h0
    apply hcx
    linear_combination (-c) * h0
  have hc1' : c - 1 ≠ 0 := by
    intro h0
    apply hcx
    linear_combination c * h0
  set c₁ : ℂ := 1 / (1 - c) with hc₁
  set c₂ : ℂ := (c - 1) / c with hc₂
  have hc₁' : c₁ ^ 3 = 2 * c₁ ^ 2 + c₁ - 1 := by
    rw [hc₁]
    field_simp
    linear_combination (-1 : ℂ) * hc
  have hc₂' : c₂ ^ 3 = 2 * c₂ ^ 2 + c₂ - 1 := by
    rw [hc₂]
    field_simp
    linear_combination (-1 : ℂ) * hc
  have rx1 : -1 / (c ^ 2 - c) = c₁ ^ 2 - 1 := by
    rw [hc₁]
    field_simp
    linear_combination (c - 1) * hc
  have rx2 : -c / (c ^ 2 - c) = c₁ := by
    rw [hc₁]
    field_simp
    ring
  have rx3 : (c ^ 2 - 1) / (c ^ 2 - c) = c₁ ^ 2 - c₁ := by
    rw [hc₁]
    field_simp
    linear_combination (c - 1) * hc
  have ry1 : -(c ^ 2 - c) / (c ^ 2 - 1) = c₂ ^ 2 - 1 := by
    rw [hc₂]
    field_simp
    linear_combination (1 - c) * hc
  have ry2 : c / (c ^ 2 - 1) = c₂ := by
    rw [hc₂]
    field_simp
    linear_combination (-1 : ℂ) * hc
  have ry3 : -1 / (c ^ 2 - 1) = c₂ ^ 2 - c₂ := by
    rw [hc₂]
    field_simp
    linear_combination hc
  -- the characters
  set W : I → Fin 5 → ℂ := fun j =>
    if j = one then ![1, c ^ 2 - 1, c, c, c ^ 2 - c]
    else if j = x then ![1, c₁ ^ 2 - 1, c₁, c₁, c₁ ^ 2 - c₁]
    else if j = y then ![1, c₂ ^ 2 - 1, c₂, c₂, c₂ ^ 2 - c₂]
    else if j = u then ![1, 1, X, X', -1]
    else ![1, 1, X', X, -1] with hW
  have hW₁ : W one = ![1, c ^ 2 - 1, c, c, c ^ 2 - c] := by
    simp [hW]
  have hWx : W x = ![1, c₁ ^ 2 - 1, c₁, c₁, c₁ ^ 2 - c₁] := by
    simp [hW, hx]
  have hWy : W y = ![1, c₂ ^ 2 - 1, c₂, c₂, c₂ ^ 2 - c₂] := by
    simp [hW, hy, hxy.symm]
  have hWu : W u = ![1, 1, X, X', -1] := by
    simp [hW, hu1, hux, huy]
  have hWv : W v = ![1, 1, X', X, -1] := by
    simp [hW, hv1, hvx, hvy, huv.symm]
  have hM : ∀ j a b, W j a * W j b = ∑ k, (psu3FourRule a b k : ℂ) * W j k := by
    intro j a b
    rcases hmem j with rfl | rfl | rfl | rfl | rfl
    · rw [hW₁]
      exact psu3FourRule_character_of_cubic hc a b
    · rw [hWx]
      exact psu3FourRule_character_of_cubic hc₁' a b
    · rw [hWy]
      exact psu3FourRule_character_of_cubic hc₂' a b
    · rw [hWu]
      exact psu3FourRule_character_of_quadratic h1 h2 a b
    · rw [hWv]
      exact psu3FourRule_character_of_quadratic (by rw [add_comm, h1]) (by rw [mul_comm, h2]) a b
  have hw : ∀ j w, S j w / d j = (1 : ℂ) * W j (e w) := by
    intro j w
    obtain ⟨k, rfl⟩ := hgsurj w
    rw [heg, one_mul]
    rcases hmem j with rfl | rfl | rfl | rfl | rfl
    · rw [hW₁, hp.hd1, div_one, hS1]
      fin_cases k <;> simp [hg, hp.hd1, hdx, hdy, hdu, hdv]
    · rw [hWx, hdx]
      fin_cases k
      · simpa [hg, hp.hone, hdx] using div_self hcx
      · simpa [hg, hxy'] using rx1
      · simpa [hg, hxu] using rx2
      · simpa [hg, hxv] using rx2
      · simpa [hg, hxx] using rx3
    · rw [hWy, hdy]
      fin_cases k
      · simpa [hg, hp.hone, hdy] using div_self hcy
      · simpa [hg, hyy] using ry1
      · simpa [hg, hyu] using ry2
      · simpa [hg, hyv] using ry2
      · simpa [hg, eyx] using ry3
    · rw [hWu, hdu]
      fin_cases k
      · simpa [hg, hp.hone, hdu] using div_self hc0
      · simpa [hg, euy] using div_self hc0
      · simpa [hg, huu] using mul_div_cancel_right₀ X hc0
      · simpa [hg, huv'] using mul_div_cancel_right₀ X' hc0
      · simpa [hg, eux] using neg_div_self hc0
    · rw [hWv, hdv]
      fin_cases k
      · simpa [hg, hp.hone, hdv] using div_self hc0
      · simpa [hg, evy] using div_self hc0
      · simpa [hg, evu] using mul_div_cancel_right₀ X' hc0
      · simpa [hg, hvv] using mul_div_cancel_right₀ X hc0
      · simpa [hg, evx] using neg_div_self hc0
  refine ⟨e, fun a b k => ?_⟩
  have key := h.natCast_N_eq_of_div_dim_eq e (fun a b k => (psu3FourRule a b k : ℂ))
    (ε := fun _ => 1) (fun _ => one_mul 1) W hw hM a b k
  rw [one_mul, one_mul, one_mul] at key
  exact_mod_cast key

end ModularData
