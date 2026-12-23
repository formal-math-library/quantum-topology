import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Zorn

/-!
# Small quadratic forms with values in `ℂˣ`

Raw data for the examples of pre-metric groups: functions from small abelian groups to the
fourth roots of unity in `ℂˣ`, written through the unit group of the Gaussian integers, where
equality is decidable. Nothing here depends on the library's notions, so that tests and
counter-proofs can both use it.
-/

namespace MetricGroupExamples

/-- The unit group of the Gaussian integers, mapped into `ℂˣ`. -/
def gaussUnit : GaussianIntˣ →* ℂˣ :=
  Units.map (GaussianInt.toComplex : GaussianInt →* ℂ)

/-- `gaussUnit` is injective. -/
theorem gaussUnit_injective : Function.Injective gaussUnit :=
  Units.map_injective fun _ _ h => GaussianInt.toComplex_inj.mp h

/-- `gaussUnit a = 1` only for `a = 1`. -/
theorem gaussUnit_eq_one_iff (a : GaussianIntˣ) : gaussUnit a = 1 ↔ a = 1 := by
  rw [← map_one gaussUnit]
  exact gaussUnit_injective.eq_iff

/-- The Gaussian unit `i`. -/
def iG : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

/-- `gaussUnit` sends the Gaussian unit `i` to the complex number `i`. -/
theorem gaussUnit_iG : ((gaussUnit iG : ℂˣ) : ℂ) = Complex.I := by
  simp [gaussUnit, iG, GaussianInt.toComplex_def]

/-- `gaussUnit` sends `-1` to `-1`. -/
theorem gaussUnit_neg_one : gaussUnit (-1) = -1 := by
  ext
  simp [gaussUnit]

/-- `(-1)^{xy}` on `(ℤ/2)²`, in Gaussian units. -/
def hypG (x : ZMod 2 × ZMod 2) : GaussianIntˣ := if x.1 = 1 ∧ x.2 = 1 then -1 else 1

/-- `i^{x²}` on `ℤ/2`, in Gaussian units. -/
def semG (x : ZMod 2) : GaussianIntˣ := if x = 1 then iG else 1

/-- `(-1)^x` on `ℤ/2`, in Gaussian units. -/
def sgnG (x : ZMod 2) : GaussianIntˣ := if x = 1 then -1 else 1

/-- `(-1)^{xy} i^{z²}` on `(ℤ/2)² × ℤ/2`, in Gaussian units. -/
def hypSemG (x : (ZMod 2 × ZMod 2) × ZMod 2) : GaussianIntˣ := hypG x.1 * semG x.2

/-- The hyperbolic plane `(x, y) ↦ (-1)^{xy}` on `(ℤ/2)²`, with values in `ℂˣ`. -/
def hypFun (x : ZMod 2 × ZMod 2) : ℂˣ := gaussUnit (hypG x)

/-- The semion `x ↦ i^{x²}` on `ℤ/2`, with values in `ℂˣ`. -/
def semFun (x : ZMod 2) : ℂˣ := gaussUnit (semG x)

/-- The sign `x ↦ (-1)^x` on `ℤ/2`, with values in `ℂˣ`. -/
def sgnFun (x : ZMod 2) : ℂˣ := gaussUnit (sgnG x)

/-- `(x, y, z) ↦ (-1)^{xy} i^{z²}` on `(ℤ/2)² × ℤ/2`, with values in `ℂˣ`. -/
def hypSemFun (x : (ZMod 2 × ZMod 2) × ZMod 2) : ℂˣ := gaussUnit (hypSemG x)

section Laws

variable {G : Type} [AddCommGroup G] (f : G → GaussianIntˣ)

/-- Evenness passes from a function in Gaussian units to its image in `ℂˣ`. -/
theorem neg_of (h : ∀ g, f (-g) = f g) (g : G) : gaussUnit (f (-g)) = gaussUnit (f g) :=
  congrArg _ (h g)

/-- Bimultiplicativity of `(g, h) ↦ f (g + h) / (f g * f h)` passes to the image in `ℂˣ`. -/
theorem bimul_of
    (h : ∀ g₁ g₂ k, f (g₁ + g₂ + k) / (f (g₁ + g₂) * f k) =
      f (g₁ + k) / (f g₁ * f k) * (f (g₂ + k) / (f g₂ * f k))) (g₁ g₂ k : G) :
    gaussUnit (f (g₁ + g₂ + k)) / (gaussUnit (f (g₁ + g₂)) * gaussUnit (f k)) =
      gaussUnit (f (g₁ + k)) / (gaussUnit (f g₁) * gaussUnit (f k)) *
        (gaussUnit (f (g₂ + k)) / (gaussUnit (f g₂) * gaussUnit (f k))) := by
  simp only [← map_mul, ← map_div]
  exact congrArg _ (h g₁ g₂ k)

variable (Q : QuadraticMap ℤ G (Additive ℂˣ))

/-- A quadratic map with values `gaussUnit (f x)` vanishes exactly where `f` is `1`. -/
theorem apply_eq_zero_iff (hQ : ∀ x, Q x = Additive.ofMul (gaussUnit (f x))) (x : G) :
    Q x = 0 ↔ f x = 1 := by
  rw [hQ, ofMul_eq_zero, gaussUnit_eq_one_iff]

/-- The polar form of a quadratic map with values `gaussUnit (f x)` vanishes at `(x, y)` exactly
when `f (x + y) = f x * f y`. -/
theorem polar_eq_zero_iff (hQ : ∀ x, Q x = Additive.ofMul (gaussUnit (f x))) (x y : G) :
    QuadraticMap.polar Q x y = 0 ↔ f (x + y) = f x * f y := by
  rw [QuadraticMap.polar, hQ, hQ, hQ, ← ofMul_div, ← ofMul_div, ofMul_eq_zero, ← map_div,
    ← map_div, gaussUnit_eq_one_iff, div_div, div_eq_one]

end Laws

/-- The function `hypG` is even: it takes the same value at `-g` and at `g`. -/
theorem hypG_neg : ∀ g, hypG (-g) = hypG g := by decide

/-- The polar form `(g, h) ↦ hypG (g + h) / (hypG g * hypG h)` of `hypG` is multiplicative in its
first argument. -/
theorem hypG_bimul : ∀ g₁ g₂ k, hypG (g₁ + g₂ + k) / (hypG (g₁ + g₂) * hypG k) =
    hypG (g₁ + k) / (hypG g₁ * hypG k) * (hypG (g₂ + k) / (hypG g₂ * hypG k)) := by decide

/-- The function `semG` is even: it takes the same value at `-g` and at `g`. -/
theorem semG_neg : ∀ g, semG (-g) = semG g := by decide

/-- The polar form `(g, h) ↦ semG (g + h) / (semG g * semG h)` of `semG` is multiplicative in its
first argument. -/
theorem semG_bimul : ∀ g₁ g₂ k, semG (g₁ + g₂ + k) / (semG (g₁ + g₂) * semG k) =
    semG (g₁ + k) / (semG g₁ * semG k) * (semG (g₂ + k) / (semG g₂ * semG k)) := by decide

/-- The function `sgnG` is even: it takes the same value at `-g` and at `g`. -/
theorem sgnG_neg : ∀ g, sgnG (-g) = sgnG g := by decide

/-- The polar form `(g, h) ↦ sgnG (g + h) / (sgnG g * sgnG h)` of `sgnG` is multiplicative in its
first argument. -/
theorem sgnG_bimul : ∀ g₁ g₂ k, sgnG (g₁ + g₂ + k) / (sgnG (g₁ + g₂) * sgnG k) =
    sgnG (g₁ + k) / (sgnG g₁ * sgnG k) * (sgnG (g₂ + k) / (sgnG g₂ * sgnG k)) := by decide

/-- The function `hypSemG` is even: it takes the same value at `-g` and at `g`. -/
theorem hypSemG_neg : ∀ g, hypSemG (-g) = hypSemG g := by decide

set_option maxRecDepth 100000 in
/-- The polar form `(g, h) ↦ hypSemG (g + h) / (hypSemG g * hypSemG h)` of `hypSemG` is
multiplicative in its first argument. -/
theorem hypSemG_bimul : ∀ g₁ g₂ k, hypSemG (g₁ + g₂ + k) / (hypSemG (g₁ + g₂) * hypSemG k) =
    hypSemG (g₁ + k) / (hypSemG g₁ * hypSemG k) *
      (hypSemG (g₂ + k) / (hypSemG g₂ * hypSemG k)) := by decide

/-- The hyperbolic plane `hypFun` is even: it takes the same value at `-g` and at `g`. -/
theorem hypFun_neg : ∀ g, hypFun (-g) = hypFun g := neg_of hypG hypG_neg

/-- The polar form `(g, h) ↦ hypFun (g + h) / (hypFun g * hypFun h)` of `hypFun` is multiplicative
in its first argument. -/
theorem hypFun_bimul : ∀ g₁ g₂ k, hypFun (g₁ + g₂ + k) / (hypFun (g₁ + g₂) * hypFun k) =
    hypFun (g₁ + k) / (hypFun g₁ * hypFun k) * (hypFun (g₂ + k) / (hypFun g₂ * hypFun k)) :=
  bimul_of hypG hypG_bimul

/-- The semion `semFun` is even: it takes the same value at `-g` and at `g`. -/
theorem semFun_neg : ∀ g, semFun (-g) = semFun g := neg_of semG semG_neg

/-- The polar form `(g, h) ↦ semFun (g + h) / (semFun g * semFun h)` of `semFun` is multiplicative
in its first argument. -/
theorem semFun_bimul : ∀ g₁ g₂ k, semFun (g₁ + g₂ + k) / (semFun (g₁ + g₂) * semFun k) =
    semFun (g₁ + k) / (semFun g₁ * semFun k) * (semFun (g₂ + k) / (semFun g₂ * semFun k)) :=
  bimul_of semG semG_bimul

/-- The sign `sgnFun` is even: it takes the same value at `-g` and at `g`. -/
theorem sgnFun_neg : ∀ g, sgnFun (-g) = sgnFun g := neg_of sgnG sgnG_neg

/-- The polar form `(g, h) ↦ sgnFun (g + h) / (sgnFun g * sgnFun h)` of `sgnFun` is multiplicative
in its first argument. -/
theorem sgnFun_bimul : ∀ g₁ g₂ k, sgnFun (g₁ + g₂ + k) / (sgnFun (g₁ + g₂) * sgnFun k) =
    sgnFun (g₁ + k) / (sgnFun g₁ * sgnFun k) * (sgnFun (g₂ + k) / (sgnFun g₂ * sgnFun k)) :=
  bimul_of sgnG sgnG_bimul

/-- The function `hypSemFun` is even: it takes the same value at `-g` and at `g`. -/
theorem hypSemFun_neg : ∀ g, hypSemFun (-g) = hypSemFun g := neg_of hypSemG hypSemG_neg

/-- The polar form `(g, h) ↦ hypSemFun (g + h) / (hypSemFun g * hypSemFun h)` of `hypSemFun` is
multiplicative in its first argument. -/
theorem hypSemFun_bimul : ∀ g₁ g₂ k,
    hypSemFun (g₁ + g₂ + k) / (hypSemFun (g₁ + g₂) * hypSemFun k) =
      hypSemFun (g₁ + k) / (hypSemFun g₁ * hypSemFun k) *
        (hypSemFun (g₂ + k) / (hypSemFun g₂ * hypSemFun k)) :=
  bimul_of hypSemG hypSemG_bimul

/-- The hyperbolic plane takes the value `-1` at `(1, 1)` and `1` elsewhere. -/
theorem hypFun_apply (x : ZMod 2 × ZMod 2) : hypFun x = if x.1 = 1 ∧ x.2 = 1 then -1 else 1 := by
  unfold hypFun hypG
  split_ifs
  · exact gaussUnit_neg_one
  · exact map_one _

/-- The sign takes the value `-1` at `1` and `1` at `0`. -/
theorem sgnFun_apply (x : ZMod 2) : sgnFun x = if x = 1 then -1 else 1 := by
  unfold sgnFun sgnG
  split_ifs
  · exact gaussUnit_neg_one
  · exact map_one _

/-- The semion takes the value `i` at `1`. -/
theorem semFun_one : ((semFun 1 : ℂˣ) : ℂ) = Complex.I := gaussUnit_iG

universe u v

/-- For a finite abelian group `A` and a field `k` there are at most `|A|` homomorphisms from `A`
to `kˣ` (independence of characters), so an injective map from `A` to them is bijective. -/
theorem bijective_of_injective {A : Type u} [AddCommGroup A] [Finite A] {k : Type v} [Field k]
    {φ : A → (A →ₗ[ℤ] Additive kˣ)} (hφ : Function.Injective φ) : Function.Bijective φ := by
  classical
  let ψ : (A →ₗ[ℤ] Additive kˣ) → (Multiplicative A →* k) := fun f =>
    { toFun := fun a => ((Additive.toMul (f (Multiplicative.toAdd a)) : kˣ) : k)
      map_one' := by rw [toAdd_one, map_zero, toMul_zero, Units.val_one]
      map_mul' := fun a b => by rw [toAdd_mul, map_add, toMul_add, Units.val_mul] }
  have hψ : Function.Injective ψ := fun f g h => LinearMap.ext fun a =>
    Additive.toMul.injective (Units.ext (DFunLike.congr_fun h (Multiplicative.ofAdd a)))
  have hli := (linearIndependent_monoidHom (Multiplicative A) k).comp ψ hψ
  have : Finite (A →ₗ[ℤ] Additive kˣ) := hli.finite
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (Multiplicative A)
  have := Fintype.ofFinite (A →ₗ[ℤ] Additive kˣ)
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at h
  refine hφ.bijective_of_nat_card_le ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact h.trans (le_of_eq (Fintype.card_congr (Equiv.refl A)))

/-- A quadratic map on a finite group with values `gaussUnit (f x)` has a bijective polar form as
soon as only `0` pairs trivially with everything, a condition on `f` alone. -/
theorem polarBilin_bijective {G : Type} [AddCommGroup G] [Finite G] (f : G → GaussianIntˣ)
    (Q : QuadraticMap ℤ G (Additive ℂˣ)) (hQ : ∀ x, Q x = Additive.ofMul (gaussUnit (f x)))
    (hf : ∀ x, (∀ y, f (x + y) = f x * f y) → x = 0) : Function.Bijective Q.polarBilin :=
  bijective_of_injective ((injective_iff_map_eq_zero _).mpr fun x hx => hf x fun y =>
    (polar_eq_zero_iff f Q hQ x y).mp (by
      rw [← QuadraticMap.polarBilin_apply_apply, hx, LinearMap.zero_apply]))

/-- The polar form of `hypG` is nondegenerate: if `hypG (x + y) = hypG x * hypG y` for all `y`, then
`x = 0`. -/
theorem hypG_nondeg : ∀ x, (∀ y, hypG (x + y) = hypG x * hypG y) → x = 0 := by decide

/-- The polar form of `semG` is nondegenerate: if `semG (x + y) = semG x * semG y` for all `y`, then
`x = 0`. -/
theorem semG_nondeg : ∀ x, (∀ y, semG (x + y) = semG x * semG y) → x = 0 := by decide

/-- The polar form of `hypSemG` is nondegenerate: if `hypSemG (x + y) = hypSemG x * hypSemG y` for
all `y`, then `x = 0`. -/
theorem hypSemG_nondeg : ∀ x, (∀ y, hypSemG (x + y) = hypSemG x * hypSemG y) → x = 0 := by
  decide

/-- If `g ≠ 0`, the quotient of a group by its trivial subgroup, formed inside the orthogonal
complement of the trivial subgroup for any bilinear map, has more than one element. -/
theorem not_subsingleton_bot_quotient {G N : Type*} [AddCommGroup G] [AddCommGroup N]
    (B : G →ₗ[ℤ] G →ₗ[ℤ] N) {g : G} (hg : g ≠ 0) :
    ¬ Subsingleton (((⊥ : Submodule ℤ G).orthogonalBilin B) ⧸
      (⊥ : Submodule ℤ G).comap ((⊥ : Submodule ℤ G).orthogonalBilin B).subtype) := fun h => by
  have hmem : ∀ x : G, x ∈ (⊥ : Submodule ℤ G).orthogonalBilin B := fun x n hn => by
    rw [(Submodule.mem_bot ℤ).mp hn]
    exact LinearMap.map_zero₂ _ _
  have key := h.elim (Submodule.Quotient.mk ⟨g, hmem g⟩) (Submodule.Quotient.mk ⟨0, hmem 0⟩)
  rw [Submodule.Quotient.eq] at key
  have key' : g - 0 ∈ (⊥ : Submodule ℤ G) := key
  rw [sub_zero] at key'
  exact hg ((Submodule.mem_bot ℤ).mp key')

end MetricGroupExamples
