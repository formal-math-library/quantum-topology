/-
Split central extensions by the integers.
-/
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic

/-!
# The class of an extension is zero exactly when it splits

A homomorphic section has factor set zero.  Conversely, when the factor set is the coboundary of
an integral one-cochain, correcting the section by the powers of the generator gives a
homomorphic section.

## Main results

* `StableMappingClass.IsExtensionClass.eq_zero_of_section`
* `StableMappingClass.IsExtensionClass.eq_zero_iff_exists_section`
-/

universe u

open groupCohomology CategoryTheory

namespace StableMappingClass

/-- A split extension has class zero, with any coefficients. -/
theorem IsExtensionClass.eq_zero_of_section {k B : Type u} [CommRing k] [Group B] {A : Type*}
    [Group A] {q : A →* B} {t : A} {e : groupCohomology (Rep.trivial k B k) 2}
    (h : IsExtensionClass q t e) (σ : B →* A) (hσ : q.comp σ = MonoidHom.id B) : e = 0 :=
  h.unique ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, σ, fun _ _ => 0, 0, DFunLike.congr_fun hσ,
    fun a b => by rw [zpow_zero, one_mul, map_mul],
    fun x => by rw [map_zero]; exact Int.cast_zero.symm, map_zero _⟩

variable {B : Type} [Group B] {A : Type*} [Group A] {q : A →* B} {t : A}

/-- **The integral class vanishes exactly for split extensions.** -/
theorem IsExtensionClass.eq_zero_iff_exists_section {e : groupCohomology (Rep.trivial ℤ B ℤ) 2}
    (h : IsExtensionClass q t e) : e = 0 ↔ ∃ σ : B →* A, q.comp σ = MonoidHom.id B := by
  refine ⟨fun h0 => ?_, fun ⟨σ, hσ⟩ => h.eq_zero_of_section σ hσ⟩
  obtain ⟨-, hc, -, hk, s, c, z, hs, hfs, hz, hze⟩ := h
  rw [← hze, TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1] at h0
  obtain ⟨w, hw⟩ := h0
  let m : B → ℤ := fun b => w ![b]
  have hm : ∀ a b, c a b = m b - m (a * b) + m a := by
    intro a b
    have hwm : w = fun y => m (y 0) := funext fun y =>
      congrArg w (funext fun i => by fin_cases i; rfl)
    have e₁ := congrFun (congrArg (iCocycles _ 2) hw) ![a, b]
    rw [hz] at e₁
    refine (Int.cast_id.symm.trans e₁.symm).trans ?_
    refine (congrFun (ConcreteCategory.congr_hom
      ((inhomogeneousCochains _).toCycles_i 1 2) w) ![a, b]).trans ?_
    rw [inhomogeneousCochains.d_def]
    conv_lhs => rw [hwm]
    exact d_one_apply m ![a, b]
  have hpow : ∀ (i : ℤ) (y : A), y * t ^ i = t ^ i * y := fun i y =>
    zpow_mul_comm_of_mem_center hc i y
  refine ⟨MonoidHom.mk' (fun b => t ^ (-m b) * s b) fun a b => ?_, MonoidHom.ext fun b => ?_⟩
  · rw [mul_assoc, ← mul_assoc (s a), hpow, mul_assoc, hfs, ← mul_assoc, ← mul_assoc, ← zpow_add,
      ← zpow_add, hm]
    congr 2
    ring
  · have ht : q t = 1 := MonoidHom.mem_ker.1 (hk ▸ Subgroup.mem_zpowers t)
    simp [ht, hs]

end StableMappingClass
