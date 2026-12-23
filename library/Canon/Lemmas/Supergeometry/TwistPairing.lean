import Canon.Lemmas.Supergeometry.MultiplierLaws
import Canon.Lemmas.Supergeometry.TwistSections

/-!
# The pairing of sections of the twist

The lines of the twist `T^n` are their own duals: two sections have a function as their product.

## Main definitions

* `Supermanifold.OddFamily.TwistSection.pairing`: the product of two sections.

## Main results

* `Supermanifold.OddFamily.eq_of_pullTo_eq`: functions on the parameters are determined by their
  pullbacks to frames.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.OddFamily

variable {S T : Supermanifold.{u}} {Y : OddFamily S} {U V : Opens S.space} {n : ℤ} {k : ℕ}

/-- Functions on the parameters of a proper family are determined by their pullbacks to frames. -/
theorem eq_of_pullTo_eq (hY : IsProperMap Y.proj.toContinuousMap) {a b : S.functions U}
    (h : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (hφ : φ.IsOver U),
      φ.base.pullTo hφ a = φ.base.pullTo hφ b) : a = b :=
  (TwistSection.bijective_ofFunction (n := 0) Even.zero hY).1 (TwistSection.ext h)

namespace TwistSection

/-- The coefficientwise product of two sections of `T^n`, a section of its square. -/
def mul (s t : Y.TwistSection n U) : Y.TwistSection (n + n) U where
  coeff φ h := s.coeff φ h * t.coeff φ h
  coeff_change φ φ' f σ e hb he h h' := by
    rw [s.coeff_change φ φ' f σ e hb he h h', t.coeff_change φ φ' f σ e hb he h h',
      multiplier_add, (commute_multiplier n σ e _).symm.mul_mul_mul_comm]
    exact congrArg _ (map_mul f.onGlobal.toAlgHom _ _).symm

theorem exists_pairing (hY : IsProperMap Y.proj.toContinuousMap) (s t : Y.TwistSection n U) :
    ∃ a : S.functions U, ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (h : φ.IsOver U),
      φ.base.pullTo h a = s.coeff φ h * t.coeff φ h := by
  obtain ⟨a, ha⟩ := (bijective_ofFunction (Even.add_self n) hY).2 (s.mul t)
  exact ⟨a, fun φ h => congrArg (fun s : Y.TwistSection (n + n) U => s.coeff φ h) ha⟩

/-- The function on the parameters that is the product of the coefficients of two sections of `T^n`
in each frame. -/
def pairing (hY : IsProperMap Y.proj.toContinuousMap) (s t : Y.TwistSection n U) : S.functions U :=
  (s.exists_pairing hY t).choose

theorem pullTo_pairing (hY : IsProperMap Y.proj.toContinuousMap) (s t : Y.TwistSection n U)
    (φ : Y.Frame T k) (h : φ.IsOver U) :
    φ.base.pullTo h (s.pairing hY t) = s.coeff φ h * t.coeff φ h :=
  (s.exists_pairing hY t).choose_spec φ h

end TwistSection

end Supermanifold.OddFamily
