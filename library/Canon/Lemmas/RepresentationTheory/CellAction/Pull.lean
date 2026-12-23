import Canon.Lemmas.RepresentationTheory.CellAction.Parts
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The ideal one step beyond

The ideal `pull t J` of polynomials whose two parts at `t` lie in `J` annihilates the generator of
the module of `J` twisted at `t`. It inherits from `J` its behaviour in degrees: the top degree
goes up by one.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type*} [Field k]

/-- The quotient by an ideal lives in degrees up to `d`, is not zero there, and pairs degree one
with degree `d - 1` without kernel. -/
structure HasTop (J : Ideal (MvPolynomial S k)) (d : ℕ) : Prop where
  one_le : 1 ≤ d
  mem : ∀ {n f}, d < n → f.IsHomogeneous n → f ∈ J
  exists_not_mem : ∃ f, f.IsHomogeneous d ∧ f ∉ J
  socle : ∀ {f}, f.IsHomogeneous 1 → (∀ g, g.IsHomogeneous (d - 1) → f * g ∈ J) → f ∈ J

theorem eq_C_of_isHomogeneous_zero {f : MvPolynomial S k} (hf : f.IsHomogeneous 0) :
    f = C (coeff 0 f) := by
  rw [← homogeneousComponent_zero, homogeneousComponent_eq_self hf]

/-- The quotient by an ideal containing all variables but one and the square of that one, but not
that variable, has top degree one. -/
theorem hasTop_one {J : Ideal (MvPolynomial S k)} (hsq : ∀ a b, (X a * X b : MvPolynomial S k) ∈ J)
    (hne : ∃ f, f.IsHomogeneous 1 ∧ f ∉ J) : HasTop J 1 := by
  refine ⟨le_rfl, fun {n f} hn hf => ?_, hne, fun {f} hf hg => ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
    have hmem : f ∈ (homogeneousSubmodule S k 1) ^ 2 * (homogeneousSubmodule S k 1) ^ p := by
      rw [← pow_add, homogeneousSubmodule_one_pow, add_comm]; exact hf
    have hle : (homogeneousSubmodule S k 1) ^ 2 * (homogeneousSubmodule S k 1) ^ p ≤
        J.restrictScalars k := by
      refine Submodule.mul_le.2 fun a ha b _ => Ideal.mul_mem_right b J ?_
      rw [homogeneousSubmodule_one_eq_span_X, pow_two, Submodule.span_mul_span] at ha
      refine (Submodule.span_le (p := J.restrictScalars k)).2 ?_ ha
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact hsq a b
    exact hle hmem
  · have := hg 1 (isHomogeneous_one _ _)
    rwa [mul_one] at this

namespace Weights

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] (Ω : Weights k S)

/-- The polynomials whose parts at `t` lie in `J`. -/
noncomputable def pull (t : S) (J : Ideal (MvPolynomial S k)) : Ideal (MvPolynomial S k) where
  carrier := {f | Ω.evenPart t f ∈ J ∧ Ω.oddPart t f ∈ J}
  zero_mem' := by simp [evenPart, oddPart]
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, evenPart, oddPart, map_add] at hp hq ⊢
    constructor
    · convert add_mem hp.1 hq.1 using 1; ring
    · convert add_mem hp.2 hq.2 using 1; ring
  smul_mem' r p hp := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, (Ω.evenPart_mul t r p).1,
      (Ω.evenPart_mul t r p).2] at hp ⊢
    exact ⟨add_mem (J.mul_mem_left _ hp.1) (J.mul_mem_left _ (J.mul_mem_left _ hp.2)),
      add_mem (J.mul_mem_left _ hp.2) (J.mul_mem_left _ hp.1)⟩

variable {t : S} {J : Ideal (MvPolynomial S k)}

theorem mem_pull {f : MvPolynomial S k} :
    f ∈ Ω.pull t J ↔ Ω.evenPart t f ∈ J ∧ Ω.oddPart t f ∈ J :=
  Iff.rfl

theorem pull_le : Ω.pull t J ≤ J := fun f hf => by
  rw [← Ω.evenPart_add_root_mul_oddPart t f]
  exact add_mem hf.1 (J.mul_mem_left _ hf.2)

theorem invariant_mem_pull {f : MvPolynomial S k} (hf : Ω.refl t f = f) (hJ : f ∈ J) :
    f ∈ Ω.pull t J := by
  rw [mem_pull, (Ω.parts_of_invariant hf).1, (Ω.parts_of_invariant hf).2]
  exact ⟨hJ, zero_mem _⟩

theorem demazure_mem_pull {f : MvPolynomial S k} (hf : f ∈ Ω.pull t J) :
    Ω.demazure t f ∈ Ω.pull t J := by
  refine Ω.invariant_mem_pull (Ω.refl_demazure t f) ?_
  have h : Ω.demazure t f = 2 * Ω.oddPart t f := by
    rw [oddPart, ← mul_assoc, mul_comm 2, two_inv_mul, one_mul]
  rw [h]
  exact J.mul_mem_left _ hf.2

theorem constCoeff_pull (hJ : ∀ q ∈ J, constCoeff k q = 0) {f : MvPolynomial S k}
    (hf : f ∈ Ω.pull t J) : constCoeff k f = 0 :=
  hJ f (Ω.pull_le hf)

/-- A variable that is fixed at `t` stays in the ideal. -/
theorem X_mem_pull {a : S} (h : a ≠ t) (hJ : (X a : MvPolynomial S k) ∈ J) :
    (X a : MvPolynomial S k) ∈ Ω.pull t J :=
  Ω.invariant_mem_pull (Ω.refl_X_of_ne h) hJ

/-- The parts of a multiple of the variable of `t` by a polynomial fixed at `t`. -/
theorem parts_X_mul {g : MvPolynomial S k} (hg : Ω.refl t g = g) :
    Ω.evenPart t (X t * g) = C (2 : k)⁻¹ * Ω.nbrSum t * g ∧
      Ω.oddPart t (X t * g) = C (2 : k)⁻¹ * g :=
  Ω.parts_eq
    (by linear_combination (C (2 : k)⁻¹ * g) * Ω.root_eq t + X t * g * two_inv_mul (k := k) (S := S))
    (by simp only [map_mul, refl_C, refl_nbrSum, hg]) (by rw [map_mul, refl_C, hg])

omit [NeZero (2 : k)] [Fintype S] in
theorem killVar_mem (hX : (X t : MvPolynomial S k) ∈ J) {g : MvPolynomial S k} :
    killVar k t g ∈ J ↔ g ∈ J := by
  obtain ⟨r, hr⟩ := X_dvd_sub_killVar (k := k) t g
  constructor <;> intro h
  · rw [eq_add_of_sub_eq hr]
    exact add_mem (J.mul_mem_right _ hX) h
  · rw [show killVar k t g = g - X t * r by rw [← hr, sub_sub_cancel]]
    exact sub_mem h (J.mul_mem_right _ hX)

/-- One step beyond, the top degree is one higher. -/
theorem hasTop_pull {d : ℕ} (h : HasTop J d) (hX : (X t : MvPolynomial S k) ∈ J) :
    HasTop (Ω.pull t J) (d + 1) := by
  refine ⟨by omega, fun {n f} hn hf => ⟨h.mem (by omega) (Ω.isHomogeneous_evenPart hf t),
    h.mem (n := n - 1) (by omega) (Ω.isHomogeneous_oddPart hf t)⟩, ?_, fun {f} hf hfg => ?_⟩
  · obtain ⟨g, hg, hgJ⟩ := h.exists_not_mem
    refine ⟨X t * killVar k t g, ?_, fun hm => hgJ ((killVar_mem hX).1 ?_)⟩
    · rw [add_comm]
      exact (isHomogeneous_X k t).mul (isHomogeneous_killVar hg t)
    · have h2 := hm.2
      rw [(Ω.parts_X_mul (Ω.refl_killVar t g)).2] at h2
      have := J.mul_mem_left (2 : MvPolynomial S k) h2
      rwa [← mul_assoc, mul_comm 2, two_inv_mul, one_mul] at this
  · have hodd : Ω.oddPart t f = 0 := by
      obtain ⟨g, hg, hgJ⟩ := h.exists_not_mem
      have h1 : (Ω.oddPart t f).IsHomogeneous 0 := Ω.isHomogeneous_oddPart hf t
      have h2 := (hfg _ (isHomogeneous_killVar hg t)).2
      rw [(Ω.evenPart_mul t f _).2, (Ω.parts_of_invariant (Ω.refl_killVar t g)).1,
        (Ω.parts_of_invariant (Ω.refl_killVar t g)).2, mul_zero, zero_add,
        eq_C_of_isHomogeneous_zero h1] at h2
      by_contra hne
      refine hgJ ((killVar_mem hX).1 ?_)
      have hc : coeff 0 (Ω.oddPart t f) ≠ 0 := fun e => hne (by
        rw [eq_C_of_isHomogeneous_zero h1, e, map_zero])
      have h3 := J.mul_mem_left (C (coeff 0 (Ω.oddPart t f))⁻¹) h2
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
    have hinv : Ω.refl t f = f := by
      conv_rhs => rw [← Ω.evenPart_add_root_mul_oddPart t f, hodd, mul_zero, add_zero]
      conv_lhs => rw [← Ω.evenPart_add_root_mul_oddPart t f, hodd, mul_zero, add_zero,
        evenPart_invariant]
    refine Ω.invariant_mem_pull hinv (h.socle hf fun g hg => ?_)
    have h2 := (hfg (X t * killVar k t g) (by
      rw [show d + 1 - 1 = 1 + (d - 1) by have := h.one_le; omega]
      exact (isHomogeneous_X k t).mul (isHomogeneous_killVar hg t))).2
    rw [(Ω.evenPart_mul t f _).2, (Ω.parts_X_mul (Ω.refl_killVar t g)).2, hodd, zero_mul,
      add_zero, (Ω.parts_of_invariant hinv).1] at h2
    have h3 := J.mul_mem_left (2 : MvPolynomial S k) h2
    rw [show (2 : MvPolynomial S k) * (f * (C (2 : k)⁻¹ * killVar k t g)) = f * killVar k t g by
      linear_combination f * killVar k t g * two_inv_mul (k := k) (S := S)] at h3
    obtain ⟨r, hr⟩ := X_dvd_sub_killVar (k := k) t g
    rw [eq_add_of_sub_eq hr, mul_add]
    exact add_mem (J.mul_mem_left _ (J.mul_mem_right _ hX)) h3

end Weights

end CellAction
