import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Vectors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineHomotopy

/-!
# Families of lines on the space of a braid word

A function without zeros from the coordinates of a braid word to Hilbert space, on which the numbers
of the strands act through a character, gives a family of lines on the space of the word. Two
functions with the same character give homotopic families.
-/

open scoped lp
open Soergel InnerProductSpace

noncomputable section

namespace WebsterWilliamson

/-- A number divided by its absolute value. -/
def phase (c : ℂˣ) : Circle :=
  ⟨((‖(c : ℂ)‖⁻¹ : ℝ) : ℂ) * c, mem_sphere_zero_iff_norm.2 (by simp)⟩

namespace UnitVector

theorem normalize_units_smul {v v' : ℓ²(ℕ, ℂ)} (hv : v ≠ 0) (hv' : v' ≠ 0) {c : ℂˣ}
    (h : v' = (c : ℂ) • v) : normalize hv' = phase c • normalize hv := by
  refine Subtype.ext ?_
  rw [coe_smul]
  simp only [normalize, phase, h, norm_smul, smul_smul]
  congr 1
  push_cast
  rw [mul_inv]
  ring

/-- Two vectors have the same line if and only if they are proportional. -/
theorem line_normalize_eq_iff {v v' : ℓ²(ℕ, ℂ)} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    (normalize hv).line = (normalize hv').line ↔ ∃ c : ℂˣ, v' = (c : ℂ) • v := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := (line_eq_iff _ _).1 h
    have h₁ : (((‖v'‖⁻¹ : ℝ) : ℂ)) • v' = (z : ℂ) • ((‖v‖⁻¹ : ℝ) : ℂ) • v := congrArg Subtype.val hz
    have h₂ : (‖v‖ : ℂ) ≠ 0 := by simpa using hv
    have h₃ : (‖v'‖ : ℂ) ≠ 0 := by simpa using hv'
    refine ⟨Units.mk0 (‖v'‖ * z * (‖v‖⁻¹ : ℂ)) (by simp [h₂, h₃]), ?_⟩
    rw [Units.val_mk0, mul_smul, mul_smul, ← Complex.ofReal_inv, ← h₁, smul_smul]
    simp [h₃]
  · rw [normalize_units_smul hv hv' hc, line_smul]

end UnitVector

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- A continuous function without zeros from the coordinates of a braid word to Hilbert space, on
which the numbers of the strands act through a character. -/
structure IsEquivariant (χ : torus w → ℂˣ) (v : Coordinates w → ℓ²(ℕ, ℂ)) : Prop where
  continuous : Continuous v
  ne_zero (x : Coordinates w) : v x ≠ 0
  map_smul (t : torus w) (x : Coordinates w) : v (t • x) = (χ t : ℂ) • v x

namespace IsEquivariant

variable {χ χ' : torus w → ℂˣ} {v v' : Coordinates w → ℓ²(ℕ, ℂ)} (h : IsEquivariant χ v)

/-- The unit vector in the direction of an equivariant function. -/
def direction : C(Coordinates w, UnitVector) :=
  ⟨_, UnitVector.continuous_normalize h.continuous h.ne_zero⟩

theorem direction_smul (t : torus w) (x : Coordinates w) :
    h.direction (t • x) = phase (χ t) • h.direction x :=
  UnitVector.normalize_units_smul (h.ne_zero x) (h.ne_zero _) (h.map_smul t x)

theorem exists_line : ∃ f : C(OpenBraid w, Line), ∀ x, f (.mk x) = (h.direction x).line :=
  exists_lineMap OpenBraid.isOpenQuotientMap_mk h.direction fun x y hxy ↦ by
    obtain ⟨t, rfl⟩ := OpenBraid.mk_eq_mk_iff.1 hxy
    exact ⟨_, h.direction_smul t x⟩

/-- The family of lines of an equivariant function. -/
def line : C(OpenBraid w, Line) := h.exists_line.choose

theorem line_mk (x : Coordinates w) : h.line (.mk x) = (h.direction x).line :=
  h.exists_line.choose_spec x

/-- Equivariant functions with the same character give homotopic families of lines. -/
theorem homotopic_line (h' : IsEquivariant χ v') : h.line.Homotopic h'.line :=
  homotopic_of_isometry OpenBraid.isOpenQuotientMap_mk h.line_mk h'.line_mk fun x y hxy ↦ by
    obtain ⟨t, rfl⟩ := OpenBraid.mk_eq_mk_iff.1 hxy
    exact ⟨_, h.direction_smul t x, h'.direction_smul t x⟩

/-- The tensor product of equivariant functions. -/
theorem tensor (h : IsEquivariant χ v) (h' : IsEquivariant χ' v') :
    IsEquivariant (fun t ↦ χ t * χ' t) fun x ↦ WebsterWilliamson.tensor (v x) (v' x) where
  continuous := continuous_tensor.comp (h.continuous.prodMk h'.continuous)
  ne_zero x := norm_ne_zero_iff.1 (by
    rw [norm_tensor]
    exact mul_ne_zero (norm_ne_zero_iff.2 (h.ne_zero x)) (norm_ne_zero_iff.2 (h'.ne_zero x)))
  map_smul t x := by rw [h.map_smul, h'.map_smul, tensor_smul, Units.val_mul]

end IsEquivariant

namespace Coordinates

/-- The vectors of the strands before the first letter. -/
theorem isEquivariant_first (w : List (Fin (n - 1) × Bool)) (q : Fin n) :
    IsEquivariant (w := w) (fun t ↦ t.1 0 q) fun x ↦ x.first q :=
  ⟨continuous_first q, fun x ↦ x.first_ne_zero q, fun t x ↦ x.first_smul t q⟩

/-- The vectors of the strands after the last letter. -/
theorem isEquivariant_last (w : List (Fin (n - 1) × Bool)) (q : Fin n) :
    IsEquivariant (w := w) (fun t ↦ t.1 (Fin.last _) q) fun x ↦ (x.2 q).1 :=
  ⟨continuous_vector q, fun x ↦ (x.2 q).2, fun _ _ ↦ rfl⟩

end Coordinates

end WebsterWilliamson
