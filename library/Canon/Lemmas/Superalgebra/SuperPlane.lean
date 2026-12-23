import Canon.Lemmas.Superalgebra.GradedEnd
import Canon.Lemmas.Superalgebra.MatrixEquivalent
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The endomorphisms of a plane with an even and an odd coordinate

The complex plane with one even and one odd coordinate, the central simple superalgebra of its
endomorphisms, and the conjugation by the exchange of the coordinates, which keeps the degrees of
endomorphisms but changes the sign of the supertrace.
-/

noncomputable section

namespace BrauerWall.SuperPlane

/-- The degrees of the two coordinates. -/
abbrev parity : Fin 2 → ZMod 2 := ![0, 1]

/-- The plane as a super vector space. -/
abbrev plane : ZMod 2 → Submodule ℂ (Fin 2 → ℂ) := parityVector parity

instance : DirectSum.Decomposition plane := parityVectorDecomposition parity

/-- The exchange of the coordinates. -/
def swap : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' a v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The involution that is the identity on even vectors and changes the sign of odd ones. -/
def mirror : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun v := ![v 0, -v 1]
  map_add' v w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a v := by ext i; fin_cases i <;> simp

/-- It is an involution. -/
theorem mirror_mirror (v : Fin 2 → ℂ) : mirror (mirror v) = v := by
  ext i; fin_cases i <;> simp [mirror]

/-- The involution on a vector of degree `c`. -/
theorem mirror_of_mem {c : ZMod 2} {v : Fin 2 → ℂ} (hv : v ∈ plane c) :
    mirror v = (-1 : ℂ) ^ c.val • v := by
  obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
  · have h : v 1 = 0 := hv 1 (by decide)
    ext i; fin_cases i <;> simp [mirror, h]
  · have h : v 0 = 0 := hv 0 (by decide)
    ext i; fin_cases i <;> simp [mirror, h, ZMod.val_one]

/-- The exchange of the coordinates is odd. -/
theorem swap_mem {c : ZMod 2} {v : Fin 2 → ℂ} (hv : v ∈ plane c) : swap v ∈ plane (c + 1) := by
  obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c <;> intro i hi <;> fin_cases i
  · exact hv 1 (by decide)
  · exact absurd rfl hi
  · exact absurd rfl hi
  · exact hv 0 (by decide)

/-- An endomorphism of degree `i` meets the involution with the sign of its degree. -/
theorem mirror_apply {i : ZMod 2} {a : Module.End ℂ (Fin 2 → ℂ)} (ha : a ∈ endGrading plane i)
    (v : Fin 2 → ℂ) : mirror (a v) = (-1 : ℂ) ^ i.val • a (mirror v) := by
  suffices h : mirror ∘ₗ a = (-1 : ℂ) ^ i.val • a ∘ₗ mirror from LinearMap.congr_fun h v
  refine LinearMap.pi_ext fun j x => ?_
  have hj : (Pi.single j x : Fin 2 → ℂ) ∈ plane (parity j) := fun k hk =>
    by simp [show k ≠ j from fun h => hk (congrArg parity h)]
  have hs : ∀ i c : ZMod 2, (-1 : ℂ) ^ (i + c).val = (-1) ^ i.val * (-1) ^ c.val := fun i c => by
    obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) i <;>
      obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c <;>
        simp [ZMod.val_one, show (1 + 1 : ZMod 2) = 0 from rfl]
  show mirror (a (Pi.single j x)) = (-1 : ℂ) ^ i.val • a (mirror (Pi.single j x))
  rw [mirror_of_mem (ha _ _ hj), mirror_of_mem hj, map_smul, smul_smul, hs]

/-- The conjugation of endomorphisms by the exchange of the coordinates. -/
def conj : Module.End ℂ (Fin 2 → ℂ) ≃ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) := swap.conjAlgEquiv ℂ

/-- The conjugate of an endomorphism, on a vector. -/
theorem conj_apply (a : Module.End ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ) :
    conj a v = swap (a (swap v)) := rfl

/-- The conjugation is an involution. -/
theorem conj_conj (a : Module.End ℂ (Fin 2 → ℂ)) : conj (conj a) = a :=
  LinearMap.ext fun v => (swap.left_inv _).trans (congrArg a (swap.left_inv v))

/-- The conjugation keeps the degrees. -/
theorem conj_mem {i : ZMod 2} {a : Module.End ℂ (Fin 2 → ℂ)} (ha : a ∈ endGrading plane i) :
    conj a ∈ endGrading plane i := fun j v hv => by
  have h := swap_mem (ha _ _ (swap_mem hv))
  rwa [← add_assoc, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero] at h

/-- The projection to the even coordinate. -/
def evenPart : Module.End ℂ (Fin 2 → ℂ) where
  toFun v := ![v 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' a v := by ext i; fin_cases i <;> simp

/-- The supertrace of this projection is one. -/
theorem trace_evenPart : LinearMap.trace ℂ _ (evenPart * mirror) = 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace]
  simp [evenPart, mirror]

/-- The supertrace of its conjugate is minus one. -/
theorem trace_conj_evenPart : LinearMap.trace ℂ _ (conj evenPart * mirror) = -1 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), Matrix.trace]
  simp [evenPart, mirror, conj_apply, swap]

end BrauerWall.SuperPlane

end
