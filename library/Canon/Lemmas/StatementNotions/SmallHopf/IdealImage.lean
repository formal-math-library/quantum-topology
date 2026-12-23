/-
The subspaces of a representation that belong to the ideals of the algebra.
-/
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.Ideal.Operations

/-!
# The image of an ideal in a representation

For a representation `V` of an algebra and a left ideal `J` the subspace `J V` is spanned by the
vectors `h v` with `h` in `J`.

* `StatementNotions.SmallHopf.idealImage ρ J`: the subspace `J V`.
-/

namespace StatementNotions.SmallHopf

variable {k H V : Type*} [CommRing k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  (ρ : H →ₐ[k] Module.End k V)

/-- The subspace `J V` of a representation `V`, for a left ideal `J`. -/
def idealImage (J : Ideal H) : Submodule k V :=
  Submodule.map₂ ρ.toLinearMap (J.restrictScalars k) ⊤

variable {ρ} {J : Ideal H}

theorem apply_mem_idealImage {h : H} (hh : h ∈ J) (v : V) : ρ h v ∈ idealImage ρ J :=
  Submodule.apply_mem_map₂ ρ.toLinearMap hh Submodule.mem_top

theorem idealImage_le {P : Submodule k V} : idealImage ρ J ≤ P ↔ ∀ h ∈ J, ∀ v, ρ h v ∈ P :=
  Submodule.map₂_le.trans
    ⟨fun H h hh v => H h hh v Submodule.mem_top, fun H h hh v _ => H h hh v⟩

theorem idealImage_top : idealImage ρ ⊤ = ⊤ :=
  eq_top_iff.2 fun v _ => by
    simpa using apply_mem_idealImage (ρ := ρ) (J := ⊤) (h := 1) Submodule.mem_top v

/-- An ideal takes the subspace of another to that of the product. -/
theorem apply_mem_idealImage_mul {I : Ideal H} {h : H} (hh : h ∈ I) {w : V}
    (hw : w ∈ idealImage ρ J) : ρ h w ∈ idealImage ρ (I * J) := by
  have h1 : idealImage ρ J ≤ (idealImage ρ (I * J)).comap (ρ h) := idealImage_le.2 fun a ha v => by
    rw [Submodule.mem_comap, ← Module.End.mul_apply, ← map_mul]
    exact apply_mem_idealImage (Ideal.mul_mem_mul hh ha) v
  exact h1 hw

end StatementNotions.SmallHopf
