import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace EulerCharModels

variable {K B D E : Type*} [DivisionRing K] [AddCommGroup B] [Module K B] [AddCommGroup D]
  [Module K D] [AddCommGroup E] [Module K E]

/-- Suppose `δ` maps `S` onto a finite-dimensional space, and `φ` maps `S ∩ ker δ` into a
finite-dimensional subspace `T`. Then `φ` maps `S` onto a finite-dimensional space. -/
theorem finiteDimensional_map_of_chase (S : Submodule K B) (δ : B →ₗ[K] D) (φ : B →ₗ[K] E)
    (T : Submodule K E) [FiniteDimensional K (S.map δ)] [FiniteDimensional K T]
    (h : ∀ b ∈ S, δ b = 0 → φ b ∈ T) : FiniteDimensional K (S.map φ) := by
  let g := δ.domRestrict S
  let ψ := T.mkQ ∘ₗ φ.domRestrict S
  have hker : LinearMap.ker g ≤ LinearMap.ker ψ := fun s hs =>
    (Submodule.Quotient.mk_eq_zero T).2 (h s s.2 hs)
  have hg : FiniteDimensional K (LinearMap.range g) := by
    rw [LinearMap.range_domRestrict]
    infer_instance
  have hquot : FiniteDimensional K (S ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  have hψ : FiniteDimensional K (LinearMap.range ψ) := by
    rw [← Submodule.range_liftQ (LinearMap.ker g) ψ hker]
    infer_instance
  have hq : (S.map φ).map T.mkQ = LinearMap.range ψ := by
    rw [LinearMap.range_comp, LinearMap.range_domRestrict]
  have h1 : ((S.map φ).map T.mkQ).FG := by
    rw [hq]
    exact Module.Finite.iff_fg.1 hψ
  have h2 : (S.map φ ⊓ LinearMap.ker T.mkQ).FG := by
    rw [Submodule.ker_mkQ]
    exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le inf_le_right)
  exact Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker T.mkQ h1 h2)

end EulerCharModels
