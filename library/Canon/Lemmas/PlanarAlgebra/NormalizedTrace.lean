/-
The normalised traces of a spherical planar algebra are one trace.
-/
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.Lemmas.PlanarAlgebra.TraceBasics

/-!
# The normalised trace of a spherical planar algebra

## Main results

* `PlanarAlgebraB.Presentation.IsSpherical.normalizedTrace_compatible`: the normalised traces on the
  algebras `P k` are one trace on their union.
-/

universe u v w

namespace PlanarAlgebraB.Presentation

variable {L : ℕ → Type u} {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} {Φ : Presentation K L P incl}

/-- **The traces `PlanarAlgebraB.Presentation.normalizedTrace` of a spherical planar algebra are one
trace on the union of the `P k`**: they take the value `1` at `1`, do not see the order of two
factors and are compatible with the inclusions. -/
theorem IsSpherical.normalizedTrace_compatible (hs : Φ.IsSpherical) (hΦ : Φ.IsPlanar) (k : ℕ) :
    Φ.normalizedTrace k 1 = 1 ∧
      (∀ x y, Φ.normalizedTrace k (x * y) = Φ.normalizedTrace k (y * x)) ∧
        ∀ x, Φ.normalizedTrace (k + 1) (incl k x) = Φ.normalizedTrace k x := by
  simp_rw [normalizedTrace_eq_trace]
  refine ⟨hs.trace_one hΦ k, fun x y => ?_, hs.trace_incl hΦ k⟩
  obtain ⟨x, rfl⟩ := Φ.surjective k x
  obtain ⟨y, rfl⟩ := Φ.surjective k y
  rw [← map_mul, ← map_mul, trace_toFun_eq_closureValue, trace_toFun_eq_closureValue,
    closureValue_mul_comm]

end PlanarAlgebraB.Presentation
