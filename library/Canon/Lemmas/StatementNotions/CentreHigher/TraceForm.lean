/-
The trace form of a semisimple algebra of endomorphisms.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The trace form of a semisimple algebra

* `StatementNotions.CentreHigher.eq_zero_of_forall_trace_mul_eq_zero`: it is not degenerate.
-/

open Module

namespace StatementNotions.CentreHigher

/-- **The trace form of a semisimple algebra of endomorphisms** is not degenerate. -/
theorem eq_zero_of_forall_trace_mul_eq_zero {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {R : Subalgebra k (End k V)}
    (hR : ∀ W : Submodule k V, (∀ a ∈ R, ∀ w ∈ W, a w ∈ W) →
      ∃ W' : Submodule k V, (∀ a ∈ R, ∀ w ∈ W', a w ∈ W') ∧ IsCompl W W')
    {u : End k V} (hu : u ∈ R) (h : ∀ b ∈ R, LinearMap.trace k V (b * u) = 0) : u = 0 := by
  have : IsSemisimpleModule R V :=
    { exists_isCompl := fun S => by
        obtain ⟨S', hS', hc⟩ := hR (S.restrictScalars k) fun a ha w hw => S.smul_mem ⟨a, ha⟩ hw
        refine ⟨{ S' with smul_mem' := fun a w hw => hS' a a.2 w hw },
          Submodule.disjoint_def.2 fun x hx hx' => Submodule.disjoint_def.1 hc.disjoint x hx hx',
          codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
        obtain ⟨y, hy, z, hz, rfl⟩ :=
          Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
        exact Submodule.add_mem_sup hy hz }
  let b := finBasis k V
  let f : R →ₗ[R] Fin (finrank k V) → V := LinearMap.pi fun i => LinearMap.toSpanSingleton R V (b i)
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (b.ext fun i => congrFun hxy i)
  have : IsSemisimpleRing R := IsSemisimpleModule.of_injective f hf
  obtain ⟨e, he, hue⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨u, hu⟩ : R)})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hue.ge (Ideal.mem_span_singleton_self e))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hue.le (Ideal.mem_span_singleton_self _))
  have h0 : e.1 = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff (congrArg Subtype.val he)).1
    (by rw [← hc]; exact h c c.2)
  have h1 : d.1 * e.1 = u := congrArg Subtype.val hd
  rw [← h1, h0, mul_zero]

end StatementNotions.CentreHigher
