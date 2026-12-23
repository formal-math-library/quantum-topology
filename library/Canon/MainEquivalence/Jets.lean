import Canon.MainEquivalence.CohomologyBound

/-!
# Frames of a torsor near the zeros of the coordinate

A curve with two charts has a coordinate `s` on the second chart. A family of torsors may have a
section over the neighbourhood `s ^ e = 0` of the zeros of `s`. It turns the sections of the twisted
bundles of a representation into tuples of functions on this neighbourhood.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Jets`: the functions on the neighbourhood.
* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame`: sections of a family of torsors over it.
* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame.values`: sections of bundles as functions.
-/

noncomputable section

universe u

open TensorProduct

namespace ClassicalLanglands

namespace Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k)

/-- The functions on the neighbourhood `s ^ e = 0` of the zeros of the second coordinate `s`. -/
abbrev Jets (e : ℕ) : Type u :=
  C.A₁ ⧸ Ideal.span {C.s ^ e}

/-- The tuples of functions on a neighbourhood of the zeros of `s` whose members are multiples of
powers of `s`. -/
def multiples {n : ℕ} (e : ℕ) (d : Fin n → ℕ) : Submodule k (Fin n → C.Jets e) where
  carrier := {q | ∀ i, Ideal.Quotient.mk _ (C.s ^ d i) ∣ q i}
  add_mem' hp hq i := dvd_add (hp i) (hq i)
  zero_mem' i := dvd_zero _
  smul_mem' r q hq i := (hq i).elim fun a ha ↦ ⟨r • a, by rw [Pi.smul_apply, ha, mul_smul_comm]⟩

end Picard.TwoChartCurve

namespace BunG.TwoChartTorsor

open Picard (TwoChartCurve)

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k}

/-- A section of a family of torsors over the neighbourhood `s ^ e = 0` of the zeros of the second
coordinate `s`. -/
structure JetFrame (T : TwoChartTorsor H C R) (e : ℕ) where
  /-- The values of the functions on the torsor. -/
  eval : T.P₁ →ₐ[k] R ⊗[k] C.Jets e
  eval_algebraMap : ∀ b, eval (algebraMap _ T.P₁ b) =
    Algebra.TensorProduct.map (AlgHom.id k R) (Ideal.Quotient.mkₐ k _) b

namespace JetFrame

/-- A map of families carries a section to another one. -/
def Agrees {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {φ : R →ₐ[k] R'} {e : ℕ}
    (f : T.JetFrame e) (h : Hom φ T T') (f' : T'.JetFrame e) : Prop :=
  ∀ a, f'.eval (h.map₁ a) = Algebra.TensorProduct.map φ (AlgHom.id k _) (f.eval a)

/-- The sections of a twisted bundle as tuples of functions near the zeros of `s`. -/
def values {T : TwoChartTorsor H C k} {e n : ℕ} (f : T.JetFrame e) (c : Fin n → Fin n → H) (m : ℤ) :
    T.sections c m →ₗ[k] Fin n → C.Jets e where
  toFun x i := TensorProduct.lid k _ (f.eval (x.1.2.1 i))
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp

end JetFrame

end BunG.TwoChartTorsor

end ClassicalLanglands

end
