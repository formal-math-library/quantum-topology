import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Monodromy of the Knizhnik–Zamolodchikov equations

For a module `V` over a complex Lie algebra and a tensor `t` in `g ⊗ g` the Knizhnik–Zamolodchikov
equations are the system `∂F/∂z_a = ℏ/(2πi) ∑_{b ≠ a} t_{ab}/(z_a - z_b) F` for `F` with values in
`V^{⊗n}`, on configurations of `n` distinct points of the plane. Parallel transport along the
half-turn of two neighbouring points, followed by the exchange of their tensor factors, gives the
value of the monodromy representation on a generator of the braid group.

A derivative in `V^{⊗n}` is taken after composing with every linear functional, so no norm is
needed.

## Main definitions

* `Canon.FiniteType.KZ.IsMonodromy`: monodromy at a complex parameter.
* `Canon.FiniteType.KZ.IsFormalMonodromy`: monodromy at a formal parameter, over `ℂ⟦ℏ⟧`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open Complex Set

noncomputable section

namespace Canon.FiniteType.KZ

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

variable (V) in
/-- The action of a tensor in `g ⊗ g` on `V ⊗ V`, each factor acting on its copy of `V`. -/
def pairAction : g ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] V) :=
  TensorProduct.homTensorHomMap (RingHom.id ℂ) V V V V ∘ₗ
    TensorProduct.map (LieModule.toEnd ℂ g V).toLinearMap (LieModule.toEnd ℂ g V).toLinearMap

variable (V) in
/-- The operator `∑_{a < b} (z_a' - z_b')/(z_a - z_b) t_{ab}` by which the connection acts on
`V^{⊗n}` at time `s` of a path `z` parametrised by `[0, 1]`. -/
def connection (t : g ⊗[ℂ] g) (z : ℝ → Fin n → ℂ) (s : ℝ) :
    Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  ∑ p : {p : Fin n × Fin n // p.1 < p.2},
    (derivWithin (fun u => z u p.1.1 - z u p.1.2) (Icc 0 1) s / (z s p.1.1 - z s p.1.2)) •
      pairMap (pairAction V t) p.2.ne

/-- `P` is the parallel transport along the path `z` of the connection with parameter `ℏ`: the
value at `1` of a solution of `F' = ℏ/(2πi) · connection · F` with `F 0 = 1`. -/
def IsTransport (t : g ⊗[ℂ] g) (ℏ : ℂ) (z : ℝ → Fin n → ℂ)
    (P : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) : Prop :=
  ∃ F : ℝ → Module.End ℂ (⨂[ℂ] _ : Fin n, V), F 0 = 1 ∧ F 1 = P ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ (v : ⨂[ℂ] _ : Fin n, V) (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin n, V)),
      HasDerivWithinAt (fun u => φ (F u v))
        (φ (((ℏ / (2 * Real.pi * I)) • (connection V t z s * F s)) v)) (Icc 0 1) s

/-- The path that starts at the points `0, …, n - 1` and turns the points in the positions `i` and
`i + 1` counterclockwise through half a circle about their midpoint, until they have changed
places. -/
def halfTurn (i : Fin (n - 1)) (s : ℝ) (k : Fin n) : ℂ :=
  if k = BraidGroup.left i then (i : ℂ) + 1 / 2 - exp (Real.pi * s * I) / 2
  else if k = BraidGroup.right i then (i : ℂ) + 1 / 2 + exp (Real.pi * s * I) / 2
  else (k : ℂ)

variable (V) in
/-- The exchange of the tensor factors in the positions `i` and `i + 1`. -/
def exchange (i : Fin (n - 1)) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  pairMap (TensorProduct.comm ℂ V V).toLinearMap
    (show BraidGroup.left i ≠ BraidGroup.right i by
      simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff])

/-- `ρ` is the monodromy representation of the Knizhnik–Zamolodchikov equations with parameter
`ℏ` on `V^{⊗n}`: `σ i` acts by parallel transport of `dF = ℏ/(2πi) ∑_{a<b} t_{ab} dlog(z_a - z_b) F`
along the counterclockwise half-turn of the points `i`, `i + 1`, followed by the exchange of the
tensor factors `i`, `i + 1`.


-/
def IsMonodromy (t : g ⊗[ℂ] g) (ℏ : ℂ)
    (ρ : BraidGroup n →* (Module.End ℂ (⨂[ℂ] _ : Fin n, V))ˣ) : Prop :=
  ∀ i, ∃ P, IsTransport t ℏ (halfTurn i) P ∧
    (ρ (BraidGroup.σ i) : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) = exchange V i * P

variable (V n) in
/-- The coefficient of `ℏ^m` in an element of `ℂ⟦ℏ⟧ ⊗ V^{⊗n}`. -/
def coeffMap (m : ℕ) :
    PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, V :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
    (PowerSeries.coeff (R := ℂ) m).rTensor (⨂[ℂ] _ : Fin n, V)

/-- `P` is the parallel transport along `z` at a formal parameter: the value at `1` of
`∑ ℏ^m F m`, where `F 0 = 1` and `(F (m + 1))' = (1/(2πi)) · connection · F m` vanishes at `0`. -/
def IsFormalTransport (t : g ⊗[ℂ] g) (z : ℝ → Fin n → ℂ)
    (P : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) : Prop :=
  ∃ F : ℕ → ℝ → Module.End ℂ (⨂[ℂ] _ : Fin n, V),
    (∀ s, F 0 s = 1) ∧ (∀ m, F (m + 1) 0 = 0) ∧
    (∀ m, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (v : ⨂[ℂ] _ : Fin n, V)
      (φ : Module.Dual ℂ (⨂[ℂ] _ : Fin n, V)),
      HasDerivWithinAt (fun u => φ (F (m + 1) u v))
        (φ (((1 / (2 * Real.pi * I)) • (connection V t z s * F m s)) v)) (Icc 0 1) s) ∧
    ∀ m v, coeffMap V n m (P (1 ⊗ₜ v)) = F m 1 v

/-- `ρ` is the monodromy representation over `ℂ⟦ℏ⟧` of the Knizhnik–Zamolodchikov equations with
formal parameter `ℏ`: `σ i` acts by the transport along the counterclockwise half-turn of the
points `i`, `i + 1`, solved coefficient by coefficient in `ℏ`, followed by the exchange of the
tensor factors `i`, `i + 1`.


-/
def IsFormalMonodromy (t : g ⊗[ℂ] g)
    (ρ : BraidGroup n →*
      (Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))ˣ) : Prop :=
  ∀ i, ∃ P, IsFormalTransport t (halfTurn i) P ∧
    (ρ (BraidGroup.σ i) :
        Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) =
      (exchange V i).baseChange (PowerSeries ℂ) * P

end Canon.FiniteType.KZ

end
