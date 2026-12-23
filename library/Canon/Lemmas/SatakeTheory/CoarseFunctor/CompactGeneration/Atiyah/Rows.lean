/-
The connection of the Atiyah algebra on associated bundles.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Naturality

/-!
# Derivations of torsors acting on associated bundles

An equivariant derivation along a map of torsors acts on the sections of the bundle of a comatrix,
with the Leibniz rule.

* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.mapRows`: the action on sections.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

namespace IsTorsorDerivation

variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {g : AffineTorsor.Hom ψ P P'}
  {d : B →ₗ[k] B'} {δ : P →ₗ[k] P'}

/-- An equivariant derivation carries sections of an associated bundle to sections. -/
theorem comp_mem_rows (h : IsTorsorDerivation g d δ) {v : Fin n → P} (hv : v ∈ P.rows c) :
    δ ∘ v ∈ P'.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have hj := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j
  rw [Function.comp_apply, ← h.isEquivariant.apply, hj, map_sum]
  simp

/-- The action of an equivariant derivation on the sections of an associated bundle. -/
def mapRows (h : IsTorsorDerivation g d δ) : P.rows c →ₗ[k] P'.rows c where
  toFun v := ⟨δ ∘ v, h.comp_mem_rows v.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add δ _ _)
  map_smul' r _ := Subtype.ext (funext fun _ ↦ map_smul δ r _)

/-- The Leibniz rule on sections. -/
theorem mapRows_smul (h : IsTorsorDerivation g d δ) (b : B) (v : P.rows c) :
    h.mapRows (b • v) = ψ b • h.mapRows v + d b • g.mapRows v :=
  Subtype.ext (funext fun j ↦ by
    show δ (b • (v : Fin n → P) j) = ψ b • δ ((v : Fin n → P) j) +
      d b • g.toAlgHom ((v : Fin n → P) j)
    rw [Algebra.smul_def, h.leibniz, g.map_algebraMap, h.apply_algebraMap, Algebra.smul_def,
      Algebra.smul_def, mul_comm (g.toAlgHom _)])

end IsTorsorDerivation

end SatakeTheory.CoarseFunctor
