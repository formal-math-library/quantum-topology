/-
Monopoles asymptotic to a reference on a manifold with ends, up to gauge and change of field.
-/
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Monopoles of all structures on a manifold with ends

On a framed three-manifold with ends a spin-c structure is a nowhere zero field which has a given
direction outside a compact set.  A monopole of it is a smooth solution whose difference from a
reference configuration is of class `L²_1`.  Conjugation by a smooth map to the unit quaternions
identifies monopoles of fields of one structure; for one field it is a gauge transformation.

## Main definitions

* `SeibergWitten.Cylinder.IsEndField`: the fields of the structures.
* `SeibergWitten.Cylinder.IsEndMonopole`: the monopoles of a field.
* `SeibergWitten.Cylinder.EndSolution`, `SeibergWitten.Cylinder.EndZero`: the monopoles of all
  fields, and their classes under conjugation.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A smooth field without zeros with the direction of `u₀` outside a compact set. -/
structure IsEndField (he : IsLocalFrameOn I E ∞ e univ) (u₀ u : (x : M) → TangentSpace I x) :
    Prop where
  contMDiff : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)
  ne_zero : ∀ x, u x ≠ 0
  exists_compact : ∃ K, IsCompact K ∧ ∀ x ∉ K, direction he u x = direction he u₀ x

/-- Two pairs of a field and a configuration are conjugate by a map to the unit quaternions. -/
def IsConjugate (he : IsLocalFrameOn I E ∞ e univ)
    (p q : ((x : M) → TangentSpace I x) × (M → C₇)) : Prop :=
  ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
    (∀ x, imQ (direction he q.1 x) = star (g x) * imQ (direction he p.1 x) * g x) ∧
    ∀ x, q.2 x = ((p.2 x).1 * g x, (p.2 x).2 + conjugationForm he p.1 g x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- A smooth monopole of the field `u` whose difference from the reference `R` is square
integrable with its derivatives along the frame. -/
structure IsEndMonopole (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (R f : M → C₇) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, C₇) ∞ f
  equation : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0
  memLp_sub : MemLp (fun x => f x - R x) 2 (frameVolume e)
  memLp_frameDeriv_sub : ∀ i,
    MemLp (fun x => frameDeriv e i f x - frameDeriv e i R x) 2 (frameVolume e)

/-- The monopoles of all structures, for perturbations which may depend on the field. -/
abbrev EndSolution (he : IsLocalFrameOn I E ∞ e univ) (u₀ : (x : M) → TangentSpace I x)
    (η : ((x : M) → TangentSpace I x) → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (R : M → C₇) : Type _ :=
  {p : ((x : M) → TangentSpace I x) × (M → C₇) //
    IsEndField he u₀ p.1 ∧ IsEndMonopole he p.1 (η p.1) R p.2}

/-- The monopoles of all structures up to conjugation. -/
def EndZero (he : IsLocalFrameOn I E ∞ e univ) (u₀ : (x : M) → TangentSpace I x)
    (η : ((x : M) → TangentSpace I x) → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (R : M → C₇) : Type _ :=
  Quot fun p q : EndSolution he u₀ η R => IsConjugate he p.1 q.1

end SeibergWitten.Cylinder

end
