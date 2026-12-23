/-
The Witten–Reshetikhin–Turaev representation of a Heegaard splitting exists and is unique: its
values are the operators of the skeins of the surface.
-/
import Canon.WRT.Representation
import Canon.Lemmas.WRT.SkeinOperator

/-!
# Existence and uniqueness of the Witten–Reshetikhin–Turaev representation

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  A homomorphism of algebras
`ρ` from the skein algebra of `F` to the endomorphisms of the space of `s` is the
Witten–Reshetikhin–Turaev representation (`WRT.IsRepresentation s R A ρ`) when
`ρ(α)[x] = [α · x]` for the module product `α · x` of the skein module of the first handlebody.

* `WRT.IsRepresentation.apply_eq_skeinOperator`: the values of the representation are the
  operators `WRT.skeinOperator s R A α`.
* `WRT.HeegaardSplitting.isRepresentation_iff`: a homomorphism of algebras is the representation
  exactly when its values are these operators.
* `WRT.HeegaardSplitting.existsUnique_isRepresentation`: there is exactly one representation,
  over every ring of coefficients and at every unit.
-/

open scoped Manifold ContDiff
open Skein

namespace WRT

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The values of the Witten–Reshetikhin–Turaev representation are the operators of the skeins
of the surface on the space of the Heegaard splitting: the module product of the definition is
the action through the collar, the only bilinear map with its values on framed links. -/
theorem IsRepresentation.apply_eq_skeinOperator [T2Space F]
    {ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ) (α : SkeinAlgebra oF R A) : ρ α = skeinOperator s R A α := by
  obtain ⟨act, hact, -, -, hρ⟩ := h
  have e : act = BHMVSpace.collarAction s R A :=
    (s.existsUnique_collarAction R A).unique hact (s.isCollarAction_collarAction R A)
  refine LinearMap.ext fun q => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s R A) q
  exact (hρ α x).trans (by rw [e]; exact (s.skeinOperator_mk R A α x).symm)

namespace HeegaardSplitting

variable (s R A)

/-- A homomorphism of algebras from the skein algebra of the surface to the endomorphisms of
the space of a Heegaard splitting is the Witten–Reshetikhin–Turaev representation exactly when
its values are the operators of the skeins of the surface. -/
theorem isRepresentation_iff [T2Space F]
    {ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)} :
    IsRepresentation s R A ρ ↔ ∀ α, ρ α = skeinOperator s R A α :=
  ⟨fun h => h.apply_eq_skeinOperator, fun h => ⟨BHMVSpace.collarAction s R A,
    s.isCollarAction_collarAction R A, s.collarAction_one R A, s.collarAction_mul R A,
    fun α x => (LinearMap.congr_fun (h α) _).trans (s.skeinOperator_mk R A α x)⟩⟩

/-- **The Witten–Reshetikhin–Turaev representation exists and is unique**: for every Heegaard
splitting of the 3-sphere along a surface `F`, over every ring of coefficients and at every
unit, exactly one homomorphism of algebras from the skein algebra of `F` to the endomorphisms of
the space of the splitting is the Witten–Reshetikhin–Turaev representation. -/
theorem existsUnique_isRepresentation [T2Space F] :
    ∃! ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A),
      IsRepresentation s R A ρ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  refine ⟨ρ, (s.isRepresentation_iff R A).2 hρ, fun ρ' h' => AlgHom.ext fun α => ?_⟩
  rw [h'.apply_eq_skeinOperator, hρ]

end HeegaardSplitting

end WRT
