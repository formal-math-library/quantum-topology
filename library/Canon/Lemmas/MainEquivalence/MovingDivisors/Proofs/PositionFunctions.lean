import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DensePart
import Canon.Lemmas.MainEquivalence.MovingDivisors.TriplePoints

/-!
# Functions of the position are unique

A function on the torsor of triples that extends a function of their position is determined by it:
the part where the section is invertible is dense.

## Main result

* `MainEquivalence.SectionOfLine.HasDegree.positionFunction_unique`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X P G : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]
  {A₀ S A : CommAlgCat.{u} k} {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine ℓ}
  {j : P ⟶ G} [IsMonHom j]
  {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
    (inducedAlong j F)} {m : ℕ} (hs : s.HasDegree m)

include hs

/-- **Functions of the position extend in one way.** -/
theorem SectionOfLine.HasDegree.positionFunction_unique {n : ℕ} {c : G ⟶ lineMonoid k}
    {h h' : (tripleFrames F ℓ g f E).tot ⟶ lineMonoid k} (hh : IsPositionFunction θ n c h)
    (hh' : IsPositionFunction θ n c h') : h = h' := by
  have : Flat (tripleFrames F ℓ g f E).proj.left := (tripleFrames F ℓ g f E).flat
  refine hs.hom_ext f (q := (tripleFrames F ℓ g f E).proj) fun z x hx => ?_
  obtain ⟨u, hu⟩ := exists_triple_units hx.symm
  obtain ⟨δ, hδ⟩ := exists_triple_position θ hx.symm
  rw [hh hu hδ, hh' hu hδ]

end MainEquivalence
