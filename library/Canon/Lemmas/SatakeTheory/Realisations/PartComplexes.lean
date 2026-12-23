import Canon.Lemmas.SatakeTheory.Realisations.LoopCostalks

/-!
# Complexes on the ambient of a part of a realisation

For a part of a matrix realisation the direct image along the projection of the ambients keeps the
bounds on the costalks of Satake modules, and holonomic complexes on the points of the loops of a
level.

## Main definitions

* `SatakeTheory.levelComplexes`: the complexes on these points.

## Main results

* `SatakeTheory.levelComplexes_push`
* `SatakeTheory.HasLoopCostalks.push`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake LanglandsStatement LanglandsStatement.MatrixRealisation
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) {τ : MatrixRealisation k H} {m n : ℕ}
  {ε : Fin m ⊕ Fin n ≃ Fin τ.count} (h₁ : τ.Generates (ε ∘ Sum.inl))
  (h₂ : τ.Generates (ε ∘ Sum.inr)) {N : ℕ}

/-- The holonomic complexes on the ambient of a realisation supported on the points of the loops of
the same level for another. -/
abbrev levelComplexes (ρ τ : MatrixRealisation k H) (N : ℕ) :
    ObjectProperty (Hol.{w} (ambientVariety ρ N)) :=
  I.operations.vanishesOn (ambientVariety ρ N) (levelOpen ρ τ N)

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {K : Hol.{w} (ambientVariety τ N)} (hV : levelComplexes I τ τ N K)

include hG h₂ hV

include P in
/-- The direct image of a complex supported on the points of the loops of the level is. -/
theorem levelComplexes_push :
    levelComplexes I (part h₁) τ N ((Q.holPush (partHom h₁ N)).obj K) :=
  I.operations.vanishesOn_push (partHom h₁ N)
    (I.operations.vanishesOn_mono (isBijectiveOff_partHom h₁ h₂ N hG P).le hV)

/-- The bounds on the costalks pass to the direct image. -/
theorem HasLoopCostalks.push (hK : HasLoopCostalks P τ Q K) :
    HasLoopCostalks P (part h₁) Q ((Q.holPush (partHom h₁ N)).obj K) := by
  have : Smooth (toSchemeHom (partHom h₁ N)) := smooth_partProjection h₁ h₂ N
  have : IsProper (toSchemeHom (partHom h₁ N)) := isProper_partProjection h₁ h₂ N
  have hp := isBijectiveOff_partHom h₁ h₂ N hG P
  obtain ⟨⟨i⟩, -⟩ := hp.nonempty_holonomic_isos I
  intro y
  by_cases hy : pointImage y ∈ levelOpen (part h₁) τ N
  · exact Or.inl (isZero_pull_of_vanishesOn (H := fun Y : SmoothVariety k => Hol.{w} Y) I.operations
      (levelComplexes_push I h₁ h₂ hG hV (P := P)) y hy)
  obtain ⟨x, rfl, hx⟩ := hp.surjective y hy
  obtain ⟨e⟩ := nonempty_pull_push_iso (H := fun Y : SmoothVariety k => Hol.{w} Y) I.operations
    (partHom h₁ N) hx i hV
  refine (hK x).imp (fun h => h.of_iso e) fun ⟨g, hg, he, h⟩ =>
    ⟨g, fun j => hg _, (congrArg _ he).trans (partHom_loopClosedPoint h₁ N g),
      fun ν hν hmem => isGE_obj_of_iso e.symm (h ν hν hmem)⟩

end SatakeTheory

end
