import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# Half-twisted crystals of stable systems at the windows over an open of the curve

Over an affine open of the curve with a coordinate the half-twisted crystal of a stable system of
modules on the lattice ambients is, at the windows of the levels from which the system is stable,
the pullback of the crystal of the member of the system along the projection to the lattice ambient.

## Main results

* `SatakeTheory.OpenWindow.nonempty_openValue_iso`
-/

noncomputable section

universe u w x y

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {σ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)]
  {E : ∀ n, C n ⥤ C (n + 1)} {P : ∀ n, ObjectProperty (C n)}
  {hP : ∀ n M, P n M → P (n + 1) ((E n).obj M)} (L : LatticeCrystals σ hP) {R : Type y}
  [CommRing R] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] [∀ n, (E n).Additive]
  [∀ n, (E n).Linear R] {A : (eventually R E P).FullSubcategory} {N : ℕ}

/-- The lattice of a charted point is that of its class. -/
theorem chartedOpenWindow_snd : (chartedOpenWindow hV hs hH (ρ := σ) (N := N) 𝒜 F).comp
    (ofFunctorMap ((Scheme.schemePoints (.of k)).map (prod.snd : openAmbient V σ N ⟶ _))) =
      (chartedMovingClass hV hs hH 𝒜 F).window σ N := by
  refine @DerivedFoundations.basedFunctor_ext _ _ _ _
    (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun a => ?_
  have h₁ := prod.lift_snd (liftOpen a.obj.obj.property.isDiscIn.le_preimage_point)
    (classWindow a.property)
  exact congrArg (Sigma.mk _) h₁

/-- **The half-twisted crystal of a stable system at the windows over an open** is the pullback of
the crystal of the member of the system. -/
theorem nonempty_openValue_iso (hσ : IsSelfDual σ) (hN : LevelFunctors.start A ≤ N) :
    Nonempty ((crystalPullback ((openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.comp
        ((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)))).obj
          ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj
            ((L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj
              A)) ≅
      (crystalPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme).obj
        ((crystalPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V σ N ⟶ _)))).obj
            ((L.crystal N).obj ⟨_, LevelFunctors.mem hN⟩))) := by
  obtain ⟨α⟩ := nonempty_openLoops_hom hH 𝒜 F hL hV hs
  obtain ⟨e⟩ := nonempty_pullback_toCrystals_iso hH 𝒜 F hasOneLabel_identity hL startEnd
    ((chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)) (fun a => a.property) α L (R := R) hN
  refine ⟨Iso.refl _ ≪≫ e ≪≫ eqToIso ?_⟩
  rw [← chartedOpenWindow_snd]
  exact rfl

end SatakeTheory.OpenWindow

end
