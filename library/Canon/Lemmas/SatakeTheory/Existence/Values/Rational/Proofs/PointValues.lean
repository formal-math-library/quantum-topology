import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.PointFamily
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# Values at the windows of the Grassmannian at a rational point

The half-twisted crystal of a stable system of modules on the lattice ambients has, at the windows
of the Grassmannian at a rational point, the crystals of the members as values.

## Main results

* `SatakeTheory.nonempty_pointWindow_iso`: the values at the windows.
* `SatakeTheory.negatedCrystalsOff_pointWindow`: signs and supports.
-/

noncomputable section

universe u w x y

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {p : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint p))} (ht : IsUniformizerAt (ratPoint p) t)
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)

variable (p) in
/-- The chains with roots of the charted points at a rational point. -/
@[reducible] def chartedRooted : (chartedFibre 𝒜 F p hH).toBasedCategory ⥤ᵇ
    (localFibre hL (identity (heckeColour 0))).toBasedCategory :=
  (chartedFibreι hH 𝒜 F p).comp (grassmannianRooted hL 0)

variable {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {E : ∀ n, C n ⥤ C (n + 1)}
  {Q : ∀ n, ObjectProperty (C n)} {hQ : ∀ n M, Q n M → Q (n + 1) ((E n).obj M)}
  (L : LatticeCrystals σ hQ) {R : Type y} [CommRing R] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] [∀ n, (E n).Additive] [∀ n, (E n).Linear R]
  (A : (eventually R E Q).FullSubcategory)

/-- The half-twisted crystal over one label of a stable system. -/
@[reducible] def systemCrystal : Crystals (localFibre hL (identity (heckeColour 0))) :=
  (rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj ((L.toCrystals
    (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 R).obj A)

variable {A} {N : ℕ} (hN : LevelFunctors.start A ≤ N)

/-- **The value at a window** of the Grassmannian at a rational point is the crystal of the member
of the level. -/
theorem nonempty_pointWindow_iso :
    Nonempty ((crystalPullback (pointWindow hH P 𝒜 F ht hσ N).toPoints).obj
        ((crystalPullback (chartedRooted hH 𝒜 F hL p)).obj (systemCrystal hH 𝒜 F hL L A)) ≅
      (crystalPullback (pointWindow hH P 𝒜 F ht hσ N).toScheme).obj
        ((L.crystal N).obj ⟨_, LevelFunctors.mem hN⟩)) := by
  obtain ⟨α⟩ := nonempty_fibreLoops_hom hH 𝒜 F hL ht
  obtain ⟨e⟩ := nonempty_pullback_toCrystals_iso hH 𝒜 F hasOneLabel_identity hL startEnd
    (chartedRooted hH 𝒜 F hL p) (fun a => a.property) α L (R := R) hN
  exact ⟨eqToIso (Functor.congr_obj (crystalPullback_comp
    (pointWindow hH P 𝒜 F ht hσ N).toPoints (chartedRooted hH 𝒜 F hL p)) _).symm ≪≫ e⟩

include ht hN in
/-- **The crystal is half-twisted** and vanishes off the points of the level. -/
theorem negatedCrystalsOff_pointWindow :
    negatedCrystalsOff ((chartedFibre 𝒜 F p hH).hoCentre
        (restrictCentre (isChartedAt.map hH) (pointSign p))) (pointWindow hH P 𝒜 F ht hσ N).off
      ((crystalPullback (chartedRooted hH 𝒜 F hL p)).obj (systemCrystal hH 𝒜 F hL L A)) := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  obtain ⟨α⟩ := nonempty_fibreLoops_hom hH 𝒜 F hL ht
  refine ⟨negatedCrystals_hoPullback (chartedRooted hH 𝒜 F hL p) (fun _ => rfl)
    (negatedAtInputs_rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd _
      ⟨(0 : Fin 1), rfl, rfl⟩), mem_zeroCrystals_iff.2 (zeroOver_pullback_toCrystals hH 𝒜 F
        hasOneLabel_identity hL startEnd (chartedRooted hH 𝒜 F hL p) (fun a => a.property) α L
          (R := R) hN (β := restrictCentre (isChartedAt.map hH) (pointSign p)) ?_)⟩
  exact isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
    ((chartedRooted hH 𝒜 F hL p).toFunctor ⋙ Functor.Fiber.fiberInclusion)
      (fun a => a.property) (Iso.refl _) fun a => isNegation_grassmannianSign a.obj.obj

end SatakeTheory

end
