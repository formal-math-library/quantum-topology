import Canon.Lemmas.SatakeTheory.DerivedFoundations.QuotientPrestacks
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ClassFunctors
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Maps.Proofs.WindowMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwoCharts

/-!
# Half-twisted crystals of one level over an open of the curve

Over an affine open of the curve with a coordinate the half-twisted crystals of the D-modules of one
level of the lattice ambients are, at the window of the level, their pullbacks along the projection
from the product of the open with the lattice ambient.

## Main definitions

* `SatakeTheory.openLabel`: the projection.
* `SatakeTheory.chartedLevel`: the half-twisted crystals.

## Main results

* `SatakeTheory.nonempty_chartedLevel_iso`: the half-twisted crystals at the window.
* `SatakeTheory.negatedCrystalsOff_chartedLevel`: their supports.
-/

noncomputable section

universe u w x y

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsStatement.FactorisationOperation (identity)
open DerivedGeometry.ClassicalPrestack (restrictPointsι elementsProj)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open SatakeTheory.LocalHecke (localFibre chartChains)
open SatakeTheory.OneLabel SatakeTheory.OpenWindow

namespace SatakeTheory

/-- An isomorphism between composites of functors, two of which are composites. -/
theorem nonempty_iso_comp_comp {A B C D E G I : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] [Category* G] [Category* I] {S : A ⥤ B} {R : B ⥤ C} {p : C ⥤ D}
    {q : D ⥤ E} {m : C ⥤ E} {M : A ⥤ G} {r : G ⥤ I} {s : I ⥤ E} {n : G ⥤ E} (hm : m = p ⋙ q)
    (hn : n = r ⋙ s) (e : Nonempty (S ⋙ R ⋙ m ≅ M ⋙ n)) :
    Nonempty ((S ⋙ R ⋙ p) ⋙ q ≅ (M ⋙ r) ⋙ s) := by
  subst hm hn
  exact e

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)

/-- The projection from the window over an open to the lattice ambient. -/
@[reducible] def openLabel (N : ℕ) :
    (openSchemeWindow hV hs hH 𝒜 F P hσ N).scheme ⟶ ambientSmooth σ N :=
  show openAmbientSmooth V σ N hV ⟶ ambientSmooth σ N from ObjectProperty.homMk prod.snd

theorem chartedOpenWindow_openLabel (N : ℕ) :
    (openSchemeWindow hV hs hH 𝒜 F P hσ N).window.comp
        (schemeMapPoints (openLabel hH P 𝒜 F hV hs hσ N)) =
      (chartedMovingClass hV hs hH 𝒜 F).window σ N := by
  refine @DerivedFoundations.basedFunctor_ext _ _ _ _
    (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun a => ?_
  have h := prod.lift_snd (liftOpen a.obj.obj.property.isDiscIn.le_preimage_point)
    (classWindow a.property)
  exact congrArg (Sigma.mk _) h

variable {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {E : ∀ n, C n ⥤ C (n + 1)}
  {Q : ∀ n, ObjectProperty (C n)} {hQ : ∀ n M, Q n M → Q (n + 1) ((E n).obj M)}
  (L : LatticeCrystals σ hQ) (N : ℕ)

variable (V) in
/-- The half-twisted crystals of one level, on the charted points over an open. -/
@[reducible] def chartedLevel : (Q N).FullSubcategory ⥤ Crystals (chartedOpen V 𝒜 F hH) :=
  (L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 N).functor ⋙
    rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd ⋙
      crystalPullback (chartChains hL V hH 𝒜 F)

/-- **The half-twisted crystals of one level at the windows** over an open are the pullbacks of the
crystals on the lattice ambient. -/
theorem nonempty_chartedLevel_iso :
    Nonempty (chartedLevel hH 𝒜 F hL V L N ⋙
        crystalPullback (openSchemeWindow hV hs hH 𝒜 F P hσ N).toPoints ≅
      (L.crystal N ⋙ crystalPullback (schemeMapPoints (openLabel hH P 𝒜 F hV hs hσ N))) ⋙
        crystalPullback (openSchemeWindow hV hs hH 𝒜 F P hσ N).toScheme) := by
  obtain ⟨α⟩ := nonempty_openLoops_hom hH 𝒜 F hL hV hs
  have e := nonempty_pullback_spread_iso hH 𝒜 F hasOneLabel_identity hL startEnd
    (chartChains hL V hH 𝒜 F) (fun a => a.property) α
      (L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 N)
  let W := openSchemeWindow hV hs hH 𝒜 F P hσ N
  have h : (elementsProj _ W.roots).comp ((chartedMovingClass hV hs hH 𝒜 F).window σ N) =
      W.toScheme.comp (schemeMapPoints (openLabel hH P 𝒜 F hV hs hσ N)) :=
    congrArg (BasedFunctor.comp _) (chartedOpenWindow_openLabel hH P 𝒜 F hV hs hσ N).symm
  exact nonempty_iso_comp_comp (crystalPullback_comp W.toPoints (chartChains hL V hH 𝒜 F))
    ((congrArg crystalPullback h).trans (crystalPullback_comp _ _)) e

/-- **They are half-twisted** and vanish off the points of the level. -/
theorem negatedCrystalsOff_chartedLevel (M : (Q N).FullSubcategory) :
    negatedCrystalsOff ((chartedOpen V 𝒜 F hH).hoCentre
        (restrictCentre (isChartedIn.map hH) (openSign H V)))
      (openSchemeWindow hV hs hH 𝒜 F P hσ N).off ((chartedLevel hH 𝒜 F hL V L N).obj M) := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  obtain ⟨α⟩ := nonempty_openLoops_hom hH 𝒜 F hL hV hs
  let K := (chartedOpenι hH 𝒜 F V).comp (grassmannianRooted hL 0)
  let c := chartedMovingClass hV hs hH 𝒜 F
  have hS : {a | c.level σ N a} = {z | LoopChain.hasLevel σ N 0 1
      ((loopsOf hH 𝒜 F hasOneLabel_identity hL startEnd K fun a => a.property).obj z)} :=
    Set.ext fun a => (ofLevel_iff_of_class α).symm
  refine ⟨negatedCrystals_hoPullback K (fun _ => rfl)
    (negatedAtInputs_rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd _
      ⟨(0 : Fin 1), rfl, rfl⟩), mem_zeroCrystals_iff.2 ?_⟩
  have h := zeroOver_pullback_rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd K
    (fun a => a.property) (β := restrictCentre (isChartedIn.map hH) (openSign H V))
    (isDoubleCover_canonicalRoots hH (spinorRootChain hH 𝒜 F)
      (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) (fun a => a.property) (Iso.refl _)
        fun a => isNegation_grassmannianSign a.obj.obj) σ
    ((L.spread (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 N).property M)
  rw [← hS] at h
  exact h

end SatakeTheory

end
