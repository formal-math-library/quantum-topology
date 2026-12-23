import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.ClassCrystals

/-!
# Half-twisted crystals of a level at points with classes, naturally

Let a family of chains with a chart with spinors have classes of loops, which are those of its
loops.  A functor to crystals on the lattice ambient of level `N` that is spread to the crystals on
pairs of loops gives half-twisted crystals.  At the points of the level with an isomorphism from the
canonical root they are the pullbacks of the crystals on the ambient, naturally.

## Main results

* `SatakeTheory.loopsOf_comp`: the loops of the points over a family.
* `SatakeTheory.nonempty_pullback_spread_iso`: the half-twisted crystals.
-/

noncomputable section

universe u w x

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift
  elementsProj)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel
open SatakeTheory.OpenWindow (NaturalClass)

namespace SatakeTheory

/-- Two isomorphisms of functors, composed along equal functors. -/
theorem nonempty_iso_comp_of_eq {A B C D D' G : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* D'] [Category* G] {S : A ⥤ B} {R : B ⥤ G} {p : G ⥤ D} {q : B ⥤ D}
    {q' : B ⥤ D'} {Φ : D' ⥤ D} {L : A ⥤ C} {w : C ⥤ D'} {w' : C ⥤ D} (e : R ⋙ p ≅ q)
    (e' : S ⋙ q' ≅ L ⋙ w) (h : q = q' ⋙ Φ) (h' : w' = w ⋙ Φ) :
    Nonempty (S ⋙ R ⋙ p ≅ L ⋙ w') := by
  subst h h'
  exact ⟨Functor.isoWhiskerLeft S e ≪≫ Functor.isoWhiskerRight e' Φ⟩

/-- A lift to a part of the points, after another morphism. -/
theorem comp_restrictPointsLift_comp {k : Type u} [CommRing k] {Z' Z L X Y : ClassicalPrestack k}
    (ι : Z'.toBasedCategory ⥤ᵇ Z.toBasedCategory) (K : Z.toBasedCategory ⥤ᵇ L.toBasedCategory)
    (G : L.toBasedCategory ⥤ᵇ X.toBasedCategory) {P : ObjectProperty X.obj}
    (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b) (h : ∀ a, P ((K.comp G).obj a))
    (S : (restrictPoints X P hP).toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    (restrictPointsLift (hP := hP) ((ι.comp K).comp G) fun a => h (ι.obj a)).comp S =
      ι.comp ((restrictPointsLift (hP := hP) (K.comp G) h).comp S) :=
  rfl

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}}
  (hρ : HasOneLabel ρ) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)
  (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain)

/-- The loops of the points over a family. -/
theorem loopsOf_comp {Z' : ClassicalPrestack k} (ι : Z'.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    loopsOf hH 𝒜 F hρ hL c (ι.comp K) (fun a => hK (ι.obj a)) =
      ι.comp (loopsOf hH 𝒜 F hρ hL c K hK) :=
  comp_restrictPointsLift_comp (X := chainsOver k H X ρ) ι K _
    (fun {_ b} φ => hasSpinorChart_of_hom hH hρ φ.1 (.inl b.2)) hK _

variable [Algebra.FinitePresentation k H] {i j : I} {cl : NaturalClass H Z}
  {h : ∀ a, ∃ g, loopTorsorClass k H (Z.p.obj a) g = cl.cls a}
  (α : (loopsOf hH 𝒜 F hρ hL c K hK).comp
    ((BasedFunctor.id (loopPrestack k H I).toBasedCategory).comp (LoopChain.restrict ![i, j])) ⟶
      cl.loops h)
  {σ : MatrixRealisation k H} {N : ℕ} {𝒞 : Type w} [Category.{x} 𝒞]
  {C : 𝒞 ⥤ Crystals (windowPoints σ N)} {m : ℕ} {hm : 2 * N ≤ m}
  (S : WindowFunctor σ (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j hm C)

include α

/-- **At the points of the level** with an isomorphism from the canonical root the half-twisted
crystals are the pullbacks of those on the ambient. -/
theorem nonempty_pullback_spread_iso :
    let ι := restrictPointsι Z (cl.level σ N) cl.level_of_hom
    let Φ := elementsProj (cl.levelPart σ N)
      (spinorFamilyRoots hH 𝒜 F hL (ι.comp K) fun a => hK a.obj)
    Nonempty (S.functor ⋙ rootedCrystals hH 𝒜 F hρ hL c ⋙ crystalPullback (Φ.comp (ι.comp K)) ≅
      C ⋙ crystalPullback (Φ.comp (cl.window σ N))) := by
  intro ι Φ
  obtain ⟨e⟩ := nonempty_rootedCrystals_elements_iso hH 𝒜 F hρ hL c (ι.comp K) fun a => hK a.obj
  obtain ⟨e'⟩ := S.nonempty_iso α
  exact nonempty_iso_comp_of_eq e e' ((congrArg (fun q => crystalPullback (Φ.comp q))
    (loopsOf_comp hH 𝒜 F hρ hL c K hK ι)).trans (crystalPullback_comp Φ _))
      (crystalPullback_comp Φ (cl.window σ N))

end SatakeTheory

end
