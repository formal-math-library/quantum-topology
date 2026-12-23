import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialFibres
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourCrystals
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates

/-!
# Crystals at the trivial chains

A sheaf on the local Hecke spaces over a tuple of colours has, at each colour, a crystal on the
tuples of points of this colour: its pullback to the trivial chains.  Transport along an operator
that restricts one colour restricts this crystal.

## Main definitions and results

* `SatakeTheory.trivialCrystal`: the crystal.
* `SatakeTheory.areNaturallyEquivalent_trivialCrystal`: transport.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry InfinityCat LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap dmodPullback)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (Y : FactorisationOperad.{u + 1})

/-- **The crystal of a sheaf at the trivial chains** over a colour of a tuple. -/
def trivialCrystal (r : Fin Y.index.card) : (fibre (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        (Prestack.QCoh (ofFunctor (colourTuples X (Y.colour r))).deRham : SSet.{u + 1}) :=
  colourCrystal hL hH Y r ≫ dmodPullback (trivialFibre hL hH (colourIdentity Y r))

/-- It preserves small colimits. -/
theorem preservesSmallColimits_trivialCrystal (r : Fin Y.index.card) :
    SSet.PreservesSmallColimits.{u} (trivialCrystal hL hH Y r) := by
  have := (isEquivalence_toCrystals hL hH Y).1
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  exact PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_colourCrystal hL hH Y r)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)

omit [IsAlgClosed k] in
/-- The identity of a functor of points acts as the identity on crystals. -/
theorem dmodPullback_ofFunctorMap_eq_id {F : CommAlgCat.{u} k ⥤ Type u} {φ : F ⟶ F} (h : φ = 𝟙 F) :
    dmodPullback (ofFunctorMap φ) = 𝟙 _ := by
  subst h
  exact dmodPullback_based_id (ofFunctor F)

/-- Squares that agree up to natural equivalence, side by side. -/
theorem areNaturallyEquivalent_of_squares {S S' A A' B T T' : SSet.{v}} [Quasicategory B]
    [Quasicategory T'] {F : S ⟶ S'} {a' : S' ⟶ A'} {a : S ⟶ A} {b' : A' ⟶ B} {b : A ⟶ B}
    {t' : A' ⟶ T'} {t : A ⟶ T} {p : B ⟶ T'} {e : T' ⟶ T'} {i : T ⟶ T'} {w' : S' ⟶ T'} {w : S ⟶ T}
    (hw' : w' = a' ≫ t') (hw : w = a ≫ t) (he : e = 𝟙 T')
    (h : AreNaturallyEquivalent (F ≫ a' ≫ b') (a ≫ b))
    (h' : AreNaturallyEquivalent (b' ≫ p) (t' ≫ e))
    (h'' : AreNaturallyEquivalent (b ≫ p) (t ≫ i)) :
    AreNaturallyEquivalent (F ≫ w') (w ≫ i) := by
  subst hw' hw he
  have h := h.comp_right p
  have h₁ := h''.comp_left a
  have h₂ := h'.comp_left (F ≫ a')
  simp only [Category.assoc, Category.comp_id] at h h₁ h₂ ⊢
  exact h₂.symm.trans (h.trans h₁)

variable {Y} {W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}
  {s : Fin W.index.card}

/-- **Transport along a restriction of one colour** restricts the crystal at the trivial chains. -/
theorem areNaturallyEquivalent_trivialCrystal (hs : ∀ s', s = s')
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some s ↔ i = r)
    {F : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm W)}
    (hF : Carries (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) f (𝟙 _) F) :
    AreNaturallyEquivalent (F ≫ trivialCrystal hL hH W s) (trivialCrystal hL hH Y r ≫
      dmodPullback (ofFunctorMap (restrictTuples X (toInputIdentity ((hf r).2 rfl))))) := by
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  have key {σ : FactorisationOperation.{u + 1}} (g : (⟨Y, W, f, s⟩ : FactorisationOperation) ⟶ σ) :
      AreNaturallyEquivalent
        (dmodPullback (localTransport hL g) ≫ dmodPullback (trivialFibre hL hH ⟨Y, W, f, s⟩))
        (dmodPullback (trivialFibre hL hH σ) ≫
          dmodPullback (ofFunctorMap (restrictTuples X g))) := by
    obtain ⟨α⟩ := nonempty_trivialFibre_transport hL hH g
    have h := areNaturallyEquivalent_underlyingPullback_deRhamMap α
    rwa [← dmodPullback_comp_eq, ← dmodPullback_comp_eq]
  have e := dmodPullback_ofFunctorMap_eq_id (F := colourTuples X (W.colour s))
    (φ := restrictTuples X (toOutputIdentity s f)) rfl
  have h := areNaturallyEquivalent_colourCrystal hL hH hs hf hF
  exact areNaturallyEquivalent_of_squares (a' := colourCrystal hL hH W s)
    (a := colourCrystal hL hH Y r) (t' := dmodPullback (trivialFibre hL hH (colourIdentity W s)))
    (t := dmodPullback (trivialFibre hL hH (colourIdentity Y r)))
    (p := dmodPullback (trivialFibre hL hH ⟨Y, W, f, s⟩)) rfl rfl e h (key _) (key _)

end SatakeTheory

end
