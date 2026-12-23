import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.DiagonalCharts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedUnits
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TupleBounds

/-!
# Maps out of joins of units

Let the crystals of a sheaf over a tuple of colours be units.  Then its transport along an operator
to one colour has no maps to a sheaf when this is so at a chart of the trivial chains.  So it has no
maps to the inverse shift of a sheaf with a bound at the trivial chains, and none to such a sheaf
that is supported where two labels agree.

## Main results

* `SatakeTheory.subsingleton_hom_of_isChainUnit`: maps at a chart.
* `SatakeTheory.subsingleton_hom_shift_of_isChainUnit`: shifts.
* `SatakeTheory.subsingleton_hom_of_isSupportedOnDiagonal`: sheaves on a diagonal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.Prestack hiding dmodPullback
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap dmodPullback)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

/-- Maps of simplicial sets keep isomorphisms of objects and zero objects with them. -/
theorem isZero_app_of_iso {C D E : SSet.{u}} (F : C ⟶ D) (G : D ⟶ E) {x y : C _⦋0⦌}
    (e : Nonempty (hoObj x ≅ hoObj y)) (h : Limits.IsZero (hoObj (G.app _ (F.app _ x)))) :
    Limits.IsZero (hoObj (G.app _ (F.app _ y))) :=
  h.of_iso ((hoFunctor.map G).toFunctor.mapIso ((hoFunctor.map F).toFunctor.mapIso e.some.symm))

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- The crystal at the trivial chains over an operation of a crystal at its output. -/
theorem nonempty_trivialCrystal_iso {Y W : FactorisationOperad.{u + 1}} (f : Y ⟶ W)
    (s : Fin W.index.card) (N : StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) W)) :
    Nonempty ((trivialCrystalHo hL hH W s).obj N ≅
      hoObj ((dmodPullback (trivialFibre hL hH ⟨Y, W, f, s⟩)).app _
        ((dmodPullback (localTransport hL (toOutputIdentity s f))).app _
          ((colourCrystal hL hH W s).app _ N.as.as)))) := by
  have h := pullbackClass_trivialFibre (hH := hH) (toOutputIdentity s f)
    (sheafClass ((colourCrystal hL hH W s).app _ N.as.as))
  have h' : pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X (toOutputIdentity s f))))
      (sheafClass ((trivialCrystal hL hH W s).app _ N.as.as)) =
        sheafClass ((trivialCrystal hL hH W s).app _ N.as.as) := pullbackClass_based_id _
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass] at h
  exact sheafClass_eq_iff.1 (h.trans h').symm

/-- **Maps from joins of units** vanish when they do so at a chart of the trivial chains. -/
theorem subsingleton_hom_of_isChainUnit (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {s : Fin W.index.card} (hs : ∀ s', s' = s)
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (hA : ∀ r, IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as))
    {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) W)}
    {B : Type u} [CommRing B] [Algebra k B]
    {x : (colourTuples X (W.colour s)).obj (CommAlgCat.of k B)} (hx : IsTupleChart (W.colour s) x)
    (hN : ∀ {a G}, Nonempty (hoObj a ≅ hoObj (structureSheaf _)) →
      Nonempty ((trivialCrystalHo hL hH W s).obj N ≅ hoObj G) →
        HasContractibleMaps a ((dmodPullback (specToFunctor x)).app _ G)) :
    Subsingleton ((sheafTransport hq f).obj A ⟶ N) := by
  obtain ⟨n, i, h, x', pr, b, t, hi, ht, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f s
  have hE : IsChainUnit hL hH (b.app _ A.as.as) :=
    .of_prod h (fun j => hA (i j)) (sheafClass_eq_prod ht A.as.as)
  have h' := hE.subsingleton_hom
    (F := (dmodPullback (localTransport hL (toOutputIdentity s f))).app _
      ((colourCrystal hL hH W s).app _ N.as.as)) hx (hN hE.nonempty_chartCrystal_iso
        (nonempty_trivialCrystal_iso f s N))
  have : (colourCrystalHo hL hH W s).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_colourCrystal hL hH hs)
  refine ⟨fun g g' => (colourCrystalHo hL hH W s).map_injective
    ((cancel_epi (φ.app A).inv).1 ((adj.homEquiv _ _).injective ?_))⟩
  exact h'.elim _ _

section Joins

variable (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {s : Fin W.index.card} (hs : ∀ s', s' = s)
  {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) Y)}
  (hA : ∀ r, IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as))
  {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)} (hN : trivialCoaisle hL hH W N)

include hs hA hN

/-- **Joins of units have no maps to shifts** of sheaves with a bound at the trivial chains. -/
theorem subsingleton_hom_shift_of_isChainUnit :
    Subsingleton ((sheafTransport hq f).obj A ⟶ N⟦(-1 : ℤ)⟧) := by
  obtain ⟨B, _, _, _, x, hx⟩ := exists_tupleChart X (W.colour s)
  obtain ⟨i⟩ := (isExactFunctor_trivialCrystalHo hL hH W s).nonempty_negShiftIso N
  have h := chartBounded.of_iso i.symm ((chartBounded.shift_iff (-1)).2 (hN s))
  refine subsingleton_hom_of_isChainUnit hq hs hA hx fun {a G} ha hg => ?_
  have hb := h.of_iso hg.some
  exact hasContractibleMaps_of_pos ha.some fun n hn =>
    hx.chartsVanish (F := G) hb (by push_cast; lia)

/-- **Joins of units have no maps to sheaves on a diagonal** with a bound at the trivial chains. -/
theorem subsingleton_hom_of_isSupportedOnDiagonal {i j : (W.colour s).Label} (hij : i ≠ j)
    (hN' : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) i j N) :
    Subsingleton ((sheafTransport hq f).obj A ⟶ N) := by
  obtain ⟨B, _, _, _, x, D, τ, hx, hD, hτ⟩ := exists_tupleChart_derivation X hij
  refine subsingleton_hom_of_isChainUnit hq hs hA hx fun {a G} ha hg => ?_
  have hb := (hN s).of_iso hg.some
  refine hasContractibleMaps_of_isZero hD ha.some (fun n hn =>
    hx.chartsVanish (F := G) hb (by push_cast; lia)) ?_
  have h₀ := isZero_away_of_isSupportedOnDiagonal (hL := hL) (hH := hH) hq hN' hτ
  exact isZero_app_of_iso _ _ hg h₀

end Joins

end SatakeTheory

end
