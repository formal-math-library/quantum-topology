import Canon.Lemmas.LanglandsTheory.PerverseCrystal.StructureLine
import Canon.Lemmas.MainEquivalence.Local.GysinTargets
import Canon.Lemmas.MainEquivalence.Local.Proofs.LocalColours
import Canon.Lemmas.MainEquivalence.Local.Proofs.PairCrystals
import Canon.Lemmas.MainEquivalence.Local.Proofs.TrivialChainMaps
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.ChartDimension

/-!
# Maps from two units to the targets of Gysin maps

Let a functor of one label with values in sheaves on the local Hecke spaces have strict values.  All
maps from the join of two units over two labels to the targets of Gysin maps go through one map to
the target for the unit.  For other simple objects there are no maps, and for the unit the maps are
seen at the trivial chains, where they are multiples of one map.

## Main results

* `SatakeTheory.MainEquivalence.HasStrictValues.surjective_comp`
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  InfinityCat FactorisationOperad TensorCat
open DerivedGeometry.ClassicalPrestack (ofFunctor dmodPullback)
open DerivedGeometry.Prestack (structureSheaf isStableCategory_qcoh)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

/-- The structure sheaf of the tuples of a colour has the bound at charts by the number of
labels. -/
theorem chartBounded_structureSheaf {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (c : FactorisationColour.{u + 1}) : chartBounded (ofFunctor (colourTuples X c)) (c.size + 1)
      (hoObj (structureSheaf _)) := fun d y hy n hn => by
  obtain ⟨w, -, hs, hd, hfin, hdim, hv⟩ := exists_point_of_chart hy
  have h := le_size_of_hasFiniteRationalFibres hfin hdim
  exact (structureSheaf_value_degree _ hy n).2 (by lia)

namespace MainEquivalence

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}

/-- At the trivial chains, multiples of a sheaf are those of its crystal. -/
theorem trivialCrystalHo_map_eq_sectionScalar {Y : FactorisationOperad.{u + 1}}
    {r : Fin Y.index.card} {A : StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) Y)} {g : A ⟶ A}
    {c : k} (h : (colourCrystalHo hL hH Y r).map g = sectionScalar _ c) :
    (trivialCrystalHo hL hH Y r).map g = sectionScalar _ c :=
  map_eq_sectionScalar_of_iso (eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _)
    (colourCrystal hL hH Y r) (dmodPullback (trivialFibre hL hH (colourIdentity Y r)))).symm)
      ((congrArg _ h).trans (map_underlyingPullback_sectionScalar _ _ c))

/-- Units on chains over one label have the bound at the trivial chains. -/
theorem trivialCoaisle_of_isChainUnit {A : StableHomotopy (isStableCategory_fibreQCat
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) (steps 1))}
    (hA : IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ A.as.as)) :
    trivialCoaisle hL hH (steps 1) A := fun r => by
  obtain rfl := Subsingleton.elim (α := Fin 1) 0 r
  obtain ⟨e⟩ := nonempty_iso_of_isChainUnit hA
  exact (chartBounded_structureSheaf _).of_iso e.symm

/-- **Maps from two units to the targets of Gysin maps** go through one map to the target for the
unit. -/
theorem HasStrictValues.surjective_comp (hF : HasStrictValues hL hH hq F) [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] [PreservesFiniteCoproducts F.toFiber] {m : ℕ}
    {f : steps m ⟶ single twoLabels}
    {J N₁ : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (single twoLabels))}
    (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f (((localRealisation hL hH hq).incl _).obj J))
    (hN₁ : IsGysinValue F (localRealisation hL hH hq) (𝟙_ C) N₁) {t : J ⟶ N₁} (ht : t ≠ 0) {V : C}
    {N} (hN : IsGysinValue F (localRealisation hL hH hq) V N) :
    Function.Surjective fun g : N₁ ⟶ N => t ≫ g := by
  have hT := hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq
  have hs : ∀ s' : Fin (single twoLabels.{u + 1}).index.card, s' = (0 : Fin 1) :=
    fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have h₁ := hN₁
  obtain ⟨hd, A, i, hi, ⟨e⟩⟩ := h₁
  have hU := hF.unit A i hi
  refine IsGysinValue.surjective_comp_of_simple k (fun V _ N hN φ => ?_) hN
  by_cases hV : Nonempty (V ≅ 𝟙_ C)
  · obtain ⟨j⟩ := hN.nonempty_iso hV.some hN₁
    obtain ⟨s⟩ := (hT.isExact restrictsTo_mergeLabels_one.toIsUnaryMap).nonempty_negShiftIso N₁
    have hb : trivialCoaisle hL hH _ (N₁⟦(-1 : ℤ)⟧) := IsDiagonal.mem_of_isCoaisle hT
      (isCoaisle_trivialCoaisle hq) (IsDiagonal.negShift hT hd) (trivialCoaisle_of_isChainUnit hU)
      (s ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso e ≪≫
        ((shiftFunctorAdd' _ (2 : ℤ) (-1) 1 rfl).app A).symm)
    obtain ⟨E, η, hE, hη⟩ := OneLabelFunctor.exists_injective_trivialCrystalHo_map i hi hU hJ hs hb
      hne hd
    have := (isExactFunctor_trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).additive
    have ha : η ≫ (trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).map t ≠ 0 := fun h =>
      ht (hη (h.trans (by simp)))
    obtain ⟨c, hc⟩ := exists_eq_comp_sectionScalar_trivialCrystalHo hq hd hU e hE ha
      (η ≫ (trivialCrystalHo hL hH (single twoLabels) (0 : Fin 1)).map (φ ≫ j.hom))
    have : (colourCrystalHo hL hH (single twoLabels) (0 : Fin 1)).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_colourCrystal hL hH hs)
    obtain ⟨g, hg⟩ := (colourCrystalHo hL hH (single twoLabels) (0 : Fin 1)).map_surjective
      (sectionScalar ((colourCrystalHo hL hH (single twoLabels) (0 : Fin 1)).obj N₁) c)
    have key : t ≫ g = φ ≫ j.hom := hη (((congrArg (η ≫ ·) (Functor.map_comp _ t g)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg _
        (trivialCrystalHo_map_eq_sectionScalar hg)))).trans hc.symm)
    exact ⟨g ≫ j.inv, by simp [reassoc_of% key]⟩
  · obtain ⟨hd', A', i', hi', ⟨e'⟩⟩ := hN
    have hb : trivialCoaisle hL hH _ N := IsDiagonal.mem_of_isCoaisle hT
      (isCoaisle_trivialCoaisle hq) hd' (hF.trivialCoaisle_shift (not_nonempty_iff.1 hV) i' hi')
      (e' ≪≫ (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app A')
    exact ⟨0, comp_zero.trans
      (OneLabelFunctor.hom_eq_zero_of_isValueJoin i hi hU hJ hs hb hne hd' φ).symm⟩

end MainEquivalence

end SatakeTheory

end
