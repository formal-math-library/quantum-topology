import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Vanishing
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueAlongEdge
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.ValueHomologyExact
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Crystals with a bound at charts

The crystals whose values at the smooth charts of dimension `d` have no homology above `s - d` are
closed under extensions and small coproducts, and shifts move the bound.  The vanishing of values is
that of a homological functor on the homotopy category, and it passes to coproducts because the
homology of a direct sum of modules vanishes with that of the summands.

## Main definitions and results

* `SatakeTheory.exists_isHomological_valueVanishes`: the homology of values.
* `SatakeTheory.chartBounded`: the crystals with a bound, as a class of objects.
* `SatakeTheory.chartBounded.of_triangle`, `SatakeTheory.chartBounded.of_isColimit`: extensions and
  coproducts.
-/

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated Simplicial Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

section Modules

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A colimit of a discrete diagram of modules has no homology in a degree where the modules have
none. -/
theorem homologyVanishes_of_isColimitCocone {J : Type (u + 1)} [Small.{u} J]
    {h : DiscreteDiagram.sset J ⊗ Δ[1] ⟶ moduleCategory R} {x : (moduleCategory R) _⦋0⦌}
    (hh : IsColimitCocone h x) {n : ℤ}
    (hn : ∀ j, (moduleOf R ((ι₀ ≫ h).app (op ⦋0⦌) j)).toDGModule.HomologyVanishes n) :
    (moduleOf R x).toDGModule.HomologyVanishes n := by
  have := quasicategory_moduleCategory R
  let s : IsColimit (Cofan.mk (DiscreteDiagram.sset J)
      fun j : J => (SSet.const j : (Δ[0] : SSet.{u + 1}) ⟶ DiscreteDiagram.sset J)) :=
    Cofan.IsColimit.mk _ (fun t => DiscreteDiagram.hom fun j => SSet.yonedaEquiv (t.inj j))
      (fun t j => by
        refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
        refine Eq.trans (congrArg _ (yonedaEquiv_const (X := DiscreteDiagram.sset J) j)) ?_
        exact DiscreteDiagram.hom_app_zero _ j)
      fun t g hg => DiscreteDiagram.hom_ext fun j => by
        rw [DiscreteDiagram.hom_app_zero, ← hg j]
        refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
        exact congrArg (fun x => g.app (op ⦋0⦌) x)
          (yonedaEquiv_const (X := DiscreteDiagram.sset J) j).symm
  let i : DiscreteDiagram.sset J ≅ (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) :=
    s.coconePointUniqueUpToIso (colimit.isColimit _)
  obtain ⟨c, hc, hcP⟩ := exists_isStronglyInitial_moduleCategory_discrete_of R J
    (i.inv ≫ ι₀ ≫ h) (fun M => M.toDGModule.HomologyVanishes n)
    (fun X hX => SemifreeModule.homologyVanishes_sigma X hX) fun v => hn (i.inv.app _ v)
  obtain ⟨g, y, hg₀, hg₁, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  have hg := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf g y hg₀ hg₁).2 hc
  have hy : (altSlice.forget _).app _ (altSlice.coconeVertexOf g y hg₀ hg₁) = y :=
    SSet.yonedaEquiv_const y
  have hcy : (moduleOf R y).toDGModule.HomologyVanishes n :=
    (congrArg (fun y => (moduleOf R y).toDGModule.HomologyVanishes n) hy) ▸ hcP
  obtain ⟨e, he⟩ := (hg.iso_comp i).exists_isInvertibleEdge hh (by
    rw [ι₀_comp_assoc, hg₀, Iso.hom_inv_id_assoc])
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact homologyVanishes_moduleOf_of_iso (@asIso _ _ _ _ _ this) hcy

end Modules

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

/-- The vanishing of a value is that of the homology of its module. -/
theorem valueVanishes_iff_pointValue (F : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌)
    {z : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hz : (dgPoints.algebra P.deRham).app _ z = algebraVertex R) (n : ℤ) :
    ValueVanishes P F z n ↔
      (moduleOf R ((pointValue hz).app _ F)).toDGModule.HomologyVanishes n := by
  unfold ValueVanishes
  rw [tupleOf_sectionValue, valueTuple_eq_pointValue hz]
  exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The vanishing of a value is that of a homological functor at a shift. -/
theorem exists_isHomological_valueVanishes (z : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ G : StableHomotopy (isStableCategory_qcoh P.deRham) ⥤ AddCommGrpCat.{u}, G.IsHomological ∧
      ∀ (A : StableHomotopy (isStableCategory_qcoh P.deRham)) (n : ℤ),
        ValueVanishes P A.as.as z n ↔ IsZero (G.obj (A⟦-n⟧)) := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra P.deRham).app _ z = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hC := isStableCategory_qcoh P.deRham
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  have := isHomological_valueHomology hR (suspensionShiftIso hC) hC fun _ => Iff.rfl
  refine ⟨valueHomologyGroup hR, this, fun A n => ?_⟩
  have h := isZero_valueHomology_shift_iff hR (suspensionShiftIso hC) hC A (-n)
  rw [neg_neg] at h
  exact (valueVanishes_iff_pointValue _ hR n).trans h.symm

/-- Vanishing passes to small coproducts. -/
theorem valueVanishes_of_isColimit_cofan {J : Type u}
    {B : J → StableHomotopy (isStableCategory_qcoh P.deRham)} {c : Cofan B} (hc : IsColimit c)
    {z : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : ∀ j, ValueVanishes P (B j).as.as z n) : ValueVanishes P c.pt.as.as z n := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra P.deRham).app _ z = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hC := isStableCategory_qcoh P.deRham
  have := hC.quasicategory
  obtain ⟨g, x, c', hg, ⟨L⟩, hx, hB⟩ :=
    DiscreteDiagram.exists_isColimitCocone_cofan (isCocomplete_qcoh P.deRham) B
  have := quasicategory_moduleCategory R
  have hk := (InfinityCat.preservesSmallColimits_iff _).1 (preservesSmallColimits_pointValue hR)
    (DiscreteDiagram.sset (Shrink.{u + 1} J)) (fun _ => small_map (equivShrink.{u + 1} J).symm) g x
      hg
  have : Small.{u} (Shrink.{u + 1} J) := small_map (equivShrink.{u + 1} J).symm
  have hv := homologyVanishes_of_isColimitCocone hk (n := n) fun j => ?_
  · have hx' : c'.pt = hoObj x := hx
    have e : c.pt ≅ hoObj x := hc.coconePointUniqueUpToIso L ≪≫ eqToIso hx'
    exact valueVanishes_of_retract (F := c.pt.as.as) (G := x) (.ofIso e)
      ((valueVanishes_iff_pointValue x hR n).2 hv)
  · obtain ⟨j, rfl⟩ := (equivShrink.{u + 1} J).surjective j
    have e := hB j
    have := (valueVanishes_iff_pointValue _ hR n).1 (h j)
    rw [e] at this
    exact this

variable [IsAlgClosed k]

variable (P) in
/-- The crystals with a bound at charts. -/
def chartBounded (s : ℤ) : ObjectProperty (StableHomotopy (isStableCategory_qcoh P.deRham)) :=
  fun A => HasChartBound P s A.as.as

namespace chartBounded

variable {s : ℤ} {A B C : StableHomotopy (isStableCategory_qcoh P.deRham)}

/-- Isomorphic crystals. -/
theorem of_iso (i : A ≅ B) (hA : chartBounded P s A) : chartBounded P s B :=
  HasChartBound.of_retract (G := A.as.as) (F := B.as.as) hA (.ofIso i.symm)

/-- Weaker bounds. -/
theorem mono {s' : ℤ} (hs : s ≤ s') (hA : chartBounded P s A) : chartBounded P s' A :=
  fun d z hz n hn => hA d z hz n (by lia)

/-- Crystals that are zero. -/
theorem of_isZero (hA : IsZero A) : chartBounded P s A := fun d z _ n _ => by
  obtain ⟨G, _, h⟩ := exists_isHomological_valueVanishes (P := P) z
  exact (h A n).2 (G.map_isZero ((shiftFunctor _ (-n)).map_isZero hA))

/-- Middle terms of triangles. -/
theorem of_triangle {f : A ⟶ B} {g : B ⟶ C} {δ : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _) (hA : chartBounded P s A) (hC : chartBounded P s C) :
    chartBounded P s B := fun d z hz n hn => by
  obtain ⟨G, _, h⟩ := exists_isHomological_valueVanishes (P := P) z
  exact (h B n).2 ((G.map_distinguished_exact _ (Triangle.shift_distinguished _ hT
    (-n))).isZero_of_both_zeros (((h A n).1 (hA d z hz n hn)).eq_of_src _ _)
      (((h C n).1 (hC d z hz n hn)).eq_of_tgt _ _))

/-- Shifts move the bound. -/
theorem shift_iff (m : ℤ) : chartBounded P (s + m) (A⟦m⟧) ↔ chartBounded P s A := by
  have key (z) (n : ℤ) : ValueVanishes P (A⟦m⟧).as.as z (n + m) ↔ ValueVanishes P A.as.as z n := by
    obtain ⟨G, _, h⟩ := exists_isHomological_valueVanishes (P := P) z
    refine (h _ _).trans (Iff.trans ?_ (h A n).symm)
    exact (G.mapIso ((shiftFunctorAdd' _ m (-(n + m)) (-n) (by ring)).app A)).isZero_iff.symm
  refine forall₃_congr fun d z _ => ⟨fun H n hn => (key z n).1 (H _ (by lia)), fun H n hn => ?_⟩
  have := (key z (n - m)).2 (H _ (by lia))
  rwa [sub_add_cancel] at this

/-- Images of small coproducts under a functor that preserves them. -/
theorem of_isColimit {J : Type u} {D : Type*} [Category* D]
    (F : D ⥤ StableHomotopy (isStableCategory_qcoh P.deRham))
    [PreservesColimitsOfShape (Discrete J) F] {B : Discrete J ⥤ D} {c : Cocone B}
    (hc : IsColimit c) (h : ∀ j, chartBounded P s (F.obj (B.obj j))) :
    chartBounded P s (F.obj c.pt) := fun d z hz n hn => valueVanishes_of_isColimit_cofan
  ((IsColimit.precomposeHomEquiv Discrete.natIsoFunctor.symm _).symm (isColimitOfPreserves F hc))
    fun j => h ⟨j⟩ d z hz n hn

end chartBounded

end SatakeTheory
