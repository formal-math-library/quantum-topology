import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StepVanishing
import Canon.Lemmas.MainEquivalence.Contraction.GerbeTower
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.VanishingCrystals
import Canon.Lemmas.MainEquivalence.DeepBundles.DeepTowers
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.BundleTower

/-!
# Half-twisted crystals that vanish on the bundles of given degrees

Half-twisted crystals on the stack of bundles that vanish on an open part keep this property under
truncation, as they are those without cohomology on the smooth charts in this part.  They are
reflective if the open part begins a tower.  So are those that vanish on the bundles with given
bounds for their degrees, if these are deep.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_iff_isZero_chartHomology`: cohomology on smooth charts.
* `SatakeTheory.MainEquivalence.vanishingHalfTwisted_truncGT`: truncations.
* `SatakeTheory.MainEquivalence.exists_reflection_of_isSplitStep`: towers of open parts.
* `SatakeTheory.MainEquivalence.exists_forall_reflection`: bundles of given degrees.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra Limits Pretriangulated
open ClassicalLanglands CurveField LanglandsStatement TensorProduct Triangulated
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals that vanish on an open part** are those without cohomology on the charts in it. -/
theorem zeroOver_iff_isZero_chartHomology {X : ClassicalPrestack k}
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hX : ∀ (x : X.obj) (p : PrimeSpectrum (X.p.obj x)), ∃ (t b : X.obj) (m : x ⟶ b) (_ : t ⟶ b),
      (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) ∧
          Algebra.Smooth k (X.p.obj t) ∧ X.HasInfinitesimalLifting t)
    {U : ObjectProperty X.obj} (hU : X.IsOpenPart U)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} : ZeroOver {a | U a} F ↔
      ∀ w : Chart X, U w.1 → ∀ m : ℤ, IsZero ((chartHomology w).obj (F⟦m⟧)) := by
  have hs (i : Chart X) : Algebra.Smooth k (X.p.obj i.1) := i.2.1
  have key (w : Chart X) : (∀ m : ℤ, IsZero ((chartHomology w).obj (F⟦m⟧))) ↔
      IsZero ((chartRestriction w.1).obj F) := by
    refine ⟨fun h => IsZero.of_full_of_faithful_of_isZero (toComplex w.1) _
      (DerivedCategory.isZero_of_homology fun n => ?_), fun h n => ?_⟩
    all_goals obtain ⟨e⟩ := nonempty_chartModule_shift_iso w.1 F n
    · exact ((isZero_chartHomology_iff w.1 w.2.2 _).1 (h n)).of_iso e.symm
    · exact (isZero_chartHomology_iff w.1 w.2.2 _).2
        (((toComplex w.1 ⋙ DerivedCategory.homologyFunctor _ n).map_isZero h).of_iso e)
  simp only [key]
  refine ⟨fun h w => isZero_chartRestriction hU.of_hom h, fun h =>
    (zeroOver_iff_vanishingOn (fun i : Chart X => i.1) (fun x _ p => ?_) hU F).2
      fun i c f hf hc => ?_⟩
  · obtain ⟨t, b, m, n, hm, hp, ht, ht'⟩ := hX x p
    exact ⟨⟨t, ht, ht'⟩, b, m, ⟨n⟩, hm, hp⟩
  · exact (h ⟨c, smooth_of_smooth_map hf, hasInfinitesimalLifting_of_smooth i.2.2 f hf⟩ hc).of_iso
      (CoarseFunctor.Frame.nonempty_iso_pointRestriction f F.as.as).some

section Bundles

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

/-- **Truncations keep the half-twisted crystals that vanish on an open part.** -/
theorem vanishingHalfTwisted_truncGT [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {U : ObjectProperty (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj}
    (hU : (bunStack X _).IsOpenPart U) {F : StableHomotopy (isStableCategory_halfTwisted L)}
    (hF : vanishingHalfTwisted L U F) (n : ℤ) :
    vanishingHalfTwisted L U (((halfTwistedTStructure hG L).truncGT n).obj F) := by
  let t := halfTwistedTStructure hG L
  have h : IsReadOn t _ := isReadOn_halfTwistedTStructure hG L
  have key (Y : StableHomotopy (isStableCategory_halfTwisted L)) : vanishingHalfTwisted L U Y ↔
      ∀ w : Chart (squareRootGerbe L), U w.1.point → ∀ m : ℤ,
        IsZero ((ofHalfTwisted L ⋙ chartHomology w).obj (Y⟦m⟧)) :=
    (zeroOver_iff_isZero_chartHomology (exists_smoothChart hG) (hU.squareRootGerbe L)).trans
      (forall₃_congr fun w _ m =>
        ((chartHomology w).mapIso (((ofHalfTwisted L).commShiftIso m).app Y)).isZero_iff.symm)
  refine (key _).2 fun w hw m => ?_
  obtain hm | hm := lt_or_ge m (n + 1)
  · exact (h.ge_iff (n + 1) _).1 (t.isGE_truncGT_obj F n (n + 1)).ge w m hm
  · have := h.isIso_map_truncGEπ F hm w
    exact ((key F).1 hF w hw m).of_iso (asIso ((ofHalfTwisted L ⋙ chartHomology w).map
      (((t.truncGEπ (n + 1)).app F)⟦m⟧' ))).symm

include hG in
/-- **The half-twisted crystals that vanish on an open part are reflective** if the part begins a
tower of open parts. -/
theorem exists_reflection_of_isSplitStep
    {U : ℕ → ObjectProperty (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj}
    (hU : ∀ m, (bunStack X _).IsOpenPart (U m))
    (hU' : ∀ m, ∃ r, (bunStack X _).IsSplitStep r (U m) (U (m + 1)))
    (hcov : ∀ e : BunPoint X _, Algebra.FiniteType k e.algebra → ∃ m, U m e)
    (F : StableHomotopy (isStableCategory_halfTwisted L)) :
    ∃ (A T : StableHomotopy (isStableCategory_halfTwisted L)) (a : A ⟶ F) (r : F ⟶ T)
      (δ : T ⟶ A⟦(1 : ℤ)⟧), Triangle.mk a r δ ∈ distTriang _ ∧ vanishingHalfTwisted L (U 0) T ∧
        (vanishingHalfTwisted L (U 0)).leftOrthogonal A := by
  choose r hr using hU'
  obtain ⟨t, ht⟩ := exists_tStructure_halfTwisted_tower L
    (U := fun m P => U m (SquareRootPoint.point (L := L) P))
    (monotone_nat_of_le_succ fun m P => (hr m).le _) (fun m => (hU m).squareRootGerbe L)
    (fun a _ => exists_finiteType_squareRootGerbe hG L a) (fun x hx => hcov _ hx)
    (fun m => exists_tStructure_of_isContractingStep L hG ((hU m).squareRootGerbe L)
      ((hU (m + 1)).squareRootGerbe L) ((hr m).squareRootGerbe (hU (m + 1)) L).isContractingStep) 0
  obtain ⟨A, T, hA, hT, a, r, δ, h⟩ := t.exists_triangle F 0 1 (by lia)
  exact ⟨A, T, a, r, δ, h, (ht _ _).1 hT, fun Y f hY => t.zero' f hA ((ht _ _).2 hY)⟩

end Bundles

/-- **The half-twisted crystals that vanish on the bundles with given bounds for their degrees** are
reflective if the bounds are deep. -/
theorem exists_forall_reflection {H Λ ι Y : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
    [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ] {D : CellDatum k H ι Λ Y}
    [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F] [Algebra k F]
    [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k)))) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      ∀ (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
        (F' : StableHomotopy (isStableCategory_halfTwisted L)),
        let 𝒪 := vanishingHalfTwisted L fun e => ∀ i,
          (restriction C e).family.LineDegreeLE (V i).c δ (genus k F) (θ i)
        ∃ (A T : StableHomotopy (isStableCategory_halfTwisted L)) (a : A ⟶ F') (r : F' ⟶ T)
          (d : T ⟶ A⟦(1 : ℤ)⟧), Triangle.mk a r d ∈ distTriang _ ∧ 𝒪 T ∧ 𝒪.leftOrthogonal A := by
  obtain ⟨N, hN⟩ := CellDatum.exists_forall_tower R V hψ hδ (C := C)
  refine ⟨N, fun θ hθ L F' => ?_⟩
  obtain ⟨U, hU₀, hU, hU', hcov⟩ := hN θ hθ
  have h := exists_reflection_of_isSplitStep (R.isReductive b) L hU hU' hcov F'
  rwa [show U 0 = _ from funext fun e => propext (hU₀ e)] at h

end SatakeTheory.MainEquivalence
