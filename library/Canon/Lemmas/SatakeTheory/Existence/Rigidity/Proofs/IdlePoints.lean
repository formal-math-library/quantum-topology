import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChartMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TuplePower
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeDetermined

/-!
# Maps of crystals on the chains whose bundles all agree, at one point

Let two crystals on the chains whose bundles all agree pull back to the structure sheaf of the
tuples along the trivial chains.  Then maps between them are equal as soon as they are so at one
point.

## Main results

* `SatakeTheory.injective_hoPullback_trivialIdle`: maps of crystals and trivial chains;
* `SatakeTheory.isDeterminedAt_colourTuples`: functions on the tuples of a colour are constant;
* `SatakeTheory.eq_of_trivialIdle`: maps at one point.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra SSet InfinityCat
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (ofFunctor dmodPullback)
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsSpectral (connectiveHo)
open AlgebraicGeometry.BeilinsonDrinfeld (power)
open SatakeTheory.IsTupleChart (clusterOpen)
open scoped Simplicial

namespace SatakeTheory

/-- The structure sheaf of a smooth affine scheme has homology in degree zero only. -/
theorem chartsVanish_of_iso_structureSheaf {k : Type u} [Field k] [CharZero k]
    {B : CommAlgCat.{u} k} [Algebra.Smooth k B]
    {F : (QCoh (LanglandsStatement.schemeDeRham (specOver B)) : SSet.{u + 1}) _⦋0⦌}
    (e : hoObj F ≅ hoObj (structureSheaf _)) {n : ℤ} (hn : n ≠ 0) :
    ChartsVanish (X := specOver B) F n := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap k B)
  let X : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨specOver B, HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, ⟨i⟩⟩ := exists_isCrystalComparison_unit X
  exact hE.chartsVanish_single (e ≪≫ i.symm) (by rwa [neg_zero])

section Tuples

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Functions on the tuples of a colour are constant**, so that they are determined at a point. -/
theorem isDeterminedAt_colourTuples (c : FactorisationColour.{u + 1})
    [Nonempty (clusterOpen X c)] (z : point k ⟶ (ofFunctor (colourTuples X c)).deRham) :
    Tori.IsDeterminedAt (ofFunctor (colourTuples X c)).deRham fun _ : Unit => z := by
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have : Smooth (power X (ULift.{u} c.Label)).hom := BeilinsonDrinfeld.property_power_hom @Smooth
    (SmoothOfRelativeDimension.smooth (n := 1) X.hom) _
  have : IsSeparated (power X (ULift.{u} c.Label)).hom :=
    BeilinsonDrinfeld.property_power_hom @IsSeparated inferInstance _
  have : IsIntegral (power X (ULift.{u} c.Label)).left := BeilinsonDrinfeld.isIntegral_power
  have : Nonempty (clusterScheme X c).left := ‹Nonempty (clusterOpen X c)›
  have : IsIntegral (clusterScheme X c).left :=
    isIntegral_of_isOpenImmersion (clusterOpen X c).ι
  have : Smooth (clusterScheme X c).hom :=
    inferInstanceAs (Smooth ((clusterOpen X c).ι ≫ (power X (ULift.{u} c.Label)).hom))
  have : IsSeparated (clusterScheme X c).hom :=
    inferInstanceAs (IsSeparated ((clusterOpen X c).ι ≫ (power X (ULift.{u} c.Label)).hom))
  have := isIso_clusterTuple X c
  let e : (ofFunctor (colourTuples X c)).deRham ⟶
      (Prestack.schemeDeRham k).obj (clusterScheme X c) :=
    (functorDeRham k).map (inv (clusterTuple X c))
  have : IsIso e := inferInstanceAs (IsIso ((functorDeRham k).map (inv (clusterTuple X c))))
  exact .of_isIso e (Tori.isDeterminedAt_schemeDeRham (z ≫ e))

end Tuples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {hH : IsReductive k H}
  {ρ : FactorisationOperation.{u + 1}}

/-- **Maps of crystals on the chains whose bundles all agree** are determined on the trivial
chains. -/
theorem injective_hoPullback_trivialIdle {A : Type u} [CommRing A] [Algebra k A]
    {x : (colourTuples X (colour ρ)).obj (CommAlgCat.of k A)} (hx : IsTupleChart (colour ρ) x)
    {a b w : (QCoh (idleFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : InfinityCat.IsSuspension _ w b)
    (hab : HasContractibleMaps
      ((dmodPullback ((specToFunctor x).comp (trivialIdle hL ρ hH))).app _ a)
      ((dmodPullback ((specToFunctor x).comp (trivialIdle hL ρ hH))).app _ w)) :
    Function.Injective ((hoPullback (trivialIdle hL ρ hH)).map : (hoObj a ⟶ hoObj b) → _) := by
  obtain ⟨B, _, _, _, _, _, t, ht, ht'⟩ := hx.exists_pairs
  obtain ⟨C, _, _, _, _, hC, α, hα, hα'⟩ := exists_idleAlgebra (hL := hL) (hH := hH) x
  exact injective_hoPullback_of_frames (trivialIdle_comp_chainTuples hL hH)
    (fun b _ p => exists_hom_trivialIdle hL hH b p) x hx.exists_lift t ht ht' hC α hα hα' hw hab

/-- **Maps of crystals on the chains whose bundles all agree, at one point.**  Let two crystals on
these chains pull back to the structure sheaf along the trivial chains.  Maps between them are equal
as soon as their pullbacks to one trivial chain are. -/
theorem eq_of_trivialIdle (z : (colourTuples X (colour ρ)).obj (CommAlgCat.of k k))
    {a b : (QCoh (idleFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌}
    (ea : (hoPullback (trivialIdle hL ρ hH)).obj (hoObj a) ≅ hoObj (structureSheaf _))
    (eb : (hoPullback (trivialIdle hL ρ hH)).obj (hoObj b) ≅ hoObj (structureSheaf _))
    {f g : hoObj a ⟶ hoObj b}
    (h : (hoPullback ((specToFunctor z).comp (trivialIdle hL ρ hH))).map f =
      (hoPullback ((specToFunctor z).comp (trivialIdle hL ρ hH))).map g) : f = g := by
  obtain ⟨A, _, _, _, x, hx⟩ := exists_tupleChart X (colour ρ)
  obtain ⟨w, hw⟩ := exists_isSuspension_to (isStableCategory_qcoh (idleFibre hL ρ).deRham) b
  refine injective_hoPullback_trivialIdle (hH := hH) hx hw ?_ ?_
  · have ha {c : (QCoh (idleFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌}
        (e : (hoPullback (trivialIdle hL ρ hH)).obj (hoObj c) ≅ hoObj (structureSheaf _)) :
        hoObj ((dmodPullback ((specToFunctor x).comp (trivialIdle hL ρ hH))).app _ c) ≅
          hoObj (structureSheaf _) :=
      (eqToIso (congrArg (fun t => hoObj (t.app _ c)) (dmodPullback_comp_eq _ _))).trans
        (pullbackStructureIso (ClassicalPrestack.deRhamMap (specToFunctor x)) e)
    refine hasContractibleMaps_of_pos (ha ea) fun n hn => ?_
    have := (chartsVanish_iff_of_isSuspension (X := specOver (CommAlgCat.of k A))
      (isSuspension_underlyingPullback _ hw) (n + 1)).1
        (chartsVanish_of_iso_structureSheaf (ha eb) (by omega))
    rwa [add_sub_cancel_right] at this
  · have := nonempty_clusterOpen z
    let s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ specOver (CommAlgCat.of k k) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (AlgHom.id k k).toRingHom))
        ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
          (AlgHom.id k k).comp_algebraMap)).trans (Spec.map_id _)))
    let q := LanglandsStatement.BasePoint.baseSection k ≫ (Prestack.schemeDeRham k).map s
    let p := q ≫ ClassicalPrestack.deRhamMap (specToFunctor z)
    refine (isDeterminedAt_colourTuples (colour ρ) p).eq_of_iso eb ?_ fun _ => ?_
    · exact (connectiveHo _).prop_of_iso ea.symm (isLineBundle_structureSheaf _).1
    · rw [hoPullback, dmodPullback_comp_eq, Functor.map_comp] at h
      exact (Tori.map_eq_iff_of_iso (eqToIso (sheafPullback_comp q
        (ClassicalPrestack.deRhamMap (specToFunctor z)))) _ _).2 (congrArg (sheafPullback q).map h)

end SatakeTheory

end
