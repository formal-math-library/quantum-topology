import Canon.Lemmas.CategoryTheory.Triangulated.CompactBoundedBelow
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ChartModels
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothVanishing
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact
import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.TensorBounds

/-!
# Bounds of tensor products with compact crystals

A compact crystal on a smooth scheme has no homology in high degrees.  So the tensor product of a
crystal bounded at smooth charts with a pullback of it is bounded at smooth charts, and the bound
grows by a constant that depends on the compact crystal only.

## Main results

* `SatakeTheory.CoarseFunctor.exists_fieldBound_of_isCardinalCompact`: compact crystals are bounded.
* `SatakeTheory.CoarseFunctor.exists_hasChartBound_mul`: tensor products.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.PerfectStacks LanglandsTheory LanglandsTheory.CrystalPoint
  LanglandsStatement DerivedCategory
open CategoryTheory.Triangulated (factorsFiniteSums_of_fullyFaithful)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums plus_isStableUnderRetracts
  prop_of_factorsFiniteSums)
open ClassicalLanglands (dimensionLocus)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Tensor products with bounded crystals keep bounds at charts.** -/
theorem hasChartBound_of_sheafClass_eq_mul [IsAlgClosed k] {Z : ClassicalPrestack k}
    {K N P : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌} {m s : ℤ} (hK : HasChartBound Z s K)
    (hN : fieldBound Z.deRham m (hoObj N)) (hP : sheafClass P = sheafClass K * sheafClass N) :
    HasChartBound Z (s + m) P := by
  intro d z hz n hn
  refine valueVanishes_of_models P (s + m) (fun a _ _ hfin e he R hR y hy φ hφ n hn => ?_) hz hn
  obtain ⟨M, M', hM, hM', ⟨i⟩⟩ := Tori.exists_pairTensor_value hy hP
  have hv {s} {Q : SemifreeModule R.1.obj} (hQ : (pointValue hy).app _ s = moduleObject R Q)
      {n : ℤ} (h : ∀ i, ((valueTuple Z.deRham s y).obj i).toDGModule.HomologyVanishes n) :
      Q.toDGModule.HomologyVanishes n := by
    rw [valueTuple_eq_pointValue hy, hQ, moduleOf_moduleObject] at h
    exact h 0
  rw [valueTuple_eq_pointValue hy]
  refine fun _ => homologyVanishes_moduleOf_of_iso i.symm ?_
  rw [moduleOf_moduleObject]
  exact homologyVanishes_pairTensor hR (a := s - e) (b := m)
    (fun n hn => hv hM (forall_homologyVanishes_of_model K s hK hfin he hR hy φ hφ hn))
    (fun n hn => hv hM' ((fieldBound_hoObj_iff N).1 hN R y hy hR n hn)) (by lia)

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}
  {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
  (hF : SSet.IsCardinalCompact.{u} Cardinal.aleph0 F)

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

include hF

/-- Compact crystals on smooth schemes have no homology in high degrees. -/
theorem exists_chartsVanish_of_isCardinalCompact : ∃ b : ℤ, ∀ n, b ≤ n → ChartsVanish F n := by
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison_unit X
  have := hE.isEquivalence
  have := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have : X.obj.left.IsSeparated :=
    SmoothCrystals.isSeparated_of_smoothSeparatedFiniteType X.property
  have hS := isStableCategory_qcoh (schemePrestack X.obj).deRham
  have := hS.quasicategory
  let := hasZeroObject_hoFunctor hS.exists_zero
  let := suspensionHasShift hS
  let := additive_shiftFunctor_hoFunctor hS
  let := cofiberPretriangulated hS (suspensionShiftIso hS)
  have := hasCoproducts_hoFunctor_qcoh (schemePrestack X.obj).deRham
  have : E.Additive := Functor.additive_of_preserves_binary_products E
  let K := E.objPreimage (hoObj F)
  have hK : factorsFiniteSums.{u} _ K := factorsFiniteSums_of_fullyFaithful (F := E)
    ((factorsFiniteSums.{u} _).prop_of_iso (E.objObjPreimageIso (hoObj F)).symm
      ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hS (isCocomplete_qcoh _) F).1 hF))
  obtain ⟨ι, G, hG, hgen⟩ := exists_coherent_generators (X := X.obj)
  have := plus_isStableUnderRetracts (TStructure.t (C := DModule X.obj))
  obtain ⟨a, ha⟩ := prop_of_factorsFiniteSums (fun i => (singleFunctor _ 0).obj (G i))
    (TStructure.t (C := DModule X.obj)).plus
    (fun i => factorsFiniteSums_single_of_isCoherentDModule (hG i))
    (fun i => ⟨0, inferInstanceAs (((singleFunctor (DModule X.obj) 0).obj (G i)).IsGE 0)⟩)
    hgen hK
  exact ⟨1 - a, fun n hn => (hE.chartsVanish_iff (E.objObjPreimageIso (hoObj F)) n).2
    ((DerivedCategory.isGE_iff K a).1 ha _ (by lia))⟩

variable [IsAlgClosed k]

/-- **Compact crystals on smooth schemes are bounded at field points.** -/
theorem exists_fieldBound_of_isCardinalCompact :
    ∃ m : ℤ, fieldBound (schemePrestack X.obj).deRham m (hoObj F) := by
  obtain ⟨b, hb⟩ := exists_chartsVanish_of_isCardinalCompact hF
  have := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  let V (d : ℕ) := dimensionLocus X.obj d
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun d => (V d : Set X.obj.left))
    (fun d => (V d).isOpen) fun x _ => by
      have : x ∈ ⨆ d, V d := (ClassicalLanglands.iSup_dimensionLocus X.obj).symm ▸ trivial
      simpa using this
  refine ⟨b + t.sup id, fieldBound_schemePoints_of_charts _ F fun d y hy n hn => ?_⟩
  obtain ⟨z, -, hs, hdom, hfin, hdim, hv⟩ := exists_point_of_chart hy
  refine hv F n (homologyVanishes_of_openCharts (s := b + t.sup id) (U := ⊤) (fun _ _ => trivial)
    (fun c a hcs hcd hco _ ha m hm => hb m ?_ c hcs hco) hfin hdim (by lia))
  have : Nontrivial (c.1.obj ⧸ nilradical c.1.obj) :=
    Ideal.Quotient.nontrivial_iff.2 ((nilradical_eq_zero c.1.obj).trans_ne bot_ne_top)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum (c.1.obj ⧸ nilradical c.1.obj)) := inferInstance
  obtain ⟨i, hi, hx⟩ : ∃ i ∈ t, c.2.left x ∈ V i := by
    simpa using ht (Set.mem_univ (c.2.left x))
  have h : (a : WithBot ℕ∞) = i :=
    ha.symm.trans (ringKrullDim_eq_of_mem_dimensionLocus ⟨x, rfl⟩ hx)
  obtain rfl : a = i := by exact_mod_cast h
  have : a ≤ t.sup id := Finset.le_sup (f := id) hi
  lia

/-- **Tensor products with pullbacks of a compact crystal** keep bounds at charts, up to a constant
that depends on the compact crystal only. -/
theorem exists_hasChartBound_mul : ∃ m : ℤ, ∀ {Z : ClassicalPrestack k}
    (q : Z.deRham ⟶ (schemePrestack X.obj).deRham) {K P : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    {s : ℤ}, HasChartBound Z s K →
      sheafClass P = sheafClass K * pullbackClass q (sheafClass F) → HasChartBound Z (s + m) P := by
  obtain ⟨m, hm⟩ := exists_fieldBound_of_isCardinalCompact hF
  exact ⟨m, fun q K P s hK hP => hasChartBound_of_sheafClass_eq_mul hK
    (fieldBound_underlyingPullback q hm) (by rw [hP, pullbackClass_sheafClass])⟩

end SatakeTheory.CoarseFunctor

end
