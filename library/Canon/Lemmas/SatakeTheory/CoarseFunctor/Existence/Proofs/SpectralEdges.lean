import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.KeptColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.LocalSystemArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.SpectralActions
import Canon.Lemmas.SatakeTheory.Tori.Mates.OneColour
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpectralColimits
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusImage

/-!
# Universal colours of the spectral family

Let the spectral family of the classifying stack of a connected reductive group be embedded in the
sections of colours by restriction to tuples of points.  Its universal colours keep coCartesian
edges along cartesian arrows, and the embedding keeps coCartesian edges.  It is enough to see this
for the action of one colour, and for crystals on exterior products.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.CoarseFunctor.keeps_spectralFamily`: the universal colours.
* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_map_spectralFamily`: the embedding.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k]

/-- Exterior products generate the sheaves on local systems with tuples of points. -/
theorem generatesUnderColimits_localSystemsWithTuples {X : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {B : Prestack k}
    (hL : IsPerfectArtinStack (localSystems X B)) (J : Type u) [Finite J] :
    GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      {M : (QCoh (localSystemsWithTuples X B J) : SSet.{u + 1}) _⦋0⦌ | ∃ K N, sheafClass M =
        pullbackClass (prod.fst (localSystems X B) (tuplesDeRham X J)) (sheafClass K) *
          pullbackClass (prod.snd _ _) (sheafClass N)} := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hT₀, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X J
  have := quasicategory_qcoh (prod (tuplesDeRham X J) (localSystems X B))
  have := quasicategory_qcoh (prod (localSystems X B) (tuplesDeRham X J))
  let s : prod (localSystems X B) (tuplesDeRham X J) ⟶ prod (tuplesDeRham X J) (localSystems X B) :=
    prod.lift (prod.snd _ _) (prod.fst _ _)
  have : IsIso s := (prodSwap (localSystems X B) (tuplesDeRham X J)).isIso_hom
  refine (Tori.generatesUnderColimits_image (isEquivalence_underlyingPullback_of_isIso
    (isCoCartesianFamily_moduleFamilyProj k) s)
      (Tori.generatesUnderColimits_exteriorProducts hL hT)).mono ?_
  rintro _ ⟨M, ⟨N, K, hM⟩, rfl⟩
  refine ⟨K, N, (pullbackClass_sheafClass s M).symm.trans ?_⟩
  rw [hM, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    Prestack.prod.lift_fst, Prestack.prod.lift_snd, mul_comm]
  rfl

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))
  {Y : ColourEmbedding (plainProj (spectralFamily.proj X B)) (representationFamily.proj X B)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X B)}
  (hV : Tori.HasRestrictionValues (fromTupleSheaves X B) Y)

include hη hH hL hV

/-- **The universal colours of the spectral family** keep coCartesian edges along the arrows that
are cartesian over the operators of plain modules. -/
theorem keeps_spectralFamily {S T : LabelledOperator.{u + 1}} (f : S ⟶ T)
    (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) : Y.Keeps f := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have := quasicategory_dgAlgebra k
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X B
  have hcc := isCoCartesianEdge_spectralFamily_keepColours X B
  have hcol := plainPart_colours (spectralFamily.keepColours_proj X B)
  refine Y.isCoCartesianEdge_adjoint_of_actOn
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X B) hcol
    (isCoCartesianEdge_plainPart_colours hQ hcc)
    (fun f hact hlabel => exists_value_spectralFamily X B f hact hlabel hcol)
    (exists_isEquivalence_lift_representations X B) (fun m => ?_) exists_edge_actOn_spectralFamily
    f hf
  exact keeps_actOn hη hH hL hQ hcc (identifiesFibre_spectralFamily X B)
    (isEquivalence_fromTupleSheaves X B (m + 1))
    (fun hg hb => preservesColimitsInEachVariable_spectralFamily hg hb)
    (Tori.preservesSmallColimits_adjoint_spectralFamily Y hη hL
      (fun l _ hE => hV.exists_values (isEquivalence_fromTupleSheaves X B) l hE) rfl)
    (fun hten ht _ hP _ hO => isEquivalence_act_spectralFamily hten hP ht (hO ▸ isUnit_one))
    (generatesUnderColimits_localSystemsWithTuples hL (Labels.{u} m))
    fun hq hten hten' ht _ hP _ hJ _ hM x ⟨K, N, hx⟩ => exists_keptValue_localSystems hq _ hcol hJ
      (isEquivalence_fromTupleSheaves X B) hV hQ hten hten' ht hP hη hH hL
        (actsByExteriorProducts_spectralFamily X B m)
        (identifiesFibre_spectralFamily X B _ rfl (fun _ => rfl) Function.bijective_id) hM hx

/-- **The embedding of the spectral family in the sections of colours** keeps coCartesian edges. -/
theorem isCoCartesianEdge_map_spectralFamily {e}
    (he : IsCoCartesianEdge (plainProj (spectralFamily.proj X B)) e) :
    IsCoCartesianEdge (SectionFamily.proj _ _) (Y.map.app _ e) :=
  Y.isCoCartesianEdge_map (isCoCartesianFibration_representationFamily X B)
    (keeps_spectralFamily hη hH hL hV) he

end SatakeTheory.CoarseFunctor
