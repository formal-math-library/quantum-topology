import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.StratumCounits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FiniteFibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataDetection

/-!
# Pushforward to the tuples of points keeps bounds

Every tuple of points over a field is a tuple of distinct points with repetitions.  Over tuples of
distinct points the pushforward of a sheaf from the spread prestack `B_{X^J}`, for the classifying
stack `B` of a connected reductive group, is a direct summand of it.  So pushforward to the tuples
of points keeps bounds at field points.

## Main results

* `SatakeTheory.CoarseFunctor.exists_distinct_of_isFieldAlgebra`: tuples of points over a field.
* `SatakeTheory.CoarseFunctor.fieldBound_of_couniversal_spreadProj`: the bound.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsStatement LanglandsSpectral SatakeTheory.Tori InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- Distinct points over a field are distinct after every map to a field. -/
theorem isDistinctTuple_of_injective {X : Over (Spec (CommRingCat.of k))} {J : Type u}
    {K : CommAlgCat.{u} k} (hK : IsField K) {x : (tupleFunctor X J).obj K}
    (hx : Function.Injective x.down) : IsDistinctTuple x := fun L φ hL => by
  have := hL.nontrivial
  exact (injective_map_of_isField hK φ).comp hx

variable [CharZero k]

/-- The reduced components of a field algebra are a field. -/
theorem isField_reducedComponents {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) : IsField (reducedComponents R) := by
  obtain ⟨e, -⟩ := exists_zeroHomology_reducedComponents R
  let _ : Field R.1.zeroHomology := hR.1.toField
  refine e.symm.toMulEquiv.isField ?_
  rw [nilradical_eq_zero]
  exact (RingEquiv.quotientBot _).toMulEquiv.isField hR.1

/-- **A tuple of points over a field** is a tuple of distinct points with repetitions. -/
theorem exists_distinct_of_isFieldAlgebra {X : Over (Spec (CommRingCat.of k))} {J : Type u}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {p : (dgPoints (tuplesDeRham X J) : SSet.{u + 1}) _⦋0⦌}
    (hp : (dgPoints.algebra _).app _ p = algebraVertex R) :
    ∃ (K : Type u) (f : J → K) (_ : Function.Surjective f)
      (q : (dgPoints (distinctTuples X K) : SSet.{u + 1}) _⦋0⦌),
        (dgPointsMap (distinctInclusion X K ≫ tuplesDiagonal X f)).app _ q = p := by
  obtain ⟨⟨x, A⟩, hx⟩ := p
  obtain rfl : A = algebraVertex R := hp
  let r := animatedAlgebras.reducedPiZero k
  obtain ⟨a, rfl⟩ := exists_eq_elementsOverVertex r _
    (s := (toAnimated k).app _ (algebraVertex R)) x hx
  let K := Quotient (Setoid.ker a.down)
  let y : (tupleFunctor X K).obj (baseObject r _) := ULift.up (Setoid.kerLift a.down)
  have hy : IsDistinctTuple y := isDistinctTuple_of_injective (isField_reducedComponents hR)
    (Setoid.kerLift_injective a.down)
  exact ⟨K, Quotient.mk _, Quotient.mk_surjective, ⟨⟨⟨elementsOverVertex r _ _ y,
    (vertex_mem_fullSubcomplex_iff _).2 (elementsOverVertex_mem_distinctPoints.2 hy)⟩,
      algebraVertex R⟩, hom_elementsOverVertex r (tupleFunctor X K) _ y⟩,
        Subtype.ext (Prod.ext (elementsOverMap_mk r (tupleDiagonal X _) _ y) rfl)⟩

section Bounds

variable {Z : Prestack k} {m : ℤ}

/-- Bounds at field points pass to retracts. -/
instance : (fieldBound Z m).IsStableUnderRetracts where
  of_retract r h R p hp hR n hn := forall_valueTuple_of_retract r p (fun M => M.HomologyVanishes n)
    (fun g g' hg hN => hN.of_maps g g' hg) (h R p hp hR n hn)

/-- **A bound at field points is tested after pullback** to prestacks that reach all of them. -/
theorem fieldBound_of_pullback {M : qcohHo.obj (op Z)}
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra Z).app _ p = algebraVertex R → IsFieldAlgebra R →
        ∃ (Y : Prestack k) (f : Y ⟶ Z) (q : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
          (dgPointsMap f).app _ q = p ∧ fieldBound Y m ((sheafPullback f).obj M)) :
    fieldBound Z m M := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  intro R p hp hR n hn
  obtain ⟨Y, f, q, rfl, hY⟩ := h R p hp hR
  exact (congrArg (fun t => ∀ a, (t.obj a).toDGModule.HomologyVanishes n)
    (valueTuple_pullback f F q)).mp (hY R q ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (dgPointsMap_algebra f) (op ⦋0⦌)) q).symm.trans hp) hR n hn)

end Bounds

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {J : Type u} [Finite J] [Nonempty J]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Pushforward to the tuples of points keeps bounds** at field points. -/
theorem fieldBound_of_couniversal_spreadProj (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B))
    {E : qcohHo.obj (op (tuplesDeRham X J))} {V : qcohHo.obj (op (spreadPrestack X B J))}
    {a : (sheafPullback (spreadProj X B J)).obj E ⟶ V}
    (ha : ∀ Z, Function.Bijective fun φ : Z ⟶ E => (sheafPullback (spreadProj X B J)).map φ ≫ a)
    {m : ℤ} (hV : fieldBound _ m V) : fieldBound _ m E := by
  refine fieldBound_of_pullback fun R p hp hR => ?_
  obtain ⟨K, f, hf, q, hq⟩ := exists_distinct_of_isFieldAlgebra hR hp
  refine ⟨_, _, q, hq, ?_⟩
  obtain ⟨-, w, -⟩ := exists_trivialLocalSystem X η
  obtain ⟨s, hs⟩ := exists_section_distinctSpreadProj (J := K)
    (s := prod.lift (toPoint _ ≫ w) (𝟙 _) ≫ restrictToTuple X B K) ((Category.assoc _ _ _).trans
      ((congrArg _ (restrictToTuple_comp_spreadProj X B K)).trans (prod.lift_snd _ _)))
  let t := sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f)
  have : IsSplitMono (t.map a) := isSplitMono_counit_stratum hη hH hL hf a ha
  let r : Retract (t.obj _) (t.obj V) :=
    ⟨t.map a, CategoryTheory.retraction (t.map a), IsSplitMono.id _⟩
  have e : sheafPullback (distinctInclusion X K ≫ tuplesDiagonal X f) =
      (sheafPullback (spreadProj X B J) ⋙ t) ⋙ sheafPullback s := by
    rw [sheafPullback_stratum X hf, Functor.assoc, ← sheafPullback_comp, hs, sheafPullback_id]
    rfl
  exact (congrArg (fun F : _ ⥤ _ => fieldBound _ m (F.obj E)) e).mpr (fieldBound_sheafPullback s
    ((fieldBound _ m).prop_of_retract r (fieldBound_sheafPullback _ hV)))

end SatakeTheory.CoarseFunctor

end
