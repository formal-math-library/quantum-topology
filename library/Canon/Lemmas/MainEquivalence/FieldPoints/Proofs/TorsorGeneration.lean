import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.Generation
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.TorsorSheaves
import Canon.Lemmas.MainEquivalence.FieldPoints.Retracts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.TorsorStack

/-!
# Points over fields generate sheaves on quotient stacks

Let `Y` be a quasi-smooth derived stack that is the quotient of a scheme by a connected reductive
group.  The affine opens of the scheme have noetherian and bounded functions, so the direct images
of sheaves from spectra of fields generate the quasi-coherent sheaves on `Y`.

## Main results

* `SatakeTheory.MainEquivalence.localizingClosure_fieldImages_of_torsor`: the theorem.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial MonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k : Type u} [Field k] [CharZero k]

/-- Direct images from fields have direct images from fields as direct images. -/
theorem fieldImages_obj {V W : Prestack k} {g : V ⟶ W}
    {S : StableHomotopy (isStableCategory_qcoh V) ⥤ StableHomotopy (isStableCategory_qcoh W)}
    (a : sheafMap (underlyingPullback g) ⊣ S) {N : StableHomotopy (isStableCategory_qcoh V)}
    (hN : fieldImages V N) : fieldImages W (S.obj N) := by
  obtain ⟨K, U, z, σ, R, b, M, hK, hz, hz', ⟨e⟩⟩ := hN
  have h : sheafMap (underlyingPullback (σ ≫ g)) =
      sheafMap (underlyingPullback g) ⋙ sheafMap (underlyingPullback σ) :=
    (congrArg sheafMap (underlyingPullback_comp σ g)).trans (StableHomotopy.map_comp _ _)
  exact ⟨K, U, z, σ ≫ g, R ⋙ S, (a.comp b).ofNatIsoLeft (eqToIso h.symm), M, hK, hz, hz',
    ⟨S.mapIso e⟩⟩

end

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Y B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (v : Y ⟶ B) (hY : IsQuasiSmoothStack Y)

include hη hY

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The affine opens of a torsor over a quasi-smooth stack have noetherian and bounded
functions. -/
theorem noetherian_isCoherent_affineOpens (hdiag : HasAffineDiagonal (torsor η v).proj)
    {c : (dgPoints (torsor η v) : SSet.{u + 1}) _⦋0⦌} (hc : IsAffineOpenPoint (torsor η v) c.1.1) :
    IsNoetherianRing
        (CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra (torsor η v)).app _ c)).1) ∧
      (DGModule.self (algebraOf ((dgPoints.algebra (torsor η v)).app _ c)).1.obj).IsCoherent := by
  have h := isSmoothPoint_app_of_isAffineMorphismWith (Hom.points (torsor.proj η v))
    (Hom.points_proj _) (isAffineMorphism_torsor_proj v hη).1
    (isAffineMorphismWith_torsor_proj hη v)
    (isSmoothPoint_of_isAffineOpenPoint (isEquivalence_toAnimated k) hdiag hc)
  exact noetherian_isCoherent_smoothPoints hY ⟨(dgPointsMap (torsor.proj η v)).app _ c,
    mem_smoothPoints_of_isSmoothPoint h⟩

include hH

/-- **Field points generate** the sheaves on a quasi-smooth stack that is the quotient of a scheme
by a reductive group. -/
theorem localizingClosure_fieldImages_of_torsor (hdiag : HasAffineDiagonal (torsor η v).proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (torsor η v).proj)
    (Z : StableHomotopy (isStableCategory_qcoh Y)) :
    ObjectProperty.localizingClosure.{u} (fieldImages Y) Z := by
  intro Q hQ hle
  let q := torsor.proj η v
  have hT := isEquivalence_toAnimated k
  obtain ⟨G, a, hG, hr⟩ := exists_torsor_pushforward hH hη v
  obtain ⟨m, c, S, b, hc, hS, h⟩ := exists_openCharts (torsor η v) hdiag hcov
  have hco (W : Prestack k) := isCocomplete_qcoh W
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh Y) (hco Y)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh Y) (hco (torsor η v)) hG
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh Y) hG
  have hQ' := Q.isLocalizing_inverseImage (sheafMap G)
  have key (M) : (Q.inverseImage (sheafMap G)) M := by
    refine h _ (fun _ => ⊤) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ i M _ _ => ?_) M trivial
    let W := pointSlice (torsor η v) (c i).1.1
    obtain ⟨_, ⟨l, r, hlr⟩, -⟩ := noetherian_isCoherent_affineOpens hη v hY hdiag (hc i)
    have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_qcoh W)
      (hD := isStableCategory_qcoh (torsor η v)) (hco W) (hS i)
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh W)
      (hD := isStableCategory_qcoh (torsor η v)) (hS i)
    refine localizingClosure_fieldImages (S := W)
      (R := algebraOf ((dgPoints.algebra (torsor η v)).app _ (c i)))
      (CoherentNerve.eq_ofNerve_zero _) (pointSlice.isStronglyInitial_identityDGPoint _ (c i) hT)
      (r + 1).toNat (fun n hn => (SemifreeModule.homologyVanishes_unit_iff n).2 fun x hx hdx =>
        hlr n (.inr (by lia)) ⟨hx, hdx⟩) _ _
      ((Q.inverseImage (sheafMap G)).isLocalizing_inverseImage (sheafMap (S i))) ?_
    exact fun F hF => hle _ (fieldImages_obj a (fieldImages_obj (b i) hF))
  have := ObjectProperty.IsLocalizing.isStableUnderRetracts Q
  exact Q.prop_of_retract (hr Z).some (key _)

end SatakeTheory.MainEquivalence
