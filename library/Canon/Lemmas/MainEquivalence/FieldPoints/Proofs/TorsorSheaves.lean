import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OpenCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorRetract

/-!
# Sheaves and direct images from torsors

The quotient of a prestack by a connected reductive group in characteristic zero has no higher
group cohomology, so every quasi-coherent sheaf is a direct summand of a direct image from the
torsor.

## Main results

* `SatakeTheory.MainEquivalence.exists_torsor_pushforward`: the theorem.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {Y B : Prestack k} {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (v : Y ⟶ B)

include hH hη

/-- **Sheaves are direct summands of direct images** from a torsor of a connected reductive
group. -/
theorem exists_torsor_pushforward :
    ∃ (G : (QCoh (torsor η v) : SSet.{u + 1}) ⟶ QCoh Y)
      (_ : sheafMap (underlyingPullback (torsor.proj η v)) ⊣ sheafMap G),
      SSet.PreservesSmallColimits.{u} G ∧ ∀ N, Nonempty (Retract N
        ((sheafMap G).obj ((sheafMap (underlyingPullback (torsor.proj η v))).obj N))) := by
  let q := torsor.proj η v
  let hC := isStableCategory_qcoh Y
  let hD := isStableCategory_qcoh (torsor η v)
  have h := isAffineMorphism_torsor_proj v hη
  obtain ⟨G, adj, -, -, hG, -⟩ := exists_affinePushforward q (leftFibrations_dgPointsMap q h.1)
    (isAffineMorphism_dgPointsMap q h.1 (isEquivalence_toAnimated k) h.2) hC.quasicategory
      hD.quasicategory
  let F : StableHomotopy hC ⥤ StableHomotopy hD := StableHomotopy.map hC hD (underlyingPullback q)
  let R : StableHomotopy hD ⥤ StableHomotopy hC := StableHomotopy.map hD hC G.hom
  let a : F ⊣ R := adj.homotopyCategoryAdjunction
  obtain ⟨Γ, adjΓ, -⟩ := exists_torsor_adjunction v hη
  obtain ⟨r⟩ := nonempty_retract_torsor v hη hH adjΓ
  let L : StableHomotopy hC ⥤ sheafColours Y := toSheafColours Y
  let L' : StableHomotopy hD ⥤ sheafColours (torsor η v) := toSheafColours (torsor η v)
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  have : L'.IsEquivalence := isEquivalence_underlyingToColours _
  let i : L ⋙ colourPullback q ≅ F ⋙ L' :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback q)
  let e : Γ ⋙ L.inv ≅ L'.inv ⋙ R := (L.asEquivalence.toAdjunction.comp adjΓ).rightAdjointUniq
    ((a.comp L'.asEquivalence.toAdjunction).ofNatIsoLeft i.symm)
  refine ⟨G.hom, a, hG, fun N => ⟨?_⟩⟩
  have r' : Retract (L.obj N) (Γ.obj ((colourPullback q).obj (L.obj N))) :=
    r.map ((CategoryTheory.evaluation _ _).obj (L.obj N))
  exact (Retract.ofIso (L.asEquivalence.unitIso.app N)).trans ((r'.map L.inv).trans
    (Retract.ofIso (e.app ((colourPullback q).obj (L.obj N)) ≪≫
      R.mapIso (L'.inv.mapIso (i.app N) ≪≫ (L'.asEquivalence.unitIso.app _).symm))))

end SatakeTheory.MainEquivalence
