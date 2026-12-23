import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OriginColumns
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RepresentationVectors

/-!
# The columns of the sheaves of representations

## Main definitions

* `SatakeTheory.MainEquivalence.HasTorsorColumns`: the values of a sheaf at torsors are the sections
  of the bundles of a representation.

## Main results

* `SatakeTheory.MainEquivalence.IsRealisation.exists_hasTorsorColumns`: the sheaf of a representation.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.PerfectStacks LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor DerivedGeometry.TrivialTorsors
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor Z : SSet.{u + 1})}

/-- The values of the sheaf `K` at torsors are the sections of the bundles of `V`. -/
def HasTorsorColumns (η : classifyingPoints k H ⟶ Z.obj) (V : FDComod.{u, u} k H)
    (K : StableHomotopy (isStableCategory_qcoh Z)) : Prop :=
  ∀ {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj}
    (_ : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (_ : IsResolvedLift (nerveMap (LocallyTrivialTorsor.forget k H)) ψ.left t) {n : ℕ}
    (b : Module.Basis (Fin n) k V),
    Nonempty (nerveToHo ⋙ mapHo t ⋙ sheafPointHomology K.as.as ≅ torsorColumns (V.coeff b))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The values of the sheaf of a representation.** -/
theorem IsRealisation.exists_hasTorsorColumns (hG : IsRealisation η G) (V : FDComod.{u, u} k H) :
    ∃ K : StableHomotopy (isStableCategory_qcoh Z), (toColours hm Z).obj K = hG.sheaves.obj V ∧
      sheafClass K.as.as = toSkeleton (hG.sheaves.obj V) ∧ HasTorsorColumns η V K := by
  obtain ⟨s, hs, h⟩ := hG.exists_lift
  obtain ⟨-, Θ, h₀, h₁, hΘ, hinv⟩ := h
  have hl := isSymMonFunctor_toSections_comp (D := qcohMonoidal hm Z) hG.isSymMon
  obtain ⟨σ, -⟩ := exists_sheafHomologyIso hl rfl h₀ h₁ hinv V
  refine ⟨hoObj (sheafVertex hl V), rfl, rfl, fun {ψ} hψ {t} ht n b => ?_⟩
  have γ := (nonempty_torsorPoints_iso hψ ht hs).some
  obtain ⟨τ, -⟩ := exists_torsorColumns_of_iso ht.1 (Functor.isoWhiskerRight γ.symm
    (sheafPointHomology (sheafVertex hl V)) ≪≫ σ) b one_ne_zero
  exact ⟨τ⟩

end SatakeTheory.MainEquivalence
