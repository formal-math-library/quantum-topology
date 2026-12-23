import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts

/-!
# Exterior products of half-twisted crystals are half-twisted

The exterior product of a half-twisted crystal with a crystal on another prestack is half-twisted
along the first factor.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main definition and result

* `SatakeTheory.Tori.twistedExteriorCrystals`: the exterior products;
* `SatakeTheory.Tori.mem_halfTwistedProd_of_sheafClass`: they are half-twisted.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement InfinityCat LanglandsTheory

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} (L : StackLine W)
  (T : ClassicalPrestack k)

/-- The exterior products of half-twisted crystals with crystals on another prestack. -/
def twistedExteriorCrystals : Set ((halfTwistedProd L T : SSet.{u + 1}) _⦋0⦌) :=
  {M | ∃ (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) (G : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌),
    sheafClass M.1 =
      pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass F.1) *
        pullbackClass (ClassicalPrestack.deRhamMap (fiberProductSnd _ _)) (sheafClass G)}

/-- **The exterior product of a half-twisted crystal with any crystal is half-twisted along the
first factor.** -/
theorem mem_halfTwistedProd_of_sheafClass
    {F : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : F ∈ (halfTwisted L).obj (op ⦋0⦌)) (K : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌)
    {M : (QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M =
      pullbackClass (ClassicalPrestack.deRhamMap (fiberProductFst _ _)) (sheafClass F) *
        pullbackClass (ClassicalPrestack.deRhamMap (fiberProductSnd _ _)) (sheafClass K)) :
    M ∈ (halfTwistedProd L T).obj (op ⦋0⦌) := by
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at hM
  obtain ⟨s, hs, θ, hθ⟩ := (Operators.isTensorOf_pair_iff
    (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2 (sheafClass_eq_mul_iff.1 hM)
  let A : Fin 2 → (QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ![(ClassicalPrestack.dmodPullback (fiberProductFst _ _)).app _ F,
      (ClassicalPrestack.dmodPullback (fiberProductSnd _ _)).app _ K]
  have hs' : ∀ i, ∃ e : SSet.Edge s (A i).1, IsCoCartesianEdge (qcohProj _) e.edge ∧
      (qcohProj _).app _ e.edge = (NFin.rho.{u + 1} 2 i).edge := Fin.forall_fin_two.2 ⟨hs 0, hs 1⟩
  choose π hπ using hs'
  let β := LanglandsSpectral.prodNegCentre (k := .of k) L T
  have hβ : β * β = 1 := LanglandsSpectral.prodNegCentre_mul_self (k := .of k) L T
  refine (vertex_mem_fullSubcomplex_iff M).2 (isNegatedBy_tensor _ β hβ π hπ θ hθ 0 ?_
    fun i hi => ?_)
  · exact (vertex_mem_fullSubcomplex_iff _).1 (range_dmodPullback_negatedSheaves_le
      (fiberProductFst _ _)
      (fun _ he => automorphismLoops_image (ν := prodNeg L T) _ (fun _ => rfl) he)
        (op ⦋0⦌) ⟨⟨F, hF⟩, rfl⟩)
  · obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
    exact ⟨_, fiberProductSnd _ _, K, fun _ => rfl, rfl⟩

end SatakeTheory.Tori
