import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedLifts
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.IdentifiedOperation

/-!
# Diagonals of the Beilinson–Drinfeld Grassmannian

Labels are identified along a surjection.  The points of the Grassmannian for the labels that are
left are those of the Grassmannian for all labels at which labels with one image agree.  A
half-twisted sheaf over the step with all labels and its image with the labels identified have
restrictions that agree there.

## Main definitions and results

* `SatakeTheory.LocalHecke.diagonalMap`: the inclusion of the diagonal.
* `SatakeTheory.LocalHecke.bijective_map_diagonalMap`, `SatakeTheory.LocalHecke.exists_iso_diagonalMap`:
  it is fully faithful and reaches all points at which the labels agree.
* `SatakeTheory.LocalHecke.pullbackClass_diagonalMap`: sheaves on the diagonal.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke
open LanglandsTheory.BunPicard (ReachesPoints)
open LanglandsStatement.FactorisationOperation (labelMap colour Label)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {n l : ℕ} {q : Fin (n + 1) → Fin (l + 1)}
  (hq : Function.Surjective q)

/-- Chains with a frame over the operation that identifies labels are all points of the
Grassmannian for the labels that are left. -/
theorem reachesPoints_identifyToOutput :
    ReachesPoints (framedGrassmannian hL hH (keepsStart_identifyToOutput.{u} hq)) := fun a =>
  exists_hom_framedGrassmannian hL hH _ (reachesSteps_identifyToOutput hq) ⟨rfl, fun _ _ => trivial⟩
    ⟨fun _ _ h => congrArg (fun i => (grassmannianLabels k H X l).point i a) h,
      fun _ _ h => absurd trivial h⟩

/-- The points of the Grassmannian for the labels that are left as chains with a frame. -/
theorem exists_identifyInverse :
    ∃ G : (grassmannianGerbe k H X l).toBasedCategory ⥤ᵇ
        (framedChains hL (identifyOperation.{u} hq)).toBasedCategory,
      G.toFunctor.Full ∧ G.toFunctor.Faithful ∧ Nonempty (G.comp (framedGrassmannian hL hH
        (keepsStart_identifyToOutput.{u} hq)) ⟶ BasedFunctor.id _) := by
  have h := bijective_map_framedGrassmannian hL hH (keepsStart_identifyToOutput.{u} hq)
    (reachesSteps_identifyToOutput hq)
  let F := framedGrassmannian hL hH (keepsStart_identifyToOutput.{u} hq)
  have : F.toFunctor.Full := ⟨(h _ _).2⟩
  have : F.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (h _ _).1 e⟩
  exact exists_inverse (reachesPoints_identifyToOutput hL hH hq)

/-- **The diagonal of the Grassmannian** along which labels with one image agree. -/
def diagonalMap : (grassmannianGerbe k H X l).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H X n).toBasedCategory :=
  (exists_identifyInverse hL hH hq).choose.comp
    (framedGrassmannian hL hH (keepsStart_identifyToInput.{u} hq))

/-- **The diagonal is fully faithful.** -/
theorem bijective_map_diagonalMap (a b : (grassmannianGerbe k H X l).obj) :
    Function.Bijective ((diagonalMap hL hH hq).map : (a ⟶ b) → _) := by
  obtain ⟨_, _, -⟩ := (exists_identifyInverse hL hH hq).choose_spec
  exact (bijective_map_framedGrassmannian hL hH _ (reachesSteps_identifyToInput hq) _ _).comp
    ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective a b)

/-- Labels with one image agree on the diagonal. -/
theorem diagonalMap_mem_locus (a : (grassmannianGerbe k H X l).obj) :
    (diagonalMap hL hH hq).obj a ∈ (grassmannianLabels k H X n).locus (Setoid.ker q) ⊤ := by
  have h := operationTransport_mem_locus hL (identifyToInput.{u} hq)
    ((exists_identifyInverse hL hH hq).choose.obj a).1
  exact ⟨fun i j e => h.1 i j e, fun _ _ e => absurd trivial e⟩

/-- **Points at which labels with one image agree lie on the diagonal.** -/
theorem exists_iso_diagonalMap {b : (grassmannianGerbe k H X n).obj}
    (hb : b ∈ (grassmannianLabels k H X n).locus (Setoid.ker q) ⊤) :
    ∃ a, Nonempty (b ≅ (diagonalMap hL hH hq).obj a) := by
  obtain ⟨c, ⟨e⟩⟩ := exists_iso_framedGrassmannian hL hH (keepsStart_identifyToInput.{u} hq)
    (reachesSteps_identifyToInput hq) ⟨rfl, fun _ _ => trivial⟩ (a := b)
      ⟨fun i j h => hb.1 i j h, fun _ _ h => absurd trivial h⟩
  obtain ⟨-, -, ⟨α⟩⟩ := (exists_identifyInverse hL hH hq).choose_spec
  let a := (framedGrassmannian hL hH (keepsStart_identifyToOutput.{u} hq)).obj c
  have hα := BunPicard.isIso_of_isHomLift_id (grassmannianGerbe k H X l) (α.toNatTrans.app a)
    (R := (grassmannianGerbe k H X l).p.obj a)
  obtain ⟨i⟩ := nonempty_iso_of_framedGrassmannian hL hH (keepsStart_identifyToOutput.{u} hq)
    (reachesSteps_identifyToOutput hq) (@asIso _ _ _ _ (α.toNatTrans.app a) hα)
  exact ⟨a, ⟨e ≪≫ (framedGrassmannian hL hH _).toFunctor.mapIso i.symm⟩⟩

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hA in
/-- **Sheaves on the diagonal**: the restriction to the Grassmannian is there that of the image with
the labels identified. -/
theorem pullbackClass_diagonalMap {M N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {θ : HomotopyCategory.mk M ⟶ HomotopyCategory.mk N}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (identifyLabels q hq) θ)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l))) :
    pullbackClass (ClassicalPrestack.deRhamMap (diagonalMap hL hH hq))
      (sheafClass (grassmannianRestriction M.1 hM)) =
        sheafClass (grassmannianRestriction N.1 hN) := by
  let G := (exists_identifyInverse hL hH hq).choose
  let Φ := framedGrassmannian hL hH (keepsStart_identifyToInput.{u} hq)
  let Ψ := framedGrassmannian hL hH (keepsStart_identifyToOutput.{u} hq)
  obtain ⟨α⟩ : Nonempty (G.comp Ψ ⟶ BasedFunctor.id _) :=
    (exists_identifyInverse hL hH hq).choose_spec.2.2
  have e : pullbackClass (ClassicalPrestack.deRhamMap Φ)
      (sheafClass (grassmannianRestriction M.1 hM)) =
      pullbackClass (ClassicalPrestack.deRhamMap Ψ) (sheafClass (grassmannianRestriction N.1 hN)) :=
    pullbackClass_framedGrassmannian_eq hL hH hA (f := identifyLabels q hq) rfl
      (keepsStart_identifyToInput hq) (keepsStart_identifyToOutput hq) hθ hM hN
  have h₁ := pullbackClass_pullbackClass (ClassicalPrestack.deRhamMap G)
    (ClassicalPrestack.deRhamMap Φ) (sheafClass (grassmannianRestriction M.1 hM))
  have h₂ := pullbackClass_pullbackClass (ClassicalPrestack.deRhamMap G)
    (ClassicalPrestack.deRhamMap Ψ) (sheafClass (grassmannianRestriction N.1 hN))
  have := quasicategory_qcoh (grassmannianGerbe k H X l).deRham
  obtain ⟨i⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  have h₀ : ClassicalPrestack.deRhamMap (diagonalMap hL hH hq) =
    ClassicalPrestack.deRhamMap G ≫ ClassicalPrestack.deRhamMap Φ := deRhamMap_comp _ _
  have h₃ := pullbackClass_sheafClass (ClassicalPrestack.deRhamMap (G.comp Ψ))
    (grassmannianRestriction N.1 hN)
  have h₄ := sheafClass_eq_iff.2 ⟨i.app (hoObj (grassmannianRestriction N.1 hN))⟩
  rw [h₀, ← h₁, e, h₂, ← deRhamMap_comp]
  refine Eq.trans h₃ (h₄.trans ?_)
  exact congrArg sheafClass (congrArg (fun f : (QCoh (grassmannianGerbe k H X l).deRham : SSet) ⟶
    (QCoh (grassmannianGerbe k H X l).deRham : SSet) => f.app _ (grassmannianRestriction N.1 hN))
      (underlyingPullback_id _))

end SatakeTheory.LocalHecke
