import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedIntegrals
import Canon.Lemmas.MainEquivalence.LineImages.AgreementLocus
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.Transfer
import Canon.Lemmas.MainEquivalence.LineImages.TowerCoordinates

/-!
# Direct images along an orbit of loops

The orbit of a power of `t` under loops with bounded poles is an affine space, with coordinates
indexed by the coefficients of the loops.  So the sheaves of crystals on framed modifications that
vanish off the orbit have direct images along the parameters: the direct images along this space.

## Main results

* `CategoryTheory.ObjectProperty.HasDirectImage.of_iso_comp`: a part of a part.
* `SatakeTheory.MainEquivalence.hasDirectImage_orbitPoint`: direct images along the orbit.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
  LanglandsStatement LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace CategoryTheory.ObjectProperty.HasDirectImage

/-- Direct images along a part of a part. -/
theorem of_iso_comp {P Y Y' B : Type*} [Category* P] [Category* Y] [Category* Y'] [Category* B]
    {A : ObjectProperty P} {z : P ⥤ Y} {q : B ⥤ P} {R : Y ⥤ B} (h : A.HasDirectImage z q R)
    {w : P ⥤ Y'} {s : Y' ⥤ Y} (e : z ≅ w ⋙ s) : A.HasDirectImage w q (s ⋙ R) := by
  obtain ⟨η, hη⟩ := h
  exact ⟨η ≫ Functor.whiskerRight (Functor.isoWhiskerLeft A.ι (Functor.isoWhiskerRight e R)).hom q,
    fun M => (Functor.IsUniversalArrowTo.postcomp_iff
      ((Functor.isoWhiskerLeft A.ι (Functor.isoWhiskerRight e R)).hom.app M) _).2 (hη M)⟩

end CategoryTheory.ObjectProperty.HasDirectImage

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos

variable {m : ι → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)

include hm

/-- **Direct images along an orbit.**  Sheaves of crystals on framed modifications with parameters
that vanish off the orbit of `t ^ ν` have direct images along the affine space of the orbit. -/
theorem hasDirectImage_orbitPoint (ν : X →+ ℤ) (Z : ClassicalPrestack k) [Z.p.Faithful] :
    (zeroColours (avoiding ((framedChains k H 1).prod Z)
      {Q | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ Q.fst)})).HasDirectImage
        (colourPullback (deRhamMap (timesMap (orbitPoint D b m ν) Z)))
        (colourPullback (deRhamMap (prodSnd (framedChains k H 1) Z)))
        (colourPullback (deRhamMap (affineTowerSpread Z (Finite.equivFin (D.OrbitIndex b m ν)))) ⋙
          towerImage Z _) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨S, O, S', O', hS, hS', hff, h⟩ :=
    exists_cutOut_orbitPoint hH R hroot hev htor hlpos hm ν
  let e := Finite.equivFin (D.OrbitIndex b m ν)
  let s := affineTowerSpread Z e
  let F := timesMap (orbitPoint D b m ν) Z
  let z := s.comp F
  have hz : z.comp (prodSnd (framedChains k H 1) Z) = affineTowerProj Z _ := rfl
  have hzff (a b) : Function.Bijective (z.map : (a ⟶ b) → _) :=
    (bijective_map_timesMap (hff _ _)).comp (bijective_affineTowerSpread_map e a b)
  have hpt (Q : ((framedChains k H 1).prod Z).obj) : (∃ y, Nonempty (z.obj y ⟶ Q)) ↔
      ∃ a, Nonempty ((orbitPoint D b m ν).obj a ⟶ Q.fst) := by
    refine Iff.trans ?_ (nonempty_hom_timesMap_iff (F := orbitPoint D b m ν))
    refine ⟨fun ⟨y, ⟨f⟩⟩ => ⟨s.obj y, ⟨f⟩⟩, fun ⟨y, ⟨f⟩⟩ => ?_⟩
    obtain ⟨x, ⟨g⟩⟩ := exists_affineTowerSpread_hom e y
    exact ⟨x, ⟨F.map g ≫ f⟩⟩
  have hE := isEquivalenceOnto_of_cutOut (F := z) (hS.preimage (prodFst _ Z))
    (hS'.preimage (prodFst _ Z)) hzff fun Q hQ => (h Q.fst hQ).trans (hpt Q).symm
  let i : colourPullback (deRhamMap F) ⋙ colourPullback (deRhamMap s) ≅
      colourPullback (deRhamMap z) :=
    InfinityCat.Operators.colourMapComp _ _ _ ((Prestack.pullback_comp _ _).symm.trans
      (congrArg Prestack.pullback (deRhamMap_comp_eq _ _)))
  let W := affineTower ((framedChains k H 1).prod Z) (Nat.card (D.OrbitIndex b m ν))
  let t : W.toBasedCategory ⥤ᵇ _ := (affineTowerMap (prodSnd (framedChains k H 1) Z) _).comp z
  let p : W.toBasedCategory ⥤ᵇ _ := affineTowerProj ((framedChains k H 1).prod Z) _
  have hcut := cutOut_agree (W := W) (t.comp (prodFst _ Z)) (p.comp (prodFst _ Z))
  have hag (a : W.obj) : (∃ f : (t.comp (prodFst _ Z)).obj a ⟶ (p.comp (prodFst _ Z)).obj a,
      (framedChains k H 1).p.IsHomLift (𝟙 (W.p.obj a)) f) ↔ ∃ g : t.obj a ⟶ p.obj a,
        ((framedChains k H 1).prod Z).p.IsHomLift (𝟙 (W.p.obj a)) g := by
    constructor
    · rintro ⟨f, hf⟩
      have e : (t.obj a).snd = (p.obj a).snd := affineTowerProj_obj_affineTowerMap _ a
      obtain ⟨g, hg, -⟩ := BunPicard.exists_prod_hom f (eqToHom e) (hφ := hf)
        (hψ := IsHomLift.eqToHom_codomain_lift_id e ((p.obj a).base_eq.trans (p.w_obj a)))
      exact ⟨g, hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g.fst, (BunPicard.isHomLift_prod_hom (R := W.p.obj a) g).1⟩
  simp only [hag] at hcut
  have key := hasDirectImage_towerImage (isUniversallyLeftAdjointable_framedSnd hH Z)
    (leftFibrations_prodSnd _ Z) hz hzff hE hcut
  simp only [hpt] at key
  exact key.of_iso_comp i.symm

end SatakeTheory.MainEquivalence

end
