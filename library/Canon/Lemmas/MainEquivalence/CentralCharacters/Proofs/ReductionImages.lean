import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedPoints
import Canon.Lemmas.LanglandsSpectral.RK1.ClassifyingRestriction
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.Affine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointAdjoint
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.LocalSystems.Proofs.Dictionary
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Points of local systems with a reduction

A homomorphism of groups induces a map between their stacks of local systems. It maps the point of a
local system to the point of the induced one. So direct images from the second point are direct
images, along the map, of those from the first.

## Main results

* `LanglandsSpectral.isClassifyingFamily_of_transport`: classifying maps do not depend on choices.
* `SatakeTheory.MainEquivalence.nonempty_iso_small`: points of reductions.
* `SatakeTheory.MainEquivalence.exists_pointImages_map`: direct images from the image of a point.
* `SatakeTheory.MainEquivalence.exists_pointImages_small`: the case of reductions.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.mappingFibration LanglandsStatement
  LanglandsSpectral HopfAlgebra SSet
open SSet.ArrowRetraction
open SatakeTheory.CoarseFunctor (hoPull)

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J] {r : C ⥤ CommAlgCat.{u} k}
  {q : J ⥤ CommAlgCat.{u} k} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {N : Over (animatedAlgebras k : SSet.{u + 1})}
  {ρ ρ' : arrowTriples N.hom (𝟙 _) ⟶ N.left} {hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {hρ' : ρ' ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)}
  {u' : Over.mk (nerveMap q ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ N}
  {Φ : C × J ⥤ LocallyTrivialTorsor k H}
  {f : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ mappingFibration N BG.obj}

/-- Classifying maps do not depend on the transport along arrows. -/
theorem isClassifyingFamily_of_transport [CharZero k]
    (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H =
      r.prod q ⋙ MonoidalCategory.tensor (CommAlgCat.{u} k))
    (hN : SSet.leftFibrations N.hom)
    (hρc : constTriple N.hom (𝟙 _) ≫ ρ = pullback.fst N.hom (𝟙 _))
    (hρc' : constTriple N.hom (𝟙 _) ≫ ρ' = pullback.fst N.hom (𝟙 _))
    (hf : IsClassifyingFamily r q ψ ρ hρ u' Φ f) : IsClassifyingFamily r q ψ ρ' hρ' u' Φ f := by
  have h := isClassifyingFamily_precomp (hρ' := hρ') (u₀ := u') hΦ hN hρc hρc' (𝟭 J) rfl (𝟙 N)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hf
  rwa [Dilatation.mappingFibration_precomp_id, Category.comp_id] at h

end LanglandsSpectral

namespace SatakeTheory.MainEquivalence

section

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} (hZ : IsPerfectArtinStack Z)

include hZ

/-- **Direct images from the image of a point** are direct images of those from the point. -/
theorem exists_pointImages_map {p : Z ⟶ Y} {z : Z.points _⦋0⦌} {y : Y.points _⦋0⦌}
    (i : hoObj ((Hom.points p).app _ z) ≅ hoObj y)
    {q : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (adj : hoPull p ⊣ q) {N : StableHomotopy (isStableCategory_qcoh Y)} (hN : pointImages Y y N) :
    ∃ M, pointImages Z z M ∧ Nonempty (N ≅ q.obj M) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Z.property
  obtain ⟨v, ⟨j⟩⟩ := exists_dgPoint_iso Z z
  obtain ⟨R, hv⟩ : ∃ R, (dgPoints.algebra Z).app _ v = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hv' : (dgPoints.algebra Y).app _ ((dgPointsMap p).app _ v) = algebraVertex R := hv
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq j.inv
  have I := nonempty_invStruct_of_isIso_homMk ε (hε ▸ j.isIso_inv)
  let m := i.symm ≪≫ @asIso _ _ _ _ _ (isIso_homMk_of_invStruct (I.some.map (Hom.points p)))
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq m.hom
  obtain ⟨G, b, M, ⟨n⟩⟩ :=
    (pointImages_iff e (nonempty_invStruct_of_isIso_homMk e (he ▸ m.isIso_hom)) hv').1 hN
  obtain ⟨G', b', _⟩ := exists_rightAdjoint_pointValue hZ hv
  refine ⟨G'.obj M, (pointImages_iff ε I hv).2 ⟨G', b', M, ⟨Iso.refl _⟩⟩,
    ⟨n ≪≫ (b.rightAdjointUniq ((adj.comp b').ofNatIsoLeft (eqToIso ?_))).app M⟩⟩
  exact (StableHomotopy.map_comp _ _).symm.trans
    (congrArg _ (underlyingPullback_comp_pointValue p hv rfl hv'))

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {π : H →ₐc[k] H'} {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {η' : classifyingPoints k H' ⟶ Z.obj} {p : Z ⟶ BG} (hp : IsInducedClassifyingMap π η' η p)
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
  {f' : Over.mk (nerveMap (localSystemAlgebras X H') ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X Z).obj} (hf' : IsLocalSystemDictionary η' f')

include hH hη hp hf hf'

/-- **The point of a reduction** of a local system maps to the point of the local system. -/
theorem nonempty_iso_small (a : Reduction π X) (ha : IsField a.bundle.toBunPoint.algebra) :
    Nonempty (hoObj ((Hom.points (localSystemsMap X p)).app _ (localSystemPoint f' a.small).pt) ≅
      hoObj (localSystemPoint f a.bundle).pt) := by
  have := animatedAlgebras.quasicategory k
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨⟨ψ, ρ, hρ, hψ, hρc, hf⟩, -⟩ := hf
  obtain ⟨⟨ψ', ρ', hρ', hψ', hρc', hf'⟩, -⟩ := hf'
  let i := ObjectProperty.ιOfLE (le_top : fieldBundles X H ≤ ⊤)
  let i' := ObjectProperty.ιOfLE (le_top : fieldBundles X H' ≤ ⊤)
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_fieldReductions hμ hη hp hψ hψ' hρc
    (isClassifyingFamily_comp hf i) (isClassifyingFamily_comp
      (isClassifyingFamily_of_transport (propertyTorsors_forget _) (schemeDeRham X).property hρc'
        hρc hf') i')
  obtain ⟨α, -⟩ := exists_natural_iso_of_areNaturallyEquivalent (Y := localSystems X BG)
    (areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (nerveMap (reductionAlgebras π X) ≫
      animatedAlgebras.ofAlgebraFunctor k)) (localSystems X BG).property K h₀ h₁
        hK).areNaturallyEquivalent
  exact ⟨(α ⟨a, ha⟩).symm⟩

/-- **Direct images from the point of a local system with a reduction** come from the point of the
reduction. -/
theorem exists_pointImages_small [ConnectedSpace (PrimeSpectrum H')] (hH' : IsReductive k H')
    (hη' : IsClassifyingStack k H' η') (a : Reduction π X)
    (ha : IsField a.bundle.toBunPoint.algebra)
    {q : StableHomotopy (isStableCategory_qcoh (localSystems X Z)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adj : hoPull (localSystemsMap X p) ⊣ q)
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hN : pointImages (localSystems X BG) (localSystemPoint f a.bundle).pt N) :
    ∃ M, pointImages (localSystems X Z) (localSystemPoint f' a.small).pt M ∧
      Nonempty (N ≅ q.obj M) := by
  have : Algebra.Smooth k H' := hH'.1
  obtain ⟨i⟩ := nonempty_iso_small hH hη hp hf hf' a ha
  exact exists_pointImages_map (isPerfectArtinStack_localSystems (X := X) hH' hη') i adj hN

end SatakeTheory.MainEquivalence

end
