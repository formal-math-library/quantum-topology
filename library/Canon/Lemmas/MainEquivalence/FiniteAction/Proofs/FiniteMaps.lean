import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FiniteValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.ClosedAffine

/-!
# Finite maps to smooth stacks

An affine map to a smooth Artin stack is finite if its base changes to the smooth affines over the
stack are affine schemes over ordinary algebras, finite over them. Then the structure sheaf of its
source, pushed forward to the stack, has a dual. The source may be a stack, as the product of an
affine scheme with the classifying stack of a torus.

## Main results

* `SatakeTheory.MainEquivalence.exists_exactPairing_of_finite_hom`: affine schemes.
* `SatakeTheory.MainEquivalence.exists_exactPairing_of_finite`: the theorem.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {W W' : Prestack k} (g : W' ⟶ W)
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The structure sheaf of an affine finite over a smooth affine scheme has a dual.** -/
theorem exists_exactPairing_of_finite_hom {x : DiscretePoint W.proj}
    (hx : IsStronglyInitial x.pt) [Algebra.Smooth k x.R]
    {q : DiscretePoint W'.proj} (hq : IsStronglyInitial q.pt)
    (e : Edge x.pt ((Hom.points g).app _ q.pt))
    (he : (DiscretePoint.hom (x := x)
      (y := q.map (Hom.points g) (Hom.points_proj g)) e).hom.Finite)
    {R : ColoursQCoh hm W' ⥤ ColoursQCoh hm W} (adj : pullbackColourMap hm g ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  obtain ⟨y, ey, hey, hy, hyd⟩ := exists_chart_of_discretePoint hx
  obtain ⟨z, ez, hez, hz, hzd⟩ := exists_chart_of_discretePoint hq
  obtain ⟨c⟩ := hy.nonempty_edge ((dgPointsMap g).app _ z.1)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((c.map (dgPoints.algebra W)).ofEq
    (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
  let π := animatedAlgebras.piZero k
  have iy : IsIso (pointMap π W.proj ey) := isIso_homEquiv_of_isInvertibleEdge (hey.map _)
  have hsm : Algebra.Smooth k y.algebra.1.zeroHomology :=
    Algebra.Smooth.of_equiv ((CommAlgCat.algEquivOfIso
      (x.ringIso.symm ≪≫ asIso (pointMap π W.proj ey))).trans (dgPoints.piZeroEquiv y.1).symm)
  have hs : (CommDGAlgCat.zeroHomologyMap φ).Finite :=
    finite_zeroHomologyMap c hφ.symm (ε := c.map (dgPoints.point W)) rfl
      (finite_pointMap (y := q.map (Hom.points g) (Hom.points_proj g)) hx e he ey
        (j := ez.map (Hom.points g)) (hez.map _) _)
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isPerfectObject g
    (isPerfectObject_of_finite g hy hz hyd hzd hsm c hφ.symm hs) adj
  exact ⟨P, ⟨exactPairingCongrLeft (R.mapIso (colourUnit hm W'))⟩⟩

/-- **The structure sheaf of a finite map to a smooth stack has a dual.** -/
theorem exists_exactPairing_of_finite {U V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) {f : U ⟶ V} (hf : IsAffineMorphism (Hom.points f))
    (hfin : ∀ w : DiscretePoint V.proj, IsSmoothPoint V w.pt →
      ∃ (q : DiscretePoint (chartBaseChange w f).hom)
        (e : Edge (DiscretePoint.identity w).pt ((Limits.pullback.fst (chartMap V w.pt)
          (Hom.points (pathReplacement.proj f))).app _ q.pt)), IsStronglyInitial q.pt ∧
        (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom.Finite)
    {R : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm f ⊣ R) :
    ∃ P, Nonempty (ExactPairing (R.obj (𝟙_ _)) P) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory U.obj.left := quasicategory_of_leftFibrations U.property
  have : Quasicategory V.obj.left := quasicategory_of_leftFibrations V.property
  have : Quasicategory (pathFibreProduct (𝟙 V.obj) f.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement f).property
  let p := pathReplacement.proj f
  let ι := pathReplacement.incl f
  have hp : leftFibrations (Hom.points p) := pathReplacement.leftFibrations_points f
  have ha : IsAffineMorphism (Hom.points p) := isAffineMorphism_points_of_dgPointsMap _
    ((isAffineMorphism_pathReplacement_iff f).2 hf)
  obtain ⟨S, adjS, -⟩ := exists_affineProjection hm p hp ha
  let I := pullbackColourMap hm ι
  have hι : InfinityCat.IsEquivalence (Hom.points ι) := isEquivalence_section_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property)
    (congrArg Hom.points (pathReplacement.incl_snd f))
  have : I.IsEquivalence := isEquivalence_pullbackColourMap hm ι hι
  have eι : ι ≫ p = f := pathReplacement.incl_proj f
  let a : pullbackColourMap hm f ⊣ I.inv ⋙ S :=
    (adjS.comp I.asEquivalence.toAdjunction).ofNatIsoLeft
      (pullbackColourMapComp hm ι p ≪≫ eqToIso (by rw [eι]))
  let i : R.obj (𝟙_ _) ≅ S.obj (𝟙_ _) := (adj.rightAdjointUniq a).app _ ≪≫
    S.mapIso (I.inv.mapIso (Functor.Monoidal.εIso I) ≪≫ (I.asEquivalence.unitIso.app _).symm)
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_smoothPoints (N := S.obj (𝟙_ _)) hV hs fun w hw => by
    obtain ⟨q, e, hq, he⟩ := hfin w hw
    let t := Prestack.pointSlice.toBase V w.pt
    let g := strictPullback.fst t p hp
    have hsq := (strictPullback.isPullback_points t p hp).flip
    have hg : leftFibrations (Hom.points g) :=
      MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
    have hga : IsAffineMorphism (Hom.points g) := ha.of_isPullback_over hp V.property
      (by rw [Hom.points_proj t]; exact (Prestack.pointSlice V w.pt).property) hsq
    obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm g hg hga
    obtain ⟨j⟩ := nonempty_pullback_pushforward_iso p hp ha adjS t
      (strictPullback.condition t p hp).symm hsq adjΓ
    have : Algebra.Smooth k (DiscretePoint.identity w).R := DiscretePoint.algebra_smooth hs w hw
    let x₀ : DiscretePoint (Prestack.pointSlice V w.pt).proj := DiscretePoint.identity w
    let q₀ : DiscretePoint (strictPullback t p hp).proj := q
    generalize hφ : DiscretePoint.hom (y := q.map _ rfl) e = φ at he
    have hφ' : DiscretePoint.hom (x := x₀) (y := q₀.map _ (Hom.points_proj g)) e = φ := hφ
    obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_finite_hom g (x := x₀)
      (HomInitial.isStronglyInitial_identity w.pt) (q := q₀) hq e (hφ' ▸ he) adjΓ
    exact ⟨P, ⟨exactPairingCongrLeft j⟩⟩
  exact ⟨P, ⟨exactPairingCongrLeft i⟩⟩

end SatakeTheory.MainEquivalence

end
