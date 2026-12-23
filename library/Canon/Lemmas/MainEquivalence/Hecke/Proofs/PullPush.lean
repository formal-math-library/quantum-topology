import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PushedAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.LastTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorFamilies
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects

/-!
# Hecke functors are pull-push

Let `h`, `h'` and `r` take a modification of bundles at some points to the first bundle, to the
modified bundle and to the modification of discs.  For a connected reductive group the functor of
the automorphic family by which a Hecke colour `F` acts on half-twisted D-modules `M` on bundles is
`M ↦ h'_!(r^*F ⊗ h^*M)`, naturally in both, where `h'_!` is left adjoint to pullback.  A convolution
of colours acts as the colours in turn.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.2.

## Main definitions and results

* `LanglandsStatement.globalAutomorphicFamily.IsHeckePullPush`: the values of pull-push.
* `LanglandsStatement.globalAutomorphicFamily.carries_heckeMap_iff_isHeckePullPush`: the Hecke
  functors are pull-push.
* `LanglandsStatement.globalAutomorphicFamily.IsHeckePullPush.convolution`: pull-push is compatible
  with convolution.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory SSet LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad SatakeTheory SatakeTheory.ModuleFibre SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open SymmetricMonoidalInfinityCategory (underlyingQCat underlyingFunctor)

noncomputable section

namespace SatakeTheory

/-- **Left adjoints of pullback push sheaves forward.** -/
theorem isSheafPush_of_isLeftAdjoint {k : Type u} [Field k] [CharZero k] {X V : Prestack k}
    {φ : X ⟶ V} (hφ : Prestack.IsUniversallyLeftAdjointable φ)
    {l : (Prestack.QCoh X : SSet.{u + 1}) ⟶ (Prestack.QCoh V : SSet.{u + 1})}
    (hl : IsLeftAdjoint l (Prestack.underlyingPullback φ)) : IsSheafPush φ l := by
  obtain ⟨hV, hX, hf, -⟩ := LanglandsSpectral.hasLinearLeftAdjoint_pullback hφ
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := (ObjectProperty.homMk l :
    underlyingQCat ⟨_, Prestack.qcohProj X, hX⟩ ⟶ underlyingQCat ⟨_, Prestack.qcohProj V, hV⟩))
    (G := underlyingFunctor hf) hl
  exact isSheafPush_of_adjunction hf adj

end SatakeTheory

namespace LanglandsStatement.globalAutomorphicFamily

section Definitions

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {K : SSet.{u + 1}}

variable (k H X) in
/-- The half-twisted D-modules on the modifications of discs at `n + 1` points: the Hecke colours
with `n + 1` labels. -/
abbrev halfTwistedColours (n : ℕ) : SSet.{u + 1} :=
  sectionsInto (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ (heckeObject.{u + 1} n).points)

/-- The half-twisted D-modules `N` on bundles with `s` points are `h'_!(r^*F ⊗ h^*M)`, naturally in
the Hecke colours `F` and the half-twisted D-modules `M`.  Here `h` and `h'` take a modification at
the points with labels `e`, with roots at both bundles and with the other points, to its first and
its last bundle, `r` takes it to the modification of discs, and `h'_!` is left adjoint to pullback
along `h'`.

If there are no other points then these modifications are the Hecke stack with roots at both
bundles: `LanglandsStatement.HeckeStackChains.isEquivalence_toRootedHeckeStack`. -/
def IsHeckePullPush (e : Fin (n + 1) → Fin s) (F : K ⟶ halfTwistedColours k H X n)
    (M N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})) : Prop :=
  ∃ (push : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) ⟶
      (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}))
    (P : K ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1})),
    IsLeftAdjoint push (dmodPullback (labelsLast L e)) ∧
      (∃ x pr t, IsPointwiseTensorOf (Prestack.qcohProj (labelsActionFibre L e).deRham)
        ![F ≫ chainSheaves hG e, M ≫ (halfTwistedProd L _).ι ≫ dmodPullback (labelsFirst L e)]
        x pr P t) ∧
      AreNaturallyEquivalent (P ≫ push) (N ≫ (halfTwistedProd L _).ι)

/-- The factors of the tensor product. -/
theorem chainFactors_eq (e : Fin (n + 1) → Fin s) (F : K ⟶ halfTwistedColours k H X n)
    (M : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})) :
    chainFactors (e := e) hG ((F ≫ (sectionsInto _ _).ι) ≫ colourSheaves hG n s) M =
      ![F ≫ chainSheaves hG e, M ≫ (halfTwistedProd L _).ι ≫ dmodPullback (labelsFirst L e)] := by
  refine congrArg₂ (fun a b => ![a, b]) ?_ (Category.assoc _ _ _)
  simp only [Category.assoc]

end Definitions

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n r s : ℕ} {K : SSet.{u + 1}}
  {e : Fin (n + 1) → Fin s} {F : K ⟶ halfTwistedColours k H X n}
  {M N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}

include hH

/-- **The pull-push of half-twisted D-modules is half-twisted** and the value of the action. -/
theorem exists_isAction_of_push
    {push : (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1}) ⟶
      (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1})}
    (hp : IsLeftAdjoint push (dmodPullback (labelsLast L e)))
    {P : K ⟶ (Prestack.QCoh (labelsActionFibre L e).deRham : SSet.{u + 1})} {x pr t}
    (ht : IsPointwiseTensorOf (Prestack.qcohProj (labelsActionFibre L e).deRham)
      ![F ≫ chainSheaves hG e, M ≫ (halfTwistedProd L _).ι ≫ dmodPullback (labelsFirst L e)]
      x pr P t) :
    ∃ N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}),
      N ≫ (halfTwistedProd L _).ι = P ≫ push ∧
        IsAction χ hχ e (F ≫ toFullFibre _ _) (M ≫ crystalsToFibre hG s)
          (N ≫ crystalsToFibre hG s) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  rw [← chainFactors_eq] at ht
  obtain ⟨w, hw⟩ := (isSheafPush_of_isLeftAdjoint
    (CoarseFunctor.isUniversallyLeftAdjointable_endTuple hH (L := L) (h := colourAction n e))
    hp).exists_universal ht
  exact exists_isAction_of_isUniversalTransformation hG hL hA F (M := M) hw

/-- **The values of actions are pull-push.** -/
theorem isAction_iff_isHeckePullPush : IsAction χ hχ e (F ≫ toFullFibre _ _)
    (M ≫ crystalsToFibre hG s) (N ≫ crystalsToFibre hG s) ↔ IsHeckePullPush hG e F M N := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have := hA.1
  have hE := isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s
  have := hE.1
  constructor
  · intro h
    obtain ⟨hV, hQ, hf, ⟨l, ⟨adj⟩⟩, -⟩ := LanglandsSpectral.hasLinearLeftAdjoint_pullback
      (CoarseFunctor.isUniversallyLeftAdjointable_endTuple hH (L := L) (h := colourAction n e))
    obtain ⟨x, pr, P, t, ht⟩ := exists_isPointwiseTensorOf
      (Prestack.qcohProj (labelsActionFibre L e).deRham)
      ![F ≫ chainSheaves hG e, M ≫ (halfTwistedProd L _).ι ≫ dmodPullback (labelsFirst L e)]
    have hl : IsLeftAdjoint l.hom (dmodPullback (labelsLast L e)) := ⟨_, adj.isUnitTransformation⟩
    obtain ⟨N', hN', h'⟩ := exists_isAction_of_push hH hG hl ht
    refine ⟨l.hom, P, hl, ⟨x, pr, t, ht⟩, ?_⟩
    rw [← hN']
    exact (hE.cancel_right (h'.unique hG hL hA h)).comp_right _
  · rintro ⟨push, P, hp, ⟨x, pr, t, ht⟩, hN⟩
    obtain ⟨N', hN', h'⟩ := exists_isAction_of_push hH hG hp ht
    rw [← hN'] at hN
    exact h'.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _) ((areNaturallyEquivalent_of_comp_ι hN).comp_right _)

/-- Half-twisted D-modules on bundles are carried to their pullbacks to bundles with points. -/
theorem carries_bunSheaves (M : K ⟶ (halfTwisted L : SSet.{u + 1})) (s : ℕ) :
    Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ (Fin.elim0 : Fin 0 → Fin s))
      (M ≫ fromBunSheaves χ hχ) ((M ≫ halfTwistedFst L _) ≫ crystalsToFibre hG s) :=
  (congrArg₂ (Carries _ _) (M ≫= halfTwistedFst_crystalsToFibre hG)
    (Category.assoc _ _ _).symm).mp ((CoarseFunctor.carries_halfTwistedFst hG
      (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) _).precomp M)

/-- **The Hecke functors are pull-push.**  Let `g` be the objects of the automorphic family with
Hecke colours `F` with `n + 1` labels and half-twisted D-modules `M` on bundles.  The half-twisted
D-modules `N` on bundles with `n + 1` points are their transports along the operation by which the
colours act exactly if they are `h'_!(r^*F ⊗ h^*M)`. -/
theorem carries_heckeMap_iff_isHeckePullPush {M : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (heckeObject n)) :
      SSet.{u + 1})}
    (hg : IsColoured χ hχ (F ≫ toFullFibre _ _) (M ≫ fromBunSheaves χ hχ) g)
    (N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1})) :
    Carries (globalAutomorphicFamily.proj χ hχ) (heckeMap n) g (N ≫ crystalsToFibre hG (n + 1)) ↔
      IsHeckePullPush hG id F (M ≫ halfTwistedFst L _) N := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  have hm := carries_bunSheaves hH hG M (n + 1)
  rw [← isAction_iff_isHeckePullPush hH hG]
  refine ⟨fun h => ?_, fun h => h.carries_heckeMap hG hL hA hg hm⟩
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (F ≫ toFullFibre _ _)
    ((M ≫ halfTwistedFst L _) ≫ crystalsToFibre hG (n + 1))
  exact ha.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _) ((ha.carries_heckeMap hG hL hA hg hm).unique hA h)

/-- **Pull-push is compatible with convolution.**  Let `F''` be the convolutions of the Hecke
colours `F` and `F'`.  If `N` are the pull-push of `F` and some D-modules `M` on bundles, and `N'`
those of `F'` and `N`, then `N'` are the pull-push of `F''` and `M`. -/
theorem IsHeckePullPush.convolution {M : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {d : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
      SSet.{u + 1})}
    {F' : K ⟶ halfTwistedColours k H X r} {F'' : K ⟶ halfTwistedColours k H X (n + r + 1)}
    (hF : Carries (automorphicFamily.proj k H X) (keepFirst n r) d (F ≫ toFullFibre _ _))
    (hF' : Carries (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r)) d
      (F' ≫ toFullFibre _ _))
    (hF'' : Carries (automorphicFamily.proj k H X) (Hom.points (convolveMap n r)) d
      (F'' ≫ toFullFibre _ _))
    {N N' : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + r + 1 + 1)))) :
      SSet.{u + 1})}
    (h : IsHeckePullPush hG (leftLabel n r) F (M ≫ halfTwistedFst L _) N)
    (h' : IsHeckePullPush hG (rightLabel n r) F' N N') :
    IsHeckePullPush hG id F'' (M ≫ halfTwistedFst L _) N' := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  rw [← isAction_iff_isHeckePullPush hH hG] at h h' ⊢
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA id (F'' ≫ toFullFibre _ _)
    ((M ≫ halfTwistedFst L _) ≫ crystalsToFibre hG (n + r + 1 + 1))
  exact ha.of_areNaturallyEquivalent hA hR (areNaturallyEquivalent_refl _)
    (areNaturallyEquivalent_refl _)
    (IsAction.iterate hG hL hA hF hF' hF'' (carries_bunSheaves hH hG M _) h h' ha)

end LanglandsStatement.globalAutomorphicFamily

end
