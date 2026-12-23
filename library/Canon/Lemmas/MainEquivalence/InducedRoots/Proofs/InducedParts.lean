import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs
import Canon.Lemmas.MainEquivalence.InducedRoots.TwistedFibres
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PartLifts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedArrows

/-!
# Universal arrows for parts of induced chains

Let `M → G` be an integral map of reductive groups, such as the inclusion of a closed subgroup, and
let colours act on a module in two steps.  The chains for `M` over the whole action are an embedded
part of those for `G` with a reduction of their part over the second step to `M`.  So an arrow that
is universal to pullback from the chains for `G` over the second step restricts to one for `M`, over
an embedded part of the chains for `M` where its source vanishes off the chains for `M`.

## Main results

* `MainEquivalence.exists_inducedPartArrow`: the restricted universal arrow.
* `MainEquivalence.isPushedClass_inducedPart`: homology of classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory SatakeTheory.ModuleFibre
  SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable SheafClasses pullbackClass)

namespace MainEquivalence

section Twist

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- The reduction of a part of an induced chain is the part of the chain. -/
def twistedPart : ((twistedFibre (StackLine.Iso.refl _) ρ).comp (toCurveLifts i o)).comp
      (fiberProductSnd _ _) ⟶
    (rootedCurveTransport L o).comp (twistedFibre (StackLine.Iso.refl _) σ) :=
  (PointArrows.transportAlong (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) (rootedCurveBase_exists_lift _)
    (rootedCurveBase_existsUnique_factor _) (twistedChains (StackLine.Iso.refl _)) rfl o).inv

variable {i o}

/-- Points off the chains with roots of `L` are points off those with roots of `L ⊗ R ⊗ R`. -/
theorem mem_pointsOff_toCurveLifts {b : (curveLifts i o).obj} (hb : b ∈ pointsOff
    ((twistedFibre (StackLine.Iso.refl (L.tensor (R.tensor R))) ρ).comp (toCurveLifts i o))) :
    b ∈ pointsOff (toCurveLifts i o) := fun y hy => ⟨fun m => by
  obtain ⟨x, μ, hμ⟩ := (isPointEquivalence_twistedFibre
    (StackLine.Iso.refl (L.tensor (R.tensor R))) ρ).2 y
  have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id _ μ
    (R := (rootedCurveFibre (L.tensor (R.tensor R)) ρ).p.obj y)
  have h := IsHomLift.domain_eq (rootedCurveFibre (L.tensor (R.tensor R)) ρ).p
    (𝟙 ((rootedCurveFibre (L.tensor (R.tensor R)) ρ).p.obj y)) μ
  exact (hb x (h ▸ hy :)).false (m ≫ (toCurveLifts i o).map (inv μ))⟩

end Twist

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {Y Y' Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {g : Y' ⟶ Z}
  {o : mapOperation f ⟶ mapOperation g} (ho : o.post = 𝟙 Z)
  (hb : IsUniversallyLeftAdjointable (deRhamMap (rootedCurveTransport L₂ o)))
  {U : ClassicalPrestack k}
  {t : U.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation g)).toBasedCategory}
  (ht : IsEmbeddedPart t)

include hφ hH₁ hH₂ ho hb ht

/-- **Universal arrows restrict to induced chains**, over an embedded part of their parts, if their
source vanishes there off them. -/
theorem exists_inducedPartArrow :
    ∃ e : colourPullback (deRhamMap (rootedCurveTransport L₂ o)) ⋙
          colourPullback (deRhamMap ((fiberProductFst (rootedCurveTransport L o) t).comp
            (inducedFibre i _))) ≅
        colourPullback (deRhamMap (t.comp (inducedFibre i _))) ⋙
          colourPullback (deRhamMap (fiberProductSnd (rootedCurveTransport L o) t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap (rootedCurveTransport L₂ o))).obj N),
        (colourPullback (deRhamMap (rootedCurveTransport L₂ o))).IsUniversalArrowTo u →
        (∀ b ∈ pointsOff (toCurveLifts i o), IsField ((curveLifts i o).p.obj b) →
          ∀ z, (b.snd ≅ (twistedFibre (StackLine.Iso.refl _) _).obj (t.obj z)) →
            VanishesAt (toSkeleton M) b.fst) →
          (colourPullback (deRhamMap (fiberProductSnd (rootedCurveTransport L o)
            t))).IsUniversalArrowTo ((colourPullback _).map u ≫ e.hom.app N) := by
  have h := isEmbeddedPart_toCurveLifts_toLastPart i hφ hH₁ hH₂
  have h₁ := isEmbeddedPart_laterCurveLifts o (h (mapOperation g))
  have h₂ := isSeenAtFields_curveLifts_toLastPart i hH₁ hH₂ (mapOperation f)
  have h₃ := (isEmbeddedPart_of_isPointEquivalence (isPointEquivalence_twistedFibre
    (StackLine.Iso.refl (L.tensor (R.tensor R))) (mapOperation f))).comp
      (isEmbeddedPart_toCurveLifts i hφ hH₁ hH₂ ho)
  obtain ⟨e, he⟩ := exists_embeddedArrow
    (isPointEquivalence_pairLift_whiskerRight (rootedCurveTransport L₂ o) (curveFibreMap i _)
      (q := BasedFunctor.id _) fun _ _ => Function.bijective_id) hb h₃
    (isPointEquivalence_twistedFibre (StackLine.Iso.refl _) _) (twistedPart i o)
    (IsSeenAtFields.of_bijective_map h₁.1 (comp_toLastPart ho ▸ h₂) h₁.2) ht
  exact ⟨e, fun u hu hM => he u hu fun b hb hf => hM b (mem_pointsOff_toCurveLifts hb) hf⟩

/-- **Homology of classes restricts to induced chains**, over an embedded part of their parts, if
the class vanishes there off them. -/
theorem isPushedClass_inducedPart {s : SheafClasses (rootedCurveFibre L₂ (mapOperation f)).deRham}
    {s' : SheafClasses (rootedCurveFibre L₂ (mapOperation g)).deRham}
    (h : IsPushedClass (deRhamMap (rootedCurveTransport L₂ o)) s s')
    (hs : ∀ b ∈ pointsOff (toCurveLifts i o), IsField ((curveLifts i o).p.obj b) →
      ∀ z, (b.snd ≅ (twistedFibre (StackLine.Iso.refl _) _).obj (t.obj z)) → VanishesAt s b.fst) :
    IsPushedClass (deRhamMap (fiberProductSnd (rootedCurveTransport L o) t))
      (pullbackClass (deRhamMap ((fiberProductFst (rootedCurveTransport L o) t).comp
        (inducedFibre i _))) s) (pullbackClass (deRhamMap (t.comp (inducedFibre i _))) s') := by
  obtain ⟨M, N, u, hu, rfl, rfl⟩ := h
  obtain ⟨e, he⟩ := exists_inducedPartArrow i hφ hH₁ hH₂ ho hb ht
  exact ⟨_, _, _, he u hu hs, toSkeleton_colourPullback _ _, toSkeleton_colourPullback _ _⟩

end MainEquivalence
