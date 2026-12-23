import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.MainEquivalence.EtaleSections.Proofs.NilThickenings
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LiftsAreSections

/-!
# Transport of local systems with values in an étale family

The local systems on `X` with values in a stack are the maps from the de Rham prestack of `X`.
Transport of maps to a left fibration with discrete fibres is injective where transport of values
is.  So transport of local systems with values in an étale affine family is injective along
nil-thickenings.

## Main results

* `MainEquivalence.isTransportInjective_postcomp`
* `MainEquivalence.isTransportInjective_localSystemsMap`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsStatement Limits

noncomputable section

namespace MainEquivalence

section

variable {S : SSet.{u}} {N W V : Over S}

/-- The values of the universal family of maps lie over its base. -/
theorem hom_valueOfMaps_apply {Γ : SSet.{u}} {z : Γ ⟶ (mappingFibration N V).left}
    {n : Γ ⟶ N.left} (w : z ≫ (mappingFibration N V).hom = n ≫ N.hom) {m : ℕ} (γ : Γ _⦋m⦌) :
    V.hom.app _ ((valueOfMaps (𝟙 (mappingFibration N V)) w).app _ γ) =
      (mappingFibration N V).hom.app _ (z.app _ γ) := by
  have h : valueOfMaps (𝟙 (mappingFibration N V)) w ≫ V.hom = z ≫ (mappingFibration N V).hom := by
    rw [Category.assoc, mappingFibration.evalMap_hom, pullback.lift_snd_assoc, w]
  rw [← NatTrans.comp_app_apply z, ← h, NatTrans.comp_app_apply _ V.hom]

/-- **Transport of maps to a family of discrete spaces** is injective when that of values is. -/
theorem isTransportInjective_postcomp [Quasicategory S] {f : W ⟶ V} (hN : leftFibrations N.hom)
    (hW : leftFibrations W.hom) (hV : leftFibrations V.hom) (hf : leftFibrations f.left)
    (hd : HasDiscreteFibres f.left) {e : (mappingFibration N V).left _⦋1⦌}
    (he : HasCommonEnds e {a | ∀ γ : V.left _⦋1⦌,
      V.hom.app _ γ = (mappingFibration N V).hom.app _ a → IsTransportInjective f.left γ}) :
    IsTransportInjective (mappingFibration.postcomp N f).left e := by
  have hK : leftFibrations (mappingFibration N V).hom := mappingFibration.leftFibrations_hom hV
  have := hK.innerFibration
  have : Quasicategory (mappingFibration N V).left :=
    quasicategory_of_innerFibration (mappingFibration N V).hom
  let z := pullback.fst (mappingFibration N V).hom N.hom
  have sqN : IsPullback z _ _ _ := IsPullback.of_hasPullback _ _
  have hz : leftFibrations z := MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hN
  have hf' : leftFibrations (mappingFibration.postcomp N f).left :=
    mappingFibration.leftFibrations_postcomp hf
  have sq := IsPullback.of_hasPullback f.left (valueOfMaps (𝟙 (mappingFibration N V)) sqN.w)
  refine isTransportInjective_of_values hf' hz (IsPullback.of_hasPullback _ _)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hf) (hd.of_isPullback sq)
    (liftValue (f := f) (𝟙 (mappingFibration N V)) IsPullback.of_id_fst sqN.w)
    (pullback.lift_snd _ _ _) (fun {T} t ht => (bijective_mapπ₀_liftsAlong_liftValue (f := f)
      (𝟙 (mappingFibration N V)) IsPullback.of_id_fst sqN hW hV hf
      (T := Over.mk (t ≫ (mappingFibration N V).hom)) (Over.homMk t rfl)
      (leftHornInclusions.rlp.comp_mem _ _ ht hK)).1) fun b h => ?_
  obtain ⟨σ, σ', h₁, h₂, h₃, h₄⟩ := he h
  refine ⟨σ, σ', h₁, h₂, h₃, fun γ hγ => .of_isPullback sq (h₄ _ ?_)⟩
  exact (hom_valueOfMaps_apply sqN.w γ).trans (congrArg _ hγ)

end

open animatedAlgebras in
/-- **Transport of local systems with values in an étale affine family** is injective along
nil-thickenings. -/
theorem isTransportInjective_localSystemsMap {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {Z W : Prestack k} {f : Z ⟶ W}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hf : leftFibrations (Hom.points f))
    (ha : IsAffineMorphismWith W.proj {e | IsEtale e} (Hom.points f))
    {e : (localSystems X W).points _⦋1⦌}
    (he : IsNilThickening (piZeroMap ((localSystems X W).proj.app _ e))) :
    IsTransportInjective (Hom.points (localSystemsMap X f)) e := by
  have := animatedAlgebras.quasicategory k
  exact isTransportInjective_postcomp (schemeDeRham X).property Z.property W.property hf
    (hasDiscreteFibres_of_isEtale hT W.property hf ha)
    ((hasCommonEnds_of_isNilThickening (localSystems X W).property he).mono fun a ha' γ hγ =>
      isTransportInjective_of_isEtale hT W.property hf ha (hγ ▸ ha'))

end MainEquivalence
