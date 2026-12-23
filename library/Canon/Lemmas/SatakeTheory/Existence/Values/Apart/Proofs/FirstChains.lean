import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointElements
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointFrames
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointParts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ReachedTransport

/-!
# Chains with a frame over an operation without order

The chains with roots over an operation without order have maps and frames that are families of
those of their parts with one step.  Those over the whole and over a part that reaches all steps and
labels agree where their points do.

## Main definitions and results

* `SatakeTheory.LocalHecke.firstChains`: the chains with a frame.
* `SatakeTheory.LocalHecke.firstTransport`: their parts.
* `SatakeTheory.LocalHecke.isJoint_firstTransport`: maps are families of maps of parts.
* `SatakeTheory.LocalHecke.bijective_map_firstTransport`,
  `SatakeTheory.LocalHecke.exists_hom_firstTransport`: parts that reach all steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsPrestack)
open LanglandsStatement.FactorisationOperation (colour heckeInputs labelMap labelMap_comp
  labelMap_id)

namespace SatakeTheory.LocalHecke

open Factorisation (IsInputPart)

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ)

/-- **The chains with a frame** over an operation without order. -/
@[reducible] def firstChains : ClassicalPrestack k :=
  elementsPrestack (localFibre hL ρ) (firstFrames hL hρ)

/-- **Parts of chains with a frame.** -/
@[reducible] def firstTransport (f : ρ ⟶ σ) :
    (firstChains hL hρ).toBasedCategory ⥤ᵇ (firstChains hL hσ).toBasedCategory :=
  elementsTransport (localTransport hL f) (firstFramesMap hL hρ hσ f)

/-- A map of chains over a part with all labels reaches all labels. -/
theorem surjective_labelMap_of_isMapOver {f : ρ ⟶ σ} (hf : Function.Surjective (labelMap f))
    {a b : RootedChainPoint.{u, u + 1} k H X} {m : a ⟶ b}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) :
    Function.Surjective (labelMap (RootedChainPoint.Hom.chain m).operation) := by
  obtain ⟨ha, hb, _, e⟩ := hm
  change a.chain.operation = ρ at ha
  change b.chain.operation = σ at hb
  subst ha hb
  have e' : (RootedChainPoint.Hom.chain m).operation = f :=
    (congrArg Prod.fst e).trans ((Category.id_comp _).trans (Category.comp_id _))
  rwa [e']

/-- The frames of a part with all labels are those of the whole. -/
theorem bijective_firstFramesMap_of_surjective {f : ρ ⟶ σ} (hf : Function.Surjective (labelMap f))
    (b : (localFibre hL ρ).obj) : Function.Bijective ((firstFramesMap hL hρ hσ f).app b) := by
  have h := surjective_labelMap_of_isMapOver hf
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f b)
  obtain ⟨B, rfl⟩ := b
  have := isIso_toPartHom hL B f
  exact bijective_pushFirstFrame_of_surjective (RootedChainPoint.Hom.chain (toPartHom hL B f)) h
    hρ (isParallel_of_fibre hL hσ ((localTransport hL f).obj ⟨B, rfl⟩)).isHecke

end Chains

section Bijective

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)
  {σ : heckeInputs ρ → FactorisationOperation.{u + 1}} (hσ : ∀ a, IsParallel (σ a))
  {f : ∀ a, ρ ⟶ σ a} (hf : ∀ a, IsInputPart (f a) a.1)

include hf in
/-- **Frames of chains are families of frames of their parts.** -/
theorem bijective_firstFramesMap (b : (localFibre hL ρ).obj) :
    Function.Bijective fun (s : (firstFrames hL hρ).obj b) a =>
      (firstFramesMap hL hρ (hσ a) (f a)).app b s := by
  obtain ⟨B, rfl⟩ := b
  exact @bijective_pushFirstFrame _ _ _ _ _ _ _ _ B.chain hρ _
    (fun a => RootedChainPoint.Hom.chain (toPartHom hL B (f a)))
    (fun a => isInputPart_toPartHom hL B (hf a)) fun a => isIso_toPartHom hL B (f a)

end Bijective

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)

include hH in
/-- **Maps of chains with a frame are families of maps of their parts.** -/
theorem isJoint_firstTransport {σ : heckeInputs ρ → FactorisationOperation.{u + 1}}
    (hσ : ∀ a, IsParallel (σ a)) {f : ∀ a, ρ ⟶ σ a} (hf : ∀ a, IsInputPart (f a) a.1) :
    IsJoint fun a => firstTransport hL hρ (hσ a) (f a) :=
  (isJoint_localTransport hL hH hρ.isHecke hρ.not_precedes hf).elements _ fun b =>
    (bijective_firstFramesMap hL hρ hσ hf b).1

variable {σ : FactorisationOperation.{u + 1}} (hσ : IsParallel σ) {f : ρ ⟶ σ} (hr : ReachesSteps f)

include hH hr

/-- **Chains with a frame have the maps of their parts that reach all steps.** -/
theorem bijective_map_firstTransport (b b' : (firstChains hL hρ).obj) :
    Function.Bijective ((firstTransport hL hρ hσ f).map : (b ⟶ b') → _) :=
  bijective_map_elementsTransport _ (bijective_map_localTransport hL hH hr)
    (fun a => (bijective_firstFramesMap_of_surjective hL hρ hσ hr.surjective a).1) b b'

/-- **Chains with a frame with points that agree and are disjoint as those of the whole** come from
chains over the whole. -/
theorem exists_hom_firstTransport {y : (firstChains hL hσ).obj}
    (hy : y.1 ∈ (labelledPoints hL σ).locus (Setoid.ker (labelMap f))
      ((colour ρ).cluster.comap (labelMap f))) :
    ∃ (b : (firstChains hL hρ).obj) (φ : (firstTransport hL hρ hσ f).obj b ⟶ y),
      (firstChains hL hσ).p.IsHomLift (𝟙 ((firstChains hL hσ).p.obj y)) φ := by
  obtain ⟨b, φ, hφ⟩ := exists_hom_localTransport hL hH hr hy
  obtain ⟨s, ψ, hψ⟩ := exists_hom_elementsTransport (firstFramesMap hL hρ hσ f)
    (fun a => (bijective_firstFramesMap_of_surjective hL hρ hσ hr.surjective a).2) hφ
  exact ⟨⟨b, s⟩, ψ, hψ⟩

end SatakeTheory.LocalHecke

end
