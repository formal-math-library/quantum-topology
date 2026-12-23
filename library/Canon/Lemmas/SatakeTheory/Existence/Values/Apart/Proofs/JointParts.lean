import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointPoints
import Canon.Lemmas.SatakeTheory.Factorisation.RootedFactorisation
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Maps of chains are families of maps of their parts

Over an operation without order the maps of chains with roots are the families of maps of the parts
with one step.

## Main results

* `SatakeTheory.LocalHecke.isJoint_localTransport`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands HopfAlgebra
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint

namespace SatakeTheory.LocalHecke

open Factorisation (IsInputPart exists_mem_range)

section Parts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (B : RootedChainPoint.{u, u + 1} k H X) {σ : FactorisationOperation.{u + 1}}
  (f : B.chain.operation ⟶ σ)

/-- The map of a chain to its part. -/
@[reducible] def toPartHom : B ⟶ ((localTransport hL f).obj ⟨B, rfl⟩).1 :=
  transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) f ⟨B, rfl⟩

/-- The algebra of a part is that of the chain. -/
theorem isIso_toPartHom : IsIso (RootedChainPoint.Hom.chain (toPartHom hL B f)).map :=
  (congrArg (fun h => IsIso h.2) (map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) f ⟨B, rfl⟩)).mpr (eqToIso (transportObj_snd
      (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) f ⟨B, rfl⟩)).isIso_hom

variable {f}

/-- The map to the part of an input singles out the input. -/
theorem isInputPart_toPartHom {a : Fin B.chain.operation.src.index.card} (hf : IsInputPart f a) :
    IsInputPart (RootedChainPoint.Hom.chain (toPartHom hL B f)).operation a := by
  have key : ∀ {τ τ'} (g : B.chain.operation ⟶ τ) (e : τ = τ'), IsInputPart g a →
      IsInputPart (eqToHom rfl ≫ g ≫ eqToHom e) a := by
    rintro τ _ g rfl h
    simpa using h
  exact (congrArg (fun h => IsInputPart h.1 a) (map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) f ⟨B, rfl⟩)).mpr (key f _ hf)

end Parts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) {ρ : FactorisationOperation.{u + 1}} (hk : (colour ρ).isHecke = true)
  (hρ : ∀ a b, ¬ Precedes ρ a b) {σ : heckeInputs ρ → FactorisationOperation.{u + 1}}
  {f : ∀ a, ρ ⟶ σ a} (hf : ∀ a, IsInputPart (f a) a.1)

/-- Two ways to move a map along equalities. -/
private theorem eqToHom_comp_comp {D : Type*} [Category* D] {r r' s x y z : D} (m : r ⟶ s)
    (e₁ : x = r) (e₂ : s = y) (e₃ : y = z) (e₄ : x = r') (e₅ : r' = r) (e₆ : s = z) :
    (eqToHom e₁ ≫ m ≫ eqToHom e₂) ≫ eqToHom e₃ =
      eqToHom e₄ ≫ eqToHom e₅ ≫ m ≫ eqToHom e₆ := by
  subst_vars
  simp

/-- Equalities that cancel. -/
private theorem eqToHom_comp_cancel {D : Type*} [Category* D] {r s x y : D} (m : r ⟶ s)
    (e₁ : r = x) (e₂ : x = r) (e₃ e₄ : s = y) :
    eqToHom e₁ ≫ eqToHom e₂ ≫ m ≫ eqToHom e₃ = m ≫ eqToHom e₄ := by
  subst_vars
  simp

include hH hk hρ hf in
/-- **Maps of chains over an operation without order are families of maps of their parts.** -/
theorem isJoint_localTransport : IsJoint fun a => localTransport hL (f a) := by
  intro a b φ g hg
  let p := RootedChainPoint.toBase k H X
  have hlift := exists_isHomLift_of_leftFibrations hL
  have hfac := fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c)
  let t := fun i => transportHom p hlift (f i) a
  let m := fun i => transportHom p hlift (f i) b
  have et := fun i => map_transportHom p hlift (f i) a
  have em := fun i => map_transportHom p hlift (f i) b
  have hψ := fun i => fiber_map_fst p (g i)
  obtain ⟨B, hB⟩ := b
  obtain rfl : B.chain.operation = ρ := hB
  have hI : ∀ i, IsInputPart (RootedChainPoint.Hom.chain (m i)).operation i.1 := fun i =>
    isInputPart_toPartHom hL B (hf i)
  have hiso : ∀ i, IsIso (RootedChainPoint.Hom.chain (m i)).map := fun i =>
    isIso_toPartHom hL B (f i)
  have hgo : ∀ i, (RootedChainPoint.Hom.chain (t i ≫ (g i).1)).operation =
      eqToHom a.2 ≫ (RootedChainPoint.Hom.chain (m i)).operation := fun i => by
    refine (congrArg Prod.fst (p.map_comp (t i) (g i).1)).trans ?_
    exact (congrArg₂ (· ≫ ·) (congrArg Prod.fst (et i)) (hψ i)).trans
      ((eqToHom_comp_comp (f i) _ _ _ _ _ _).trans
        (congrArg (_ ≫ ·) (congrArg Prod.fst (em i))).symm)
  have hgm : ∀ i, (RootedChainPoint.Hom.chain (t i ≫ (g i).1)).map =
      φ ≫ (RootedChainPoint.Hom.chain (m i)).map := fun i => by
    refine (congrArg Prod.snd (p.map_comp (t i) (g i).1)).trans ?_
    exact (congrArg₂ (· ≫ ·) (congrArg Prod.snd (et i)) (hg i)).trans
      ((eqToHom_comp_cancel φ (transportObj_snd p hlift (f i) a) _ _
        (transportObj_snd p hlift (f i) ⟨B, rfl⟩)).trans
          (congrArg (φ ≫ ·) (congrArg Prod.snd (em i))).symm)
  have hp : ∀ i, B.chain.points i = testHom φ ≫ a.1.chain.points (labelMap (eqToHom a.2) i) :=
    fun i => by
      obtain ⟨j, l, rfl⟩ := exists_mem_range hI hk i
      refine SatakeTheory.Factorisation.points_cancel (RootedChainPoint.Hom.chain (m j)).map ?_
      refine ((RootedChainPoint.Hom.chain (m j)).points_eq l).symm.trans
        (((RootedChainPoint.Hom.chain (t j ≫ (g j).1)).points_eq l).trans ?_)
      rw [hgo, hgm]
      refine (congrArg (fun i => testHom (φ ≫ (RootedChainPoint.Hom.chain (m j)).map) ≫
        a.1.chain.points i) (labelMap_comp (RootedChainPoint.Hom.chain (m j)).operation l)).trans ?_
      exact (congrArg (· ≫ _) (PuncturedDiscData.testHom_comp φ _)).trans (Category.assoc _ _ _)
  obtain ⟨h, ⟨ho, hm, hh⟩, hu⟩ := Factorisation.existsUnique_rootedHom hρ m hI
    (invertible_runDet_chainPoint (X := X) hH) (fun {_ _} g {_ _} h => exists_runPushMap hH g h)
    (fun Q _ _ _ e => (RunMul.exists_bijective_runCompositeMap hH Q e).imp fun _ e => e.2)
    (fun {_ _} g {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH g h₁ h₂ h₃ h h') (eqToHom a.2) φ hp
    (fun i => t i ≫ (g i).1) hgo hgm
  let ψ : a ⟶ (⟨B, rfl⟩ : (localFibre hL B.chain.operation).obj) :=
    ⟨h, IsHomLift.of_fac' _ _ _ a.2 rfl (ho.trans (by simp; rfl))⟩
  refine ⟨ψ, ⟨hm, fun i => Subtype.ext ?_⟩, fun ψ' ⟨hψ', hg'⟩ => Subtype.ext (hu ψ'.1
    ⟨fiber_map_fst p ψ', hψ', fun i => ?_⟩)⟩
  · exact ((existsUnique_transportMap p hlift hfac (f i) ψ).choose_spec.2 (g i).1
      ⟨Prod.ext (hψ i) ((hg i).trans (congrArg (imageMap (localTransport hL (f i))) hm.symm)),
        (hh i).symm⟩).symm
  · exact (existsUnique_transportMap p hlift hfac (f i) ψ').choose_spec.1.2.symm.trans
      (congrArg (fun g => t i ≫ g.1) (hg' i))

end SatakeTheory.LocalHecke

end
