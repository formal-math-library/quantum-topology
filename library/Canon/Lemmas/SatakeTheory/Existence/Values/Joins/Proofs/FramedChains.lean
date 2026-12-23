import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Chains over an operation with a frame

The chains with roots over an operation whose output is of Hecke kind with one cluster form a
prestack in groupoids together with their frames, sections of the first bundle on the disc.  It
moves along maps of operations that keep the first bundle.

## Main definitions

* `SatakeTheory.LocalHecke.framedChains`: the prestack.
* `SatakeTheory.LocalHecke.framedTransport`: transport along maps of operations.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (elementsPrestack elementsProj)
open LanglandsStatement.FactorisationOperation (colour)

noncomputable section

namespace SatakeTheory

/-- A map of operations conjugated by equalities keeps the start if it does. -/
theorem KeepsStart.conj {ρ ρ' σ σ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : KeepsStart f) (e : ρ' = ρ) (e' : σ = σ') : KeepsStart (eqToHom e ≫ f ≫ eqToHom e') := by
  subst e e'
  rwa [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Frames of a part do not depend on how a map is written. -/
theorem StartFrame.push_congr {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (s : StartFrame A) {f g : ChainPoint.Hom A B}
    (h : f = g) {hf : KeepsStart f.operation} {hg : KeepsStart g.operation} :
    s.push f hf = s.push g hg := by
  subst h
  rfl

namespace LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

omit [CharZero k] in
/-- Maps of chains over a map of operations that keeps the start keep it. -/
theorem keepsStart_of_isMapOver {f : ρ ⟶ σ} (hf : KeepsStart f)
    {a b : RootedChainPoint.{u, u + 1} k H X} {m : a ⟶ b}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) f m) :
    KeepsStart (RootedChainPoint.Hom.chain m).operation := by
  obtain ⟨ha, hb, _, e⟩ := hm
  rw [show (RootedChainPoint.Hom.chain m).operation = _ from congrArg Prod.fst e]
  exact hf.conj ha hb.symm

omit [CharZero k] in
/-- Maps of chains over one operation keep the start. -/
theorem keepsStart_of_fiber {a b : (localFibre hL ρ).obj} (φ : a ⟶ b)
    (h : (colour a.1.chain.operation).isHecke = true) :
    KeepsStart (RootedChainPoint.Hom.chain φ.1).operation := by
  rw [show (RootedChainPoint.Hom.chain φ.1).operation = _ from
    fiber_map_fst (RootedChainPoint.toBase k H X) φ]
  have := (keepsStart_id h).conj rfl (a.2.trans b.2.symm)
  rwa [eqToHom_refl, Category.id_comp, Category.id_comp] at this

variable (ρ) in
/-- **The frames of the chains over an operation.** -/
def chainFrames : (localFibre hL ρ).obj ⥤ Type u where
  obj a := StartFrame a.1.chain
  map φ := ↾fun s => s.push (RootedChainPoint.Hom.chain φ.1)
    (keepsStart_of_fiber hL φ s.isConnected.isHecke)
  map_id a := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact s.push_id (keepsStart_id s.isConnected.isHecke)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have h := keepsStart_of_fiber hL φ s.isConnected.isHecke
    exact (s.push_push (RootedChainPoint.Hom.chain φ.1) (RootedChainPoint.Hom.chain ψ.1) h
      (keepsStart_of_fiber hL ψ h.isHecke)
      (keepsStart_of_fiber hL (φ ≫ ψ) s.isConnected.isHecke)).symm

variable (ρ) in
/-- **The chains over an operation with a frame.** -/
@[reducible] def framedChains : ClassicalPrestack k :=
  elementsPrestack (localFibre hL ρ) (chainFrames hL ρ)

/-- Frames move along maps of operations that keep the start. -/
def chainFramesMap {f : ρ ⟶ σ} (hf : KeepsStart f) :
    chainFrames hL ρ ⟶ (localTransport hL f).toFunctor ⋙ chainFrames hL σ where
  app a := ↾fun s => s.push (RootedChainPoint.Hom.chain (transportHom
    (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) f a))
      (keepsStart_of_isMapOver hf
        (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) f a))
  naturality a b φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    let p := RootedChainPoint.toBase k H X
    have hlift := exists_isHomLift_of_leftFibrations hL
    let t := transportHom p hlift f
    have ht : ∀ c, KeepsStart (RootedChainPoint.Hom.chain (t c)).operation := fun c =>
      keepsStart_of_isMapOver hf (isMapOver_transportHom hlift f c)
    have h := keepsStart_of_fiber hL φ s.isConnected.isHecke
    have h' := keepsStart_of_fiber hL ((localTransport hL f).map φ) (ht a).isHecke
    have e : t a ≫ ((localTransport hL f).map φ).1 = φ.1 ≫ t b :=
      (existsUnique_transportMap p hlift
        (existsUnique_factor_of_leftFibrations hL) f φ).choose_spec.1.2
    refine (s.push_push (RootedChainPoint.Hom.chain φ.1) (RootedChainPoint.Hom.chain (t b)) h (ht b)
      ((keepsStart_comp_iff s.isConnected).2 ⟨h, ht b⟩)).trans ?_
    refine Eq.trans ?_ (s.push_push (RootedChainPoint.Hom.chain (t a)) (RootedChainPoint.Hom.chain
      ((localTransport hL f).map φ).1) (ht a) h'
      ((keepsStart_comp_iff s.isConnected).2 ⟨ht a, h'⟩)).symm
    exact s.push_congr (congrArg RootedChainPoint.Hom.chain e.symm)

/-- **Transport of chains with a frame** along maps of operations that keep the start. -/
def framedTransport {f : ρ ⟶ σ} (hf : KeepsStart f) :
    (framedChains hL ρ).toBasedCategory ⥤ᵇ (framedChains hL σ).toBasedCategory where
  toFunctor := CategoryOfElements.map (chainFramesMap hL hf) ⋙
    elementsBaseMap (localTransport hL f).toFunctor (chainFrames hL σ)
  w := congrArg (CategoryOfElements.π (chainFrames hL ρ) ⋙ ·) (localTransport hL f).w

end LocalHecke

end SatakeTheory
