import Canon.Lemmas.SatakeTheory.Existence.Framed.KeptFrames
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.TorsorSections
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Frames of chains over an operation without order

Over an operation whose output is of Hecke kind and none of whose steps precedes another the chains
have frames, the sections of their first bundle on the disc.  These frames move along maps of such
operations.

## Main definitions and results

* `SatakeTheory.IsParallel`: operations without order.
* `SatakeTheory.LocalHecke.firstFrames`: the functor of frames.
* `SatakeTheory.LocalHecke.firstFramesMap`: frames of parts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint

namespace SatakeTheory

/-- The output is of Hecke kind and no step precedes another. -/
structure IsParallel (ρ : FactorisationOperation.{u + 1}) : Prop where
  isHecke : (colour ρ).isHecke = true
  not_precedes (a b : Fin ρ.src.index.card) : ¬ Precedes ρ a b

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Chains

variable {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)}

variable (A) in
/-- The frames of a chain: the sections of its first bundle on the disc. -/
@[reducible] def FirstFrame (hA : (colour A.operation).isHecke = true) : Type u :=
  TorsorSection (A.torsor ((startNode hA).around Set.univ))

/-- The frame of a part. -/
@[reducible] def pushFirstFrame (f : ChainPoint.Hom A B) (hA : IsParallel A.operation)
    (hB : (colour B.operation).isHecke = true) : FirstFrame A hA.isHecke → FirstFrame B hB :=
  pullSection (pushTorsor f (start_le_lift hA.isHecke hB hA.not_precedes f.operation))

/-- **The frames of a part with all labels** are those of the whole, over an isomorphism of
algebras. -/
theorem bijective_pushFirstFrame_of_surjective (f : ChainPoint.Hom A B) [IsIso f.map]
    (hf : Function.Surjective (labelMap f.operation)) (hA : IsParallel A.operation)
    (hB : (colour B.operation).isHecke = true) : Function.Bijective (pushFirstFrame f hA hB) :=
  have := isIso_pushDiscHom f hf
  bijective_pullSection _

variable [Algebra.FiniteType k H]

theorem pushFirstFrame_id (hA : IsParallel A.operation) (s : FirstFrame A hA.isHecke) :
    pushFirstFrame (ChainPoint.Hom.id A) hA hA.isHecke s = s := by
  refine pullSection_eq_iff.2 ?_
  rw [pushTorsor_id, Category.comp_id]
  refine ((congrArg (· ≫ s.1) ?_).trans (Category.id_comp _)).symm
  refine (functionsTestHom_congr (g := 𝟙 _) rfl).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

theorem pushFirstFrame_pushFirstFrame (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
    (hA : IsParallel A.operation) (hB : IsParallel B.operation)
    (hC : (colour C.operation).isHecke = true) (s : FirstFrame A hA.isHecke) :
    pushFirstFrame g hB hC (pushFirstFrame f hA hB.isHecke s) =
      pushFirstFrame (ChainPoint.Hom.comp f g) hA hC s :=
  pullSection_pullSection (functionsTestHom_comp _ _ _ rfl) (pushTorsor_comp f g _ _ _) s

omit [Algebra.FiniteType k H] in
theorem pushFirstFrame_congr {f g : ChainPoint.Hom A B} (h : f = g) (hA : IsParallel A.operation)
    (hB : (colour B.operation).isHecke = true) :
    pushFirstFrame f hA hB = pushFirstFrame g hA hB := by
  rw [h]

end Chains

namespace LocalHecke

variable [Algebra.FiniteType k H]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ)

include hρ in
theorem isParallel_of_fibre (a : (localFibre hL ρ).obj) : IsParallel a.1.chain.operation :=
  (congrArg IsParallel a.2).mpr hρ

/-- **The frames of the chains** over an operation without order. -/
def firstFrames : (localFibre hL ρ).obj ⥤ Type u where
  obj a := FirstFrame a.1.chain (isParallel_of_fibre hL hρ a).isHecke
  map {a b} φ := ↾pushFirstFrame (RootedChainPoint.Hom.chain φ.1) (isParallel_of_fibre hL hρ a)
    (isParallel_of_fibre hL hρ b).isHecke
  map_id a := ConcreteCategory.hom_ext _ _ (pushFirstFrame_id (isParallel_of_fibre hL hρ a))
  map_comp {a b c} φ ψ := ConcreteCategory.hom_ext _ _ fun s =>
    (pushFirstFrame_pushFirstFrame (RootedChainPoint.Hom.chain φ.1) (RootedChainPoint.Hom.chain ψ.1)
      (isParallel_of_fibre hL hρ a) (isParallel_of_fibre hL hρ b)
      (isParallel_of_fibre hL hρ c).isHecke s).symm

/-- **Frames of parts.** -/
def firstFramesMap (f : ρ ⟶ σ) :
    firstFrames hL hρ ⟶ (localTransport hL f).toFunctor ⋙ firstFrames hL hσ where
  app a := ↾pushFirstFrame (RootedChainPoint.Hom.chain (transportHom
    (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) f a))
      (isParallel_of_fibre hL hρ a)
      (isParallel_of_fibre hL hσ ((localTransport hL f).obj a)).isHecke
  naturality a b φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    let p := RootedChainPoint.toBase k H X
    have hlift := exists_isHomLift_of_leftFibrations hL
    let t := transportHom p hlift f
    have e : t a ≫ ((localTransport hL f).map φ).1 = φ.1 ≫ t b :=
      (existsUnique_transportMap p hlift
        (existsUnique_factor_of_leftFibrations hL) f φ).choose_spec.1.2
    have ha := isParallel_of_fibre hL hρ a
    have hb := isParallel_of_fibre hL hσ ((localTransport hL f).obj b)
    refine (pushFirstFrame_pushFirstFrame _ _ ha (isParallel_of_fibre hL hρ b) hb.isHecke s).trans
      (Eq.trans ?_ (pushFirstFrame_pushFirstFrame _ _ ha
        (isParallel_of_fibre hL hσ ((localTransport hL f).obj a)) hb.isHecke s).symm)
    exact congrFun (pushFirstFrame_congr (congrArg RootedChainPoint.Hom.chain e.symm) ha _) s

end LocalHecke

end SatakeTheory
