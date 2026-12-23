import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.MainEquivalence.Families.PairedChains

/-!
# Pairs of chains over the module

Objects of a collage are paired with objects of another category that agree on the first side.  Over
an operation that no object of the second side lies over, the pairs are the objects of the collage.
For chains this is so when the output is the module: then all chains are chains on the curve.

## Main results

* `SatakeTheory.MainEquivalence.PairedChain.isEquivalence_toFirst`: pairs over an operation of the
  first side alone.
* `SatakeTheory.MainEquivalence.toBase_right_ne`: operations with the module as output are such.
-/

universe u

open CategoryTheory LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Sides

open PairedChain

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {M N D : Type (u + 1)} [Category.{u} M] [Category.{u} N] [Category.{u} D]
  {P : Mᵒᵖ ⥤ N ⥤ Type u} {p : Collage P ⥤ B × CommAlgCat.{u} k} {r : D ⥤ B × CommAlgCat.{u} k}
  {J : M ⥤ D} (h : J ⋙ r = Collage.inclLeft ⋙ p)
  (hlift : ∀ (a : PairedChain h) {d : B × CommAlgCat.{u} k} (f : (toFirst h ⋙ p).obj a ⟶ d),
    ∃ (b : PairedChain h) (φ : a ⟶ b), (toFirst h ⋙ p).IsHomLift f φ)
  (hfac : ∀ {a b c : PairedChain h} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (toFirst h ⋙ p).obj b ⟶ (toFirst h ⋙ p).obj c),
    (toFirst h ⋙ p).map φ ≫ w = (toFirst h ⋙ p).map g →
      ∃! χ : b ⟶ c, (toFirst h ⋙ p).map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : Collage P) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : Collage P) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac' : ∀ {a b c : Collage P} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

/-- **Over an operation of the first side alone** the pairs are the objects of the collage. -/
theorem PairedChain.isEquivalence_toFirst {ρ : B} (hρ : ∀ n : N, (p.obj (.right n)).1 ≠ ρ)
    (R : CommAlgCat.{u} k) : (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (fibreFunctor (toFirst h) (𝟭 B) rfl hlift hfac hlift' hfac' ρ) R)).IsEquivalence := by
  have : (fibreFunctor (toFirst h) (𝟭 B) rfl hlift hfac hlift' hfac' ρ).toFunctor.Full :=
    ⟨fun {a b} f => by
      obtain ⟨a | a, ha⟩ := a
      · obtain ⟨b | b, hb⟩ := b
        · have : (p ⋙ CategoryTheory.Prod.fst _ _).IsHomLift (𝟙 ρ) f.1 := f.2
          exact ⟨⟨f.1, IsHomLift.of_fac' _ _ _ ha hb
            (IsHomLift.fac' (p ⋙ CategoryTheory.Prod.fst _ _) (𝟙 ρ) f.1)⟩, rfl⟩
        · exact (hρ _ hb).elim
      · exact (hρ _ ha).elim⟩
  have : (fibreFunctor (toFirst h) (𝟭 B) rfl hlift hfac hlift' hfac' ρ).toFunctor.Faithful :=
    ⟨fun {a b f g} e => by
      obtain ⟨a | a, ha⟩ := a
      · obtain ⟨b | b, hb⟩ := b
        · have e' := congrArg Subtype.val e
          exact Subtype.ext e'
        · exact (hρ _ hb).elim
      · exact (hρ _ ha).elim⟩
  refine LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful _ (fun y => ?_) R
  obtain ⟨y | y, hy⟩ := y
  · exact ⟨⟨Collage.left y, hy⟩, 𝟙 _, IsHomLift.id rfl⟩
  · exact (hρ _ hy).elim

end Sides

section Module

open AlgebraicGeometry ClassicalLanglands LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- Chains of other outputs do not lie over an operation with the module as output. -/
theorem toBase_right_ne {ρ : HeckeOperation.{u}}
    (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt) (n) :
    ((HeckeChain.toBase χ hχ).obj (.right n)).1 ≠ ρ := by
  obtain ⟨s, t, f, r⟩ := ρ
  change r = ModuleOperation.modulePosition t at hρ
  subst hρ
  intro h
  obtain B | B := n
  · exact (isEmpty_colour_to_module B.operation ⟨s, t, f⟩).false (eqToHom h)
  · exact (isEmpty_scalar_to_module B.1 ⟨s, t, f⟩).false (eqToHom h)

end Module

end SatakeTheory.MainEquivalence

end
