import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DiscVectors

/-!
# The label at which a colour acts, on its disc

A Hecke colour with one label acts on the module at one of its labels: the chain on the disc of the colour has its label there.

## Main results

* `SatakeTheory.Tori.exists_label_eq`
* `SatakeTheory.Tori.exists_map_crossDisc`
* `SatakeTheory.Tori.isMapOver_toColourDisc`
* `SatakeTheory.Tori.labelMap_of_heq`
* `SatakeTheory.Tori.labelMap_toActing`
* `SatakeTheory.Tori.operation_crossDisc`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open LanglandsStatement.FactorisationOperation (Label)
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.Tori

variable {s : ℕ} {e : Fin 1 → Fin s}

/-- The label of the colour of an action. -/
theorem labelMap_toActing : CrossMap.labelMap (toActing.{u} e) = e :=
  Option.some_injective _ (CrossMap.act_post (toActing.{u} e)).symm

/-- **The disc of the colour sees the point at its label.** -/
theorem labelMap_of_heq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (a : (curveFibre X G (mapOperation (colourAction.{u + 1} 0 e))).obj)
    {B : ColourChain.{u, u + 1} X G} (x : CrossChain a.1 B)
    (hB : B.operation = actingColour.{u} s) (hx : HEq x.operation (toActing.{u} e)) (i) :
    x.operation.labelMap i = labelAt a (e 0) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  obtain ⟨o, φ, hpts, res, hnat⟩ := x
  dsimp only at hx i ⊢
  revert o
  change ρ = _ at hA
  subst hA
  intro o hpts res hnat hx
  obtain rfl := eq_of_heq hx
  have key : ∀ {ρ : ModuleOperation.{u + 1}} (i : Fin ρ.tgt.size) (h : ρ = ρ),
      ModuleOperation.labelMap (eqToHom h) i = i := fun i h =>
    congrArg (fun f => ModuleOperation.labelMap f i) (eqToHom_refl _ h)
  exact (congrFun labelMap_toActing i).trans
    ((congrArg e (Subsingleton.elim (α := Fin 1) _ _)).trans
      (key (ρ := mapOperation (colourAction.{u + 1} 0 e)) (e 0) rfl).symm)

section Disc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The restriction of a chain to the disc of its colour lies over that of the operations. -/
theorem isMapOver_toColourDisc (a : (actionFibre L e).obj) :
    IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e) (toColourDisc hG a) := by
  have key : ∀ {c d d' : HeckeChain χ hχ} {m : c ⟶ d} (h : d = d'),
      IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e) m →
        IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e) (m ≫ eqToHom h) := by
    rintro c d _ m rfl h
    rwa [eqToHom_refl, Category.comp_id]
  exact key _ (isMapOver_transportHom _ _ _)

/-- Its map of algebras is an equality. -/
theorem exists_map_crossDisc (a : (actionFibre L e).obj) :
    ∃ h, (crossDisc hG a).chain.map = eqToHom h := by
  obtain ⟨_, _, h, hm⟩ := isMapOver_toColourDisc hG a
  exact ⟨h, congrArg Prod.snd hm⟩

/-- Its map of operations is that of the colour. -/
theorem operation_crossDisc (a : (actionFibre L e).obj) :
    (colourDisc hG a).operation = actingColour.{u} s ∧
      HEq (crossDisc hG a).chain.operation (toActing.{u} e) := by
  obtain ⟨_, h, _, hm⟩ := isMapOver_toColourDisc hG a
  exact ⟨colourOperation_whole_injective h, (heq_of_eq (congrArg Prod.fst hm)).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))⟩

end Disc

/-- Labels of a chain are those of its operation. -/
theorem exists_label_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (B : ColourChain.{u, u + 1} X G) (i : Label B.chain.operation) : ∃ j, B.label j = i := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e'
  subst e'
  exact ⟨i, rfl⟩

end SatakeTheory.Tori
