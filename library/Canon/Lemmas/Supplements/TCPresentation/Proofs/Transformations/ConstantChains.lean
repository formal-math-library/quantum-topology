/-
Transformations of constant chains over the product with a point.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Relative
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Chains
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.Cylinders

/-!
# Transformations of constant chains

Diagrams of chains of length zero are diagrams of 1-cells, also over the product of a simplicial set
with a point, and transformations between these diagrams give transformations of the diagrams of
chains.

## Main definitions and results

* `Supplements.lowDiagram`, `Supplements.comap_fst_lowDiagram`: the diagram of 1-cells.
* `Supplements.highTrans`: the transformation of diagrams of chains.
* `Supplements.exists_restrictMap_highTrans_iso`: its restrictions to parts of the shape.
-/

universe u v v' v''

noncomputable section

open CategoryTheory Simplicial Bicategory Published2.DuskinNerve
open MonoidalCategoryStruct (tensorObj)
open CartesianMonoidalCategory (fst)
open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictMap restrictFunctor)

namespace Supplements

section Constant

variable {B : Type v} [Bicategory.{v', v''} B] {A : SSet.{u}}

/-- The diagram of 1-cells at the point, of a diagram over the product with a point. -/
abbrev lowDiagram (D : Diagram (tensorObj A (Δ[0] : SSet.{u})) (Chains B ⦋0⦌)) :
    Diagrams A B :=
  ⟨Chains.eval 0 (D.comap (inclAt A (SSet.stdSimplex.obj₀Equiv.symm 0)))⟩

/-- A diagram over the product with a point is that of its restriction to the point. -/
theorem comap_fst_lowDiagram (D : Diagram (tensorObj A (Δ[0] : SSet.{u})) (Chains B ⦋0⦌)) :
    (Chains.constDiagram ⦋0⦌ (lowDiagram D).as).comap (fst A Δ[0]) = D := by
  have h : fst A (Δ[0] : SSet.{u}) ≫ inclAt A (SSet.stdSimplex.obj₀Equiv.symm 0) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [inclAt])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (congrArg (fun H => Diagram.comap (fst A Δ[0]) H) (constDiagram_eval _)).trans ?_
  exact congrArg (fun φ => Diagram.comap φ D) h

end Constant

section Transformations

variable {B : Type v} [Bicategory.{v', v''} B] {A A' : SSet.{u}} {X Y : Diagrams A B}
  {l : SimplexCategory}

variable (l) in
/-- The transformation of constant chains of a transformation of diagrams. -/
abbrev constTrans (ψ : X ⟶ Y) : Chains.constObj l X ⟶ Chains.constObj l Y :=
  Chains.ofChain ((Functor.const _).obj ψ)

/-- The transformation of constant chains of an equality is that of an equality. -/
theorem nonempty_constTrans_eqToHom_iso (h : X = Y) :
    Nonempty (constTrans l (eqToHom h) ≅ eqToHom (congrArg (Chains.constObj l) h)) := by
  subst h
  refine ⟨Diagrams.isoMk (fun x => NatIso.ofComponents (fun _ => Iso.refl (𝟙 (X.as.obj x)))
    fun _ => rfl) fun {x y} E => NatTrans.ext (funext fun i => ?_)⟩
  have e : X.as.map E ◁ 𝟙 (𝟙 (X.as.obj y)) ≫ (Diagrams.Trans.naturality (𝟙 X) E).hom =
      (Diagrams.Trans.naturality (𝟙 X) E).hom ≫ 𝟙 (𝟙 (X.as.obj x)) ▷ X.as.map E := by
    rw [Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact e

/-- The restriction of an equality of diagrams. -/
theorem restrictMap_eqToHom (g : A' ⟶ A) (h : X = Y) :
    restrictMap g (eqToHom h) = eqToHom (congrArg (restrictObj g) h) := by
  subst h
  rfl

/-- The transformation of constant chains over the product with a point. -/
abbrev highTrans (ψ : X ⟶ Y) : restrictObj (fst A (Δ[0] : SSet.{u})) (Chains.constObj ⦋0⦌ X) ⟶
    restrictObj (fst A (Δ[0] : SSet.{u})) (Chains.constObj ⦋0⦌ Y) :=
  restrictMap (fst A (Δ[0] : SSet.{u})) (constTrans ⦋0⦌ ψ)

/-- If a transformation is an identity over a part of the shape, up to isomorphism, then so is that
over the product with a point. -/
theorem exists_restrictMap_highTrans_iso {g : A' ⟶ A}
    {g₀ : tensorObj A' (Δ[0] : SSet.{u}) ⟶ tensorObj A (Δ[0] : SSet.{u})}
    (hg : g₀ ≫ fst A Δ[0] = fst A' Δ[0] ≫ g) {ψ : X ⟶ Y}
    (h : ∃ h, Nonempty (restrictMap g ψ ≅ eqToHom h)) :
    ∃ h, Nonempty (restrictMap g₀ (highTrans ψ) ≅ eqToHom h) := by
  obtain ⟨h, ⟨α⟩⟩ := h
  obtain ⟨β⟩ := nonempty_constTrans_eqToHom_iso (l := ⦋0⦌) h
  have key : ∀ φ : tensorObj A' (Δ[0] : SSet.{u}) ⟶ A, φ = fst _ _ ≫ g →
      ∃ h, Nonempty (restrictMap φ (constTrans ⦋0⦌ ψ) ≅ eqToHom h) := by
    rintro _ rfl
    exact ⟨_, ⟨(restrictFunctor (fst A' Δ[0]) _ _).mapIso ((Chains.ofChainFunctor ⦋0⦌ _ _).mapIso
      ((Functor.const _).mapIso α) ≪≫ β) ≪≫ eqToIso (restrictMap_eqToHom _ _)⟩⟩
  exact key _ hg

end Transformations

end Supplements
