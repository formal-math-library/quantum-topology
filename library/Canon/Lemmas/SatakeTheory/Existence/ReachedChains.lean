import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourChain
import Canon.Lemmas.LanglandsTheory.SegalLocal.SquareRoots
import Canon.Lemmas.SatakeTheory.Existence.ReachedSteps

/-!
# Chains over a part that come from the whole

Let the labels of a part of an operation go onto those of the whole, and let the Hecke inputs be
those of the part.  A chain with roots over the part whose points agree when their labels do in the
whole, and are disjoint for the clusters of the whole, comes from one over the whole.

## Main results

* `SatakeTheory.ReachesSteps.exists_chain`: the chain over the whole.
* `SatakeTheory.ReachesSteps.exists_rootedLift`: with roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsTheory
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.ReachesSteps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

/-- **Chains over the part at points that agree and are disjoint as those of the whole** come from
chains over the whole. -/
theorem exists_chain {ρ : FactorisationOperation.{w}} {Y : ChainPoint.{u, w} X (hopfGroup k H)}
    {f : ρ ⟶ Y.operation} (h : ReachesSteps f)
    (hf : ∀ i j, labelMap f i = labelMap f j → Y.points i = Y.points j)
    (hY : ∀ i j, ¬ (colour ρ).cluster (labelMap f i) (labelMap f j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (Y.points i).left) (𝟙 _) (Y.points j).left) :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H)) (eP : P.operation = ρ)
      (eA : P.algebra = Y.algebra) (c : P ⟶ Y), ChainPoint.Hom.operation c = eqToHom eP ≫ f ∧
        ChainPoint.Hom.map c = eqToHom eA := by
  let e := Function.surjInv h.surjective
  have he : ∀ l, labelMap f (e l) = l := Function.surjInv_eq h.surjective
  let x : Label ρ → (testScheme Y.algebra ⟶ X) := fun j => Y.points (e j)
  have hx : IsClusterDisjoint X (colour ρ) x := fun i j hij =>
    hY (e i) (e j) (by rwa [he, he])
  have hp : ∀ i, Y.points i = testHom (𝟙 Y.algebra) ≫ x (labelMap f i) := fun i => by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    exact hf _ _ (he _).symm
  by_cases hc : (colour ρ).isHecke = true
  · obtain ⟨P, eP, eA, c, hc, hm⟩ := exists_chain_after f (𝟙 _) hp hx hc (h.isHecke_eq.trans hc)
      h.surjective fun n i => (exists_cut_of_isCoveredByParts h.isCoveredByParts n i).elim id id
    exact ⟨P, eP, eA, c, hc, hm.trans (Category.comp_id _)⟩
  · obtain ⟨t⟩ : Nonempty (∀ n : ChainNode ρ, SchemeTorsor (hopfGroup k H)
        (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))) :=
      ⟨fun n => absurd n.isHecke hc⟩
    have hc' : ¬ (colour Y.operation).isHecke = true := fun h' => hc (h.isHecke_eq.symm.trans h')
    exact ⟨⟨ρ, Y.algebra, x, hx, t, fun {n _} _ => absurd n.isHecke hc,
        fun n => absurd n.isHecke hc, fun {n _ _} _ _ => absurd n.isHecke hc⟩, rfl, rfl,
      ⟨f, 𝟙 _, hp, fun n => absurd n.isHecke hc', fun {n} _ => absurd n.isHecke hc'⟩,
      (Category.id_comp f).symm, rfl⟩

section Roots

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ c : P.RunDet D₁ ⊗[P.algebra] P.RunDet D₂ →ₗ[P.algebra] P.RunDet D₃,
      Function.Bijective c ∧ ∀ a₁ a₂ a₃, P.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
  (hcomp : ∀ {P Q : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom P Q)
    {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
    ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
      ChainPoint.IsRunPushed f h₃ a₃ b₃ → P.IsRunComposite h a₁ a₂ a₃ →
        Q.IsRunComposite h' b₁ b₂ b₃)
  (hassoc : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H))
    {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation} (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂)
    (h : RootSet.IsSplit D₁₂ D₃ D) (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃)
    (h' : RootSet.IsSplit D₁ D₂₃ D) {a₁ a₂ a₃ a₁₂ a₂₃ a},
    P.IsRunComposite h₁₂ a₁ a₂ a₁₂ → P.IsRunComposite h a₁₂ a₃ a →
      P.IsRunComposite h₂₃ a₂ a₃ a₂₃ → P.IsRunComposite h' a₁ a₂₃ a)
  (hswap : ∀ (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
    P.IsRunComposite h a₁ a₂ a₃ → P.IsRunComposite h' a₂ a₁ a₃)

include hinv hpush hmul hcomp hassoc hswap in
/-- **Chains with roots over the part at points that agree and are disjoint as those of the whole**
come from those over the whole. -/
theorem exists_rootedLift {ρ : FactorisationOperation.{u + 1}}
    {Y : RootedChainPoint.{u, u + 1} k H X} {f : ρ ⟶ Y.chain.operation} (h : ReachesSteps f)
    (hf : ∀ i j, labelMap f i = labelMap f j → Y.chain.points i = Y.chain.points j)
    (hY : ∀ i j, ¬ (colour ρ).cluster (labelMap f i) (labelMap f j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (Y.chain.points i).left) (𝟙 _)
        (Y.chain.points j).left) :
    ∃ (W : RootedChainPoint.{u, u + 1} k H X) (φ : W ⟶ Y) (eW : W.chain.operation = ρ)
      (aW : W.chain.algebra = Y.chain.algebra),
      (RootedChainPoint.Hom.chain φ).operation = eqToHom eW ≫ f ∧
        (RootedChainPoint.Hom.chain φ).map = eqToHom aW := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨P, eP, aP, c, hc, hm⟩ := h.exists_chain hf hY
  have : IsIso (ChainPoint.Hom.map c) := hm ▸ inferInstance
  have hid : IsIso (RootedChainPoint.Hom.chain (𝟙 Y)).map := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨W, i, φ, -, ⟨eW, hiW⟩, ⟨aW, hiA⟩, hφ, -, -⟩ := exists_roots_of_square hinv hpush hmul
    hcomp hassoc hswap h.isGluingSquare
    (fun G hG => (RootSet.isComap_id_iff.1 (RootSet.isComap_comap (𝟙 _) G)).symm ▸ hG)
    (𝟙 Y) (𝟙 Y) P c c eP rfl rfl rfl (by simp; rfl) (by simp; rfl) (by simpa using hc)
    (by simpa using hc) this this hid hid rfl
  refine ⟨W, φ, eW.trans eP, aW.trans aP, ?_, ?_⟩
  · rw [hφ]
    show i.operation ≫ ChainPoint.Hom.operation c = _
    rw [hiW, hc, eqToHom_trans_assoc]
  · rw [hφ]
    show i.map ≫ ChainPoint.Hom.map c = _
    rw [hiA, hm, eqToHom_trans]

end Roots

end SatakeTheory.ReachesSteps

end
