import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.SatakeTheory.DisjointAction.ChainLift

/-!
# Backward lifts of chains at points that are disjoint for the whole

Chains with roots over a part with the labels and Hecke inputs of the whole, at points that are
disjoint for the clusters of the whole, are the ends of maps over the map of operations through
which all such maps factor uniquely.

## Main results

* `SatakeTheory.KeepsSteps.exists_backLift`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.Hecke
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.KeepsSteps

section Maps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} {A B : RootedChainPoint.{u, u + 1} k H X}
  {φ : A ⟶ B}

/-- A map over a map of operations that fixes the algebra is a lift of it. -/
theorem isHomLift_of_isMapOver (h : IsMapOver (RootedChainPoint.toBase k H X) f φ)
    {R : CommAlgCat.{u} k} (hR : B.chain.algebra = R) :
    (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom f (𝟙 R)) φ := by
  obtain ⟨ha, hb, h, e⟩ := h
  exact isHomLift_of_eq ha hb (h.trans hR) hR (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- A lift is a map over the map of operations. -/
theorem isMapOver_of_isHomLift {R : CommAlgCat.{u} k}
    (h : (RootedChainPoint.toBase k H X).IsHomLift (Prod.mkHom f (𝟙 R)) φ) :
    IsMapOver (RootedChainPoint.toBase k H X) f φ := by
  obtain ⟨ha, hb, aA, aB, ho, hm⟩ := exists_eq_of_isHomLift h
  exact ⟨ha, hb, aA.trans aB.symm, Prod.ext ho hm⟩

end Maps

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
/-- **Backward lifts**: chains with roots over the part, at points that are disjoint for the
clusters of the whole. -/
theorem exists_backLift {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} (h : KeepsSteps f)
    (b : RootedChainPoint.{u, u + 1} k H X) (hb : b.chain.operation = σ)
    (hd : ∀ i j, ¬ (colour ρ).cluster (labelMap (f ≫ eqToHom hb.symm) i)
        (labelMap (f ≫ eqToHom hb.symm) j) →
      LiesOffGraphs (fun _ : PUnit.{1} => (b.chain.points i).left) (𝟙 _)
        (b.chain.points j).left) :
    ∃ (a : RootedChainPoint.{u, u + 1} k H X) (m : a ⟶ b),
      IsMapOver (RootedChainPoint.toBase k H X) f m ∧
        ∀ (a' : RootedChainPoint.{u, u + 1} k H X) (g : a' ⟶ b),
          IsMapOver (RootedChainPoint.toBase k H X) f g →
            ∃! χ : a' ⟶ a, IsMapOver (RootedChainPoint.toBase k H X) (𝟙 ρ) χ ∧ χ ≫ m = g := by
  subst hb
  simp only [eqToHom_refl, Category.comp_id] at hd
  obtain ⟨a, m, ea, aa, ho, hm⟩ := h.exists_rootedLift hinv hpush hmul hcomp hassoc hswap hd
  have hm' : IsMapOver (RootedChainPoint.toBase k H X) f m :=
    ⟨ea, rfl, aa, Prod.ext (ho.trans (by simp)) hm⟩
  refine ⟨a, m, hm', fun a' g hg => ?_⟩
  have hid : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 b.chain.operation) (𝟙 b.chain.algebra)) (𝟙 b) :=
    isHomLift_of_isMapOver ⟨rfl, rfl, rfl, Prod.ext (by simp; rfl) rfl⟩ rfl
  have hmR := isHomLift_of_isMapOver hm' rfl
  have hgR := isHomLift_of_isMapOver hg rfl
  obtain ⟨χ, ⟨h₁, h₂, -⟩, hu⟩ := existsUnique_hom_of_square hinv hpush
    (fun P {_ _ _} h => (hmul P h).imp fun _ h => h.2) hcomp h.isGluingSquare m m (𝟙 b) (𝟙 b) g g
    hmR hmR hid hid rfl hgR hgR rfl
  exact ⟨χ, ⟨isMapOver_of_isHomLift h₁, h₂⟩, fun χ' ⟨h₁', h₂'⟩ =>
    hu χ' ⟨isHomLift_of_isMapOver h₁' aa, h₂', h₂'⟩⟩

end SatakeTheory.KeepsSteps

end
