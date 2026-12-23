import Canon.Lemmas.SatakeTheory.LocalHecke.NodePush
import Canon.Lemmas.SatakeTheory.LocalHecke.StepRoots

/-!
# Morphisms of chains with one step and a root

A morphism of chains with one step and a root is the same as maps of the bundles before and after
the step that come with one off the points, and a map of the roots that squares to the map of
relative determinants.

## Main results

* `SatakeTheory.LocalHecke.exists_stepHom`, `SatakeTheory.LocalHecke.stepHom_ext`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation (heckeInputs labelMap)
open scoped TensorProduct

namespace SatakeTheory.LocalHecke

/-- The node before a run, around its labels. -/
abbrev startNode {ρ : FactorisationOperation.{w}} (D : RootSet ρ) : ChainNode ρ :=
  D.before.around D.labels

/-- The node after a run, around its labels. -/
abbrev endNode {ρ : FactorisationOperation.{w}} (D : RootSet ρ) : ChainNode ρ :=
  D.after.around D.labels

/-- The node after a run, off its labels. -/
abbrev offNode {ρ : FactorisationOperation.{w}} (D : RootSet ρ) : ChainNode ρ :=
  D.after.offPoints D.labels

/-- The node before a run restricts to the one off its points. -/
theorem startNode_le {ρ : FactorisationOperation.{w}} (D : RootSet ρ) : startNode D ≤ offNode D :=
  D.agreesOff_before_after.around_le

/-- The node after a run restricts to the one off its points. -/
theorem endNode_le {ρ : FactorisationOperation.{w}} (D : RootSet ρ) : endNode D ≤ offNode D :=
  D.after.around_le_offPoints D.labels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A B : RootedChainPoint.{u, w} k H X}
  (hA : (heckeInputs A.chain.operation).Subsingleton)
  (hB : (heckeInputs B.chain.operation).Subsingleton)
  {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
  {o : A.chain.operation ⟶ B.chain.operation} {φ : A.chain.algebra ⟶ B.chain.algebra}
  (hp : ∀ i, B.chain.points i = testHom φ ≫ A.chain.points (labelMap o i))
  {d : A.chain.discOn D.labels ⟶ B.chain.discOn E.labels} (hd : d.map = φ)
  {d' : (offNode D).disc A.chain.points ⟶ (offNode E).disc B.chain.points} (hd' : d'.map = φ)
  (t₀ : SchemeTorsor.MapOver (functionsTestHom X d) (B.chain.torsor (startNode E))
    (A.chain.torsor (startNode D)))
  (t₁ : SchemeTorsor.MapOver (functionsTestHom X d) (B.chain.torsor (endNode E))
    (A.chain.torsor (endNode D)))
  (t : SchemeTorsor.MapOver (functionsTestHom X d') (B.chain.torsor (offNode E))
    (A.chain.torsor (offNode D)))
  (e₀ : t.hom ≫ (A.chain.restrict (startNode_le D)).hom =
    (B.chain.restrict (startNode_le E)).hom ≫ t₀.hom)
  (e₁ : t.hom ≫ (A.chain.restrict (endNode_le D)).hom =
    (B.chain.restrict (endNode_le E)).hom ≫ t₁.hom)
  (r : A.root D →ₛₗ[φ.hom.toRingHom] B.root E)
  (hr : Submodule.span B.chain.algebra (Set.range r) = ⊤)
  (hsq : ∀ x y, RelativeDet.IsPushedBy (DiscSections.pullbackₛₗ d t₀)
    (DiscSections.pullbackₛₗ d t₁) (A.square D (x ⊗ₜ y)).1 (B.square E (r x ⊗ₜ r y)).1)

include hA hB hp hd hd' e₀ e₁ hr hsq

/-- **Maps at a step are those of a morphism** of chains with one step and a root. -/
theorem exists_stepHom (h : RootSet.IsComap o D E) :
    ∃ (f : A ⟶ B) (ho : f.chain.operation = o) (hf : f.chain.map = φ),
      nodePush f.chain (n := startNode D) (n' := startNode E)
          (h.before_le_lift.trans (ho ▸ le_rfl)) d (hd.trans hf.symm) = t₀ ∧
        nodePush f.chain (n := endNode D) (n' := endNode E)
            (h.after_le_lift.trans (ho ▸ le_rfl)) d (hd.trans hf.symm) = t₁ ∧
          ∀ (h' : RootSet.IsComap f.chain.operation D E) x, f.root h' x = r x := by
  have hoff : offNode D ≤ (offNode E).lift o :=
    offPoints_le hA D (h.before_le_lift.trans (ChainNode.lift_monotone o (startNode_le E)))
      (h.after_le_lift.trans (ChainNode.lift_monotone o (endNode_le E)))
  obtain ⟨f, rfl, rfl, h₀, h₁⟩ := exists_chainHom (A := A.chain) (B := B.chain) hp
    (N₀ := startNode D) (N₁ := endNode D) (M₀ := startNode E) (M₁ := endNode E)
    h.before_le_lift h.after_le_lift hoff (startNode_le D) (endNode_le D) (startNode_le E)
    (endNode_le E) (before_le_or_after_le hB E) (fun n => offPoints_le hB E) (d₀ := d) hd
    (d₁ := d) hd hd' t₀ t₁ t e₀ e₁
  obtain rfl : d = ChainPoint.pushDiscHom f h.before_le_lift.1 := PuncturedDiscData.Hom.ext hd
  obtain ⟨m, rfl, hm⟩ := exists_rootedHom hA hB f h r hr (by
    subst h₀ h₁
    exact hsq)
  exact ⟨m, rfl, rfl, h₀, h₁, hm⟩

omit hp hd hd' e₀ e₁ hr hsq

/-- **A morphism is determined at the step** and on the roots. -/
theorem stepHom_ext {f g : A ⟶ B} (ho : f.chain.operation = g.chain.operation)
    (hm : f.chain.map = g.chain.map) (h : RootSet.IsComap f.chain.operation D E)
    {hd : d.map = f.chain.map}
    (e₀ : (nodePush f.chain (n := startNode D) (n' := startNode E) h.before_le_lift d hd).hom =
      (nodePush g.chain (n := startNode D) (n' := startNode E)
        (h.before_le_lift.trans (ho ▸ le_rfl)) d (hd.trans hm)).hom)
    (e₁ : (nodePush f.chain (n := endNode D) (n' := endNode E) h.after_le_lift d hd).hom =
      (nodePush g.chain (n := endNode D) (n' := endNode E)
        (h.after_le_lift.trans (ho ▸ le_rfl)) d (hd.trans hm)).hom)
    (er : ∀ (h : RootSet.IsComap f.chain.operation D E)
      (h' : RootSet.IsComap g.chain.operation D E) (x : A.root D), f.root h x = g.root h' x) :
    f = g :=
  rootedHom_ext hA hB (chainHom_ext ho hm (before_le_or_after_le hB E) _ _ e₀ e₁) er

end SatakeTheory.LocalHecke

end
