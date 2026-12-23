import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.StepRoots
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# The disc of the colour of an action

One Hecke colour acts by one step, so its disc has two bundles and one run.  A chain on the curve
over the action that maps to a chain with roots on the disc has roots, with a given one at its
start.

## Main results

* `SatakeTheory.CoarseFunctor.lift_actionNodes`: the bundles on the disc and on the curve.
* `SatakeTheory.CoarseFunctor.exists_rooted_action`: the roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

variable {s : ℕ} {e : Fin 1 → Fin s}

/-- The disc of the colour has two bundles. -/
theorem aroundAll_eq_or_eq {ρ : FactorisationOperation.{u + 1}}
    (hρ : ρ = ColourOperation.toFactorisation.obj (actingColour.{u} s))
    (h : (FactorisationOperation.colour ρ).isHecke = true) (c : ChainNode ρ) :
    aroundAll c ∅ = aroundAll (ChainPoint.startNode h) ∅ ∨
      aroundAll c ∅ = aroundAll (ChainPoint.endNode h) ∅ := by
  subst hρ
  rcases c.inputs.eq_empty_or_nonempty with hc | ⟨a, ha⟩
  · exact Or.inl (ChainNode.ext rfl rfl hc)
  · refine Or.inr (ChainNode.ext rfl rfl (c.inputs_subset.antisymm fun b _ => ?_))
    exact (Subsingleton.elim (α := Fin 1) a b) ▸ ha

section Nodes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {B : ColourChain.{u, u + 1} X G}
  (hB : B.operation = actingColour.{u} s)

include hB

/-- **The bundles on the disc** are those at the start and at the end of the curve, and they agree
off the labels of the action. -/
theorem lift_actionNodes {o : CrossMap (mapOperation (colourAction.{u + 1} 0 e)) B.operation}
    (ho : HEq o (toActing.{u} e))
    (h : (FactorisationOperation.colour B.chain.operation).isHecke = true) :
    o.lift (B.node (aroundAll (ChainPoint.startNode h) ∅)) = (GlobalCut.start _).1 ∧
      o.lift (B.node (aroundAll (ChainPoint.endNode h) ∅)) = (finish _).1 ∧
        o.lift (B.node (topNode h)) = HeckeKernel.offNode (actionLabels.{u} e) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain rfl := eq_of_heq ho
  obtain ⟨h₀, h₁⟩ := lift_toActing (e := e) h
  have hi : (CrossMap.lift (toActing.{u} e) (topNode h)).inputs = ∅ :=
    congrArg GlobalNode.inputs h₀
  refine ⟨h₀, h₁, GlobalNode.ext hi (Set.ext fun j => ?_)⟩
  change j ∈ CrossMap.labelMap (toActing.{u} e) '' Set.univ ↔ j ∈ Set.range (actionLabels.{u} e)
  rw [labelMap_toActing]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨⟨i⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i.down, Set.mem_univ _, hi⟩⟩

/-- The disc of the colour has one run, between the start and the end of the curve. -/
theorem exists_run (a : (curveFibre X G (mapOperation (colourAction.{u + 1} 0 e))).obj)
    (x : CrossChain a.1 B) (hx : HEq x.operation (toActing.{u} e)) :
    ∃ D : RootSet B.chain.operation, (∀ D', D' = D) ∧
      x.cut D.before rfl = cutAt a (GlobalCut.start _) ∧
        x.cut D.after rfl = cutAt a (finish _) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  obtain ⟨o, φ, hpts, res, hnat⟩ := x
  dsimp only at hx ⊢
  revert o
  change ρ = _ at hA
  subst hA
  intro o hpts res hnat hx
  obtain rfl := eq_of_heq hx
  obtain ⟨h₀, h₁⟩ := lift_toActing (e := e) rfl
  have hu : ∀ a, a ∈ FactorisationOperation.heckeInputs
      (ColourOperation.toFactorisation.obj (actingColour.{u} s)) := fun a =>
    ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  let D : RootSet (ColourOperation.toFactorisation.obj (actingColour.{u} s)) :=
    ⟨Set.univ, fun a _ => hu a, ⟨(0 : Fin 1), trivial⟩, fun _ _ _ _ => trivial⟩
  have hD : D.before.inputs = ∅ := Set.eq_empty_of_forall_notMem fun a ha => ha.1 trivial
  have key : ∀ {n n' : ChainNode (ColourOperation.toFactorisation.obj (actingColour.{u} s))},
      n.inputs = n'.inputs → n.punctured = n'.punctured →
        CrossMap.lift (toActing.{u} e) n = CrossMap.lift (toActing.{u} e) n' := fun h h' =>
    GlobalNode.ext (congrArg (CrossMap.inputsOver (toActing.{u} e) · ∪ _) h)
      (congrArg (CrossMap.labelMap (toActing.{u} e) '' ·) h')
  have k₀ : CrossMap.lift (toActing.{u} e) D.before = (GlobalCut.start _).1 :=
    (key (n' := (ChainPoint.startNode rfl).around Set.univ) hD rfl).trans h₀
  have k₁ : CrossMap.lift (toActing.{u} e) D.after = (finish _).1 :=
    (key (n := D.after) (n' := (ChainPoint.endNode rfl).around Set.univ)
      (Set.ext fun a => ⟨fun _ => hu a, fun _ => Or.inr trivial⟩) rfl).trans h₁
  refine ⟨D, fun D' => RootSet.ext (Set.ext fun a => ⟨fun _ => trivial, fun _ => ?_⟩), ?_, ?_⟩
  · obtain ⟨b, hb⟩ := D'.nonempty
    exact (Subsingleton.elim (α := Fin 1) b a) ▸ hb
  · exact Subtype.ext (k₀.trans (congrArg Subtype.val (Hecke.lift_id _)).symm)
  · exact Subtype.ext (k₁.trans (congrArg Subtype.val (Hecke.lift_id _)).symm)

end Nodes

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}

/-- **A chain over the action of a colour that maps to a chain with roots on discs has roots** with
a given one at its start. -/
theorem exists_rooted_action (hχ : IsDetRatio χ)
    (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj)
    {F : RootedColourChain.{u, u + 1} k H X} (hF : F.operation = actingColour.{u} s)
    (f : CrossChain a.1 F.colourChain) [IsIso f.map] (hf : HEq f.operation (toActing.{u} e))
    (c : (squareRootGerbe L).obj)
    (g : (squareRootGerbeProj L).obj c ⟶ (cutFunctor (GlobalCut.start _)).obj a)
    {P : ∀ a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj,
      CrossChain a.1 F.colourChain →
        ((squareRootGerbeProj L).obj c ⟶ (cutFunctor (GlobalCut.start _)).obj a) → Prop}
    (hP : P a f g) :
    ∃ (w : (actionFibre L e).obj) (y : RootedCrossChain χ w.1 F)
      (m : c ⟶ (rootFunctor L (GlobalCut.start _)).obj w),
        P ((forgetCurveRoots L _).obj w) y.chain ((squareRootGerbeProj L).map m) := by
  obtain ⟨D, hD, h₀, h₁⟩ := exists_run hF a f hf
  have hne : f.cut D.after rfl ≠ cutAt a (GlobalCut.start _) := by
    rw [h₁]
    intro h
    refine (isStep_colourAction e).finish_ne_start ?_
    have h' := congrArg (GlobalCut.lift (eqToHom (operation_eq a).symm)) h
    rwa [cutAt, cutAt, lift_lift, lift_lift, eqToHom_trans, eqToHom_refl, lift_id, lift_id] at h'
  have hcut : ∀ d, d = cutAt a (GlobalCut.start _) ∨ f.cut D.after rfl = d := fun d => by
    obtain ⟨E, rfl⟩ := exists_cutAt_eq a d
    rw [h₁]
    exact ((isStep_colourAction e).eq_start_or_eq_finish E).imp (congrArg (cutAt a))
      fun h => (congrArg (cutAt a) h).symm
  obtain ⟨N, hN, s, hs, m, y, hm, hy⟩ := exists_rooted_of_step hχ f
    (bijective_toRingHom_of_isIso _) hD (Grassmannian.not_isSplit_identity
      (F.operation_eq.trans (congrArg ColourOperation.toFactorisation.obj hF))) h₀ hne hcut c g
  subst hm hy
  exact ⟨⟨⟨a.1, N, hN, s, hs⟩, a.2⟩, y, m, hP⟩

end SatakeTheory.CoarseFunctor

end
