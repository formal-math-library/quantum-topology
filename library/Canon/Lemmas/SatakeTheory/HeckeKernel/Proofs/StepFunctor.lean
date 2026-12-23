import Canon.Lemmas.SatakeTheory.HeckeKernel.StepObjects
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ToHecke
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartEquivalence

/-!
# Chains by which one Hecke colour acts are modifications with a tuple of points

A chain over an operation by which one colour acts gives a point of the Hecke stack, its
modification at the labels of the colour, and a tuple of points at all labels.  Morphisms of
chains are those of both, and every such pair comes from a chain.

## Main definitions

* `SatakeTheory.HeckeKernel.stepFunctor`: the modification of a chain.

## Main results

* `SatakeTheory.HeckeKernel.exists_map_stepFunctor`
* `SatakeTheory.HeckeKernel.stepFunctor_map_injective`
* `SatakeTheory.HeckeKernel.exists_hom_stepFunctor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre LanglandsTheory.SegalSquare
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.HeckeKernel

section Operations

variable {σ ρ : ModuleOperation.{u + 1}} (e : σ = ρ) {ι : Type u} {l : ι → Fin ρ.tgt.size}

/-- The end lifts to the end along an identification. -/
theorem finish_lift_eqToHom : (finish ρ).lift (eqToHom e) = finish σ := by
  subst e
  exact lift_id _

/-- The node off some labels lifts to that off their images. -/
theorem offNode_lift_eqToHom : (offNode l).lift (eqToHom e) =
    offNode fun i => ModuleOperation.labelMap (eqToHom e) (l i) := by
  subst e
  exact (offNode l).lift_id

/-- One colour acts over an identified operation. -/
theorem IsStep.of_eq (h : IsStep l) :
    IsStep fun i => ModuleOperation.labelMap (eqToHom e) (l i) := by
  subst e
  exact h

end Operations

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  [Fintype ι]

section Chains

variable {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)} {l : ι → Fin B.operation.tgt.size}
  {l' : ι → Fin A.operation.tgt.size} {D E : GlobalCut A.operation} {M : GlobalNode A.operation}
  {d e : GlobalCut B.operation} {N : GlobalNode B.operation}

/-- A morphism of the points of the Hecke stack of two chains by which one colour acts is that of a
morphism of chains. -/
theorem exists_chainHom_of_pointHom (h : IsStep l) (o : A.operation ⟶ B.operation)
    (hd : d = GlobalCut.start B.operation) (he : e = finish B.operation) (hN : N = offNode l)
    (hD : D = d.lift o) (hE : E = e.lift o) (hM : M = N.lift o)
    {hDM : D.1 ≤ M} {hEM : E.1 ≤ M} {hlM : M.punctured ⊆ Set.range l'} {hdN : d.1 ≤ N}
    {heN : e.1 ≤ N} {hlN : N.punctured ⊆ Set.range l}
    (m : chainPoint hDM hEM hlM ⟶ chainPoint hdN heN hlN)
    (hp : ∀ i, B.points i =
      testHom (HeckePoint.Hom.map m) ≫ A.points (ModuleOperation.labelMap o i)) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧
      ∀ (ed : D.1 ≤ d.1.lift f.operation) (ee : E.1 ≤ e.1.lift f.operation)
        (eN : M ≤ N.lift f.operation)
        (el : ∀ i, l' i = ModuleOperation.labelMap f.operation (l i)),
        chainPointMap f hDM hEM hlM hdN heN hlN ed ee eN el = m := by
  subst hd he hN hD hE hM
  obtain rfl : hdN = start_le_offNode l := rfl
  obtain rfl : heN = h.finish_le_offNode := rfl
  obtain rfl : hDM = GlobalNode.lift_monotone o (start_le_offNode l) := rfl
  obtain rfl : hEM = GlobalNode.lift_monotone o h.finish_le_offNode := rfl
  have := isIso_complementToNode B.points hlN subset_rfl
  obtain ⟨φ, p, q, -, hcomm, hφ, hm⟩ := exists_of_pointHom m
  have hp' : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i) := fun i =>
    (hp i).trans (congrArg (fun z => testHom z ≫ A.points (ModuleOperation.labelMap o i)) hφ)
  have w : GlobalChain.liftDomain o φ hp' (offNode l) ≫ nodeι A.points ((offNode l).lift o) =
      nodeι B.points (offNode l) ≫ X ◁ testHom φ :=
    GlobalNode.domainHom_ι _ _ _ _ _
  let r := (nodeToCut (start_le_offNode l)).compOver p rfl
  have hr : r.hom = (nodeToCut (start_le_offNode l)).hom ≫ p.hom := rfl
  let t := nodeToCut (d := (GlobalCut.start B.operation).lift o)
    (GlobalNode.lift_monotone o (start_le_offNode l))
  let n := t.lift r (GlobalChain.liftDomain o φ hp' (offNode l)) w
  have hs : (nodeToCut (start_le_offNode l)).hom ≫ p.hom = n.hom ≫ t.hom :=
    hr.symm.trans (MapOver.lift_hom_fst t r (GlobalChain.liftDomain o φ hp' (offNode l)) w).symm
  obtain ⟨f, ho, hf, hf'⟩ := exists_chainHom_of_step h o hp' p q n hs (hcomm n w hs)
  exact ⟨f, ho, fun h₀ h₁ _ _ => hm hf (hf' h₀ h₁).1 (hf' h₀ h₁).2⟩

end Chains

section Functor

variable {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}

/-- The modification of a chain by which one colour acts. -/
abbrev stepFunctor (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] (H : Type u)
    [CommRing H] [HopfAlgebra k H] (h : IsStep l) :
    (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
      (heckeStack X (hopfGroup k H) ι).toBasedCategory :=
  toHecke (start_le_offNode l) h.finish_le_offNode subset_rfl

/-- Morphisms of the modifications that keep the tuples of points are those of chains. -/
theorem exists_map_stepFunctor (h : IsStep l) {a b : (curveFibre X (hopfGroup k H) ρ).obj}
    (m : (stepFunctor X H h).obj a ⟶ (stepFunctor X H h).obj b)
    (τ : (tupleFunctor X (hopfGroup k H) ρ).obj a ⟶ (tupleFunctor X (hopfGroup k H) ρ).obj b)
    (hτ : HeckePoint.Hom.map m = τ.val) : ∃ φ : a ⟶ b, (stepFunctor X H h).map φ = m := by
  have hop : a.1.operation = b.1.operation := (operation_eq a).trans (operation_eq b).symm
  have hp : ∀ i, b.1.points i = testHom (HeckePoint.Hom.map m) ≫
      a.1.points (ModuleOperation.labelMap (eqToHom hop) i) := by
    intro i
    obtain ⟨j, rfl⟩ := labelAt_surjective b i
    refine (congrFun τ.2 ⟨j⟩).symm.trans ?_
    rw [hτ]
    refine congrArg (fun l => testHom τ.val ≫ a.1.points l) ?_
    exact congrArg (fun f => ModuleOperation.labelMap f j)
      (eqToHom_trans hop (operation_eq b)).symm
  have key : ∀ c : GlobalCut ρ, cutAt a c = (cutAt b c).lift (eqToHom hop) := fun c => by
    rw [cutAt, cutAt, lift_lift, eqToHom_trans]
  have key' : nodeAt a (offNode l) = (nodeAt b (offNode l)).lift (eqToHom hop) := by
    rw [nodeAt, nodeAt, ← GlobalNode.lift_comp, eqToHom_trans]
  obtain ⟨f, hf, hf'⟩ := exists_chainHom_of_pointHom (h.of_eq (operation_eq b)) (eqToHom hop)
    (start_lift_eqToHom (operation_eq b)) (finish_lift_eqToHom (operation_eq b))
    (offNode_lift_eqToHom (operation_eq b)) (key _) (key _) key' m hp
  let φ : a ⟶ b := ⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 (hf.trans (by simp; rfl))⟩
  exact ⟨φ, hf' (congrArg Subtype.val (cutAt_lift φ _)).le
    (congrArg Subtype.val (cutAt_lift φ _)).le (nodeAt_lift φ _).le fun i => labelAt_eq φ (l i)⟩

/-- A morphism of chains is determined by that of their modifications. -/
theorem stepFunctor_map_injective (h : IsStep l) {a b : (curveFibre X (hopfGroup k H) ρ).obj}
    {φ ψ : a ⟶ b} (e : (stepFunctor X H h).map φ = (stepFunctor X H h).map ψ) : φ = ψ :=
  Subtype.ext (chainHom_ext_cut ((hom_operation φ).trans (hom_operation ψ).symm)
    (congrArg Subtype.val (cutAt_lift φ (GlobalCut.start ρ))).le
    (congrArg Subtype.val (cutAt_lift ψ (GlobalCut.start ρ))).le
    (congrArg (fun m => (heckeSource X (hopfGroup k H) ι).map m) e))

omit [IsAlgClosed k] in
/-- A morphism to the point of a chain at equal cuts. -/
theorem exists_hom_chainPoint_of_eq {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {l l' : ι → Fin A.operation.tgt.size} {d c d' c' : GlobalCut A.operation}
    {N N' : GlobalNode A.operation} (ed : d' = d) (ec : c' = c) (eN : N' = N) (el : l' = l)
    {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range l} (hd' : d'.1 ≤ N')
    (hc' : c'.1 ≤ N') (hl' : N'.punctured ⊆ Set.range l') {P : HeckePoint X (hopfGroup k H) ι}
    {φ : P.algebra ⟶ A.algebra} (h : ∃ g : P ⟶ chainPoint hd hc hl, HeckePoint.Hom.map g = φ) :
    ∃ g : P ⟶ chainPoint hd' hc' hl', HeckePoint.Hom.map g = φ := by
  subst ed ec eN el
  exact h

/-- **Every modification with a tuple of points** that has those of the modification at the labels
of the colour is that of a chain. -/
theorem exists_hom_stepFunctor (h : IsStep l) {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X))
    {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x)) :
    ∃ (a : (curveFibre X (hopfGroup k H) ρ).obj) (e : R = a.1.algebra)
      (g : (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X (hopfGroup k H) ι) ⟶
        (stepFunctor X H h).obj a),
      HeckePoint.Hom.map g = eqToHom e ∧
        ∀ j, a.1.points (labelAt a j) = testHom (eqToHom e) ≫ x j := by
  obtain ⟨T, r, hr, g, hg⟩ := exists_chain_of_modification β h
  let a : (curveFibre X (hopfGroup k H) ρ).obj := ⟨T.chainOf @r hr, rfl⟩
  obtain ⟨g', hg'⟩ := exists_hom_chainPoint_of_eq (A := T.chainOf @r hr)
    (start_lift_eqToHom (operation_eq a)) (finish_lift_eqToHom (operation_eq a))
    (offNode_lift_eqToHom (operation_eq a)) rfl (cutAt_le_nodeAt a (start_le_offNode l))
    (cutAt_le_nodeAt a h.finish_le_offNode) (nodeAt_punctured_subset a subset_rfl) ⟨g, hg⟩
  have hx (j) : testHom (𝟙 R) ≫ x j = x j := by simp [testHom]
  exact ⟨a, rfl, g', hg', fun j => (hx j).symm⟩

end Functor

end SatakeTheory.HeckeKernel

end
