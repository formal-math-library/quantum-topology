import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe

/-!
# The disc of a colour that acts at labels

A colour acts at some of the labels of a chain on the curve.  The disc of its colour sees the start
and the end of the chain and the part off these labels.

## Main results

* `SatakeTheory.MainEquivalence.lift_labelsNodes`: the parts of the curve over those of the disc.
* `SatakeTheory.MainEquivalence.exists_discLabels`: the labels of the disc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {n s : ℕ} {e : Fin (n + 1) → Fin s}

/-- The disc of the colour has two bundles. -/
theorem labelsCut_eq_or_eq {ρ : FactorisationOperation.{u + 1}}
    (hρ : ρ = ColourOperation.toFactorisation.obj (labelsColour.{u} n s))
    (h : (FactorisationOperation.colour ρ).isHecke = true) (c : ChainNode ρ) :
    aroundAll c ∅ = aroundAll (ChainPoint.startNode h) ∅ ∨
      aroundAll c ∅ = aroundAll (ChainPoint.endNode h) ∅ := by
  subst hρ
  rcases c.inputs.eq_empty_or_nonempty with hc | ⟨a, ha⟩
  · exact Or.inl (ChainNode.ext rfl rfl hc)
  · refine Or.inr (ChainNode.ext rfl rfl (c.inputs_subset.antisymm fun b _ => ?_))
    exact (Subsingleton.elim (α := Fin 1) a b) ▸ ha

/-- The labels of the colour of an action. -/
theorem labelMap_toColourPart : CrossMap.labelMap (toColourPart.{u} e) = e :=
  Option.some_injective _ (CrossMap.act_post (toColourPart.{u} e)).symm

/-- The first and the last bundle of the colour of an action are the start and the end. -/
theorem lift_toColourPart
    (h : (FactorisationOperation.colour (ColourOperation.toFactorisation.obj
      (labelsColour.{u} n s))).isHecke = true) :
    CrossMap.lift (toColourPart.{u} e) (aroundAll (ChainPoint.startNode h) ∅) =
        (GlobalCut.start (mapOperation (colourAction.{u + 1} n e))).1 ∧
      CrossMap.lift (toColourPart.{u} e) (aroundAll (ChainPoint.endNode h) ∅) =
        (finish (mapOperation (colourAction.{u + 1} n e))).1 ∧
      CrossMap.lift (toColourPart.{u} e) (topNode h) = offNode (actionLabels.{u} e) := by
  have hb : ∀ a c, ¬ (mapOperation (colourAction.{u + 1} n e)).hom.before a c := fun a c h => h
  have h₀ : (CrossMap.lift (toColourPart.{u} e) (topNode h)).inputs = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ha => ha.elim (fun h => h.2.elim fun _ h => h.1)
      fun h => h.2.elim fun c hc => hb a c hc.2
  refine ⟨GlobalNode.ext h₀ (Set.image_empty _), GlobalNode.ext ?_ (Set.image_empty _),
    GlobalNode.ext h₀ (Set.ext fun j => ?_)⟩
  · refine Set.ext fun a => ⟨fun ha => (CrossMap.lift (toColourPart.{u} e) _).inputs_subset ha,
      fun _ => Or.inl ⟨rfl, a, ⟨rfl, ?_⟩, rfl, ?_⟩⟩ <;>
    exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  · change j ∈ CrossMap.labelMap (toColourPart.{u} e) '' Set.univ ↔
      j ∈ Set.range (actionLabels.{u} e)
    rw [labelMap_toColourPart]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨⟨i⟩, hi⟩, fun ⟨i, hi⟩ => ⟨i.down, Set.mem_univ _, hi⟩⟩

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {B : ColourChain.{u, u + 1} X G}
  (hB : B.operation = labelsColour.{u} n s)

include hB

/-- **The disc of the colour sees the start and the end** of a chain and the part off its labels. -/
theorem lift_labelsNodes (a : (curveFibre X G (mapOperation (colourAction.{u + 1} n e))).obj)
    {o : CrossMap a.1.operation B.operation} (ho : HEq o (toColourPart.{u} e))
    (h : (FactorisationOperation.colour B.chain.operation).isHecke = true) :
    o.lift (B.node (aroundAll (ChainPoint.startNode h) ∅)) = (cutAt a (GlobalCut.start _)).1 ∧
      o.lift (B.node (aroundAll (ChainPoint.endNode h) ∅)) = (cutAt a (finish _)).1 ∧
        o.lift (B.node (topNode h)) = nodeAt a (offNode (actionLabels.{u} e)) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB
  subst e' hB
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  dsimp only at o ho ⊢
  revert o
  change ρ = _ at hA
  subst hA
  rintro o ho
  obtain rfl := eq_of_heq ho
  obtain ⟨h₀, h₁, h₂⟩ := lift_toColourPart (e := e) h
  exact ⟨h₀.trans (congrArg Subtype.val (Hecke.lift_id _)).symm,
    h₁.trans (congrArg Subtype.val (Hecke.lift_id _)).symm, h₂.trans (GlobalNode.lift_id _).symm⟩

/-- **The labels of the disc of the colour** are those at which it acts on a chain. -/
theorem exists_discLabels : ∃ φ : Fin (n + 1) → FactorisationOperation.Label
      (ColourOperation.toFactorisation.obj B.operation), Function.Surjective φ ∧
    Function.Surjective B.label ∧
      (∀ (h : B.chain.operation = ColourOperation.toFactorisation.obj (labelsColour.{u} n s)) j,
        FactorisationOperation.labelMap (eqToHom h) j = B.label (φ j)) ∧
      ∀ (a : (curveFibre X G (mapOperation (colourAction.{u + 1} n e))).obj)
        {o : CrossMap a.1.operation B.operation}, HEq o (toColourPart.{u} e) →
          ∀ j, o.labelMap (φ j) = labelAt a (e j) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' hB ⊢
  subst e' hB
  refine ⟨fun j => j, fun j => ⟨j, rfl⟩, fun j => ⟨j, rfl⟩, fun h j =>
    congrArg (FactorisationOperation.labelMap · j) (eqToHom_refl _ h), ?_⟩
  rintro ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ o ho j
  dsimp only at o ho ⊢
  revert o
  change ρ = _ at hA
  subst hA
  rintro o ho
  obtain rfl := eq_of_heq ho
  have key : ∀ {ρ : ModuleOperation.{u + 1}} (i : Fin ρ.tgt.size) (h : ρ = ρ),
      ModuleOperation.labelMap (eqToHom h) i = i := fun i h =>
    congrArg (fun f => ModuleOperation.labelMap f i) (eqToHom_refl _ h)
  exact (congrFun labelMap_toColourPart j).trans
    (key (ρ := mapOperation (colourAction.{u + 1} n e)) (e j) rfl).symm

end Chains

end SatakeTheory.MainEquivalence

end
