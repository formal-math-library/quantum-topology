import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.RatioIso

/-!
# The run of the disc of a colour

The disc of a colour that acts at labels of a chain on the curve has one run of steps.  The bundles
before and after it are those at the start and at the end of the chain.

## Main definitions

* `SatakeTheory.HeckeTransport.labelsRun`: the run.
* `SatakeTheory.HeckeTransport.IsColourRun`: it lies under the step of a colour on the curve.

## Main results

* `SatakeTheory.HeckeTransport.isColourRun_toColourPart`
* `SatakeTheory.HeckeTransport.isColourRun_toHeckeColour`
* `SatakeTheory.HeckeTransport.IsColourRun.isUnder`: the parts of a chain under the run of its disc.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open LanglandsStatement.FactorisationOperation (Label labelMap)
open LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.HeckeTransport

section Steps

variable {ι : Type u} {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} {n n' : GlobalNode ρ}

/-- When one colour acts, parts of the curve off its labels do not see it. -/
theorem le_of_isStep (h : IsStep l) (hn : n.punctured ⊆ n'.punctured)
    (hn' : Set.range l ⊆ n'.punctured) : n ≤ n' := by
  obtain ⟨a, ha, hl⟩ := h.exists_actingInputs
  refine ⟨hn, fun b hb j hj => ?_⟩
  by_cases hab : b ∈ ModuleOperation.actingInputs ρ
  · obtain rfl : b = a := by rwa [ha] at hab
    exact hn' ((hl j).1 hj)
  · exact absurd (iff_of_false (fun h' => hab (n.inputs_subset h'))
      fun h' => hab (n'.inputs_subset h')) hb

end Steps

section Labels

variable {n s : ℕ}

/-- The only run of the identity of a colour. -/
def labelsRun (n s : ℕ) : RootSet (ColourOperation.toFactorisation.obj (labelsColour.{u} n s)) where
  carrier := Set.univ
  subset_heckeInputs _ _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  nonempty := ⟨(0 : Fin 1), trivial⟩
  mem_of_between _ _ _ _ := trivial

/-- There are no others. -/
theorem eq_labelsRun (D : RootSet (ColourOperation.toFactorisation.obj (labelsColour.{u} n s))) :
    D = labelsRun n s := by
  refine RootSet.ext (Set.eq_univ_of_forall fun a => ?_)
  obtain ⟨b, hb⟩ := D.nonempty
  exact Subsingleton.elim (α := Fin 1) b a ▸ hb

/-- It changes the bundle at all labels. -/
theorem labels_labelsRun : (labelsRun.{u} n s).labels = Set.univ :=
  Set.eq_univ_of_forall fun j => ⟨(0 : Fin 1), trivial, rfl, j, rfl⟩

/-- The run lies under the step of a colour on the curve. -/
structure IsColourRun {ρ : ModuleOperation.{u + 1}} (l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size)
    (o : CrossMap ρ (labelsColour.{u} n s)) : Prop where
  before : o.lift (labelsRun n s).before = (GlobalCut.start ρ).1
  after : o.lift (labelsRun n s).after = (finish ρ).1
  label i : o.labelMap i = l ⟨i⟩

variable {ρ : ModuleOperation.{u + 1}} {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size}
  {o : CrossMap ρ (labelsColour.{u} n s)}

/-- A colour that acts alone has the run of its disc. -/
theorem isColourRun_of_act (hb : ∀ a c, ¬ ρ.hom.before a c)
    (ha : ∀ a ∈ ModuleOperation.actingInputs ρ, ∃ b, o.pre.points.index a = some b)
    (hl : ∀ i, o.labelMap i = l ⟨i⟩) : IsColourRun l o where
  before := by
    refine GlobalNode.ext (Set.eq_empty_of_forall_notMem fun a h => ?_) (Set.image_empty _)
    rcases h with ⟨-, b, h, -⟩ | ⟨-, c, -, h⟩
    · exact h.1 trivial
    · exact hb a c h
  after := by
    refine GlobalNode.ext (Set.Subset.antisymm (o.lift _).inputs_subset fun a h => ?_)
      (Set.image_empty _)
    obtain ⟨b, hb⟩ := ha a h
    exact Or.inl ⟨h.2, b, Or.inr trivial, hb, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  label := hl

/-- **The run under the action of a colour.** -/
theorem isColourRun_toColourPart (e : Fin (n + 1) → Fin s) :
    IsColourRun (actionLabels.{u} e) (toColourPart.{u} e) :=
  isColourRun_of_act (fun _ _ h => h) (fun a _ => ⟨a, rfl⟩) (congrFun labelMap_toColourPart)

/-- **The run under the Hecke map.** -/
theorem isColourRun_toHeckeColour :
    IsColourRun (ρ := mapOperation.{u + 1} (heckeMap n)) (fun i => i.down) (toHeckeColour.{u} n) :=
  isColourRun_of_act (fun _ _ h => h) (fun a _ => ⟨a, rfl⟩)
    (congrFun (Option.some_injective _ (CrossMap.act_post (toHeckeColour.{u} n)).symm))

end Labels

section Chains

variable {n s : ℕ} {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B : ColourChain.{u, u + 1} X (hopfGroup k H)}
  (hB : B.operation = labelsColour.{u} n s)

include hB

/-- A disc over the identity of a colour has one run. -/
theorem eq_of_operation_eq (D D' : RootSet B.chain.operation) : D = D' := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at D D' e' hB
  subst e' hB
  exact (eq_labelsRun D).trans (eq_labelsRun D').symm

variable {ρ : ModuleOperation.{u + 1}} {l : ULift.{u} (Fin (n + 1)) → Fin ρ.tgt.size}
  {o : CrossMap ρ (labelsColour.{u} n s)}

/-- **The parts of a chain on the curve under the run of its disc.** -/
theorem IsColourRun.isUnder (h : IsColourRun l o) (hl : IsStep l)
    (a : (curveFibre X (hopfGroup k H) ρ).obj) {o' : CrossMap a.1.operation B.operation}
    (ho : HEq o' o) (D : RootSet B.chain.operation)
    {j : Fin (n + 1) → Label (ColourOperation.toFactorisation.obj B.operation)}
    (hj : HEq j (id : Fin (n + 1) → Fin (n + 1))) :
    Set.range (fun i => B.label (j i)) = D.labels ∧
      IsUnder o' D j (cutAt a (GlobalCut.start ρ)) (cutAt a (finish ρ))
        (nodeAt a (HeckeKernel.offNode l)) fun i => labelAt a (l i) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at D e' hB j
  subst e' hB
  obtain ⟨⟨ρ', R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  dsimp only at o' ho ⊢
  revert o'
  change ρ' = _ at hA
  subst hA
  rintro o' ho
  obtain rfl := eq_of_heq ho
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_labelsRun D
  have hr : o'.labelMap '' (labelsRun n s).labels = Set.range l := by
    rw [labels_labelsRun, Set.image_univ]
    exact Set.ext fun x => ⟨fun ⟨i, hi⟩ => ⟨⟨i⟩, (h.label i).symm.trans hi⟩,
      fun ⟨i, hi⟩ => ⟨i.down, (h.label i.down).trans hi⟩⟩
  refine ⟨Set.range_id.trans labels_labelsRun.symm, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · exact h.before.trans (congrArg Subtype.val (Hecke.lift_id _)).symm
  · exact h.after.trans (congrArg Subtype.val (Hecke.lift_id _)).symm
  · exact (GlobalNode.lift_id _).le.trans (le_of_isStep hl hr.ge hr.ge)
  · exact (le_of_isStep (n' := HeckeKernel.offNode l) hl hr.le subset_rfl).trans
      (GlobalNode.lift_id _).ge
  · have key : ∀ {ρ : ModuleOperation.{u + 1}} (i : Fin ρ.tgt.size) (h : ρ = ρ),
        ModuleOperation.labelMap (eqToHom h) i = i := fun i h =>
      congrArg (fun f => ModuleOperation.labelMap f i) (eqToHom_refl _ h)
    exact (h.label i).trans (key (l ⟨i⟩) rfl).symm

end Chains

end SatakeTheory.HeckeTransport

end
