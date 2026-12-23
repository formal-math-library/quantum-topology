import Canon.Lemmas.MainEquivalence.Isogeny.LastParts

/-!
# Nodes of operations on the curve over those of a part

Let all colours of an operation on the curve that act go to one colour of a part.  We read the nodes
of the operation over nodes of the part: the modifications that they have made and the labels that
they leave out.

## Main results

* `MainEquivalence.inputs_crossLift`, `MainEquivalence.inputsOver_heckeInputs`: the modifications
  made at a node over one of the part.
* `MainEquivalence.image_labelMap_univ`: the labels of a part are those reached from the colours
  that go to it.
* `MainEquivalence.lift_lastPart`: nodes over those of the part after the first modifications.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement LanglandsStatement.ModuleOperation LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open HeckeActionOperad (compAct compAct_of_index)

namespace MainEquivalence

variable {ρ : ModuleOperation.{u + 1}} {τ : ColourOperation.{u + 1}} {f : CrossMap ρ τ}

/-- If all colours that act go to a part, a node of the part has made the modifications over its
own. -/
theorem inputs_crossLift (hf : f.inputsBelow = actingInputs ρ)
    (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    (f.lift n).inputs = f.inputsOver n.inputs :=
  Set.union_eq_self_of_subset_right fun a ⟨ha, c, _, hac⟩ =>
    absurd (hf ▸ (ρ.hom.acting_of_before a c hac).1) ha

/-- The colours over all those of a part are those that go to it. -/
theorem inputsOver_heckeInputs :
    f.inputsOver (FactorisationOperation.heckeInputs (ColourOperation.toFactorisation.obj τ)) =
      f.inputsBelow :=
  Set.Subset.antisymm (f.inputsOver_subset _) fun _ ⟨hk, a', h, h'⟩ =>
    ⟨hk, a', ⟨f.pre.points.hecke_of_meets h hk, h'⟩, h, h'⟩

/-- **The labels of a part are those reached from the colours that go to it.** -/
theorem image_labelMap_univ (hτ : (τ.tgt.points.colour τ.root).isHecke = true) :
    f.labelMap '' Set.univ = {j | ∃ a ∈ f.inputsBelow, Reaches ρ a j} := by
  refine Set.ext fun j => ⟨?_, ?_⟩
  · rintro ⟨i, -, rfl⟩
    obtain ⟨a', h', l', hk', rfl⟩ := τ.hom.points.exists_eq_label τ.root hτ i
    obtain ⟨a, h, l, hk, rfl⟩ := f.pre.points.exists_eq_label a' hk' l'
    refine ⟨a, ⟨hk, a', h, h'⟩, fun x => f.labelMap (τ.hom.points.label a' τ.root h'
      (f.pre.points.label a a' h x)), ?_, l, rfl⟩
    rw [f.fac_hom]
    change compAct f.pre (τ.hom.comp f.post) a = _
    rw [compAct_of_index f.pre _ h]
    change (compAct τ.hom f.post a').map _ = _
    rw [compAct_of_index τ.hom f.post h', f.act_post]
    rfl
  · rintro ⟨a, ⟨-, a', h, h'⟩, hj⟩
    obtain ⟨i, -, rfl⟩ := f.exists_reaches h h' hj
    exact ⟨i, trivial, rfl⟩

/-- Properties of nodes are kept by identifications of operations. -/
theorem node_cast {σ σ' : FactorisationOperation.{u + 1}} (e : σ = σ') (n : ChainNode σ) :
    (n.inputs = ∅ → (e ▸ n : ChainNode σ').inputs = ∅) ∧
      (n.inputs = FactorisationOperation.heckeInputs σ →
        (e ▸ n : ChainNode σ').inputs = FactorisationOperation.heckeInputs σ') ∧
      (n.punctured = ∅ → (e ▸ n : ChainNode σ').punctured = ∅) ∧
        (n.punctured = Set.univ → (e ▸ n : ChainNode σ').punctured = Set.univ) := by
  subst e
  exact ⟨id, id, id, id⟩

/-- Nodes that have made all modifications stay so along identifications of operations. -/
theorem globalNode_cast {σ : ModuleOperation.{u + 1}} (e : σ = ρ) (n : GlobalNode ρ)
    (h : n.inputs = actingInputs ρ) : (n.lift (eqToHom e)).inputs = actingInputs σ ∧
      (n.punctured = ∅ → (n.lift (eqToHom e)).punctured = ∅) ∧
        (n.punctured = {j | ∃ a ∈ actingInputs ρ, Reaches ρ a j} →
          (n.lift (eqToHom e)).punctured = {j | ∃ a ∈ actingInputs σ, Reaches σ a j}) := by
  subst e
  rw [show eqToHom rfl = 𝟙 σ from rfl, GlobalNode.lift_id]
  exact ⟨h, id, id⟩

/-- The nodes of the last part along a map of operations that it gives up to identifications. -/
theorem lift_lastPart {σ σ' : ModuleOperation.{u + 1}} {t : σ ⟶ σ'} (e : σ = ρ)
    (e' : σ' = lastPart ρ) (ht : t = eqToHom e ≫ toLastPart ρ ≫ eqToHom e'.symm)
    (M : GlobalNode (lastPart ρ)) :
    (M.lift (eqToHom e')).lift t = (M.lift (toLastPart ρ)).lift (eqToHom e) := by
  subst ht
  rw [← GlobalNode.lift_comp, ← GlobalNode.lift_comp]
  simp

end MainEquivalence
