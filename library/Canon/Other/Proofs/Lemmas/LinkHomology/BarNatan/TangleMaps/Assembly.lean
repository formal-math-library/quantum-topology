import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Uniqueness
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TangleValues

/-!
# Functoriality on cobordisms of tangle diagrams

Every cobordism of tangle diagrams has a map, so, seen in faithful closings, the identity is a
map of the product and composites are maps of stacks.

## Main results

* `Canon.TangleCobordism.isMap_product_id`, `Canon.TangleCobordism.IsMap.stack`.
-/

noncomputable section

open CategoryTheory

namespace Canon.TangleCobordism

variable {X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- The identity is a map of the product. -/
theorem isMap_product_id (hW : W.IsOver X.link c r) : (product X W hW).IsMap (𝟙 _) :=
  let ⟨_, hf, _⟩ := (product X W hW).exists_isMap_isHomogeneousMap
  let ⟨_, _, hc, hr, hfaith, ⟨P⟩, hX⟩ := DrawnTangle.exists_faithful_closing hW
  hf.id_of_isFaithful hc hr hfaith P hX

/-- The composite is a map of the stack. -/
theorem IsMap.stack {Y' : DrawnDiagram} {W'' : DrawnTangle b}
    {C : TangleCobordism X Y c r W W'} {C' : TangleCobordism Y Y' c r W' W''}
    {f : W.MapTo W'} {g : W'.MapTo W''} (hf : C.IsMap f) (hg : C'.IsMap g) :
    (C.stack C').IsMap (f ≫ g) :=
  let ⟨_, hh, _⟩ := (C.stack C').exists_isMap_isHomogeneousMap
  let ⟨_, _, hc, hr, hfaith, ⟨P⟩, hX⟩ := DrawnTangle.exists_faithful_closing C.isOver
  hh.stack_of_isFaithful hf hg hc hr hfaith P hX

end Canon.TangleCobordism

end
