/-
The labelled graphs made by four arcs between a sphere with four holes and an annulus.
-/
import Canon.Knot.LabelledPairing

/-!
# A labelled graph with four vertices and its partner with two

The four edges of the first graph join the vertices `k` and `k + 2` of `ZMod 4` and have different
labels in `ZMod 2` at their ends.  In the second graph the vertices and the labels change places.
Signs alternate.

## Main definitions

* `Published5.TorusKnotLevels.sphereLabelled`, `Published5.TorusKnotLevels.annulusLabelled`: the two
  graphs.
* `Published5.TorusKnotLevels.pairing`: their pairing.
-/

namespace Published5.TorusKnotLevels

/-- The graph with four vertices and two labels. -/
def sphereLabelled : Knot.LabelledGraph (ZMod 4) 2 where
  partner := (Equiv.addRight 2).prodCongr (Equiv.addRight 1)
  partner_partner := by decide
  vertexSign k := if Even k.val then 1 else -1
  labelSign i := if Even i.val then 1 else -1
  parity_rule := by decide

/-- The graph with two vertices and four labels. -/
def annulusLabelled : Knot.LabelledGraph (ZMod 2) 4 where
  partner := (Equiv.addRight 1).prodCongr (Equiv.addRight 2)
  partner_partner := by decide
  vertexSign i := if Even i.val then 1 else -1
  labelSign k := if Even k.val then 1 else -1
  parity_rule := by decide

/-- The vertices of either graph are the labels of the other. -/
def pairing : sphereLabelled.Pairing annulusLabelled where
  endpoint := Equiv.prodComm _ _
  endpoint_partner := by decide
  label := id
  fst_endpoint _ := rfl
  vertexSign_label _ := rfl
  shift := 0
  periodic_label i := add_zero i
  exists_nsmul_of_label_eq i j h := ⟨0, by rw [zero_smul, add_zero]; exact h.symm⟩
  label' := id
  fst_endpoint_symm _ := rfl
  vertexSign_label' _ := rfl
  shift' := 0
  periodic_label' i := add_zero i
  exists_nsmul_of_label'_eq i j h := ⟨0, by rw [zero_smul, add_zero]; exact h.symm⟩

end Published5.TorusKnotLevels
