import Canon.Lemmas.Tangle.Ribbon.Stacking
import Canon.Lemmas.Tangle.Ribbon.StackingComp
import Canon.Lemmas.Tangle.Ribbon.StackingRelations

/-!
# Stacking and juxtaposition of framed tangles

The composition `TangleB.FramedHom.comp` and the tensor product `TangleB.FramedHom.tensor` of
classes of framed tangles satisfy the laws of a strict monoidal category on the sign words, and
the classes of the crossings, the cups and the caps satisfy the relations of the presented
ribbon category.  Together they are `TangleB.FramedHom.stacking`, the structure from which the
morphisms of the presented ribbon category get their classes of framed tangles.
-/

namespace TangleB

namespace FramedHom

/-- Stacking and juxtaposition of framed tangles: the composition and the tensor product of
classes of framed tangles, with the laws of a strict monoidal category on the sign words and
with the relations between the classes of the crossings, the cups and the caps. -/
noncomputable def stacking : Stacking where
  comp := comp
  tensor := tensor
  isComp_iff := isComp_iff
  isTensor_iff := isTensor_iff
  strands_comp := strands_comp
  comp_strands := comp_strands
  comp_assoc := comp_assoc
  tensor_strands := tensor_strands
  tensor_comp := tensor_comp
  tensor_assoc := tensor_assoc
  strands_nil_tensor := strands_nil_tensor
  tensor_strands_nil := tensor_strands_nil
  zig := zig_of_isComp_isTensor (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1)
  zag := zag_of_isComp_isTensor (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1)
  crossing_inv := crossing_inv_of_isComp (fun f g h => (isComp_iff f g h).1)
  yangBaxter := yangBaxter_of_isComp_isTensor (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1)
  cupRight := cupRight_of_laws (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1) comp_assoc tensor_comp strands_comp comp_strands
    tensor_strands
  cupLeft := cupLeft_of_laws (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1) comp_assoc tensor_comp strands_comp comp_strands
    tensor_strands
  capRight := capRight_of_laws (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1) comp_assoc tensor_comp strands_comp tensor_strands
  capLeft := capLeft_of_laws (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1) comp_assoc tensor_comp strands_comp tensor_strands
  curlL_eq_curlR := curlL_eq_curlR_of_isComp_isTensor (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1)
  curlR_comp_curlR := curlR_comp_curlR_of_isComp_isTensor (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1)
  curlR_eq_twist := curlR_eq_twist_of_isComp_isTensor (fun f g h => (isComp_iff f g h).1)
    (fun f g h => (isTensor_iff f g h).1)

end FramedHom

end TangleB
