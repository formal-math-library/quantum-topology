/-
Transforms of composite kernels, and cones of adjunction morphisms between bounded coherent kernels.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels

/-!
# The transform of the kernel of a diagram

When the transform of the diagonal is the identity and that of a convolution the composite, both on
bounded coherent objects, the transform of the composite kernel of a diagram agrees there with the
composite of the transforms of its pieces.  Cones of morphisms inducing the counit or the unit of
an adjunction between bounded coherent kernels are bounded coherent.
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Pretriangulated Limits

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {u v : List Bool}

/-- Every line of a diagram has at most as many points as its width. -/
theorem TangleDiagram.length_cod_le_width (D : TangleDiagram u v) :
    ∀ l ∈ D.1, (l.cod Bool.not PEmpty.elim).length ≤ D.width := fun _ hl =>
  (show _ ≤ (D.1.map fun l => (l.cod Bool.not PEmpty.elim).length).foldr max 0 from
    List.le_max_of_le (List.mem_map_of_mem hl) le_rfl).trans (le_max_right _ _)

end KernelCalculus.CautisKamnitzer

end
