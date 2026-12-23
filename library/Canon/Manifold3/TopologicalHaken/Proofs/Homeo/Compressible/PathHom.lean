/-
Loops of a space read along a path in another, and the classes of the sides of a piece in it.
-/
import Canon.Lemmas.Port.Notions.CharacterVariety.AssociatedSurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.GlobalPairing

/-!
# Homomorphisms along paths

## Main definitions

* `LowDimensionalTopology.pathHom`: the loops of a space in another, read along a path.
* `LowDimensionalTopology.PieceInput.classToSpace`: a class of sides in the space of its piece.
* `LowDimensionalTopology.PieceInput.classVertex`: the label of a class in its space.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Canon.CharacterVariety (pi1Image)

noncomputable section

namespace LowDimensionalTopology

variable {Z M : Type} [TopologicalSpace Z] [TopologicalSpace M] {x₀ : M}

/-- The loops at a point of a space, mapped into another and read along a path to their base. -/
def pathHom (f : C(Z, M)) (z : Z) (γ : Path x₀ (f z)) :
    FundamentalGroup Z z →* FundamentalGroup M x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map f z)

/-- The group of a set along a path is the range of its inclusion read along it. -/
theorem pi1Image_eq_range {W : Set M} (w : W) (γ : Path x₀ (w : M)) :
    pi1Image W w γ = (pathHom ⟨Subtype.val, continuous_subtype_val⟩ w γ).range :=
  rfl

namespace PieceInput

/-- A class of the sides in the space of the piece. -/
def classToSpace (x : PieceInput) (v : ℕ) : C(classSpace x.1.1 (sideList x.1) v, x.space) :=
  x.sideInclusion.comp (classInclusion x.1.1 (sideList x.1) v)

/-- The label of a class in its space. -/
def classVertex (x : PieceInput) {v : ℕ} (hv : SameMember x.sides v v) :
    classSpace x.1.1 (sideList x.1) v :=
  labelVertex (sameMember_classList hv ⟨[v], isWalk_singleton.2 ⟨rfl, rfl, hv⟩⟩)

end PieceInput

end LowDimensionalTopology

end
