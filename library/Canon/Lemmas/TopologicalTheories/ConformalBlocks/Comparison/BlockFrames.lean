/-
Glueings of standard spheres round blocks of consecutive points.
-/
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom

/-!
# Block frames of the standard spheres

Glueings of standard spheres along circles round blocks of consecutive standard points.  The half
turns inside a block are glued from those of its piece, and the two circles round the first `m`
and the first `m + 1` points come from one double glueing.

## Main definitions

* `FarTopology.ConformalBlocks.BlockGlueing`: the glueing data of two standard spheres at the last
  point of the first and the first point of the second.
* `FarTopology.ConformalBlocks.IsBlockNumbered`: the points are numbered through both pieces.
* `FarTopology.ConformalBlocks.LiftsLeft`, `FarTopology.ConformalBlocks.LiftsRight`: half turns
  of a piece and of the glued sphere correspond.
* `FarTopology.ConformalBlocks.HasBlockFrames`: the frames which a comb of pants uses exist.
-/

noncomputable section

open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The last point of the first piece, in the two pieces. -/
def cutLeft (m n : ℕ) : ((standardSphere (m + 1)).union (standardSphere (n + 1))).points :=
  sumInl _ _ (standardNumbering (m + 1) (Fin.last m))

/-- The first point of the second piece, in the two pieces. -/
def cutRight (m n : ℕ) : ((standardSphere (m + 1)).union (standardSphere (n + 1))).points :=
  sumInr _ _ (standardNumbering (n + 1) 0)

/-- The maps of rays from the last point of the first piece to the first point of the second. -/
def BlockMap (m n : ℕ) : Type :=
  Module.RaySpace (TangentSpace (𝓡 2)
      (cutLeft m n : ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2)
      (cutRight m n : ((standardSphere (m + 1)).union (standardSphere (n + 1))).surface.carrier))

/-- The glueing data of the standard spheres with `m + 1` and `n + 1` points at the last point of
the first and the first point of the second onto the standard sphere with `m + n` points. -/
def BlockGlueing (m n : ℕ) (c : BlockMap m n) : Type :=
  ((standardSphere (m + 1)).union (standardSphere (n + 1))).Glueing
    (cutLeft m n) (cutRight m n) c (standardSphere (m + n))

variable {m n : ℕ} {c : BlockMap m n}

/-- The points are numbered through the first piece and then through the second. -/
def IsBlockNumbered (G : BlockGlueing m n c) : Prop :=
  (∀ j : Fin m, G.collapse (standardPoint (m + n) (Fin.castAdd n j)) =
      Sum.inl (standardPoint (m + 1) j.castSucc)) ∧
    ∀ j : Fin n, G.collapse (standardPoint (m + n) (Fin.natAdd m j)) =
      Sum.inr (standardPoint (n + 1) j.succ)

/-- The half turn of the points `i`, `i + 1` of the first piece glues to that of the same points
of the glued sphere. -/
def LiftsLeft (G : BlockGlueing m n c) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < m), haveI : NeZero (m + n) := ⟨by omega⟩
    Glueing.IsGluedMorphism G G
      (Morphism.sum ⟨Quot.mk _ (halfTurn (m + 1) (by omega) ⟨i, by omega⟩), 0⟩
        (Morphism.id (standardSphere (n + 1))))
      ⟨Quot.mk _ (halfTurn (m + n) (by omega) ⟨i, by omega⟩), 0⟩

/-- The half turn of the points `i + 1`, `i + 2` of the second piece glues to that of the points
`m + i`, `m + i + 1` of the glued sphere. -/
def LiftsRight (G : BlockGlueing m n c) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n), haveI : NeZero (m + n) := ⟨by omega⟩
    Glueing.IsGluedMorphism G G
      (Morphism.sum (Morphism.id (standardSphere (m + 1)))
        ⟨Quot.mk _ (halfTurn (n + 1) (by omega) ⟨i + 1, by omega⟩), 0⟩)
      ⟨Quot.mk _ (halfTurn (m + n) (by omega) ⟨m + i, by omega⟩), 0⟩

/-- **The frames of a comb of pants exist**: after the first `m` points a pair of pants `P m`, a
four-pointed sphere `Q m` or a disc `R m`, with the half turns of the pieces lifted, and the pants
`P m` under `P (m + 1)` are the other order of the double glueing of `Q m` with `P 2`. -/
def HasBlockFrames : Prop :=
  ∃ (cP : ∀ m, BlockMap m 2) (P : ∀ m, BlockGlueing m 2 (cP m))
    (cQ : ∀ m, BlockMap m 3) (Q : ∀ m, BlockGlueing m 3 (cQ m))
    (cR : ∀ m, BlockMap m 0) (R : ∀ m, BlockGlueing m 0 (cR m)),
    (∀ m, IsBlockNumbered (P m) ∧ IsBlockNumbered (Q m) ∧ IsBlockNumbered (R m)) ∧
    (∀ m, LiftsLeft (P m) ∧ LiftsLeft (Q m) ∧ LiftsRight (Q m) ∧ LiftsLeft (R m)) ∧
    ∀ (m : ℕ) (y : (standardSphere (m + 3)).surface.carrier),
      y ∉ Set.range (P (m + 1)).seam → y ∉ Set.range (Q m).seam →
        Equiv.sumAssoc _ _ _ (Sum.map (P m).collapse id ((P (m + 1)).collapse y)) =
          Sum.map id (P 2).collapse ((Q m).collapse y)

end FarTopology.ConformalBlocks
