/-
The string-net space of a cell decomposition does not depend on the auxiliary choices.
-/
import Canon.StringNet.ReorientRebase

/-!
# Independence of the orientation of the edges and the first sides of the faces

The string-net space `StringNet.space` of a cell decomposition is written with two auxiliary
choices: an orientation of the edges and a first side of every face. Over a linear pivotal
category the isomorphism `StringNet.reorientRebase` shows that the spaces for any two
orientations and any two choices of first sides are isomorphic.

## Main results

* `StringNet.nonempty_space_linearEquiv`: the spaces for two orientations and two choices of a
  side of every face are isomorphic.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D}

/-- **The string-net space does not depend on the orientation of the edges and the first sides
of the faces.** When `base f` and `base' f` are sides of the face `f` for every `f`, the
string-net spaces for two orientations `o`, `o'` of the edges and the first sides `base`,
`base'` are isomorphic. -/
theorem nonempty_space_linearEquiv (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M.face (base' f) = f) :
    Nonempty (space k C M o base ≃ₗ[k] space k C M o' base') :=
  ⟨reorientRebase k o o' fun f => (hbase f).trans (hbase' f).symm⟩

end StringNet
