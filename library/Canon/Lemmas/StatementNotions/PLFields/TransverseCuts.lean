/-
Cuts that are transverse to polyhedra.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs
import Canon.StatementNotions.PLManifold

/-!
# Transverse cuts

A cut of a piecewise-linear manifold is transverse to a family of polyhedra, for instance to the
cells of an embedded cell complex, if near the cut all of them are products of their intersection
with the cut and a line.

## Main definitions

* `PLBlob.IsTransverse W Y 𝓢`: the cut `Y` of `W` is transverse to the polyhedra in `𝓢`.
* `PLBlob.Gluing.cut g`: the place where a manifold is glued to itself.
-/

open Set Topology

noncomputable section

namespace PLBlob

/-- The cut `Y` of `W` is **transverse** to the polyhedra in `𝓢`: near each point of `Y`, the space
`W` is the product of `Y` and a line, and every `S ∈ 𝓢` is the product of `S ∩ Y` and this line.

See more: morrison-walker-blob-complex p.58 -/
def IsTransverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W Y : Set V)
    (𝓢 : Set (Set V)) : Prop :=
  ∀ y ∈ Y, ∃ f g, PLTopology.IsGermIso f g W y (Y ×ˢ univ) (y, (0 : ℝ)) ∧
    (∀ᶠ z in 𝓝[Y] y, f z = (z, 0)) ∧ ∀ S ∈ 𝓢, ∀ᶠ z in 𝓝[W] y, z ∈ S ↔ (f z).1 ∈ S

/-- The **cut** of a gluing: the place in `W` where `X` is glued to itself. -/
def Gluing.cut {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) : Set W :=
  range (g.proj ∘ X.incl ∘ g.fst)

end PLBlob

end
