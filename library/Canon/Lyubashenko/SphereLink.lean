import Canon.Knot.IntFramed
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lyubashenko.LinkNumber
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The number of a framed link of the 3-sphere

Surgery presentations are framed links of `S³` with integer framings, without a numbering or an
orientation of their components, while the tangle of a link is cut out of a link of
`ℝ × ℝ × ℝ` with a normal field. The second presents the first when it is carried onto it by
`(x, y, z) ↦ (x, y, z) ∈ ℝ³ ⊆ S³` and its self-linking numbers are the framings.

## Main definitions

* `Knot.FramedLink.PresentsSphereLink`: a framed link of space presents one of the sphere.
* `Lyubashenko.IsSphereLinkValue`: the number `τ(L, Λ)` of a framed link of the sphere.
-/

open scoped Manifold
open Metric CategoryTheory MonoidalCategory

namespace Knot.FramedLink

/-- The framed link `K` of `ℝ × ℝ × ℝ` presents the integer-framed link `L` of the 3-sphere: read
in Euclidean space by `(x, y, z) ↦ (x, y, z)`, its components have self-linking numbers which,
with the curves, make an integer-framed link whose image in the sphere is isotopic to `L` as a
framed link without numbering or orientation of the components.

See more: standard textbooks
Convention: `ℝ × ℝ × ℝ` has the orientation of the coordinates in this order, and the sphere that for which inverse stereographic projection keeps linking numbers. -/
def PresentsSphereLink {n : ℕ} (K : FramedLink (ℝ × ℝ × ℝ) n)
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (f : Fin n → ℤ),
    (∀ i t, K'.toFun i t = !₂[(K.toFun i t).1, (K.toFun i t).2.1, (K.toFun i t).2.2]) ∧
    (∀ i t, K'.framing i t = !₂[(K.framing i t).1, (K.framing i t).2.1, (K.framing i t).2.2]) ∧
    (∀ i, (K'.component i).IsSelfLinkingNumber (f i)) ∧
    (⟨K'.toLink, f⟩ : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n).toSphere.IsotopicB L

end Knot.FramedLink

namespace Lyubashenko

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The scalar `t` is a value `τ(L, Λ)` of the framed link `L` of the 3-sphere at the morphism
`Λ : 𝟙 ⟶ F` to the coend `F` of `X ⊗ X∨` in a ribbon category: some framed link of space presents
`L`, some tangle is cut out of it, the morphisms that this tangle represents in the colours induce
`Φ : F^{⊗n} ⟶ 𝟙`, and `Φ ∘ Λ^{⊗n}` is `t` times the identity of the unit object.

See more: lyubashenko-invariants-mcg p.54
See more: lyubashenko-invariants-mcg p.55
Convention: a relation over all presenting links, numberings, orientations and cuts; that it has one and only one value is not part of it; the coend lies in `C` itself. -/
def IsSphereLinkValue (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (t : k) :
    Prop :=
  ∃ K : Knot.FramedLink (ℝ × ℝ × ℝ) n, K.PresentsSphereLink L ∧
    ∃ (f : TangleB.FT.of (cutWord n) ⟶ TangleB.FT.of []) (hf : IsCutTangle f K)
      (Φ : BraidRep.tensorPow F n ⟶ 𝟙_ C) (hΦ : IsInducedMorphism hθ (𝟭 C) hF hf Φ),
      linkNumber hθ (𝟭 C) hΦ Λ = t • 𝟙 (𝟙_ C)

end Lyubashenko
