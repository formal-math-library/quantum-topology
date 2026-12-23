import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended.FiniteHomCategory

noncomputable section

namespace CorBGModel

open CategoryTheory CategoryTheory.FinGroupoid

/-- The cyclic group of order three, written multiplicatively.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
abbrev G : Type := Multiplicative (ZMod 3)

/-- The classifying groupoid `BG`, one object with automorphism group `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
abbrev BG : Type := SingleObj G

/-- `BG` is a finite groupoid.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
instance isFinite_BG : Groupoid.IsFinite BG :=
  ⟨inferInstanceAs (Finite Unit), fun _ _ => inferInstanceAs (Finite G)⟩

/-- `BG` as an object of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
abbrev BGf : FinGroupoid.{0} := ⟨BG⟩

/-- An arrow of `BG` read as the group element that it is.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
def toG {a b : BG} (f : a ⟶ b) : G := f

/-- The generator `g` of `G`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
def g : G := Multiplicative.ofAdd 1

/-- The only object of `BG`.
See more: Teleman, Five lectures on topological field theory, Example 3.8, pdf p. 16.
-/
abbrev star : BG := SingleObj.star G

/-- The interval 1-morphism `BG ← BG → BG` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.
-/
abbrev I : BGf.Hom BGf := Hom.id BGf

/-- The interval correspondence `BG ← BG → BG` as a correspondence of groupoids.
See more: Teleman, Five lectures on topological field theory, §3.5 and §3.7, pdf pp. 15–16.
-/
abbrev Ic : Groupoid.Correspondence.{0} BG BG := Groupoid.Correspondence.id BG

/-- The compatibility over `BG × BG` that multiplies by `(a, b)`, for `a, b ∈ G`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
-/
def twist (a b : G) : Ic.toProd ≅ 𝟭 BG ⋙ Ic.toProd :=
  NatIso.ofComponents
    (fun _ =>
      { hom := show _ ⟶ _ from ((a, b) : G × G)
        inv := show _ ⟶ _ from ((a⁻¹, b⁻¹) : G × G)
        hom_inv_id := Prod.ext (@inv_mul_cancel G _ a) (@inv_mul_cancel G _ b)
        inv_hom_id := Prod.ext (@mul_inv_cancel G _ a) (@mul_inv_cancel G _ b) })
    (fun f => Prod.ext (@mul_comm G _ a f) (@mul_comm G _ b f))

/-- The twisted graph `Ic ← BG → Ic` of `𝟭`, compatible over `BG × BG` by `(a, b)`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
-/
abbrev tw (a b : G) : Ic.Hom2 Ic :=
  Groupoid.Correspondence.Hom2.ofFunctor (X := Ic) (X' := Ic) (𝟭 BG) (twist a b)

/-- The twisted graph `tw a b` as a finite 2-morphism `I ⇒ I` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
-/
def twF (a b : G) : FinGroupoid.Hom2 I I where
  toHom2 := tw a b
  isFinite := isFinite_BG

/-- The square correspondence `BG ← BG × BG → BG` (both projections), not the identity.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
-/
abbrev Sq : Groupoid.Correspondence.{0} BG BG :=
  ⟨BG × BG, CategoryTheory.Prod.fst BG BG, CategoryTheory.Prod.snd BG BG⟩

/-- The square correspondence as a 1-morphism `BG → BG` of `Cor_2`.
See more: Teleman, Five lectures on topological field theory, §3.7, pdf p. 16.
-/
abbrev SqF : BGf.Hom BGf where
  toCorrespondence := Sq
  isFinite := Groupoid.IsFinite.prod BG BG

end CorBGModel
