import Canon.Topology.Knot.Kontsevich.Carriers

noncomputable section

open Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

/-- The curve `f` meets the level `c` on `D` only where it crosses it or where it has a strict
extremum on the side of the slice: a minimum when the slice lies above `c` (`above`), a maximum
when it lies below. -/
def LevelAdmissible (f : ℝ → ℝ³) (D : Set ℝ) (c : ℝ) (above : Bool) : Prop :=
  ∀ t ∈ D, (f t) 2 = c → deriv (fun s => (f s) 2) t ≠ 0 ∨
    (if above then 0 < deriv (deriv fun s => (f s) 2) t
      else deriv (deriv fun s => (f s) 2) t < 0)

/-- The levels `a < b` cut `K` admissibly: every component meets `a` and `b` as in
`LevelAdmissible` (the arcs at their interior points). -/
def SliceLevelsAdmissible {X₀ : TangleSkeleton} (K : Tangle X₀) (a b : ℝ) : Prop :=
  (∀ i, LevelAdmissible (fun t => K.circ i (Circle.exp t)) univ a true ∧
      LevelAdmissible (fun t => K.circ i (Circle.exp t)) univ b false) ∧
    ∀ j, LevelAdmissible (K.arc j) (Ioo 0 1) a true ∧ LevelAdmissible (K.arc j) (Ioo 0 1) b false

/-- Every library tangle is a slice tangle with the same box and the same oriented image. -/
def ofTangleStatement : Prop :=
  ∀ {X : TangleSkeleton} (T : Tangle X), ∃ S : SliceTangle X,
    S.width = T.width ∧ S.height = T.height ∧ S.orientedImage = T.orientedImage

/-- Every admissible pair of levels `0 ≤ a < b ≤ h` inside the box of `K` cuts a slice of `K`
on some skeleton: the part of `K` on which `a ≤ t ≤ b` is a slice tangle. -/
def sliceExistsStatement : Prop :=
  ∀ {X₀ : TangleSkeleton} (K : Tangle X₀) (a b : ℝ), 0 ≤ a → a < b → b ≤ K.height →
    SliceLevelsAdmissible K a b → ∃ (X : TangleSkeleton) (S : SliceTangle X),
      SliceTangle.IsSliceOf K a b S

section Super

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- Each homogeneous `x` acts on `S(𝔤)` by exactly one superderivation extending `ad x`. -/
def superAdjointStatement (g : LieSuperalgebra 𝓛) : Prop :=
  ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∃! D, IsSuperAdjoint g p x D

/-- The action is one of the Lie superalgebra: `D_{[x,y]} = D_x D_y - (-1)^{p q} D_y D_x`. -/
def superAdjointBracketStatement (g : LieSuperalgebra 𝓛) : Prop :=
  ∀ (p q : ZMod 2) (x y : L) (D E F : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛),
    x ∈ 𝓛 p → y ∈ 𝓛 q → IsSuperAdjoint g p x D → IsSuperAdjoint g q y E →
      IsSuperAdjoint g (p + q) (g.bracket x y) F →
        F = D ∘ₗ E - (-1 : k) ^ (p.val * q.val) • (E ∘ₗ D)

variable (𝓛) in
/-- For an even form `B`, every homogeneous `x` has exactly one contraction by `B(x, ·)`. -/
def contractionStatement (B : LinearMap.BilinForm k L) : Prop :=
  (∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → p ≠ q → B x y = 0) →
    ∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∃! D, IsContraction (𝓛 := 𝓛) B p x D

/-- The metric pairing, with the generator acting from the right: for an even form `B`
invariant under the bracket there is a pairing `P` with `P(1, 1) = 1`, `P(1, y t) = 0` and
`P(s x, t) = P(s, ∂_x t)` that vanishes on the coinvariant relations against the invariants.
Supersymmetry and nondegeneracy of `B` are not used. -/
def superPairingRightStatement (g : LieSuperalgebra 𝓛) (B : LinearMap.BilinForm k L) : Prop :=
  (∀ (p q : ZMod 2) (x y : L), x ∈ 𝓛 p → y ∈ 𝓛 q → p ≠ q → B x y = 0) →
  (∀ x y z : L, B (g.bracket x y) z = B x (g.bracket y z)) →
    ∃ P : SuperSymmetricAlgebra 𝓛 →ₗ[k] SuperSymmetricAlgebra 𝓛 →ₗ[k] k,
      P 1 1 = 1 ∧ (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) ∧
      (∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, P (s * superSymι 𝓛 x) t = P s (D t)) ∧
      ∀ s ∈ superCoinvariantRel g, ∀ t ∈ superInvariants g, P s t = 0

end Super

end KontsevichCarriers
