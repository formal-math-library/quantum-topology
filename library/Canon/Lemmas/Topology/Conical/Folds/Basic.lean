import Canon.Lemmas.Topology.Conical.WithWalls

/-!
# Folds over walls and open mapping cylinders

A link map of manifolds with walls is a proper map `p` from an open part `U` of `X₁` to `X₀`.  Off
the walls of `X₀` it is a finite covering.  Over a wall it is a fold: in suitable charts it keeps
the coordinates of the wall, and over the wall it is a product.  Its open mapping cylinder consists
of `X₀` and of `X₁ × (0, 1)`.

## Main definitions

* `Topology.Fold.IsFoldAt`: near a point of a wall the map is a fold.
* `Topology.Fold.IsCover`: finitely many charts of the source over a chart of the target.
* `Topology.Fold.IsEvenAt`: near a point off the walls the map is a finite covering.
* `Topology.Fold.IsFoldMap`: the two conditions together.
* `Topology.Fold.IsOpenCylinder`: open mapping cylinders.
* `Topology.Fold.IsSheetChart`: their charts at the points of `X₀` off the walls.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology.Fold

variable {E V V' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {δ : ℝ} {s : Set ℤˣ}

/-- The box of size `δ` in `E × ℝ`. -/
def box (E : Type) [NormedAddCommGroup E] (δ : ℝ) : Set (E × ℝ) :=
  {z | ‖z.1‖ < δ ∧ |z.2| < δ}

/-- The part of the box on the sides `s` of the wall `E × {0}`. -/
def sideBox (E : Type) [NormedAddCommGroup E] (s : Set ℤˣ) (δ : ℝ) : Set (E × ℝ) :=
  {z ∈ box E δ | z.2 ∈ range (OpenCone.height (s := s))}

/-- The map `c` parametrises an open part of `S` by the sides `s` of the wall in the box of size
`δ`, smoothly and with a smooth inverse `φ`.  The points of the wall are those of `A`, or there are
both sides and no points of `A`. -/
structure IsBoxChart (S A : Set V) (s : Set ℤˣ) (δ : ℝ) (c : E × ℝ → V) (φ : V → E × ℝ) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ c (box E δ)
  contDiffOn_inv : ContDiffOn ℝ ∞ φ (c '' sideBox E s δ)
  left_inv : ∀ z ∈ sideBox E s δ, φ (c z) = z
  exists_isOpen : ∃ O, IsOpen O ∧ S ∩ O = c '' sideBox E s δ
  mem_wall : (∀ z ∈ sideBox E s δ, c z ∈ A ↔ z.2 = 0) ∨ s = univ ∧ ∀ z ∈ sideBox E s δ, c z ∉ A

/-- The data of a chart of the source of a fold: its sides, its parametrisation with the inverse,
and the height of the image over the wall. -/
structure Chart (E V : Type) where
  /-- The sides. -/
  sides : Set ℤˣ
  /-- The parametrisation. -/
  param : E × ℝ → V
  /-- Its inverse. -/
  inv : V → E × ℝ
  /-- The height of the image. -/
  height : E × ℝ → ℝ

/-- In the chart `C` of the part `U` and the chart `c₀` of the target the map `p` is a fold over the
wall: it keeps `E`, and on every side either all points lie over the wall, or their distance to the
wall grows with the distance in the chart. -/
structure IsFoldChart (U A : Set V) (p : V → V') (s₀ : Set ℤˣ) (δ₀ : ℝ) (c₀ : E × ℝ → V') (δ : ℝ)
    (C : Chart E V) : Prop where
  isBoxChart : IsBoxChart U A C.sides δ C.param C.inv
  contDiffOn : ContDiffOn ℝ ∞ C.height (box E δ)
  map_eq : ∀ z ∈ sideBox E C.sides δ, (z.1, C.height z) ∈ sideBox E s₀ δ₀ ∧
    p (C.param z) = c₀ (z.1, C.height z)
  height_zero : ∀ u, ‖u‖ < δ → C.height (u, 0) = 0
  flat_or : ∀ ε ∈ C.sides, (∀ z ∈ sideBox E C.sides δ, 0 < (ε : ℤ) * z.2 → C.height z = 0) ∨
    ∀ z ∈ sideBox E C.sides δ, 0 < (ε : ℤ) * z.2 →
      0 < z.2 * C.height z * fderiv ℝ C.height z (0, 1)

/-- Near the point `b` of the wall `A₀` the map `p` is a fold, and over the wall it is a product. -/
def IsFoldAt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X₀ A₀ : Set V') (U A : Set V)
    (p : V → V') (b : V') : Prop :=
  ∃ (s₀ : Set ℤˣ) (δ₀ : ℝ) (c₀ : E × ℝ → V') (φ₀ : V' → E × ℝ)
    (C : {x ∈ U | p x = b} → Chart E V) (δ : {x ∈ U | p x = b} → ℝ),
    0 < δ₀ ∧ IsBoxChart X₀ A₀ s₀ δ₀ c₀ φ₀ ∧ c₀ 0 = b ∧
      (∀ z ∈ sideBox E s₀ δ₀, c₀ z ∈ A₀ ↔ z.2 = 0) ∧
      (∀ x, 0 < δ x ∧ IsFoldChart U A p s₀ δ₀ c₀ (δ x) (C x) ∧ (C x).param 0 = x.1) ∧
      ∀ x y u t t', (u, t) ∈ sideBox E (C x).sides (δ x) → (u, t') ∈ sideBox E (C y).sides (δ y) →
        (C x).height (u, t) = 0 → (C x).param (u, t) = (C y).param (u, t') →
          ∀ v, ‖v‖ < δ x → ‖v‖ < δ y → (C x).param (v, t) = (C y).param (v, t')

/-- Finitely many charts of the source over a chart `c₀` of the target, of the same size `δ`, which
contain all points over a neighbourhood of the centre.  Two charts only meet over the wall, and
there the map is a product. -/
structure IsCover (X₀ A₀ : Set V') (U A : Set V) (p : V → V') (s₀ : Set ℤˣ) (δ₀ : ℝ)
    (c₀ : E × ℝ → V') (φ₀ : V' → E × ℝ) {J : Type} (C : J → Chart E V) (δ : ℝ) : Prop where
  finite : Finite J
  pos : 0 < δ
  le : δ ≤ δ₀
  isBoxChart : IsBoxChart X₀ A₀ s₀ δ₀ c₀ φ₀
  mem_wall : ∀ z ∈ sideBox E s₀ δ₀, c₀ z ∈ A₀ ↔ z.2 = 0
  isFoldChart : ∀ j, IsFoldChart U A p s₀ δ₀ c₀ δ (C j)
  height_eq : ∀ i j, i ≠ j → ∀ z ∈ sideBox E (C i).sides δ, ∀ z' ∈ sideBox E (C j).sides δ,
    (C i).param z = (C j).param z' → (C i).height z = 0
  param_eq : ∀ i j u t t', (u, t) ∈ sideBox E (C i).sides δ → (u, t') ∈ sideBox E (C j).sides δ →
    (C i).height (u, t) = 0 → (C i).param (u, t) = (C j).param (u, t') →
      ∀ v, ‖v‖ < δ → (C i).param (v, t) = (C j).param (v, t')
  covers : ∃ η > 0, ∀ y ∈ U, p y ∈ c₀ '' sideBox E s₀ η →
    ∃ j, ∃ z ∈ sideBox E (C j).sides (δ / 2), (C j).param z = y

/-- The space `S` is the open mapping cylinder of the map `p` from the part `U` of `X₁` to `X₀`: it
consists of `X₀` and of `X₁ × (0, 1)`, and a point `(y, t)` of the second part is near the point `x`
of the first if `t` is small, `y` lies in `U` and `p y` is near `x`. -/
structure IsOpenCylinder {S : Type} [TopologicalSpace S] (X₀ : Set V') (X₁ U : Set V) (p : V → V')
    (i₀ : X₀ → S) (i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S) : Prop where
  isOpenEmbedding : IsOpenEmbedding i₁
  injective : Function.Injective i₀
  range_eq : range i₀ = (range i₁)ᶜ
  hasBasis (x : X₀) : (𝓝 (i₀ x)).HasBasis (fun O : Set V' × ℝ => O.1 ∈ 𝓝 x.1 ∧ 0 < O.2) fun O =>
    i₀ '' {y | y.1 ∈ O.1} ∪ i₁ '' {z | z.1.1 ∈ U ∧ p z.1.1 ∈ O.1 ∧ z.1.2 < O.2}

/-- A chart of an open mapping cylinder at a point of `X₀` over which there are `k` points of `U`:
its sheets are smooth up to the cone-locus, and they do not meet the walls `A`. -/
structure IsSheetChart {S : Type} [TopologicalSpace S] {X₀ : Set V'} {X₁ : Set V} (U A : Set V)
    (i₀ : X₀ → S) (i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S) {m k : ℕ}
    (ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S) : Prop where
  isOpenEmbedding : IsOpenEmbedding ψ
  exists_base : ∃ (a : EuclideanSpace ℝ (Fin m) → V') (v : V' → EuclideanSpace ℝ (Fin m)),
    ContDiff ℝ ∞ a ∧ ContDiffOn ℝ ∞ v (range a) ∧
      ∀ q, v (a q) = q ∧ ∃ h, ψ (q, OpenCone.apex) = i₀ ⟨a q, h⟩
  exists_sheets : ∃ (a : Fin k → EuclideanSpace ℝ (Fin m) × ℝ → V)
      (b : Fin k → EuclideanSpace ℝ (Fin m) × ℝ → ℝ)
      (v : Fin k → V × ℝ → EuclideanSpace ℝ (Fin m) × ℝ),
    (∀ j, ContDiffOn ℝ ∞ (a j) {z | 0 ≤ z.2} ∧ ContDiffOn ℝ ∞ (b j) {z | 0 ≤ z.2}) ∧
      (∀ j q, a j (q, 0) ∈ U ∧ 0 < b j (q, 0)) ∧
        (∀ q, Function.Injective fun j => a j (q, 0)) ∧
          (∀ j, ContDiffOn ℝ ∞ (v j) ((fun z => (a j z, z.2 * b j z)) '' {z | 0 < z.2})) ∧
            ∀ j z, 0 < z.2 → v j (a j z, z.2 * b j z) = z ∧
              a j z ∉ A ∧ ∃ h, ψ (z.1, OpenCone.mk z.2.toNNReal j) = i₁ ⟨(a j z, z.2 * b j z), h⟩

/-- Near the point `x` the set `X₀` has a smooth chart over which `U` consists of finitely many
smooth sheets. -/
def IsEvenAt (m : ℕ) (X₀ : Set V') (U : Set V) (p : V → V') (x : V') : Prop :=
  ∃ (a : EuclideanSpace ℝ (Fin m) → V') (v : V' → EuclideanSpace ℝ (Fin m)) (k : ℕ)
    (σ : Fin k → EuclideanSpace ℝ (Fin m) → V), ContDiff ℝ ∞ a ∧ ContDiffOn ℝ ∞ v (range a) ∧
      (∀ q, v (a q) = q) ∧ (∃ O, IsOpen O ∧ X₀ ∩ O = range a) ∧ x ∈ range a ∧
        (∀ j, ContDiff ℝ ∞ (σ j)) ∧ (∀ q, Function.Injective fun j => σ j q) ∧
          ∀ y q, y ∈ U ∧ p y = a q ↔ ∃ j, σ j q = y

/-- The map `p` from the open part `U` of the manifold `X₁`, with the walls `A`, to the manifold
`X₀`, with the walls `A₀` of dimension `n`, is a link map: it is smooth and proper and takes walls to
walls, it is a fold over the walls, and off the walls it is a finite covering. -/
structure IsFoldMap (n : ℕ) (X₀ A₀ : Set V') (X₁ U A : Set V) (p : V → V') : Prop where
  exists_isOpen : ∃ O, IsOpen O ∧ X₁ ∩ O = U
  contDiffOn : ContDiffOn ℝ ∞ p U
  mapsTo : MapsTo p U X₀
  mapsTo_wall : MapsTo p (U ∩ A) A₀
  proper : ∀ K ⊆ X₀, IsCompact K → IsCompact (U ∩ p ⁻¹' K)
  wall_subset : A₀ ⊆ X₀
  exists_isClosed : ∃ Z, IsClosed Z ∧ X₀ ∩ Z = A₀
  isFoldAt : ∀ b ∈ A₀, IsFoldAt (EuclideanSpace ℝ (Fin n)) X₀ A₀ U A p b
  isEvenAt : ∀ x ∈ X₀ \ A₀, IsEvenAt (n + 1) X₀ U p x

end Topology.Fold

end
