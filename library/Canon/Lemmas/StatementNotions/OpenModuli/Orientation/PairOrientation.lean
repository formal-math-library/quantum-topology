/-
Orientations of the determinant lines of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.OutgoingPart

/-!
# Orientations of families of surfaces

The chains on the moduli spaces of surfaces have coefficients in powers of a local system of lines,
the determinant of the cohomology of a surface relative to its outgoing boundaries.  A section of
this local system over a simplex is a multiple of an orientation, which is a generator of the
determinant line of the whole family.

## Main definitions

* `StatementNotions.OpenModuli.PairOrientation`: orientations of pairs of spaces.
* `StatementNotions.OpenModuli.PairOrientation.IsProduct`: products along the exact sequence of a
  triple.
* `StatementNotions.OpenModuli.SurfaceFamily.DetOrientation`: orientations of families of surfaces.
* `StatementNotions.OpenModuli.SurfaceFamily.degree`: the degree of the determinant line.
* `StatementNotions.OpenModuli.SurfaceFamily.IsCarried`: the action of isomorphisms.
* `StatementNotions.OpenModuli.SurfaceFamily.IsGlued`: the orientation of a surface that consists of
  two pieces.
-/

open AlgebraicTopology ChainFactorization Function Module Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]

/-- An orientation of the pair `(S, A)`: a generator of the line `det H⁰(S, A) ⊗ (det H¹(S, A))⁻¹`
of its integral cohomology, given by its coordinates `1` or `-1` with respect to the generators that
bases of the two groups define. -/
def PairOrientation (A : Set S) : Type u :=
  {o : ∀ m n : ℕ, Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0) →
      Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1) → ℤˣ //
    ∀ m n b b' c c', (o m n b' c' : ℤ) = b.det b' * c.det c' * o m n b c}

namespace PairOrientation

variable {A : Set S} {B : Set T} {C : Set Z}

/-- The opposite orientation. -/
instance : Neg (PairOrientation A) :=
  ⟨fun o => ⟨fun m n b c => -o.1 m n b c, fun m n b b' c c' => by
    rw [Units.val_neg, Units.val_neg, o.2 m n b b' c c', mul_neg]⟩⟩

/-- The orientation of a pair without cohomology given by the number `1`. -/
def IsOne (o : PairOrientation A) : Prop :=
  ∃ b c, o.1 0 0 b c = 1

/-- The pullback of an orientation along a map of pairs that is bijective on cohomology. -/
def pull (f : C(S, T)) (h : MapsTo f A B)
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) (o : PairOrientation B) :
    PairOrientation A :=
  ⟨fun m n b c => o.1 m n (b.map (LinearEquiv.ofBijective _ (hf 0 two_pos)).symm)
    (c.map (LinearEquiv.ofBijective _ (hf 1 one_lt_two)).symm), fun m n b b' c c' => by
    rw [o.2 m n (b.map (LinearEquiv.ofBijective _ (hf 0 two_pos)).symm)
      (b'.map (LinearEquiv.ofBijective _ (hf 0 two_pos)).symm)
      (c.map (LinearEquiv.ofBijective _ (hf 1 one_lt_two)).symm)
      (c'.map (LinearEquiv.ofBijective _ (hf 1 one_lt_two)).symm), Basis.det_map, Basis.det_map]
    congr 3 <;> exact funext fun i => by simp⟩

/-- The orientation `o` of `(S, A)` is the pullback of the orientation `o'` of `(T, B)` along `f`,
which is bijective on cohomology. -/
def IsPullback (f : C(S, T)) (o : PairOrientation A) (o' : PairOrientation B) : Prop :=
  ∃ h hf, o'.pull f h hf = o

/-- The orientation `o''` of `(Z, C)` is the product of the orientations `o` of `(Z, W)` and `o'` of
`(W, C)`: its coordinate is the product of theirs, up to a sign, at bases that are adapted to the
exact sequence `0 → H⁰(Z, W) → H⁰(Z, C) → H⁰(W, C) → H¹(Z, W) → H¹(Z, C) → H¹(W, C) → 0`.  The sign
comes from the exchange of factors of `(det H¹(Z, W))⁻¹` with later ones. -/
def IsProduct {W : Set Z} (h : C ⊆ W) (o : PairOrientation W)
    (o' : PairOrientation (Subtype.val ⁻¹' C : Set W)) (o'' : PairOrientation C) : Prop :=
  ∃ (a b c d e : ℕ) (x : Basis (Fin a) ℤ (relativeCohomology ℤ Z ℤ W 0))
    (x' : Basis (Fin (c + d)) ℤ (relativeCohomology ℤ Z ℤ W 1))
    (y : Basis (Fin (c + b)) ℤ (relativeCohomology ℤ W ℤ (Subtype.val ⁻¹' C) 0))
    (y' : Basis (Fin e) ℤ (relativeCohomology ℤ W ℤ (Subtype.val ⁻¹' C) 1))
    (z : Basis (Fin (a + b)) ℤ (relativeCohomology ℤ Z ℤ C 0))
    (z' : Basis (Fin (d + e)) ℤ (relativeCohomology ℤ Z ℤ C 1)),
    (∀ i, relativeCohomology.map ℤ ℤ 0 (.id Z) (fun _ hz => h hz) (x i) = z (i.castAdd b)) ∧
    (∀ i : Fin b, relativeCohomology.map ℤ ℤ 0 ((ContinuousMap.id Z).restrict W)
      (mapsTo_preimage _ _) (z (i.natAdd a)) = y (i.natAdd c)) ∧
    (∀ i : Fin c, relativeCohomology.connecting ℤ ℤ W _ 0 (y (i.castAdd b)) = x' (i.castAdd d)) ∧
    (∀ i : Fin d, relativeCohomology.map ℤ ℤ 1 (.id Z) (fun _ hz => h hz) (x' (i.natAdd c)) =
      z' (i.castAdd e)) ∧
    (∀ i, relativeCohomology.map ℤ ℤ 1 ((ContinuousMap.id Z).restrict W)
      (mapsTo_preimage _ _) (z' (i.natAdd d)) = y' i) ∧
    o''.1 _ _ z z' = (-1) ^ (d * (b + e)) * o.1 _ _ x x' * o'.1 _ _ y y'

/-- The orientation `o''` of `(Z, C)` is glued from the orientations `o` of `(S, A)` and `o'` of
`(T, B)`: it is their product, where excision replaces `(S, A)` by `(Z, W)` and `(T, B)` by `(W, C)`
for the union `W` of `C` and the image of `T`. -/
def IsGlued (f : C(S, Z)) (g : C(T, Z)) (o : PairOrientation A) (o' : PairOrientation B)
    (o'' : PairOrientation C) : Prop :=
  ∃ (g' : C(T, ↥(C ∪ range g))) (p p' : PairOrientation _), (∀ y, g' y = g y) ∧
    IsPullback f o p ∧ IsPullback g' o' p' ∧ IsProduct (C := C) subset_union_left p p' o''

end PairOrientation

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {n : ℕ}

/-- An orientation of a family of surfaces: a generator of the determinant line of the cohomology of
its total space relative to the outgoing collars. -/
abbrev DetOrientation (X : SurfaceFamily α β n) : Type := PairOrientation X.outgoingPart

/-- The maps `φ` from the members of `X` to those of `Y` carry the orientation `o` to `o'`. -/
def IsCarried {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) (o : X.DetOrientation)
    (o' : Y.DetOrientation) : Prop :=
  ∃ f, (∀ q, f q = (q.1, φ q.1 q.2)) ∧ PairOrientation.IsPullback f o o'

/-- The orientation `o''` of `Z`, which consists of an earlier piece `X` and a later piece `Y`, is
glued from `o` and `o'`. -/
def IsGlued {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}
    (i : ExtendedSimplex n → X.carrier → Z.carrier) (j : ExtendedSimplex n → Y.carrier → Z.carrier)
    (o : X.DetOrientation) (o' : Y.DetOrientation) (o'' : Z.DetOrientation) : Prop :=
  ∃ f g, (∀ q, f q = (q.1, i q.1 q.2)) ∧ (∀ q, g q = (q.1, j q.1 q.2)) ∧
    PairOrientation.IsGlued f g o o' o''

end SurfaceFamily

end StatementNotions.OpenModuli
