/-
Braided G-crossed structures on the skeletal pointed category of a monoid.
-/
import Canon.TensorCat.GCrossed
import Canon.Lemmas.TensorCat.PointedSkelCrossed

/-!
# Braided G-crossed structures on the skeletal pointed category

The gradings, actions and crossed braidings of `Canon.Lemmas.TensorCat.PointedSkelCrossed` are
assembled into braided `G`-crossed structures on the skeletal pointed category `PointedSkel k A`
of a monoid `A`:

* `TensorCat.PointedSkel.crossed d Φ c`: the structure given by a crossed module `d : A →* G`,
  `Φ : G →* MulAut A` and scalars `c a b` for the braiding;
* `TensorCat.PointedSkel.crossedBichar k G ε`: the `ℤ`-graded lines with braiding
  `ε ^ (a * b)`, concentrated in degree `1` with trivial action;
* `TensorCat.PointedSkel.crossedTwist m`: every object in degree `1`, braiding of scalar `1`,
  and `G` acting by identity functors with tensor structures of scalars `m g a b`;
* `TensorCat.PointedSkel.crossedUntwisted k A G`, `TensorCat.PointedSkel.crossedSignTwist k`:
  the trivial family `m = 1`, and the sign family on the group with two elements.
-/

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory

universe w w' u

/-- The braided `G`-crossed structure on the skeletal pointed category of `A` given by a
crossed module `d : A →* G`, `Φ : G →* MulAut A` and scalars `c a b` for the braiding. -/
def crossed {k : Type w} [Field k] {A : Type u} [Monoid A] {G : Type w'} [Group G]
    (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
    (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
    (hP : ∀ a b : A, Φ (d a) b * a = a * b)
    (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
    (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
    (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) :
    BraidedGCrossed k G (PointedSkel k A) where
  grading := PointedSkel.grading k d
  action := PointedSkel.action k Φ
  braiding := PointedSkel.braidIso d Φ hP c
  map_add := PointedSkel.action_map_add Φ
  map_smul := PointedSkel.action_map_smul Φ
  map_component := PointedSkel.action_map_component d Φ hd
  braiding_naturality_left := PointedSkel.braidIso_naturality_left d Φ hP c
  braiding_naturality_right := PointedSkel.braidIso_naturality_right d Φ hP c
  hexagon_forward := PointedSkel.braidIso_hexagon_forward d Φ hP c hc₁
  hexagon_reverse := PointedSkel.braidIso_hexagon_reverse d Φ hP c hc₂
  braiding_action g h X hX Y := PointedSkel.braidIso_action d Φ hP c hc₃ g h X hX _ Y

/-- The braided category of `ℤ`-graded lines with braiding `c_{a,b} = ε ^ (a * b)`, as a
braided `G`-crossed category concentrated in degree `1` with trivial action. -/
def crossedBichar (k : Type w) [Field k] (G : Type w') [Group G] (ε : kˣ) :
    BraidedGCrossed k G (PointedSkel k (Multiplicative ℤ)) :=
  crossed (1 : Multiplicative ℤ →* G) (1 : G →* MulAut (Multiplicative ℤ))
    (fun a b => ε ^ (a.toAdd * b.toAdd))
    (fun g a => by simp) (fun a b => by simp [mul_comm])
    (fun a b b' => by simp [mul_add, zpow_add]) (fun a a' b => by simp [add_mul, zpow_add])
    (fun _ _ _ => rfl)

/-- The skeletal pointed category of a commutative monoid `A`, with every object in degree `1`
and the braiding of scalar `1`, on which `G` acts by identity functors: the tensor structure
of `T_g` has scalar `m g a b` on the objects of labels `a` and `b`, for symmetric
bimultiplicative maps `m g` on `A` that are multiplicative in `g`. -/
def crossedTwist {k : Type w} [Field k] {A : Type u} [CommMonoid A] {G : Type w'} [Group G]
    (m : G → A → A → kˣ)
    (hm₁ : ∀ g a b b', m g a (b * b') = m g a b * m g a b')
    (hm₂ : ∀ g a a' b, m g (a * a') b = m g a b * m g a' b)
    (hm₃ : ∀ g h a b, m (g * h) a b = m g a b * m h a b)
    (hm₄ : ∀ g a b, m g a b = m g b a) : BraidedGCrossed k G (PointedSkel k A) where
  grading := PointedSkel.grading k (1 : A →* G)
  action := PointedSkel.twistAction k m hm₁ hm₂ hm₃
  braiding := PointedSkel.twistBraidIso m hm₁ hm₂ hm₃
  map_add := PointedSkel.twistAction_map_add m hm₁ hm₂ hm₃
  map_smul := PointedSkel.twistAction_map_smul m hm₁ hm₂ hm₃
  map_component := PointedSkel.twistAction_map_component m hm₁ hm₂ hm₃
  braiding_naturality_left := PointedSkel.twistBraidIso_naturality_left m hm₁ hm₂ hm₃
  braiding_naturality_right := PointedSkel.twistBraidIso_naturality_right m hm₁ hm₂ hm₃
  hexagon_forward := PointedSkel.twistBraidIso_hexagon_forward m hm₁ hm₂ hm₃
  hexagon_reverse := PointedSkel.twistBraidIso_hexagon_reverse m hm₁ hm₂ hm₃
  braiding_action g h X hX Y :=
    PointedSkel.twistBraidIso_action m hm₁ hm₂ hm₃ hm₄ g h X hX _ Y

/-- The skeletal pointed category of a commutative monoid, with every object in degree `1` and
the braiding of scalar `1`, on which `G` acts by identity functors with trivial tensor
structures. -/
def crossedUntwisted (k : Type w) [Field k] (A : Type u) [CommMonoid A] (G : Type w')
    [Group G] : BraidedGCrossed k G (PointedSkel k A) :=
  crossedTwist (fun _ _ _ => 1) (fun _ _ _ _ => (mul_one 1).symm)
    (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ _ => rfl)

/-- The lines graded by the group with two elements, all in degree `1` and with the braiding
of scalar `1`, on which the group with two elements acts by identity functors: the tensor
structure of the functor of `-1` has scalar `-1` on the pair of non-trivial lines, and all
other tensor structures are trivial. -/
def crossedSignTwist (k : Type w) [Field k] : BraidedGCrossed k ℤˣ (PointedSkel k ℤˣ) :=
  crossedTwist (PointedSkel.signTwist k) (PointedSkel.signTwist_mul_right k)
    (PointedSkel.signTwist_mul_left k) (PointedSkel.signTwist_mul_group k)
    (PointedSkel.signTwist_symm k)

end PointedSkel

end TensorCat
