import Canon.Lemmas.Bicategory.DiscDeloopPairing

/-!
# The laws of braided and sylleptic monoidal bicategories on `DiscDeloop G A`

Let `G` be a commutative monoid and `A` an abelian group. In the bicategory `DiscDeloop G A` the
objects are the elements of `G`, every 1-cell is an identity, and the 2-cells are the elements of
`A`. With the sum as tensor product and the braiding `a + b = b + a`, a pentagonator is a function
`p : G⁴ → A`, the hexagonators are functions `R, S : G³ → A`, and a syllepsis is a function
`v : G² → A`, all of them arbitrary. This file shows that each law of a braided, sylleptic or
symmetric monoidal bicategory is one equation between the values of these functions. The equations
are those of a cocycle in the cohomology of Eilenberg–MacLane spaces.

## Main results

* `Supplements.DiscDeloopLaws.shuffleOneThree_iff`, `shuffleThreeOne_iff`, `shuffleTwoTwo_iff`,
  `breenPolytope_iff`: the laws (SM3.i), (SM3.ii), (SM4) and (SM5).
* `Supplements.DiscDeloopLaws.compatR_iff`, `compatS_iff`, `symmetric_iff`: the laws (SM6.i),
  (SM6.ii) and (SM7).
-/

universe u w

open CategoryTheory Bicategory DiscDeloop TensorAssociator
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements.DiscDeloopLaws

section Coherence

variable {G : Type u} {A : Type w} [AddCommGroup A] {x y z t : DiscDeloop G A}

/-- The structural isomorphism `c` between two 1-cells of `DiscDeloop G A` has the value `0`. -/
class IsZero {f g : x ⟶ y} (c : BicategoricalCoherence f g) : Prop where
  val_eq : val A c.iso.hom = 0

instance (f : x ⟶ y) : IsZero (.refl f) :=
  ⟨rfl⟩

instance (f : x ⟶ y) (g h : y ⟶ z) (c : BicategoricalCoherence g h) [IsZero c] :
    IsZero (.whiskerLeft f g h) :=
  ⟨IsZero.val_eq (c := c)⟩

instance (f g : x ⟶ y) (h : y ⟶ z) (c : BicategoricalCoherence f g) [IsZero c] :
    IsZero (.whiskerRight f g h) :=
  ⟨IsZero.val_eq (c := c)⟩

instance (f : x ⟶ y) (g : y ⟶ y) (c : BicategoricalCoherence (𝟙 y) g) [IsZero c] :
    IsZero (.tensorRight f g) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f : x ⟶ y) (g : y ⟶ y) (c : BicategoricalCoherence g (𝟙 y)) [IsZero c] :
    IsZero (.tensorRight' f g) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f g : x ⟶ y) (c : BicategoricalCoherence f g) [IsZero c] : IsZero (.left f g) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f g : x ⟶ y) (c : BicategoricalCoherence f g) [IsZero c] : IsZero (.left' f g) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f g : x ⟶ y) (c : BicategoricalCoherence f g) [IsZero c] : IsZero (.right f g) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f g : x ⟶ y) (c : BicategoricalCoherence f g) [IsZero c] : IsZero (.right' f g) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) (i : x ⟶ t)
    (c : BicategoricalCoherence (f ≫ g ≫ h) i) [IsZero c] : IsZero (.assoc f g h i) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

instance (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) (i : x ⟶ t)
    (c : BicategoricalCoherence i (f ≫ g ≫ h)) [IsZero c] : IsZero (.assoc' f g h i) :=
  ⟨by simp [IsZero.val_eq (c := c)]⟩

/-- The value of a composite of 2-cells up to structural isomorphisms is the sum of their values. -/
theorem val_bicategoricalComp {f g h i : x ⟶ y} [c : BicategoricalCoherence g h] [IsZero c]
    (η : f ⟶ g) (θ : h ⟶ i) : val A (η ⊗≫ θ) = val A η + val A θ := by
  simp [bicategoricalComp, IsZero.val_eq (c := c)]

end Coherence

variable {G : Type u} {A : Type w} [AddCommMonoid G] [AddCommGroup A]

section Pentagonator

variable (p : G → G → G → G → A) (X Y Z W : DiscDeloop G A)

/-- The value of the conjugate `π•` of a pentagonator. -/
theorem val_conjApp_pentagonator :
    val A ((pentagonator A p).conjApp X Y Z W).hom = -p X.pt Y.pt Z.pt W.pt := by
  simp [Pentagonator.conjApp, bicategoricalComp]

/-- The value of the mate `π₁` of a pentagonator. -/
theorem val_leftMate_pentagonator :
    val A ((pentagonator A p).leftMate X Y Z W) = -p X.pt Y.pt Z.pt W.pt := by
  simp [Pentagonator.leftMate, val_bicategoricalComp]

/-- The value of the mate `π₂` of a pentagonator. -/
theorem val_rightMate_pentagonator :
    val A ((pentagonator A p).rightMate X Y Z W) = -p X.pt Y.pt Z.pt W.pt := by
  simp [Pentagonator.rightMate, val_bicategoricalComp]

end Pentagonator

/-- The hexagonators with the values `r a b c` and `s a b c`, for any two functions `r` and `s`. -/
def hexagonators (r s : G → G → G → A) : Hexagonators (braiding G A) where
  hexR X Y Z := isoOf (r X.pt Y.pt Z.pt)
  hexR_naturality := by
    rintro _ _ _ _ _ _ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    exact val_injective (by simp)
  hexS X Y Z := isoOf (s X.pt Y.pt Z.pt)
  hexS_naturality := by
    rintro _ _ _ _ _ _ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    exact val_injective (by simp)

variable (H : Hexagonators (braiding G A)) (v : Syllepsis (braiding G A))

/-- The value `R(a, b, c)` of the first hexagonator. -/
def valR (a b c : G) : A :=
  val A (H.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom

/-- The value `S(a, b, c)` of the second hexagonator. -/
def valS (a b c : G) : A :=
  val A (H.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom

/-- The value `v(a, b)` of a syllepsis. -/
def valV (a b : G) : A :=
  val A (v.app ⟨a⟩ ⟨b⟩).hom

@[simp] theorem valR_hexagonators (r s : G → G → G → A) (a b c : G) :
    valR (hexagonators r s) a b c = r a b c :=
  rfl

@[simp] theorem valS_hexagonators (r s : G → G → G → A) (a b c : G) :
    valS (hexagonators r s) a b c = s a b c :=
  rfl

@[simp] theorem valV_syllepsis (f : G → G → A) (a b : G) : valV (syllepsis f) a b = f a b :=
  rfl

/-- The first hexagonator at three objects. -/
theorem val_hexR (X Y Z : DiscDeloop G A) :
    val A (H.hexR X Y Z).hom = valR H X.pt Y.pt Z.pt :=
  rfl

/-- The second hexagonator at three objects. -/
theorem val_hexS (X Y Z : DiscDeloop G A) :
    val A (H.hexS X Y Z).hom = valS H X.pt Y.pt Z.pt :=
  rfl

/-- The syllepsis at two objects. -/
theorem val_app (X Y : DiscDeloop G A) : val A (v.app X Y).hom = valV v X.pt Y.pt :=
  rfl

attribute [local simp] val_conjApp_pentagonator val_leftMate_pentagonator
  val_rightMate_pentagonator val_bicategoricalComp val_hexR val_hexS val_app

/-- The first hexagonator with its outer associators moved to the other side. -/
theorem val_hexR₁ (X Y Z : DiscDeloop G A) :
    val A (H.hexR₁ X Y Z).hom = valR H X.pt Y.pt Z.pt := by
  simp [Hexagonators.hexR₁, bicategoricalIsoComp, IsZero.val_eq]

section Values

variable (p : G → G → G → G → A) (a b c d : G)

/-- The value of the diagram (SM3.i.a). -/
theorem val_shuffleOneThreeA :
    val A (H.shuffleOneThreeA (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      -p b c d a + (p a b c d + (valR H a b (c + d) + -p b a c d)) := by
  simp [Hexagonators.shuffleOneThreeA]

/-- The value of the diagram (SM3.i.b). -/
theorem val_shuffleOneThreeB :
    val A (H.shuffleOneThreeB (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      valR H a (b + c) d + (-p b c a d + (valR H a b c + -valR H a c d)) := by
  simp [Hexagonators.shuffleOneThreeB]

/-- The value of the diagram (SM3.ii.a). -/
theorem val_shuffleThreeOneA :
    val A (H.shuffleThreeOneA (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      p d a b c + (-p a b c d + (valS H (a + b) c d + p a b d c)) := by
  simp [Hexagonators.shuffleThreeOneA]

/-- The value of the diagram (SM3.ii.b). -/
theorem val_shuffleThreeOneB :
    val A (H.shuffleThreeOneB (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      valS H a (b + c) d + (p a d b c + (valS H b c d + -valS H a b d)) := by
  simp [Hexagonators.shuffleThreeOneB]

/-- The value of the diagram (SM4.a). -/
theorem val_shuffleTwoTwoA :
    val A (H.shuffleTwoTwoA (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      -valR H (a + b) c d + (-p a b c d + (-p c d a b + valS H a b (c + d))) := by
  simp [Hexagonators.shuffleTwoTwoA]

/-- The value of the diagram (SM4.b). -/
theorem val_shuffleTwoTwoB :
    val A (H.shuffleTwoTwoB (pentagonator A p) ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩) =
      valS H a b c + (p c a b d + (valS H a b d + (-p a c b d + (-p c a d b + (p a c d b +
        (-valR H a c d + -valR H b c d)))))) := by
  simp only [Hexagonators.shuffleTwoTwoB, val_bicategoricalComp, val_whiskerLeft,
    val_whiskerRight, val_id, zero_add, add_zero]
  simp

/-- The value of the diagram (SM5.a). -/
theorem val_breenA : val A (H.breenA ⟨a⟩ ⟨b⟩ ⟨c⟩) = -valR H a b c + valR H a c b := by
  simp [Hexagonators.breenA, val_hexR₁]

/-- The value of the diagram (SM5.b). -/
theorem val_breenB : val A (H.breenB ⟨a⟩ ⟨b⟩ ⟨c⟩) = -valS H b a c + valS H a b c := by
  simp [Hexagonators.breenB]

/-- The value of the right side of (SM6.i). -/
theorem val_compatRSide : val A (v.compatRSide H ⟨a⟩ ⟨b⟩ ⟨c⟩) =
    valV v a (b + c) + (-valS H b c a + (-valV v a b + -valV v a c)) := by
  simp [Syllepsis.compatRSide, Hexagonators.hexSConj]

/-- The value of the right side of (SM6.ii). -/
theorem val_compatSSide : val A (v.compatSSide H ⟨a⟩ ⟨b⟩ ⟨c⟩) =
    valV v (a + b) c + (-valR H c a b + (-valV v b c + -valV v a c)) := by
  simp [Syllepsis.compatSSide, Hexagonators.hexRConj]

end Values

section Laws

omit [AddCommMonoid G] in
/-- Two 2-cells with known values are equal exactly when an equation between their values holds. -/
theorem eq_iff_of_val {X Y : DiscDeloop G A} {f g : X ⟶ Y} {η θ : f ⟶ g} {r s r' s' : A}
    (hη : val A η = r) (hθ : val A θ = s) (h : r - s = r' - s') : η = θ ↔ r' = s' := by
  subst hη hθ
  exact ⟨fun e => (eq_iff_eq_of_sub_eq_sub h).1 (congrArg (val A) e),
    fun e => val_injective ((eq_iff_eq_of_sub_eq_sub h).2 e)⟩

variable (p : G → G → G → G → A)

/-- The law (SM3.i) of the `(1, 3)`-shuffle polytope for the pentagonator `p`. -/
theorem shuffleOneThree_iff : H.ShuffleOneThree (pentagonator A p) ↔ ∀ a b c d : G,
    p a b c d + p b c a d + valR H a b (c + d) + valR H a c d =
      p b a c d + p b c d a + valR H a (b + c) d + valR H a b c := by
  have e (a b c d : G) := eq_iff_of_val (r' := p a b c d + p b c a d + valR H a b (c + d) +
      valR H a c d) (s' := p b a c d + p b c d a + valR H a (b + c) d + valR H a b c)
    (val_shuffleOneThreeA H p a b c d) (val_shuffleOneThreeB H p a b c d) (by abel)
  exact ⟨fun h a b c d => (e a b c d).1 (h _ _ _ _), fun h X Y Z W => (e _ _ _ _).2 (h _ _ _ _)⟩

/-- The law (SM3.ii) of the `(3, 1)`-shuffle polytope for the pentagonator `p`. -/
theorem shuffleThreeOne_iff : H.ShuffleThreeOne (pentagonator A p) ↔ ∀ a b c d : G,
    p a b d c + p d a b c + valS H (a + b) c d + valS H a b d =
      p a b c d + p a d b c + valS H a (b + c) d + valS H b c d := by
  have e (a b c d : G) := eq_iff_of_val (r' := p a b d c + p d a b c + valS H (a + b) c d +
      valS H a b d) (s' := p a b c d + p a d b c + valS H a (b + c) d + valS H b c d)
    (val_shuffleThreeOneA H p a b c d) (val_shuffleThreeOneB H p a b c d) (by abel)
  exact ⟨fun h a b c d => (e a b c d).1 (h _ _ _ _), fun h X Y Z W => (e _ _ _ _).2 (h _ _ _ _)⟩

/-- The law (SM4) of the `(2, 2)`-shuffle polytope for the pentagonator `p`. -/
theorem shuffleTwoTwo_iff : H.ShuffleTwoTwo (pentagonator A p) ↔ ∀ a b c d : G,
    p a c b d + p c a d b + valR H a c d + valR H b c d + valS H a b (c + d) =
      p a b c d + p a c d b + p c a b d + p c d a b + valR H (a + b) c d + valS H a b c +
        valS H a b d := by
  have e (a b c d : G) := eq_iff_of_val (r' := p a c b d + p c a d b + valR H a c d +
      valR H b c d + valS H a b (c + d)) (s' := p a b c d + p a c d b + p c a b d + p c d a b +
      valR H (a + b) c d + valS H a b c + valS H a b d)
    (val_shuffleTwoTwoA H p a b c d) (val_shuffleTwoTwoB H p a b c d) (by abel)
  exact ⟨fun h a b c d => (e a b c d).1 (h _ _ _ _), fun h X Y Z W => (e _ _ _ _).2 (h _ _ _ _)⟩

/-- The law (SM5) of the Breen polytope. -/
theorem breenPolytope_iff : H.BreenPolytope ↔ ∀ a b c : G,
    valR H a c b + valS H b a c = valR H a b c + valS H a b c := by
  have e (a b c : G) := eq_iff_of_val (r' := valR H a c b + valS H b a c)
    (s' := valR H a b c + valS H a b c) (val_breenA H a b c) (val_breenB H a b c) (by abel)
  exact ⟨fun h a b c => (e a b c).1 (h _ _ _), fun h X Y Z => (e _ _ _).2 (h _ _ _)⟩

/-- The law (SM6.i): the hexagonators measure how far the syllepsis is from being additive in its
second argument. -/
theorem compatR_iff : v.CompatR H ↔ ∀ a b c : G,
    valR H a b c + valS H b c a + valV v a b + valV v a c = valV v a (b + c) := by
  have e (a b c : G) := eq_iff_of_val
    (r' := valR H a b c + valS H b c a + valV v a b + valV v a c) (s' := valV v a (b + c))
    (val_hexR H ⟨a⟩ ⟨b⟩ ⟨c⟩) (val_compatRSide H v a b c) (by abel)
  exact ⟨fun h a b c => (e a b c).1 (h _ _ _), fun h X Y Z => (e _ _ _).2 (h _ _ _)⟩

/-- The law (SM6.ii): the hexagonators measure how far the syllepsis is from being additive in its
first argument. -/
theorem compatS_iff : v.CompatS H ↔ ∀ a b c : G,
    valS H a b c + valR H c a b + valV v a c + valV v b c = valV v (a + b) c := by
  have e (a b c : G) := eq_iff_of_val
    (r' := valS H a b c + valR H c a b + valV v a c + valV v b c) (s' := valV v (a + b) c)
    (val_hexS H ⟨a⟩ ⟨b⟩ ⟨c⟩) (val_compatSSide H v a b c) (by abel)
  exact ⟨fun h a b c => (e a b c).1 (h _ _ _), fun h X Y Z => (e _ _ _).2 (h _ _ _)⟩

/-- The isomorphism from the full twist to the identity has the value of the syllepsis. -/
theorem val_fullTwistIso (X Y : DiscDeloop G A) :
    val A (v.fullTwistIso X Y).hom = valV v X.pt Y.pt := by
  simp [Syllepsis.fullTwistIso]

/-- The law (SM7): the syllepsis is symmetric in its two arguments. -/
theorem symmetric_iff : v.Symmetric ↔ ∀ a b : G, valV v b a = valV v a b := by
  have e (a b : G) := eq_iff_of_val (r' := valV v b a) (s' := valV v a b)
    (show val A (leftZigzag (v.fullTwistIso ⟨a⟩ ⟨b⟩).inv (v.fullTwistIso ⟨b⟩ ⟨a⟩).hom) =
      -valV v a b + valV v b a by simp [leftZigzag, val_fullTwistIso])
    (show val A ((λ_ ((braiding G A).bApp ⟨a⟩ ⟨b⟩)).hom ≫ (ρ_ _).inv) = 0 by simp) (by abel)
  exact ⟨fun h a b => (e a b).1 (h _ _), fun h X Y => (e _ _).2 (h _ _)⟩

end Laws

end Supplements.DiscDeloopLaws
