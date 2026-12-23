import Canon.Lemmas.Supplements.Bicategory.DiscDeloopLaws

/-!
# Braided, sylleptic and symmetric structures from cocycles

Over the bicategory `DiscDeloop G A`, with the elements of a commutative monoid `G` as objects and
those of an abelian group `A` as 2-cells, a braided monoidal bicategory is given by functions
`p : G⁴ → A` and `R, S : G³ → A`, and a syllepsis by a function `v : G² → A`. This file shows which
functions occur.

* `Supplements.SymmetricBicategory.exists_braided_iff`: `p`, `R` and `S` satisfy the cocycle
  equations `UnitEquations` and `BraidedEquations`.
* `Supplements.SymmetricBicategory.exists_sylleptic_iff`: `R` and `S` measure how far `v` is from
  being additive.
* `Supplements.SymmetricBicategory.exists_symmetric_iff`: `v` is symmetric.
-/

universe u w

open CategoryTheory Bicategory DiscDeloop

namespace Supplements.SymmetricBicategory

variable {G : Type u} {A : Type w} [AddCommMonoid G] [AddCommGroup A]

/-- The unit laws (SM2.i) and (SM2.ii) as equations between labels: the middle 2-unitor `m` and the
pentagonator `p` have a left and a right 2-unitor that go with them. -/
def UnitEquations (p : G → G → G → G → A) (m : G → G → A) : Prop :=
  ∃ l r : G → G → A, (∀ a c d, p a 0 c d + m a (c + d) = l c d + m a c) ∧
    ∀ a b d, p a b 0 d + m (a + b) d = m b d + r a b

/-- The laws (SM3), (SM4) and (SM5) as equations between labels: with the equation of `p` they say
that `p`, `R` and `S` form a cocycle of degree five on the Eilenberg–MacLane space `K(G, 2)`. -/
def BraidedEquations (p : G → G → G → G → A) (R S : G → G → G → A) : Prop :=
  (∀ a b c d, p a b c d + p b c a d + R a b (c + d) + R a c d =
    p b a c d + p b c d a + R a (b + c) d + R a b c) ∧
  (∀ a b c d, p a b d c + p d a b c + S (a + b) c d + S a b d =
    p a b c d + p a d b c + S a (b + c) d + S b c d) ∧
  (∀ a b c d, p a c b d + p c a d b + R a c d + R b c d + S a b (c + d) =
    p a b c d + p a c d b + p c a b d + p c d a b + R (a + b) c d + S a b c + S a b d) ∧
  ∀ a b c, R a c b + S b a c = R a b c + S a b c

variable (p : G → G → G → G → A)

/-- The law (SM2.i) for any 2-unitors. -/
theorem unitPrism₂_iff (ν : TwoUnitors (tensorUnit G A)) :
    ν.UnitPrism₂ (pentagonator A p) ↔ ∀ a c d : G,
      p a 0 c d + val A (ν.middleApp ⟨a⟩ ⟨c + d⟩).hom =
        val A (ν.leftApp ⟨c⟩ ⟨d⟩).hom + val A (ν.middleApp ⟨a⟩ ⟨c⟩).hom := by
  refine ⟨fun h a c d => ?_, fun h a c d => val_injective ?_⟩
  · have h' := congrArg (val A) (h ⟨a⟩ ⟨c⟩ ⟨d⟩)
    simp only [bicategoricalComp] at h'
    simp at h'
    exact neg_add_eq_iff_eq_add.1 h'
  · simp [bicategoricalComp]
    exact neg_add_eq_iff_eq_add.2 (h a.pt c.pt d.pt)

/-- The law (SM2.ii) for any 2-unitors. -/
theorem unitPrism₃_iff (ν : TwoUnitors (tensorUnit G A)) :
    ν.UnitPrism₃ (pentagonator A p) ↔ ∀ a b d : G,
      p a b 0 d + val A (ν.middleApp ⟨a + b⟩ ⟨d⟩).hom =
        val A (ν.middleApp ⟨b⟩ ⟨d⟩).hom + val A (ν.rightApp ⟨a⟩ ⟨b⟩).hom := by
  have e (x y z t : A) : -x + y = z + -t ↔ y + t = x + z :=
    (eq_iff_eq_of_sub_eq_sub (by abel))
  refine ⟨fun h a b d => ?_, fun h a b d => val_injective ?_⟩
  · have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp only [bicategoricalComp] at h'
    simp at h'
    exact (e _ _ _ _).1 h'
  · simp [bicategoricalComp]
    exact (e _ _ _ _).2 (h a.pt b.pt d.pt)

variable (hp : (pentagonator A p).Associahedron) (l m r : G → G → A) {R S : G → G → G → A}
  {v : G → G → A}

/-- The braided monoidal bicategory of functions that satisfy the equations. -/
def braidedOf {l' r' : G → G → A} (hl : ∀ a c d, p a 0 c d + m a (c + d) = l' c d + m a c)
    (hr : ∀ a b d, p a b 0 d + m (a + b) d = m b d + r' a b) (h : BraidedEquations p R S) :
    BraidedMonoidalBicategory (tensorAssociator G A) (pentagonator A p) hp (tensorUnit G A)
      (twoUnitors A l m r) where
  twoUnitors := twoUnitors A l' m r'
  unitLaws := ⟨rfl, (unitPrism₂_iff p _).2 hl, (unitPrism₃_iff p _).2 hr⟩
  braiding := braiding G A
  hexagonators := DiscDeloopLaws.hexagonators R S
  shuffleOneThree := (DiscDeloopLaws.shuffleOneThree_iff _ p).2 h.1
  shuffleThreeOne := (DiscDeloopLaws.shuffleThreeOne_iff _ p).2 h.2.1
  shuffleTwoTwo := (DiscDeloopLaws.shuffleTwoTwo_iff _ p).2 h.2.2.1
  breenPolytope := (DiscDeloopLaws.breenPolytope_iff _).2 h.2.2.2

/-- The functions `p`, `R` and `S` that occur in braided monoidal bicategories. -/
theorem exists_braided_iff :
    (∃ B : BraidedMonoidalBicategory (tensorAssociator G A) (pentagonator A p) hp (tensorUnit G A)
        (twoUnitors A l m r), B.braiding = braiding G A ∧ ∀ a b c : G,
          val A (B.hexagonators.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = R a b c ∧
            val A (B.hexagonators.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom = S a b c) ↔
      UnitEquations p m ∧ BraidedEquations p R S := by
  constructor
  · rintro ⟨@⟨ν, hν, β, H, h₁, h₂, h₃, h₄⟩, rfl, h⟩
    obtain ⟨hm, hl, hr⟩ := hν.out
    rw [unitPrism₂_iff, hm] at hl
    rw [unitPrism₃_iff, hm] at hr
    obtain rfl : DiscDeloopLaws.valR H = R := funext₃ fun a b c => (h a b c).1
    obtain rfl : DiscDeloopLaws.valS H = S := funext₃ fun a b c => (h a b c).2
    exact ⟨⟨_, _, hl, hr⟩, (DiscDeloopLaws.shuffleOneThree_iff _ p).1 h₁,
      (DiscDeloopLaws.shuffleThreeOne_iff _ p).1 h₂, (DiscDeloopLaws.shuffleTwoTwo_iff _ p).1 h₃,
      (DiscDeloopLaws.breenPolytope_iff _).1 h₄⟩
  · rintro ⟨⟨_, _, hl, hr⟩, h⟩
    exact ⟨braidedOf p hp l m r hl hr h, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

variable {p} {π : Pentagonator (tensorAssociator G A)} {hπ : π.Associahedron}
  {U : TensorUnit (tensorAssociator G A)} {ν : TwoUnitors U}

/-- The functions that occur as syllepses of a braided monoidal bicategory. -/
theorem exists_sylleptic_iff (B : BraidedMonoidalBicategory (tensorAssociator G A) π hπ U ν)
    (hB : B.braiding = braiding G A) (f : G → G → A) :
    (∃ C : SyllepticMonoidalBicategory (tensorAssociator G A) π hπ U ν,
        C.toBraidedMonoidalBicategory = B ∧
          ∀ a b : G, val A (C.syllepsis.app ⟨a⟩ ⟨b⟩).hom = f a b) ↔
      (∀ a b c, f a (b + c) = f a b + f a c + val A (B.hexagonators.hexR ⟨a⟩ ⟨b⟩ ⟨c⟩).hom +
        val A (B.hexagonators.hexS ⟨b⟩ ⟨c⟩ ⟨a⟩).hom) ∧
      ∀ a b c, f (a + b) c = f a c + f b c + val A (B.hexagonators.hexR ⟨c⟩ ⟨a⟩ ⟨b⟩).hom +
        val A (B.hexagonators.hexS ⟨a⟩ ⟨b⟩ ⟨c⟩).hom := by
  obtain @⟨ν, hν, β, H, k₁, k₂, k₃, k₄⟩ := B
  obtain rfl : β = braiding G A := hB
  have key (σ : Syllepsis (braiding G A)) (hσ : DiscDeloopLaws.valV σ = f) :
      σ.CompatR H ∧ σ.CompatS H ↔
        (∀ a b c, f a (b + c) = f a b + f a c + DiscDeloopLaws.valR H a b c +
          DiscDeloopLaws.valS H b c a) ∧
        ∀ a b c, f (a + b) c = f a c + f b c + DiscDeloopLaws.valR H c a b +
          DiscDeloopLaws.valS H a b c := by
    subst hσ
    rw [DiscDeloopLaws.compatR_iff, DiscDeloopLaws.compatS_iff]
    refine and_congr (forall₃_congr fun _ _ _ => ?_) (forall₃_congr fun _ _ _ => ?_) <;>
    exact eq_comm.trans (Eq.congr_right (by abel))
  constructor
  · rintro ⟨⟨_, σ, h₁, h₂⟩, rfl, hσ⟩
    exact (key σ (funext₂ hσ)).1 ⟨h₁, h₂⟩
  · intro h
    obtain ⟨h₁, h₂⟩ := (key (syllepsis f) rfl).2 h
    exact ⟨⟨⟨braiding G A, H, k₁, k₂, k₃, k₄⟩, syllepsis f, h₁, h₂⟩, rfl, fun _ _ => rfl⟩

/-- A sylleptic monoidal bicategory is symmetric if and only if its syllepsis is. -/
theorem exists_symmetric_iff (B : SyllepticMonoidalBicategory (tensorAssociator G A) π hπ U ν)
    (hB : B.braiding = braiding G A) :
    (∃ C : SymmetricMonoidalBicategory (tensorAssociator G A) π hπ U ν,
        C.toSyllepticMonoidalBicategory = B) ↔
      ∀ a b : G, val A (B.syllepsis.app ⟨a⟩ ⟨b⟩).hom = val A (B.syllepsis.app ⟨b⟩ ⟨a⟩).hom := by
  have h : B.syllepsis.Symmetric ↔
      ∀ a b : G, val A (B.syllepsis.app ⟨a⟩ ⟨b⟩).hom = val A (B.syllepsis.app ⟨b⟩ ⟨a⟩).hom := by
    obtain ⟨@⟨_, _, β, _, _, _, _, _⟩, σ, _, _⟩ := B
    obtain rfl : β = braiding G A := hB
    exact (DiscDeloopLaws.symmetric_iff σ).trans forall_comm
  rw [← h]
  exact ⟨by rintro ⟨C, rfl⟩; exact C.symmetric, fun h => ⟨{ B with symmetric := h }, rfl⟩⟩

end Supplements.SymmetricBicategory
