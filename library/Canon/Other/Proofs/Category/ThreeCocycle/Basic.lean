import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Three-cocycles of a group: definition

Three-cocycles of a group `G` with values in a commutative group `A`, written multiplicatively,
on which `G` acts trivially, with their group structure, normalisation and pullback. These are the
data that twist associators of `G`-graded monoidal categories.
-/

namespace Canon

variable {G H : Type*} [Monoid G] [Monoid H] {A : Type*} [CommGroup A]

/-- The three-cocycle equation for trivial action,
`ω (g₁g₂, g₃, g₄) ω (g₁, g₂, g₃g₄) = ω (g₁, g₂, g₃) ω (g₁, g₂g₃, g₄) ω (g₂, g₃, g₄)`.

-/
def IsThreeCocycle (ω : G → G → G → A) : Prop :=
  ∀ g₁ g₂ g₃ g₄ : G, ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
    ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄

variable (G A) in
/-- A three-cocycle of `G` with values in the commutative group `A` with trivial action.

-/
structure ThreeCocycle where
  /-- The underlying function of three arguments. -/
  toFun : G → G → G → A
  /-- The cocycle equation. -/
  isThreeCocycle' : IsThreeCocycle toFun

namespace ThreeCocycle

instance : CoeFun (ThreeCocycle G A) fun _ => G → G → G → A :=
  ⟨toFun⟩

theorem isThreeCocycle (ω : ThreeCocycle G A) : IsThreeCocycle ω :=
  ω.isThreeCocycle'

@[ext]
theorem ext {ω ω' : ThreeCocycle G A} (h : ∀ g₁ g₂ g₃, ω g₁ g₂ g₃ = ω' g₁ g₂ g₃) : ω = ω' := by
  cases ω
  cases ω'
  simp only [mk.injEq]
  funext a b c
  exact h a b c

/-- The pointwise product of two cocycles. -/
instance : Mul (ThreeCocycle G A) where
  mul ω ω' :=
    { toFun := fun a b c => ω a b c * ω' a b c
      isThreeCocycle' := fun a b c d => by
        have h := congrArg₂ (· * ·) (ω.isThreeCocycle a b c d) (ω'.isThreeCocycle a b c d)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h }

/-- The constant cocycle `1`. -/
instance : One (ThreeCocycle G A) where
  one := ⟨fun _ _ _ => 1, fun _ _ _ _ => by simp⟩

/-- The pointwise inverse of a cocycle. -/
instance : Inv (ThreeCocycle G A) where
  inv ω :=
    { toFun := fun a b c => (ω a b c)⁻¹
      isThreeCocycle' := fun a b c d => by
        have h := congrArg (·⁻¹) (ω.isThreeCocycle a b c d)
        simpa [mul_comm, mul_left_comm, mul_assoc] using h }

@[simp]
theorem mul_apply (ω ω' : ThreeCocycle G A) (a b c : G) : (ω * ω') a b c = ω a b c * ω' a b c :=
  rfl

@[simp]
theorem one_apply (a b c : G) : (1 : ThreeCocycle G A) a b c = 1 :=
  rfl

@[simp]
theorem inv_apply (ω : ThreeCocycle G A) (a b c : G) : ω⁻¹ a b c = (ω a b c)⁻¹ :=
  rfl

/-- Three-cocycles form a commutative group under pointwise multiplication. -/
instance : CommGroup (ThreeCocycle G A) where
  mul_assoc a b c := by ext; simp [mul_assoc]
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  inv_mul_cancel a := by ext; simp
  mul_comm a b := by ext; simp [mul_comm]

/-- A cocycle is normalised if it is `1` whenever its middle argument is the unit.

-/
def IsNormalized (ω : ThreeCocycle G A) : Prop :=
  ∀ g h : G, ω g 1 h = 1

/-- The pullback of a cocycle along a monoid homomorphism. -/
def comap (f : H →* G) (ω : ThreeCocycle G A) : ThreeCocycle H A where
  toFun a b c := ω (f a) (f b) (f c)
  isThreeCocycle' a b c d := by simpa using ω.isThreeCocycle (f a) (f b) (f c) (f d)

@[simp]
theorem comap_apply (f : H →* G) (ω : ThreeCocycle G A) (a b c : H) :
    ω.comap f a b c = ω (f a) (f b) (f c) :=
  rfl

end ThreeCocycle

end Canon
