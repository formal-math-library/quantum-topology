/-
Signs of the classes of discs, triangles and rectangles that multiply under gluing.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule

/-!
# Characters of classes

A character gives each homotopy class of discs, triangles and rectangles with edges on tori of
circles a sign, such that the signs multiply where classes are glued.  A sign rule twisted by a
character is another sign rule.

## Main definitions

* `RefinedNotions.SignedNaturality.ClassCharacter`: characters of classes.
* `RefinedNotions.SignedNaturality.SignRule.twist`: the twisted rule.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.Degeneration (Gen Cls)
open FloerAnalysis.Weighted (RectClass)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (d : ℕ)

/-- A *character of classes*: signs of the homotopy classes of discs, triangles and rectangles with
edges on the tori of families of `d` circles, which multiply where classes are glued. -/
structure ClassCharacter where
  /-- The sign of a class of discs. -/
  disc {a b : Fin d → Circle → S} {x x' : Gen a b} : Cls a b x x' → ℤˣ
  /-- The sign of a class of triangles. -/
  triangle {a b c : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {v : Gen a c} :
    TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1 → ℤˣ
  /-- The sign of a class of rectangles. -/
  rectangle {a b c e : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {z : Gen c e} {v : Gen a e} :
    RectClass a b c e x y z v → ℤˣ
  disc_juxtapose {a b : Fin d → Circle → S} {x y z : Gen a b} (φ : Cls a b x y) (ψ : Cls a b y z) :
    disc (x := x) (x' := z) (juxtapose φ ψ) = disc φ * disc ψ
  triangle_first {a b c : Fin d → Circle → S} {x x' : Gen a b} {y : Gen b c} {v : Gen a c}
    (φ : Cls a b x x') (ψ : TriangleClass _ _ _ x'.1 y.1 v.1) :
    triangle (x := x) (y := y) (v := v) (spliceFirst φ ψ) = disc φ * triangle ψ
  triangle_second {a b c : Fin d → Circle → S} {x : Gen a b} {y y' : Gen b c} {v : Gen a c}
    (φ : Cls b c y y') (ψ : TriangleClass _ _ _ x.1 y'.1 v.1) :
    triangle (x := x) (y := y) (v := v) (spliceSecond φ ψ) = disc φ * triangle ψ
  triangle_third {a b c : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {v v' : Gen a c}
    (ψ : TriangleClass _ _ _ x.1 y.1 v'.1) (φ : Cls a c v' v) :
    triangle (x := x) (y := y) (v := v) (spliceThird ψ φ) = triangle ψ * disc φ
  rectangle_upper {a b c e : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {z : Gen c e}
    {v : Gen a e} {p : Gen a c} (ψ : TriangleClass _ _ _ x.1 y.1 p.1)
    (ψ' : TriangleClass _ _ _ p.1 z.1 v.1) :
    rectangle (x := x) (y := y) (z := z) (v := v) (spliceFirstPair ψ ψ') = triangle ψ * triangle ψ'
  rectangle_lower {a b c e : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {z : Gen c e}
    {v : Gen a e} {q : Gen b e} (ψ : TriangleClass _ _ _ y.1 z.1 q.1)
    (ψ' : TriangleClass _ _ _ x.1 q.1 v.1) :
    rectangle (x := x) (y := y) (z := z) (v := v) (spliceSecondPair ψ ψ') = triangle ψ * triangle ψ'
  rectangle_first {a b c e : Fin d → Circle → S} {x x' : Gen a b} {y : Gen b c} {z : Gen c e}
    {v : Gen a e} (φ : Cls a b x x') (R : RectClass a b c e x' y z v) :
    rectangle (x := x) (y := y) (z := z) (v := v) (spliceRectangleFirst φ R) = disc φ * rectangle R
  rectangle_second {a b c e : Fin d → Circle → S} {x : Gen a b} {y y' : Gen b c} {z : Gen c e}
    {v : Gen a e} (φ : Cls b c y y') (R : RectClass a b c e x y' z v) :
    rectangle (x := x) (y := y) (z := z) (v := v) (spliceRectangleSecond φ R) = disc φ * rectangle R
  rectangle_third {a b c e : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {z z' : Gen c e}
    {v : Gen a e} (φ : Cls c e z z') (R : RectClass a b c e x y z' v) :
    rectangle (x := x) (y := y) (z := z) (v := v) (spliceRectangleThird φ R) = disc φ * rectangle R
  rectangle_last {a b c e : Fin d → Circle → S} {x : Gen a b} {y : Gen b c} {z : Gen c e}
    {v v' : Gen a e} (R : RectClass a b c e x y z v') (φ : Cls a e v' v) :
    rectangle (x := x) (y := y) (z := z) (v := v) (spliceRectangleLast R φ) = rectangle R * disc φ

variable {S d}

/-- The rule `σ` twisted by the character `χ`. -/
@[simps] def SignRule.twist (σ : SignRule S d) (χ : ClassCharacter S d) : SignRule S d where
  parity := σ.parity
  disc t := χ.disc t.1.1 * σ.disc t
  triangle t := χ.triangle t.1.1 * σ.triangle t

/-- The trivial character. -/
instance : One (ClassCharacter S d) where
  one :=
    { disc := fun _ => 1
      triangle := fun _ => 1
      rectangle := fun _ => 1
      disc_juxtapose := fun _ _ => (mul_one 1).symm
      triangle_first := fun _ _ => (mul_one 1).symm
      triangle_second := fun _ _ => (mul_one 1).symm
      triangle_third := fun _ _ => (mul_one 1).symm
      rectangle_upper := fun _ _ => (mul_one 1).symm
      rectangle_lower := fun _ _ => (mul_one 1).symm
      rectangle_first := fun _ _ => (mul_one 1).symm
      rectangle_second := fun _ _ => (mul_one 1).symm
      rectangle_third := fun _ _ => (mul_one 1).symm
      rectangle_last := fun _ _ => (mul_one 1).symm }

/-- The trivial character changes nothing. -/
@[simp]
theorem SignRule.twist_one (σ : SignRule S d) : σ.twist 1 = σ := by
  have h : ∀ a : ℤ, ((1 : ℤˣ) : ℤ) * a = a := fun a => one_mul a
  obtain ⟨p, s, t⟩ := σ
  exact congrArg₂ (SignRule.mk p) (by funext; exact h _) (by funext; exact h _)

end RefinedNotions.SignedNaturality
