import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# A two-generator presentation for the `(-2, 3, 2n + 1)` pretzel knots

The group has generators `a` and `w` and the relation `wⁿE = Fwⁿ` between two words `E`, `F` in
`a` and `w`. Lê and Tran reach it from the Wirtinger relations by `w = cb`.

## Main definitions

* `Canon.PretzelTwoThree.Relation`
* `Canon.PretzelTwoThree.Group`

## See more

* T. Lê, A. Tran, *On the AJ conjecture for knots*, §4.1.
-/

noncomputable section

namespace Canon.PretzelTwoThree

variable {G H : Type*} [_root_.Group G] [_root_.Group H]

/-- The word `E = awa⁻¹w⁻¹a⁻¹`. -/
def wordE (a w : G) : G := a * w * a⁻¹ * w⁻¹ * a⁻¹

/-- The word `F = a⁻¹w⁻¹awaw⁻¹`. -/
def wordF (a w : G) : G := a⁻¹ * w⁻¹ * a * w * a * w⁻¹

/-- The defining relation `wⁿE = Fwⁿ`. -/
def Relation (n : ℤ) (a w : G) : Prop := w ^ n * wordE a w = wordF a w * w ^ n

theorem map_wordE (φ : G →* H) (a w : G) : φ (wordE a w) = wordE (φ a) (φ w) := by
  simp [wordE]

theorem map_wordF (φ : G →* H) (a w : G) : φ (wordF a w) = wordF (φ a) (φ w) := by
  simp [wordF]

/-- Homomorphisms keep the relation. -/
theorem Relation.map {n : ℤ} {a w : G} (h : Relation n a w) (φ : G →* H) :
    Relation n (φ a) (φ w) := by
  have := congrArg φ h
  simpa [Relation, map_wordE, map_wordF] using this

/-- The relation is symmetric under inverting both generators. -/
theorem Relation.inv {n : ℤ} {a w : G} (h : Relation n a w) : Relation n a⁻¹ w⁻¹ := by
  rw [Relation, wordE, wordF] at h ⊢
  calc w⁻¹ ^ n * (a⁻¹ * w⁻¹ * a⁻¹⁻¹ * w⁻¹⁻¹ * a⁻¹⁻¹)
      = w⁻¹ ^ n * (a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w ^ n) * (w ^ n)⁻¹ * w := by group
    _ = w⁻¹ ^ n * (w ^ n * (a * w * a⁻¹ * w⁻¹ * a⁻¹)) * (w ^ n)⁻¹ * w := by rw [← h]
    _ = _ := by group

/-- The relator in the free group. -/
def relator (n : ℤ) : FreeGroup (Fin 2) :=
  let a := FreeGroup.of 0
  let w := FreeGroup.of 1
  w ^ n * wordE a w * (wordF a w * w ^ n)⁻¹

/-- The group `⟨a, w | wⁿE = Fwⁿ⟩`. -/
def Group (n : ℤ) : Type := PresentedGroup {relator n}

instance (n : ℤ) : _root_.Group (Group n) :=
  inferInstanceAs (_root_.Group (PresentedGroup {relator n}))

/-- The generator `a`, a meridian. -/
def Group.a (n : ℤ) : Group n := PresentedGroup.of 0

/-- The generator `w`, a product of two meridians. -/
def Group.w (n : ℤ) : Group n := PresentedGroup.of 1

theorem Group.relation (n : ℤ) : Relation n (Group.a n) (Group.w n) := by
  have h := PresentedGroup.one_of_mem (rels := {relator n}) (x := relator n) rfl
  rw [relator, map_mul, map_inv, mul_inv_eq_one] at h
  simp only [map_mul, map_zpow, map_wordE, map_wordF] at h
  exact h

/-- Two elements satisfying the relation define a homomorphism. -/
def Group.lift {n : ℤ} {a w : G} (h : Relation n a w) : Group n →* G :=
  PresentedGroup.toGroup (f := ![a, w]) <| by
    rintro r rfl
    rw [relator, map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, map_zpow, map_wordE, map_wordF, FreeGroup.lift_apply_of]
    exact h

@[simp] theorem Group.lift_a {n : ℤ} {a w : G} (h : Relation n a w) :
    Group.lift h (Group.a n) = a :=
  PresentedGroup.toGroup.of _

@[simp] theorem Group.lift_w {n : ℤ} {a w : G} (h : Relation n a w) :
    Group.lift h (Group.w n) = w :=
  PresentedGroup.toGroup.of _

/-- Homomorphisms out of the group that agree on both generators agree. -/
theorem Group.hom_ext {n : ℤ} {φ ψ : Group n →* G} (ha : φ (Group.a n) = ψ (Group.a n))
    (hw : φ (Group.w n) = ψ (Group.w n)) : φ = ψ :=
  PresentedGroup.ext fun i => by
    fin_cases i
    exacts [ha, hw]

/-- The involution of the group that inverts both generators. -/
def Group.invGenerators (n : ℤ) : Group n ≃* Group n :=
  MonoidHom.toMulEquiv (Group.lift (Group.relation n).inv) (Group.lift (Group.relation n).inv)
    (Group.hom_ext (by simp) (by simp)) (Group.hom_ext (by simp) (by simp))

theorem Group.invGenerators_a (n : ℤ) : Group.invGenerators n (Group.a n) = (Group.a n)⁻¹ :=
  Group.lift_a (Group.relation n).inv

end Canon.PretzelTwoThree

end
