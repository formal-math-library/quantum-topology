import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Presentation
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalLabelling

/-!
# The meridians of the three bands of a `(-2, 3, 2n + 1)` pretzel

The meridians at the ends of a vertical band are two elements and their images under half twists.
Three bands `-2`, `3`, `2n + 1` glued cyclically leave three relations between three meridians,
and these are the relation of the two-generator presentation.

## Main results

* `Canon.PretzelTwoThree.IsBandTriple.relation`
* `Canon.PretzelTwoThree.isBandTriple_of_relation`
-/

noncomputable section

namespace Canon

namespace UnorientedVirtualTangleDiagram

variable {G : Type*} [Group G]

/-- An even number of half twists conjugates both meridians by a power of their product. -/
theorem halfTwist_zpow_two_mul (m : ℤ) (A B : G) :
    (halfTwist ^ (2 * m)) (A, B) =
      ((B * A) ^ m * A * ((B * A) ^ m)⁻¹, (B * A) ^ m * B * ((B * A) ^ m)⁻¹) := by
  have h2 : ∀ x : G × G, (halfTwist ^ (2 : ℤ)) x =
      ((x.2 * x.1) * x.1 * (x.2 * x.1)⁻¹, (x.2 * x.1) * x.2 * (x.2 * x.1)⁻¹) := fun x => by
    simp [zpow_ofNat, pow_two, halfTwist, mul_assoc]
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hc := halfTwist_zpow_mul (2 * (i : ℤ)) (A, B)
    rw [mul_add, mul_one, add_comm, zpow_add, Equiv.Perm.mul_apply, h2, hc, ih, add_comm (i : ℤ),
      zpow_one_add]
    simp [mul_assoc]
  | pred i ih =>
    have hc := halfTwist_zpow_mul (2 * (-(i : ℤ) - 1)) (A, B)
    have e := h2 ((halfTwist ^ (2 * (-(i : ℤ) - 1))) (A, B))
    rw [← Equiv.Perm.mul_apply, ← zpow_add, show (2 : ℤ) + 2 * (-(i : ℤ) - 1) = 2 * -(i : ℤ) by ring,
      ih, hc, Prod.ext_iff] at e
    obtain ⟨e₁, e₂⟩ := e
    simp only at e₁ e₂ ⊢
    generalize B * A = c at e₁ e₂ ⊢
    refine Prod.ext ?_ ?_
    · rw [zpow_sub_one]
      calc ((halfTwist ^ (2 * (-(i : ℤ) - 1))) (A, B)).1
          = c⁻¹ * (c * ((halfTwist ^ (2 * (-(i : ℤ) - 1))) (A, B)).1 * c⁻¹) * c := by group
        _ = _ := by rw [← e₁]; group
    · rw [zpow_sub_one]
      calc ((halfTwist ^ (2 * (-(i : ℤ) - 1))) (A, B)).2
          = c⁻¹ * (c * ((halfTwist ^ (2 * (-(i : ℤ) - 1))) (A, B)).2 * c⁻¹) * c := by group
        _ = _ := by rw [← e₂]; group

/-- An odd number of half twists also exchanges the two meridians. -/
theorem halfTwist_zpow_two_mul_add_one (m : ℤ) (A B : G) :
    (halfTwist ^ (2 * m + 1)) (A, B) =
      ((B * A) ^ m * B * ((B * A) ^ m)⁻¹, (B * A) ^ (m + 1) * A * ((B * A) ^ (m + 1))⁻¹) := by
  rw [zpow_add_one, Equiv.Perm.mul_apply,
    show halfTwist (A, B) = (B, B * A * B⁻¹) from rfl, halfTwist_zpow_two_mul]
  have h : B * A * B⁻¹ * B = B * A := by group
  refine Prod.ext ?_ ?_ <;> simp only [h]
  rw [zpow_add_one]
  group

/-- The upper ends of a vertical band of `x` half twists, from its two lower ends. -/
def upperEnds (x : ℤ) (u v : G) : G × G := (halfTwist ^ x) (v⁻¹, u⁻¹)

/-- The meridians at the ends of a vertical band. -/
theorem pairEnds_vertical (x : ℤ) (u v : G) :
    pairEnds true [0, x] (u, v) = ![u, v, (upperEnds x u v).1, (upperEnds x u v).2] := by
  show addBand 0 (pairEnds false [x] (u, v)) = _
  rw [addBand_zero]
  funext i
  fin_cases i <;> simp [pairEnds, addBand, upperEnds, show (0 : Fin 4) - 1 = 3 from rfl,
    show (2 : Fin 4) - 1 = 1 from rfl, show (3 : Fin 4) - 1 = 2 from rfl,
    show (1 : Fin 4) + 1 = 2 from rfl, show (2 : Fin 4) + 1 = 3 from rfl,
    show (3 : Fin 4) + 1 = 0 from rfl]

end UnorientedVirtualTangleDiagram

namespace PretzelTwoThree

open UnorientedVirtualTangleDiagram

variable {G : Type*} [_root_.Group G]

/-- Three meridians at the lower left ends of the bands `-2`, `3`, `2n + 1` such that the upper
ends of neighbouring bands are inverse. -/
structure IsBandTriple (n : ℤ) (s₁ s₂ s₃ : G) : Prop where
  first : (upperEnds 3 s₂ s₃⁻¹).2 = (upperEnds (-2) s₁ s₂⁻¹).1⁻¹
  second : (upperEnds (2 * n + 1) s₃ s₁⁻¹).2 = (upperEnds 3 s₂ s₃⁻¹).1⁻¹
  third : (upperEnds (-2) s₁ s₂⁻¹).2 = (upperEnds (2 * n + 1) s₃ s₁⁻¹).1⁻¹

private theorem upperEnds_neg_two (u v : G) :
    upperEnds (-2) u v⁻¹ = (((u⁻¹ * v) ^ (-1 : ℤ)) * v * ((u⁻¹ * v) ^ (-1 : ℤ))⁻¹,
      ((u⁻¹ * v) ^ (-1 : ℤ)) * u⁻¹ * ((u⁻¹ * v) ^ (-1 : ℤ))⁻¹) := by
  rw [upperEnds, inv_inv, show (-2 : ℤ) = 2 * -1 by norm_num, halfTwist_zpow_two_mul]

private theorem upperEnds_odd (m : ℤ) (u v : G) :
    upperEnds (2 * m + 1) u v⁻¹ = (((u⁻¹ * v) ^ m) * u⁻¹ * ((u⁻¹ * v) ^ m)⁻¹,
      ((u⁻¹ * v) ^ (m + 1)) * v * ((u⁻¹ * v) ^ (m + 1))⁻¹) := by
  rw [upperEnds, inv_inv, halfTwist_zpow_two_mul_add_one]

private theorem upperEnds_three (u v : G) :
    upperEnds 3 u v⁻¹ = ((u⁻¹ * v) * u⁻¹ * (u⁻¹ * v)⁻¹,
      (u⁻¹ * v) * (u⁻¹ * v) * v * ((u⁻¹ * v) * (u⁻¹ * v))⁻¹) := by
  rw [show (3 : ℤ) = 2 * 1 + 1 by norm_num, upperEnds_odd, zpow_add, zpow_one]

variable {n : ℤ} {s₁ s₂ s₃ : G}

/-- The third meridian in the two generators `a = s₂`, `w = s₃⁻¹s₁`. -/
theorem IsBandTriple.inv_third (h : IsBandTriple n s₁ s₂ s₃) :
    s₃⁻¹ = s₂ * (s₃⁻¹ * s₁) * s₂ * (s₃⁻¹ * s₁)⁻¹ * s₂⁻¹ := by
  have e := h.first
  rw [upperEnds_neg_two, upperEnds_three] at e
  simp only at e
  have e' : (s₁ * s₂ * s₁⁻¹ : G) = s₃ * s₂⁻¹ * s₃⁻¹ * s₂ * s₃⁻¹ := by
    have := congrArg (fun t => s₂ * t⁻¹ * s₂⁻¹) e
    refine Eq.trans ?_ (this.symm.trans ?_) <;> group
  calc s₃⁻¹ = s₂ * s₃⁻¹ * (s₃ * s₂⁻¹ * s₃⁻¹ * s₂ * s₃⁻¹) * s₃ * s₂⁻¹ := by group
    _ = s₂ * s₃⁻¹ * (s₁ * s₂ * s₁⁻¹) * s₃ * s₂⁻¹ := by rw [e']
    _ = _ := by group

/-- The three meridians satisfy the relation of the presentation. -/
theorem IsBandTriple.relation (h : IsBandTriple n s₁ s₂ s₃) : Relation n s₂ (s₃⁻¹ * s₁) := by
  have e := h.third
  rw [upperEnds_neg_two, upperEnds_odd] at e
  simp only at e
  have hA := h.inv_third
  set w := s₃⁻¹ * s₁ with hw
  have e' : s₂⁻¹ * s₁ * s₂ = w ^ n * s₃⁻¹ * (w ^ n)⁻¹ := by
    have := congrArg (·⁻¹) e
    refine Eq.trans ?_ (this.trans ?_) <;> group
  have hs : s₁ = (s₃⁻¹)⁻¹ * w := by rw [hw]; group
  rw [hs, hA] at e'
  have e'' := congrArg (fun t => t⁻¹ * w ^ n) e'
  rw [Relation, wordE, wordF]
  refine Eq.trans ?_ (e''.symm.trans ?_) <;> group

/-- Two elements with the relation give three meridians of the bands. -/
theorem isBandTriple_of_relation {a w : G} (h : Relation n a w) :
    IsBandTriple n ((a * w * a * w⁻¹ * a⁻¹)⁻¹ * w) a (a * w * a * w⁻¹ * a⁻¹)⁻¹ := by
  set A := a * w * a * w⁻¹ * a⁻¹ with hA
  have hw : ((A⁻¹)⁻¹ * (A⁻¹ * w) : G) = w := by group
  -- the relation moved to the third meridian
  have key : w ^ n * A * (w ^ n)⁻¹ = a⁻¹ * (A⁻¹ * w) * a := by
    rw [Relation, wordE, wordF] at h
    calc w ^ n * A * (w ^ n)⁻¹
        = (a⁻¹ * (A⁻¹ * w) * a) *
            ((w ^ n * (a * w * a⁻¹ * w⁻¹ * a⁻¹)) * (a⁻¹ * w⁻¹ * a * w * a * w⁻¹ * w ^ n)⁻¹)⁻¹ := by
          rw [hA]; group
      _ = _ := by rw [h, mul_inv_cancel, inv_one, mul_one]
  constructor
  · rw [upperEnds_neg_two, upperEnds_three]
    simp only [hA]
    group
  · rw [upperEnds_three, upperEnds_odd, hw]
    simp only
    calc w ^ (n + 1) * (A⁻¹ * w) * (w ^ (n + 1))⁻¹
        = w ^ n * A * (w ^ n)⁻¹ * ((w ^ n * A * (w ^ n)⁻¹)⁻¹ * w) *
            (w ^ n * A * (w ^ n)⁻¹)⁻¹ := by group
      _ = a⁻¹ * (A⁻¹ * w) * a * ((a⁻¹ * (A⁻¹ * w) * a)⁻¹ * w) *
            (a⁻¹ * (A⁻¹ * w) * a)⁻¹ := by rw [key]
      _ = _ := by rw [hA]; group
  · rw [upperEnds_neg_two, upperEnds_odd, hw]
    simp only
    calc _ = (a⁻¹ * (A⁻¹ * w) * a)⁻¹ := by group
      _ = (w ^ n * A * (w ^ n)⁻¹)⁻¹ := by rw [key]
      _ = _ := by group

end PretzelTwoThree

end Canon

end
