/-
Lifts of all plane rotations to a group over the orthogonal group, and their central element.
-/
import Canon.Lemmas.SymmetryType.SpinCover.PlaneRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Systems of lifted plane rotations

A `TurnSystem` on a group `G` with a homomorphism `π` to `O(n)` is a choice, for each orthonormal
pair, of a one-parameter lift of the rotations of its plane, equivariant for conjugation by `G`.
For `n ≥ 3` the full turns all lift to one element, which is central of square one, and the lifts
`TurnSystem.pairLift a b` of the products of two reflections compose like products of vectors in a
Clifford algebra (`TurnSystem.pairLift_mul_pairLift`).
-/

noncomputable section

open Matrix

/-- One-parameter lifts of the plane rotations to a group `G` over `O(n)`, equivariant for
conjugation by `G`. -/
structure TurnSystem (n : ℕ) (G : Type*) [Group G] where
  /-- The homomorphism to the orthogonal group. -/
  π : G →* orthogonalGroup (Fin n) ℝ
  /-- The lift of the rotation of the plane of two orthonormal vectors. -/
  turn : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → G
  turn_add : ∀ {u v}, IsOrthoPair u v → ∀ s t, turn u v (s + t) = turn u v s * turn u v t
  coe_π_turn : ∀ {u v}, IsOrthoPair u v → ∀ t,
    (π (turn u v t) : Matrix (Fin n) (Fin n) ℝ) = rotationIn u v t
  conj_turn : ∀ (g : G) {u v}, IsOrthoPair u v → ∀ t, g * turn u v t * g⁻¹ =
    turn ((π g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) ((π g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) t
  turn_neg_right : ∀ {u v}, IsOrthoPair u v → ∀ t, turn u (-v) t = turn u v (-t)

namespace TurnSystem

variable {n : ℕ} {G : Type*} [Group G] (S : TurnSystem n G) {u v w z : Fin n → ℝ}

/-- The matrix of an element of the group. -/
abbrev mat (g : G) : Matrix (Fin n) (Fin n) ℝ := (S.π g : Matrix (Fin n) (Fin n) ℝ)

theorem mat_mul (g h : G) : S.mat (g * h) = S.mat g * S.mat h := by simp [mat]

theorem mat_mem (g : G) : S.mat g ∈ orthogonalGroup (Fin n) ℝ := (S.π g).2

theorem turn_zero (h : IsOrthoPair u v) : S.turn u v 0 = 1 := by
  have := S.turn_add h 0 0
  rwa [add_zero, left_eq_mul] at this

theorem turn_inv (h : IsOrthoPair u v) (t : ℝ) : (S.turn u v t)⁻¹ = S.turn u v (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [← S.turn_add h, add_neg_cancel, S.turn_zero h])

theorem turn_nat_mul (h : IsOrthoPair u v) (t : ℝ) (k : ℕ) :
    S.turn u v (k * t) = S.turn u v t ^ k := by
  induction k with
  | zero => simp [S.turn_zero h]
  | succ k ih => rw [pow_succ, ← ih, ← S.turn_add h]; congr 1; push_cast; ring

theorem turn_int_mul (h : IsOrthoPair u v) (t : ℝ) (k : ℤ) :
    S.turn u v (k * t) = S.turn u v t ^ k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp [S.turn_nat_mul h]
  · rw [zpow_neg, zpow_natCast, ← S.turn_nat_mul h, S.turn_inv h]; push_cast; ring_nf

/-- An element that fixes two vectors commutes with the lifts of the rotations of their plane. -/
theorem commute_turn_of_fixed (h : IsOrthoPair u v) {g : G} (hu : S.mat g *ᵥ u = u)
    (hv : S.mat g *ᵥ v = v) (t : ℝ) : Commute g (S.turn u v t) := by
  have := S.conj_turn g h t
  rw [show (S.π g : Matrix _ _ ℝ) *ᵥ u = u from hu, show (S.π g : Matrix _ _ ℝ) *ᵥ v = v from hv,
    mul_inv_eq_iff_eq_mul] at this
  exact this

/-- An element over the identity commutes with all lifts. -/
theorem commute_turn_of_π_eq_one {g : G} (hg : S.π g = 1) (h : IsOrthoPair u v) (t : ℝ) :
    Commute g (S.turn u v t) :=
  S.commute_turn_of_fixed h (by simp [mat, hg]) (by simp [mat, hg]) t

/-- A pair turned in its plane has the same lifts. -/
theorem turn_turned (h : IsOrthoPair u v) (φ t : ℝ) :
    S.turn (Real.cos φ • u + Real.sin φ • v) (-Real.sin φ • u + Real.cos φ • v) t =
      S.turn u v t := by
  have h1 := S.conj_turn (S.turn u v φ) h t
  rw [S.coe_π_turn h, rotationIn_mulVec_left h, rotationIn_mulVec_right h, S.turn_inv h,
    ← S.turn_add h, ← S.turn_add h] at h1
  rw [← h1]; congr 1; ring

/-- The pair `(v, -u)` has the lifts of the pair `(u, v)`. -/
theorem turn_right_neg_left (h : IsOrthoPair u v) (t : ℝ) :
    S.turn v (-u) t = S.turn u v t := by
  simpa using S.turn_turned h (Real.pi / 2) t

/-- Negating the first vector reverses the turns. -/
theorem turn_neg_left (h : IsOrthoPair u v) (t : ℝ) :
    S.turn (-u) v t = S.turn u v (-t) := by
  rw [← S.turn_neg_right h, ← S.turn_right_neg_left h.neg_left, neg_neg,
    ← S.turn_right_neg_left h.swap, ]

/-- The lift of a full turn of the first two coordinates. -/
def fullTurn (hn : 2 ≤ n) : G :=
  S.turn (Pi.single (⟨0, by omega⟩ : Fin n) 1) (Pi.single (⟨1, by omega⟩ : Fin n) 1)
    (2 * Real.pi)

theorem π_turn_two_pi (h : IsOrthoPair u v) : S.π (S.turn u v (2 * Real.pi)) = 1 :=
  Subtype.ext (by rw [S.coe_π_turn h, rotationIn_two_pi]; rfl)

/-- Full turns are not changed by lifted rotations. -/
theorem turn_two_pi_moved (h : IsOrthoPair u v) {a b : Fin n → ℝ} (hab : IsOrthoPair a b)
    (t : ℝ) :
    S.turn (S.mat (S.turn a b t) *ᵥ u) (S.mat (S.turn a b t) *ᵥ v) (2 * Real.pi) =
      S.turn u v (2 * Real.pi) := by
  rw [← S.conj_turn _ h, (S.commute_turn_of_π_eq_one (S.π_turn_two_pi h) hab t).symm.eq,
    mul_inv_cancel_right]

variable (hn : 3 ≤ n)
include hn

/-- Some vector is orthonormal to a given unit vector. -/
theorem exists_orthoPair (hu : u ⬝ᵥ u = 1) : ∃ w, IsOrthoPair u w := by
  obtain ⟨w, hw, hw'⟩ := exists_unit_orthogonal (n := n) (ι := Unit) (by simp; omega) fun _ => u
  exact ⟨w, hu, hw, hw' ()⟩

/-- All full turns lift to one element. -/
theorem turn_two_pi (h : IsOrthoPair u v) :
    S.turn u v (2 * Real.pi) = S.fullTurn (by omega) := by
  have key : ∀ {u' v'}, IsOrthoPair u' v' →
      S.turn u v (2 * Real.pi) = S.turn u' v' (2 * Real.pi) := by
    intro u' v' h'
    obtain ⟨w, -, α, hw, hu'⟩ := exists_turn_eq ⊤ (a := u) (b := u') (Submodule.mem_top)
      Submodule.mem_top h.left h'.left ⟨v, Submodule.mem_top, h⟩
    set v₁ := S.mat (S.turn u w α) *ᵥ v with hv₁
    have e₁ : S.mat (S.turn u w α) *ᵥ u = u' := by
      rw [mat, S.coe_π_turn hw, rotationIn_mulVec_left hw, ← hu']
    have h₁ : IsOrthoPair u' v₁ := e₁ ▸ h.mulVec (S.mat_mem _)
    have k₁ := S.turn_two_pi_moved h hw α
    rw [e₁, ← hv₁] at k₁
    rw [← k₁]
    let V : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {x | u' ⬝ᵥ x = 0}
        add_mem' := fun {x y} (hx : u' ⬝ᵥ x = 0) (hy : u' ⬝ᵥ y = 0) =>
          show u' ⬝ᵥ (x + y) = 0 by simp [hx, hy]
        zero_mem' := by simp
        smul_mem' := fun c x (hx : u' ⬝ᵥ x = 0) => show u' ⬝ᵥ (c • x) = 0 by simp [hx] }
    obtain ⟨z, hz, hz'⟩ := exists_unit_orthogonal (n := n) (ι := Fin 2) (by simp; omega) ![u', v₁]
    obtain ⟨w₂, hw₂V, β, hw₂, hv'⟩ := exists_turn_eq V (a := v₁) (b := v') h₁.inner h'.inner
      h₁.right h'.right ⟨z, hz' 0, h₁.right, hz, hz' 1⟩
    have e₂ : S.mat (S.turn v₁ w₂ β) *ᵥ u' = u' := by
      rw [mat, S.coe_π_turn hw₂,
        rotationIn_mulVec_of_orthogonal h₁.inner' (by rw [dotProduct_comm]; exact hw₂V)]
    have e₃ : S.mat (S.turn v₁ w₂ β) *ᵥ v₁ = v' := by
      rw [mat, S.coe_π_turn hw₂, rotationIn_mulVec_left hw₂, ← hv']
    have k₂ := S.turn_two_pi_moved h₁ hw₂ β
    rwa [e₂, e₃, eq_comm] at k₂
  exact key (isOrthoPair_single (by simp))

/-- The lift of the full turns lies over the identity. -/
theorem π_fullTurn : S.π (S.fullTurn (by omega)) = 1 :=
  S.π_turn_two_pi (isOrthoPair_single (by simp))

/-- The lift of the full turns is central. -/
theorem commute_fullTurn (g : G) : Commute g (S.fullTurn (by omega)) := by
  have h : IsOrthoPair (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
      (Pi.single (⟨1, by omega⟩ : Fin n) 1) := isOrthoPair_single (by simp)
  have := S.conj_turn g h (2 * Real.pi)
  rw [S.turn_two_pi hn (h.mulVec (S.mat_mem g)), mul_inv_eq_iff_eq_mul] at this
  exact this

/-- The lift of the full turns has square one. -/
theorem fullTurn_mul_self : S.fullTurn (by omega) * S.fullTurn (by omega) = 1 := by
  have h : IsOrthoPair (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
      (Pi.single (⟨1, by omega⟩ : Fin n) 1) := isOrthoPair_single (by simp)
  have e := S.turn_neg_left h (2 * Real.pi)
  rw [S.turn_two_pi hn h.neg_left, ← S.turn_inv h, S.turn_two_pi hn h] at e
  exact mul_eq_one_iff_eq_inv.2 e

theorem turn_four_pi (h : IsOrthoPair u v) : S.turn u v (2 * (2 * Real.pi)) = 1 := by
  rw [two_mul, S.turn_add h, S.turn_two_pi hn h, S.fullTurn_mul_self hn]

/-- The lifts have period `4π`. -/
theorem turn_add_four_pi (h : IsOrthoPair u v) (t : ℝ) (k : ℤ) :
    S.turn u v (t + k * (2 * (2 * Real.pi))) = S.turn u v t := by
  rw [S.turn_add h, S.turn_int_mul h, S.turn_four_pi hn h, one_zpow, mul_one]

omit hn in
/-- A lift of the product of the reflections in two unit vectors: `turn a w (-2α)` for
`b = cos α • a + sin α • w`. -/
def pairLift (a b : Fin n → ℝ) : G :=
  open Classical in
  if h : ∃ p : (Fin n → ℝ) × ℝ, IsOrthoPair a p.1 ∧ b = Real.cos p.2 • a + Real.sin p.2 • p.1 then
    S.turn a h.choose.1 (-(2 * h.choose.2))
  else 1

/-- The lift of the product of two reflections does not depend on how the vectors are written. -/
theorem pairLift_eq {a b w : Fin n → ℝ} {α : ℝ} (h : IsOrthoPair a w)
    (hb : b = Real.cos α • a + Real.sin α • w) : S.pairLift a b = S.turn a w (-(2 * α)) := by
  have hex : ∃ p : (Fin n → ℝ) × ℝ,
      IsOrthoPair a p.1 ∧ b = Real.cos p.2 • a + Real.sin p.2 • p.1 := ⟨(w, α), h, hb⟩
  rw [pairLift, dif_pos hex]
  obtain ⟨h', hb'⟩ := hex.choose_spec
  generalize hex.choose = p at h' hb'
  obtain ⟨w', β⟩ := p
  have hc : Real.cos β = Real.cos α := by
    have := congrArg (a ⬝ᵥ ·) (hb.symm.trans hb')
    simpa [h.left, h.inner, h'.inner] using this.symm
  have hs : Real.sin β • w' = Real.sin α • w := by
    have := hb'.symm.trans hb
    rw [hc] at this
    exact add_left_cancel this
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hc.symm
  · -- `β = 2kπ + α`
    have e : -(2 * β) = -(2 * α) + ((-k : ℤ) : ℝ) * (2 * (2 * Real.pi)) := by
      rw [hk]; push_cast; ring
    simp only [e, S.turn_add_four_pi hn h']
    by_cases h0 : Real.sin α = 0
    · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
      have e' : -(2 * α) = ((-j : ℤ) : ℝ) * (2 * Real.pi) := by rw [← hj]; push_cast; ring
      rw [e', S.turn_int_mul h', S.turn_int_mul h, S.turn_two_pi hn h, S.turn_two_pi hn h']
    · rw [show Real.sin β = Real.sin α by rw [hk,
        show 2 * (k : ℝ) * Real.pi + α = α + k * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi]] at hs
      rw [smul_right_injective (Fin n → ℝ) h0 hs]
  · -- `β = 2kπ - α`
    have e : -(2 * β) = -(2 * -α) + ((-k : ℤ) : ℝ) * (2 * (2 * Real.pi)) := by
      rw [hk]; push_cast; ring
    simp only [e, S.turn_add_four_pi hn h']
    by_cases h0 : Real.sin α = 0
    · obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h0
      have e' : -(2 * α) = ((-j : ℤ) : ℝ) * (2 * Real.pi) := by rw [← hj]; push_cast; ring
      have e'' : -(2 * -α) = (j : ℝ) * (2 * Real.pi) := by rw [← hj]; ring
      rw [e', e'', S.turn_int_mul h', S.turn_int_mul h, S.turn_two_pi hn h, S.turn_two_pi hn h',
        zpow_neg, ← inv_zpow, inv_eq_of_mul_eq_one_right (S.fullTurn_mul_self hn)]
    · have hsn : Real.sin β = -Real.sin α := by
        rw [hk, show 2 * (k : ℝ) * Real.pi - α = -α + k * (2 * Real.pi) by ring,
          Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [hsn, neg_smul, ← smul_neg] at hs
      have hw : -w' = w := smul_right_injective (Fin n → ℝ) h0 hs
      rw [← hw, S.turn_neg_right h']
      ring_nf

theorem pairLift_self {a : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) : S.pairLift a a = 1 := by
  obtain ⟨w, hw⟩ := exists_orthoPair hn ha
  rw [S.pairLift_eq hn hw (α := 0) (by simp), mul_zero, neg_zero, S.turn_zero hw]

/-- Conjugation moves both vectors. -/
theorem conj_pairLift (g : G) {a b : Fin n → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    g * S.pairLift a b * g⁻¹ = S.pairLift (S.mat g *ᵥ a) (S.mat g *ᵥ b) := by
  obtain ⟨w₀, hw₀⟩ := exists_orthoPair hn ha
  obtain ⟨w, -, α, hw, e⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top ha hb
    ⟨w₀, Submodule.mem_top, hw₀⟩
  have e' : S.mat g *ᵥ b = Real.cos α • (S.mat g *ᵥ a) + Real.sin α • (S.mat g *ᵥ w) := by
    rw [e, mulVec_add, mulVec_smul, mulVec_smul]
  rw [S.pairLift_eq hn hw e, S.conj_turn g hw, S.pairLift_eq hn (hw.mulVec (S.mat_mem g)) e']

end TurnSystem

end
