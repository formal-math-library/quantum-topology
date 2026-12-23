/-
Ribbons of a diagram run in their direction, and the facts about coupon-free diagrams that the
passage to tangles uses.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Basic
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Ribbons run in their direction

The ribbons of a diagram are parametrised from their bottom base to their top base, and carry a
direction; the components of a tangle are directed by their parameter. `RibbonGraphB.dirParam`
is the change of parameter between the two.

* `RibbonGraphB.dirParam`: the parameter `t` for the direction `+` and `1 - t` for the
  direction `-`.
* `RibbonGraphB.Diagram.deriv_strand_ne_zero`, `RibbonGraphB.Diagram.strand_add_intCast`: the
  velocity of a ribbon does not vanish, and an annulus has every integer as a period.
* `RibbonGraphB.Diagram.isFree_of_coupons_eq_zero`: in a diagram without coupons both bases of a
  ribbon that is not an annulus are free.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The parameter of a ribbon that is run in its direction: `t` for the direction `+`, from the
bottom base to the top base, and `1 - t` for the direction `-`. -/
def dirParam (d : Bool) (t : ℝ) : ℝ :=
  if d then t else 1 - t

/-- The parameter of a ribbon run in its direction is an affine function of slope `1` or `-1`. -/
theorem dirParam_eq (d : Bool) (t : ℝ) : dirParam d t = level (!d) + outward d * t := by
  cases d <;> simp [dirParam, level, outward, sub_eq_add_neg]

/-- Running a ribbon in its direction keeps the parameters in `[0, 1]`. -/
theorem dirParam_mem_Icc {d : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dirParam d t ∈ Icc (0 : ℝ) 1 := by
  cases d
  · have e : dirParam false t = 1 - t := rfl
    rw [e]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact ht

/-- Running a ribbon in its direction keeps the parameters in `(0, 1)`. -/
theorem dirParam_mem_Ioo {d : Bool} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    dirParam d t ∈ Ioo (0 : ℝ) 1 := by
  cases d
  · have e : dirParam false t = 1 - t := rfl
    rw [e]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · exact ht

/-- Running a ribbon twice in the same direction gives the parameter back. -/
@[simp] theorem dirParam_dirParam (d : Bool) (t : ℝ) : dirParam d (dirParam d t) = t := by
  cases d <;> simp [dirParam]

/-- The change of parameter of a ribbon run in its direction is injective. -/
theorem dirParam_injective (d : Bool) : Function.Injective (dirParam d) :=
  Function.LeftInverse.injective (dirParam_dirParam d)

/-- A ribbon run in its direction starts at its bottom base for the direction `+` and at its top
base for the direction `-`. -/
theorem dirParam_zero (d : Bool) : dirParam d 0 = level (!d) := by
  cases d <;> simp [dirParam, level]

/-- A ribbon run in its direction ends at its top base for the direction `+` and at its bottom
base for the direction `-`. -/
theorem dirParam_one (d : Bool) : dirParam d 1 = level d := by
  cases d <;> simp [dirParam, level]

/-- The change of parameter of a ribbon run in its direction carries an integer shift to the
same shift or its opposite. -/
theorem dirParam_add_intCast (d : Bool) (t : ℝ) (n : ℤ) :
    dirParam d (t + n) = dirParam d t + ((if d then n else -n : ℤ) : ℝ) := by
  cases d
  · simp only [dirParam, Bool.false_eq_true, if_false, Int.cast_neg]
    ring
  · simp [dirParam]

/-- The change of parameter of a ribbon run in a direction keeps distances. -/
theorem abs_dirParam_sub (d : Bool) (t t' : ℝ) : |dirParam d t - dirParam d t'| = |t - t'| := by
  cases d
  · have e : dirParam false t - dirParam false t' = -(t - t') := by
      simp only [dirParam, Bool.false_eq_true, if_false]
      ring
    rw [e, abs_neg]
  · rfl

/-- Opposite directions leave the interval `[0, 1]` through opposite ends. -/
theorem outward_not (d : Bool) : outward (!d) = -outward d := by
  cases d <;> simp [outward]

/-- The derivative of the change of parameter of a ribbon run in its direction is `1` or `-1`. -/
theorem hasDerivAt_dirParam (d : Bool) (t : ℝ) : HasDerivAt (dirParam d) (outward d) t := by
  have e : dirParam d = fun t => level (!d) + outward d * t := funext (dirParam_eq d)
  rw [e]
  simpa using ((hasDerivAt_id t).const_mul (outward d)).const_add (level (!d))

/-- The change of parameter of a ribbon run in its direction is smooth. -/
theorem contDiff_dirParam (d : Bool) : ContDiff ℝ ∞ (dirParam d) := by
  have e : dirParam d = fun t => level (!d) + outward d * t := funext (dirParam_eq d)
  rw [e]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- The velocity of a curve that is run in a direction. -/
theorem deriv_comp_dirParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    (hγ : Differentiable ℝ γ) (d : Bool) (t : ℝ) :
    deriv (fun t => γ (dirParam d t)) t = outward d • deriv γ (dirParam d t) :=
  ((hγ _).hasDerivAt.scomp t (hasDerivAt_dirParam d t)).deriv

/-- The velocity of the rotated image of a curve that is run in a direction. -/
theorem deriv_toBox_comp_dirParam {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) (d : Bool)
    (t : ℝ) :
    deriv (fun t => toBox (γ (dirParam d t))) t = outward d • toBoxL (deriv γ (dirParam d t)) := by
  have h1 : DifferentiableAt ℝ (fun t => γ (dirParam d t)) t :=
    ((hγ _).hasDerivAt.scomp t (hasDerivAt_dirParam d t)).differentiableAt
  rw [deriv_toBox_comp (γ := fun t => γ (dirParam d t)) h1, deriv_comp_dirParam hγ, map_smul]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The velocity of a ribbon does not vanish at the parameters of `[0, 1]`. -/
theorem deriv_strand_ne_zero (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : deriv (D.strand r) s ≠ 0 :=
  (D.framing_independent r s hs).ne_zero 0

/-- The framing vector of a ribbon is not a multiple of its velocity. -/
theorem framing_ne_smul_deriv (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (c : ℝ) : D.framing r s ≠ c • deriv (D.strand r) s := by
  intro h
  have h1 := LinearIndependent.pair_iff.1 (D.framing_independent r s hs) c (-1)
    (by rw [neg_smul, one_smul, h, add_neg_cancel])
  linarith [h1.2]

/-- An annulus has every integer as a period. -/
theorem strand_add_intCast (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (s : ℝ) (n : ℤ) : D.strand r (s + n) = D.strand r s := by
  simpa using (D.annular_periodic r hr).1.int_mul n s

/-- The framing of an annulus has every integer as a period. -/
theorem framing_add_intCast (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (s : ℝ) (n : ℤ) : D.framing r (s + n) = D.framing r s := by
  simpa using (D.annular_periodic r hr).2.int_mul n s

/-- The velocity of an annulus has every integer as a period. -/
theorem deriv_strand_add_intCast (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (s : ℝ) (n : ℤ) :
    deriv (D.strand r) (s + n) = deriv (D.strand r) s :=
  TangleB.deriv_add_intCast_of_periodic (D.annular_periodic r hr).1 s n

/-- Every parameter of an annulus is, up to an integer, a parameter of `[0, 1)`. -/
theorem exists_fract_eq (s : ℝ) : ∃ n : ℤ, s + n ∈ Ico (0 : ℝ) 1 :=
  ⟨-⌊s⌋, by
    have h := Int.fract_nonneg s
    have h' := Int.fract_lt_one s
    rw [Int.fract] at h h'
    push_cast
    exact ⟨by linarith, by linarith⟩⟩

/-- In a diagram without coupons, both bases of a ribbon that is not an annulus are free. -/
theorem isFree_of_coupons_eq_zero (D : Diagram A B) (h0 : D.graph.coupons = 0)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) (e : Bool) :
    D.graph.IsFree (r, e) :=
  ⟨hr, fun c => (Fin.elim0 (h0 ▸ c))⟩

end Diagram

end RibbonGraphB

end
