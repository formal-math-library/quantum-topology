/-
A homotopy on homogeneous vectors extended to formal functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The symmetric extension of a homotopy

Let a map `h` of homogeneous vectors and a linear field `L` of degree `-1` satisfy
`h L + L h = 1 - π`, with `π L = L π = 0`.  The extension to functionals puts `h` in one entry and
`π` in some of the others, weighted by `s! u! / (s + u + 1)!` for `s` entries with `π` and `u`
without.  With the derivation of `L` it gives `1 - π` on all entries at once, and it keeps formal
functionals.

## Main definitions

* `QuantisationTheory.BVBFV.RegularPrimitive.IsPointHomotopy`: the hypotheses.
* `QuantisationTheory.BVBFV.RegularPrimitive.mixedSum`: sums over the entries with `π`.
* `QuantisationTheory.BVBFV.RegularPrimitive.functionalHomotopy`: the extension.

## Main results

* `QuantisationTheory.BVBFV.RegularPrimitive.derivation_functionalHomotopy`: the homotopy identity.
* `QuantisationTheory.BVBFV.RegularPrimitive.functionalHomotopy_mem`: formal functionals stay formal.
* `QuantisationTheory.BVBFV.RegularPrimitive.slotHomotopy_relation`: and symmetries stay.

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV
open FieldTheoryResults.BVBFV.ResidualStates (map_zero_vector)

noncomputable section

namespace QuantisationTheory.BVBFV.RegularPrimitive

variable {W : GradedSpace.{0}} {R : Type} [CommRing R] [Algebra ℂ R]

/-- The weight of `s` entries with `π` and `u` entries without. -/
def betaWeight (s u : ℕ) : ℂ :=
  (s.factorial * u.factorial : ℂ) / (s + u + 1).factorial

/-- The weight that telescoping leaves, for entries counted from `s` and `u`. -/
def closingWeight (s u S U : ℕ) : ℂ :=
  (s : ℂ) * betaWeight (S - 1) U - (u : ℂ) * betaWeight S (U - 1) +
    ((if S = 0 then 1 else 0) - if U = 0 then 1 else 0)

variable (π h : W.Point → W.Point)

/-- The sum over the ways to put `π` in some entries, each with the weight of the numbers of
entries with and without `π`, counted from `s` and `u`. -/
def mixedSum (wt : ℕ → ℕ → ℂ) : List W.Point → (List W.Point → R) → ℕ → ℕ → R
  | [], f, s, u => algebraMap ℂ R (wt s u) * f []
  | x :: l, f, s, u =>
      mixedSum wt l (insertion x f) s (u + 1) + mixedSum wt l (insertion (π x) f) (s + 1) u

/-- The recursion of `functionalHomotopy`: `s` and `u` count the entries passed. -/
def slotHomotopy : List W.Point → (List W.Point → R) → ℕ → ℕ → R
  | [], _, _, _ => 0
  | x :: l, f, s, u =>
      mixedSum π betaWeight l (insertion (h x) f) s u +
        koszulSign R (-1) (W.degree x.1) *
          (slotHomotopy l (insertion x f) s (u + 1) +
            slotHomotopy l (insertion (π x) f) (s + 1) u)

/-- **The homotopy on functionals.** -/
def functionalHomotopy (f : List W.Point → R) : List W.Point → R := fun l =>
  slotHomotopy π h l f 0 0

/-- A projection and a homotopy of the linear field `L`, read by formal functionals. -/
structure IsPointHomotopy [Algebra ℝ R] (L : GradedMap W W (-1)) : Prop where
  degree_projection : ∀ x, W.degree (π x).1 = W.degree x.1
  degree_homotopy : ∀ x, W.degree (h x).1 = W.degree x.1 + 1 ∨
    ∀ f ∈ formalFunctionals W R, ∀ m, f (h x :: m) = 0
  projection_add : ∀ f ∈ formalFunctionals W R, ∀ m i (v v' : W.space i),
    f (π ⟨i, v + v'⟩ :: m) = f (π ⟨i, v⟩ :: m) + f (π ⟨i, v'⟩ :: m)
  projection_smul : ∀ f ∈ formalFunctionals W R, ∀ m i (c : ℝ) (v : W.space i),
    f (π ⟨i, c • v⟩ :: m) = c • f (π ⟨i, v⟩ :: m)
  homotopy_add : ∀ f ∈ formalFunctionals W R, ∀ m i (v v' : W.space i),
    f (h ⟨i, v + v'⟩ :: m) = f (h ⟨i, v⟩ :: m) + f (h ⟨i, v'⟩ :: m)
  homotopy_smul : ∀ f ∈ formalFunctionals W R, ∀ m i (c : ℝ) (v : W.space i),
    f (h ⟨i, c • v⟩ :: m) = c • f (h ⟨i, v⟩ :: m)
  field_projection : ∀ f ∈ formalFunctionals W R, ∀ m x,
    ((L.apply (π x)).map fun y => f (y :: m)).sum = 0
  projection_field : ∀ f ∈ formalFunctionals W R, ∀ m x,
    ((L.apply x).map fun y => f (π y :: m)).sum = 0
  homotopy_field : ∀ f ∈ formalFunctionals W R, ∀ m x,
    ((L.apply x).map fun y => f (h y :: m)).sum + ((L.apply (h x)).map fun y => f (y :: m)).sum =
      f (x :: m) - f (π x :: m)

section Sums

variable (wt : ℕ → ℕ → ℂ)

theorem mixedSum_add (l : List W.Point) (f g : List W.Point → R) (s u : ℕ) :
    mixedSum π wt l (f + g) s u = mixedSum π wt l f s u + mixedSum π wt l g s u := by
  induction l generalizing f g s u with
  | nil => exact mul_add _ _ _
  | cons x l ih =>
    simp only [mixedSum, show insertion x (f + g) = insertion x f + insertion x g from rfl,
      show insertion (π x) (f + g) = insertion (π x) f + insertion (π x) g from rfl, ih]
    ring

theorem mixedSum_smul (a : R) (l : List W.Point) (f : List W.Point → R) (s u : ℕ) :
    mixedSum π wt l (a • f) s u = a * mixedSum π wt l f s u := by
  induction l generalizing f s u with
  | nil => exact mul_left_comm _ _ _
  | cons x l ih =>
    simp only [mixedSum, show insertion x (a • f) = a • insertion x f from rfl,
      show insertion (π x) (a • f) = a • insertion (π x) f from rfl, ih]
    ring

theorem mixedSum_zero (l : List W.Point) (s u : ℕ) :
    mixedSum π wt l (0 : List W.Point → R) s u = 0 := by
  simpa using mixedSum_smul π wt (0 : R) l (0 : List W.Point → R) s u

theorem mixedSum_list_sum {α : Type*} (ys : List α) (g : α → List W.Point → R)
    (l : List W.Point) (s u : ℕ) :
    mixedSum π wt l (fun m => (ys.map fun y => g y m).sum) s u =
      (ys.map fun y => mixedSum π wt l (g y) s u).sum := by
  induction ys with
  | nil => exact mixedSum_zero π wt l s u
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    exact mixedSum_add π wt l _ _ s u

theorem mixedSum_weight_add (wt' : ℕ → ℕ → ℂ) (l : List W.Point) (f : List W.Point → R)
    (s u : ℕ) :
    mixedSum π (wt + wt') l f s u = mixedSum π wt l f s u + mixedSum π wt' l f s u := by
  induction l generalizing f s u with
  | nil => simp only [mixedSum, Pi.add_apply, map_add, add_mul]
  | cons x l ih =>
    simp only [mixedSum, ih]
    ring

/-- Only the weights from the first counts on matter. -/
theorem mixedSum_congr {wt' : ℕ → ℕ → ℂ} (l : List W.Point) (f : List W.Point → R)
    {s u s' u' : ℕ} (hw : ∀ a b, wt (s + a) (u + b) = wt' (s' + a) (u' + b)) :
    mixedSum π wt l f s u = mixedSum π wt' l f s' u' := by
  induction l generalizing f s u s' u' with
  | nil => simp only [mixedSum, show wt s u = wt' s' u' by simpa using hw 0 0]
  | cons x l ih =>
    simp only [mixedSum]
    rw [ih (insertion x f) (s' := s') (u' := u' + 1) fun a b => by
        simpa [add_assoc, add_comm, add_left_comm] using hw a (b + 1),
      ih (insertion (π x) f) (s' := s' + 1) (u' := u') fun a b => by
        simpa [add_assoc, add_comm, add_left_comm] using hw (a + 1) b]

theorem mixedSum_eq_zero_of_weight (l : List W.Point) (f : List W.Point → R) {s u : ℕ}
    (hw : ∀ a b, wt (s + a) (u + b) = 0) : mixedSum π wt l f s u = 0 := by
  induction l generalizing f s u with
  | nil => simp [mixedSum, show wt s u = 0 by simpa using hw 0 0]
  | cons x l ih =>
    simp only [mixedSum]
    rw [ih _ fun a b => by simpa [add_assoc, add_comm, add_left_comm] using hw a (b + 1),
      ih _ fun a b => by simpa [add_assoc, add_comm, add_left_comm] using hw (a + 1) b, add_zero]

/-- The weight one on no `π` gives the value. -/
theorem mixedSum_none (l : List W.Point) (f : List W.Point → R) (s u : ℕ) :
    mixedSum π (fun S _ => if S = s then 1 else 0) l f s u = f l := by
  induction l generalizing f u with
  | nil => simp [mixedSum]
  | cons x l ih =>
    rw [mixedSum, ih, mixedSum_eq_zero_of_weight π _ l _ fun a b => if_neg (by omega), add_zero]
    rfl

/-- The weight one on `π` everywhere gives the value on the images. -/
theorem mixedSum_all (l : List W.Point) (f : List W.Point → R) (s u : ℕ) :
    mixedSum π (fun _ U => if U = u then 1 else 0) l f s u = f (l.map π) := by
  induction l generalizing f s with
  | nil => simp [mixedSum]
  | cons x l ih =>
    rw [mixedSum, ih, mixedSum_eq_zero_of_weight π _ l _ fun a b => if_neg (by omega), zero_add]
    rfl

theorem slotHomotopy_add (l : List W.Point) (f g : List W.Point → R) (s u : ℕ) :
    slotHomotopy π h l (f + g) s u = slotHomotopy π h l f s u + slotHomotopy π h l g s u := by
  induction l generalizing f g s u with
  | nil => exact (add_zero _).symm
  | cons x l ih =>
    simp only [slotHomotopy, show ∀ y, insertion y (f + g) = insertion y f + insertion y g from
      fun _ => rfl, ih, mixedSum_add]
    ring

theorem slotHomotopy_smul (a : R) (l : List W.Point) (f : List W.Point → R) (s u : ℕ) :
    slotHomotopy π h l (a • f) s u = a * slotHomotopy π h l f s u := by
  induction l generalizing f s u with
  | nil => exact (mul_zero a).symm
  | cons x l ih =>
    simp only [slotHomotopy, show ∀ y, insertion y (a • f) = a • insertion y f from fun _ => rfl,
      ih, mixedSum_smul]
    ring

theorem slotHomotopy_list_sum {α : Type*} (ys : List α) (g : α → List W.Point → R)
    (l : List W.Point) (s u : ℕ) :
    slotHomotopy π h l (fun m => (ys.map fun y => g y m).sum) s u =
      (ys.map fun y => slotHomotopy π h l (g y) s u).sum := by
  induction ys with
  | nil =>
    show slotHomotopy π h l (0 : List W.Point → R) s u = _
    simpa using slotHomotopy_smul π h (0 : R) l (0 : List W.Point → R) s u
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    exact slotHomotopy_add π h l _ _ s u

end Sums

/-- The telescoping leaves nothing on the empty list. -/
theorem closingWeight_self (s u : ℕ) : closingWeight s u s u = 0 := by
  rcases s with _ | s <;> rcases u with _ | u
  · simp [closingWeight]
  · have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero u)
    simp [closingWeight, betaWeight, Nat.factorial_succ]
    field_simp
    ring
  · have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero s)
    simp [closingWeight, betaWeight, Nat.factorial_succ]
    field_simp
    ring
  · simp only [closingWeight, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, sub_self, add_zero,
      betaWeight, show s + (u + 1) + 1 = s + u + 2 by ring, show s + 1 + u + 1 = s + u + 2 by ring,
      Nat.factorial_succ s, Nat.factorial_succ u]
    push_cast
    ring

/-- One entry more without `π`. -/
theorem closingWeight_keep (s u a b : ℕ) :
    closingWeight s u (s + a) (u + 1 + b) =
      closingWeight s (u + 1) (s + a) (u + 1 + b) + betaWeight (s + a) (u + b) := by
  simp only [closingWeight, show u + 1 + b - 1 = u + b by omega]
  push_cast
  ring

/-- One entry more with `π`. -/
theorem closingWeight_project (s u a b : ℕ) :
    closingWeight s u (s + 1 + a) (u + b) =
      closingWeight (s + 1) u (s + 1 + a) (u + b) - betaWeight (s + a) (u + b) := by
  simp only [closingWeight, show s + 1 + a - 1 = s + a by omega]
  push_cast
  ring

/-- The weights with one more entry, with and without `π`, add up. -/
theorem betaWeight_add (s u : ℕ) :
    betaWeight s (u + 1) + betaWeight (s + 1) u = betaWeight s u := by
  simp only [betaWeight, show s + (u + 1) + 1 = s + u + 1 + 1 by ring,
    show s + 1 + u + 1 = s + u + 1 + 1 by ring, Nat.factorial_succ u, Nat.factorial_succ s,
    Nat.factorial_succ (s + u + 1)]
  have h1 := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero (s + u + 1))
  have h2 : ((s + u + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  push_cast at h1 h2 ⊢
  field_simp
  ring

/-- Equal insertions with and without `π` add up to the sums with one entry fewer. -/
theorem mixedSum_split (l : List W.Point) (f : List W.Point → R) (s u : ℕ) :
    mixedSum π betaWeight l f s (u + 1) + mixedSum π betaWeight l f (s + 1) u =
      mixedSum π betaWeight l f s u := by
  rw [mixedSum_congr π betaWeight l f (wt' := fun S U => betaWeight S (U + 1)) (s' := s) (u' := u)
      fun a b => by rw [Nat.add_right_comm],
    mixedSum_congr π betaWeight l f (wt' := fun S U => betaWeight (S + 1) U) (s := s + 1) (s' := s)
      (u' := u) fun a b => by rw [Nat.add_right_comm], ← mixedSum_weight_add]
  exact mixedSum_congr π _ l f fun a b => betaWeight_add (s + a) (u + b)

/-- The same for the homotopy. -/
theorem slotHomotopy_split (l : List W.Point) (f : List W.Point → R) (s u : ℕ) :
    slotHomotopy π h l f s (u + 1) + slotHomotopy π h l f (s + 1) u =
      slotHomotopy π h l f s u := by
  induction l generalizing f s u with
  | nil => exact add_zero 0
  | cons x l ih =>
    simp only [slotHomotopy]
    rw [← mixedSum_split π l (insertion (h x) f) s u, ← ih (insertion x f) s (u + 1),
      ← ih (insertion (π x) f) (s + 1) u]
    ring

/-- An entry that `π` fixes and `h` kills passes with its sign. -/
theorem slotHomotopy_cons_fixed {x : W.Point} (hπ : π x = x) (l : List W.Point)
    (f : List W.Point → R) (hx : ∀ m, f (h x :: m) = 0) (s u : ℕ) :
    slotHomotopy π h (x :: l) f s u =
      koszulSign R (-1) (W.degree x.1) * slotHomotopy π h l (insertion x f) s u := by
  rw [slotHomotopy, show insertion (h x) f = 0 from funext hx, mixedSum_zero, hπ,
    slotHomotopy_split, zero_add]

variable [Algebra ℝ R] {π h} {L : GradedMap W W (-1)} {f : List W.Point → R}

section Identity

variable (H : IsPointHomotopy (R := R) π h L)

include H

/-- The derivation commutes with the sums over the entries with `π`. -/
theorem derivation_mixedSum (hf : f ∈ formalFunctionals W R) (wt : ℕ → ℕ → ℂ) (l : List W.Point)
    (s u : ℕ) :
    derivation L (fun m => mixedSum π wt m f s u) l = mixedSum π wt l (derivation L f) s u := by
  induction l generalizing f s u with
  | nil => simp [mixedSum]
  | cons x l ih =>
    have hins : insertion x (fun m => mixedSum π wt m f s u) =
        (fun m => mixedSum π wt m (insertion x f) s (u + 1)) +
          fun m => mixedSum π wt m (insertion (π x) f) (s + 1) u := rfl
    have hD : ∀ z, insertion z (derivation L f) =
        (fun m => ((L.apply z).map fun y => f (y :: m)).sum) +
          koszulSign R (-1) (W.degree z.1) • derivation L (insertion z f) :=
      fun z => funext fun m => derivation_cons L f z m
    rw [derivation_cons, hins, derivation_add, Pi.add_apply, ih (insertion_mem hf x),
      ih (insertion_mem hf (π x))]
    simp only [mixedSum, hD, mixedSum_add, mixedSum_smul, H.degree_projection]
    rw [show (fun m => ((L.apply (π x)).map fun y => f (y :: m)).sum) = 0 from
        funext fun m => H.field_projection f hf m x, mixedSum_zero, List.sum_map_add,
      ← mixedSum_list_sum π wt _ (fun y => insertion y f),
      ← mixedSum_list_sum π wt _ (fun y => insertion (π y) f),
      show (fun m => ((L.apply x).map fun y => insertion (π y) f m).sum) = 0 from
        funext fun m => H.projection_field f hf m x, mixedSum_zero]
    simp only [insertion]
    ring

/-- **The homotopy identity**, from any counts. -/
theorem derivation_slotHomotopy (hf : f ∈ formalFunctionals W R) (l : List W.Point) (s u : ℕ) :
    derivation L (fun m => slotHomotopy π h m f s u) l +
        slotHomotopy π h l (derivation L f) s u =
      mixedSum π (closingWeight s u) l f s u := by
  induction l generalizing f s u with
  | nil => simp [slotHomotopy, mixedSum, closingWeight_self]
  | cons x l ih =>
    have hins : insertion x (fun m => slotHomotopy π h m f s u) =
        (fun m => mixedSum π betaWeight m (insertion (h x) f) s u) +
          koszulSign R (-1) (W.degree x.1) •
            ((fun m => slotHomotopy π h m (insertion x f) s (u + 1)) +
              fun m => slotHomotopy π h m (insertion (π x) f) (s + 1) u) := rfl
    have hD : ∀ z, insertion z (derivation L f) =
        (fun m => ((L.apply z).map fun y => f (y :: m)).sum) +
          koszulSign R (-1) (W.degree z.1) • derivation L (insertion z f) :=
      fun z => funext fun m => derivation_cons L f z m
    have hsq : ∀ a : ℤ, koszulSign R (-1) a * koszulSign R (-1) a = 1 :=
      fun a => koszulSign_mul_self _ _
    have hsucc : ∀ y ∈ L.apply x, koszulSign R (-1) (W.degree y.1) =
        -koszulSign R (-1) (W.degree x.1) := fun y hy => by
      rw [L.degree_of_mem_apply hy, koszulSign_add_right]
      simp [koszulSign]
    have hhx : koszulSign R (-1) (W.degree (h x).1) •
          mixedSum π betaWeight l (derivation L (insertion (h x) f)) s u =
        -(koszulSign R (-1) (W.degree x.1) *
          mixedSum π betaWeight l (derivation L (insertion (h x) f)) s u) := by
      rcases H.degree_homotopy x with hd | hd
      · rw [hd, koszulSign_add_right, smul_eq_mul]
        simp [koszulSign]
      · have h0 : insertion (h x) f = 0 := funext fun m => hd f hf m
        rw [h0, show derivation L (0 : List W.Point → R) = 0 by
          simpa using derivation_smul L (0 : R) (0 : List W.Point → R), mixedSum_zero]
        simp
    have key := congrArg₂ (fun p q : R => p + q) (ih (insertion_mem hf x) s (u + 1))
      (ih (insertion_mem hf (π x)) (s + 1) u)
    -- the sum over the images of `x`, on both sides
    have himg : ((L.apply x).map fun y => slotHomotopy π h (y :: l) f s u).sum =
        mixedSum π betaWeight l (fun m => ((L.apply x).map fun y => f (h y :: m)).sum) s u -
          koszulSign R (-1) (W.degree x.1) *
            slotHomotopy π h l (fun m => ((L.apply x).map fun y => f (y :: m)).sum) s (u + 1) := by
      rw [List.map_congr_left (g := fun y => mixedSum π betaWeight l (insertion (h y) f) s u +
          (-koszulSign R (-1) (W.degree x.1)) * (slotHomotopy π h l (insertion y f) s (u + 1) +
            slotHomotopy π h l (insertion (π y) f) (s + 1) u)) fun y hy => by
          rw [slotHomotopy, hsucc y hy],
        List.sum_map_add, List.sum_map_mul_left, List.sum_map_add,
        ← mixedSum_list_sum π betaWeight _ (fun y => insertion (h y) f),
        ← slotHomotopy_list_sum π h _ (fun y => insertion y f),
        ← slotHomotopy_list_sum π h _ (fun y => insertion (π y) f),
        show (fun m => ((L.apply x).map fun y => insertion (π y) f m).sum) = 0 from
          funext fun m => H.projection_field f hf m x,
        show slotHomotopy π h l (0 : List W.Point → R) (s + 1) u = 0 by
          simpa using slotHomotopy_smul π h (0 : R) l (0 : List W.Point → R) (s + 1) u]
      simp only [insertion]
      ring
    have hsum : mixedSum π betaWeight l (fun m => ((L.apply x).map fun y => f (h y :: m)).sum) s u +
        mixedSum π betaWeight l (fun m => ((L.apply (h x)).map fun y => f (y :: m)).sum) s u =
        mixedSum π betaWeight l (insertion x f) s u -
          mixedSum π betaWeight l (insertion (π x) f) s u := by
      rw [← mixedSum_add, eq_sub_iff_add_eq, ← mixedSum_add]
      refine congrArg (fun g => mixedSum π betaWeight l g s u) (funext fun m => ?_)
      simp only [Pi.add_apply, insertion]
      rw [H.homotopy_field f hf m x, sub_add_cancel]
    have hclose : mixedSum π (closingWeight s u) (x :: l) f s u =
        mixedSum π (closingWeight s (u + 1)) l (insertion x f) s (u + 1) +
            mixedSum π betaWeight l (insertion x f) s u +
          (mixedSum π (closingWeight (s + 1) u) l (insertion (π x) f) (s + 1) u -
            mixedSum π betaWeight l (insertion (π x) f) s u) := by
      rw [mixedSum]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [mixedSum_congr π betaWeight l (insertion x f)
          (wt' := fun S U => betaWeight S (U - 1)) (s' := s) (u' := u + 1)
          fun a b => by simp [add_right_comm], ← mixedSum_weight_add]
        refine mixedSum_congr π _ l _ fun a b => ?_
        simpa [add_right_comm] using closingWeight_keep s u a b
      · rw [eq_sub_iff_add_eq, mixedSum_congr π betaWeight l (insertion (π x) f)
          (wt' := fun S U => betaWeight (S - 1) U) (s' := s + 1) (u' := u)
          fun a b => by simp [add_right_comm], ← mixedSum_weight_add]
        refine mixedSum_congr π _ l _ fun a b => ?_
        have := closingWeight_project s u a b
        simp only [Pi.add_apply, show s + 1 + a - 1 = s + a by omega]
        linear_combination this
    rw [derivation_cons, himg, hins, derivation_add, derivation_smul, derivation_add,
      Pi.add_apply, Pi.smul_apply, Pi.add_apply, derivation_mixedSum H (insertion_mem hf (h x))]
    simp only [slotHomotopy, hD, slotHomotopy_add, slotHomotopy_smul, mixedSum_add,
      mixedSum_smul, H.degree_projection, smul_eq_mul]
    rw [show (fun m => ((L.apply (π x)).map fun y => f (y :: m)).sum) = 0 from
        funext fun m => H.field_projection f hf m x,
      show slotHomotopy π h l (0 : List W.Point → R) (s + 1) u = 0 by
        simpa using slotHomotopy_smul π h (0 : R) l (0 : List W.Point → R) (s + 1) u]
    rw [smul_eq_mul] at hhx
    linear_combination hhx + hsum + key +
      (derivation L (fun m => slotHomotopy π h m (insertion x f) s (u + 1)) l +
        derivation L (fun m => slotHomotopy π h m (insertion (π x) f) (s + 1) u) l +
        slotHomotopy π h l (derivation L (insertion x f)) s (u + 1) +
        slotHomotopy π h l (derivation L (insertion (π x) f)) (s + 1) u) *
        hsq (W.degree x.1) - hclose

/-- **The derivation and the homotopy give the identity less `π` everywhere.** -/
theorem derivation_functionalHomotopy (hf : f ∈ formalFunctionals W R) (l : List W.Point) :
    derivation L (functionalHomotopy π h f) l + functionalHomotopy π h (derivation L f) l =
      f l - f (l.map π) := by
  refine (derivation_slotHomotopy H hf l 0 0).trans ?_
  rw [eq_sub_iff_add_eq, ← mixedSum_all π l f 0 0, ← mixedSum_weight_add]
  refine Eq.trans (mixedSum_congr π _ l f fun a b => ?_) (mixedSum_none π l f 0 0)
  simp [closingWeight]

/-- The sums over the entries with `π` keep formal functionals. -/
theorem mixedSum_mem (wt : ℕ → ℕ → ℂ) (hf : f ∈ formalFunctionals W R) (s u : ℕ) :
    (fun l => mixedSum π wt l f s u) ∈ formalFunctionals W R := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · induction pre generalizing f s u with
    | nil =>
      simp only [List.nil_append, mixedSum]
      rw [show insertion ⟨i, v + v'⟩ f = insertion ⟨i, v⟩ f + insertion ⟨i, v'⟩ f from
          funext fun m => hf.1 [] m i v v',
        show insertion (π ⟨i, v + v'⟩) f = insertion (π ⟨i, v⟩) f + insertion (π ⟨i, v'⟩) f from
          funext fun m => H.projection_add f hf m i v v', mixedSum_add, mixedSum_add]
      ring
    | cons z pre ih =>
      simp only [List.cons_append, mixedSum, ih (insertion_mem hf z),
        ih (insertion_mem hf (π z))]
      ring
  · induction pre generalizing f s u with
    | nil =>
      simp only [List.nil_append, mixedSum, Algebra.smul_def, mul_add]
      rw [show insertion ⟨i, c • v⟩ f = algebraMap ℝ R c • insertion ⟨i, v⟩ f from
          funext fun m => (hf.2.1 [] m i c v).trans (Algebra.smul_def _ _),
        show insertion (π ⟨i, c • v⟩) f = algebraMap ℝ R c • insertion (π ⟨i, v⟩) f from
          funext fun m => (H.projection_smul f hf m i c v).trans (Algebra.smul_def _ _),
        mixedSum_smul, mixedSum_smul]
    | cons z pre ih =>
      simp only [List.cons_append, mixedSum, ih (insertion_mem hf z),
        ih (insertion_mem hf (π z)), Algebra.smul_def]
      ring
  · induction pre generalizing f s u with
    | nil =>
      have e : ∀ a b, insertion b (insertion a f) =
          koszulSign R (W.degree a.1) (W.degree b.1) • insertion a (insertion b f) :=
        fun a b => funext fun m => hf.2.2 [] m a b
      simp only [List.nil_append, mixedSum]
      rw [e x y, e x (π y), e (π x) y, e (π x) (π y)]
      simp only [mixedSum_smul, H.degree_projection]
      ring
    | cons z pre ih =>
      simp only [List.cons_append, mixedSum, ih (insertion_mem hf z),
        ih (insertion_mem hf (π z)), mul_add]

/-- The recursion keeps formal functionals. -/
theorem slotHomotopy_mem (hf : f ∈ formalFunctionals W R) (s u : ℕ) :
    (fun l => slotHomotopy π h l f s u) ∈ formalFunctionals W R := by
  have hm := fun {g : List W.Point → R} (hg : g ∈ formalFunctionals W R) s u =>
    mixedSum_mem H betaWeight hg s u
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · induction pre generalizing f s u with
    | nil =>
      simp only [List.nil_append, slotHomotopy]
      rw [show insertion ⟨i, v + v'⟩ f = insertion ⟨i, v⟩ f + insertion ⟨i, v'⟩ f from
          funext fun m => hf.1 [] m i v v',
        show insertion (π ⟨i, v + v'⟩) f = insertion (π ⟨i, v⟩) f + insertion (π ⟨i, v'⟩) f from
          funext fun m => H.projection_add f hf m i v v',
        show insertion (h ⟨i, v + v'⟩) f = insertion (h ⟨i, v⟩) f + insertion (h ⟨i, v'⟩) f from
          funext fun m => H.homotopy_add f hf m i v v',
        slotHomotopy_add, slotHomotopy_add, mixedSum_add]
      ring
    | cons z pre ih =>
      simp only [List.cons_append, slotHomotopy, (hm (insertion_mem hf (h z)) s u).1 pre,
        ih (insertion_mem hf z), ih (insertion_mem hf (π z))]
      ring
  · induction pre generalizing f s u with
    | nil =>
      simp only [List.nil_append, slotHomotopy, Algebra.smul_def, mul_add]
      rw [show insertion ⟨i, c • v⟩ f = algebraMap ℝ R c • insertion ⟨i, v⟩ f from
          funext fun m => (hf.2.1 [] m i c v).trans (Algebra.smul_def _ _),
        show insertion (π ⟨i, c • v⟩) f = algebraMap ℝ R c • insertion (π ⟨i, v⟩) f from
          funext fun m => (H.projection_smul f hf m i c v).trans (Algebra.smul_def _ _),
        show insertion (h ⟨i, c • v⟩) f = algebraMap ℝ R c • insertion (h ⟨i, v⟩) f from
          funext fun m => (H.homotopy_smul f hf m i c v).trans (Algebra.smul_def _ _),
        mixedSum_smul, slotHomotopy_smul, slotHomotopy_smul]
      ring
    | cons z pre ih =>
      simp only [List.cons_append, slotHomotopy, (hm (insertion_mem hf (h z)) s u).2.1 pre,
        ih (insertion_mem hf z), ih (insertion_mem hf (π z)), Algebra.smul_def]
      ring
  · induction pre generalizing f s u with
    | nil =>
      have e : ∀ a b, insertion b (insertion a f) =
          koszulSign R (W.degree a.1) (W.degree b.1) • insertion a (insertion b f) :=
        fun a b => funext fun m => hf.2.2 [] m a b
      have hh : ∀ a b, insertion b (insertion (h a) f) =
          (koszulSign R (W.degree a.1) (W.degree b.1) * koszulSign R (-1) (W.degree b.1)) •
            insertion (h a) (insertion b f) := by
        intro a b
        rcases H.degree_homotopy a with hd | hd
        · rw [e (h a) b, hd]
          congr 1
          simp only [koszulSign, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
          refine congrArg (fun z : ℤˣ => ((z : ℤ) : R)) ((Int.negOnePow_eq_iff _ _).2 ?_)
          exact ⟨W.degree b.1, by ring⟩
        · have h1 : insertion b (insertion (h a) f) = 0 := funext fun m => hd f hf (b :: m)
          have h2 : insertion (h a) (insertion b f) = 0 :=
            funext fun m => hd _ (insertion_mem hf b) m
          rw [h1, h2, smul_zero]
      have hh' : ∀ a b, insertion (h b) (insertion a f) =
          (koszulSign R (W.degree a.1) (W.degree b.1) * koszulSign R (-1) (W.degree a.1)) •
            insertion a (insertion (h b) f) := by
        intro a b
        rcases H.degree_homotopy b with hd | hd
        · rw [e a (h b), hd]
          congr 1
          simp only [koszulSign, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
          refine congrArg (fun z : ℤˣ => ((z : ℤ) : R)) ((Int.negOnePow_eq_iff _ _).2 ?_)
          exact ⟨W.degree a.1, by ring⟩
        · have h1 : insertion a (insertion (h b) f) = 0 := funext fun m => hd f hf (a :: m)
          have h2 : insertion (h b) (insertion a f) = 0 :=
            funext fun m => hd _ (insertion_mem hf a) m
          rw [h1, h2, smul_zero]
      simp only [List.nil_append, slotHomotopy, mixedSum]
      rw [e x y, e x (π y), e (π x) y, e (π x) (π y), hh x y, hh x (π y), hh' x y, hh' (π x) y]
      simp only [mixedSum_smul, slotHomotopy_smul, H.degree_projection]
      have hsq : ∀ a : ℤ, koszulSign R (-1) a * koszulSign R (-1) a = 1 :=
        fun a => koszulSign_mul_self _ _
      linear_combination (koszulSign R (W.degree x.1) (W.degree y.1) *
        (mixedSum π betaWeight post (insertion x (insertion (h y) f)) s (u + 1) +
          mixedSum π betaWeight post (insertion (π x) (insertion (h y) f)) (s + 1) u)) *
        hsq (W.degree x.1)
    | cons z pre ih =>
      simp only [List.cons_append, slotHomotopy, (hm (insertion_mem hf (h z)) s u).2.2 pre post x y,
        ih (insertion_mem hf z), ih (insertion_mem hf (π z))]
      ring

/-- **The homotopy keeps formal functionals.** -/
theorem functionalHomotopy_mem (hf : f ∈ formalFunctionals W R) :
    functionalHomotopy π h f ∈ formalFunctionals W R :=
  slotHomotopy_mem H hf 0 0

end Identity

section Values

omit [Algebra ℝ R] in
/-- An additive map of the values that commutes with the constants commutes with the sums. -/
theorem map_mixedSum {R' : Type} [CommRing R'] [Algebra ℂ R'] (φ : R →+ R')
    (hφ : ∀ (c : ℂ) x, φ (algebraMap ℂ R c * x) = algebraMap ℂ R' c * φ x) (wt : ℕ → ℕ → ℂ)
    (l : List W.Point) (g : List W.Point → R) (s u : ℕ) :
    φ (mixedSum π wt l g s u) = mixedSum π wt l (φ ∘ g) s u := by
  induction l generalizing g s u with
  | nil => exact hφ _ _
  | cons x l ih =>
    simp only [mixedSum, map_add, ih]
    rfl

omit [Algebra ℝ R] in
/-- An additive map of the values that commutes with the constants commutes with the homotopy. -/
theorem map_slotHomotopy {R' : Type} [CommRing R'] [Algebra ℂ R'] (φ : R →+ R')
    (hφ : ∀ (c : ℂ) x, φ (algebraMap ℂ R c * x) = algebraMap ℂ R' c * φ x)
    (l : List W.Point) (g : List W.Point → R) (s u : ℕ) :
    φ (slotHomotopy π h l g s u) = slotHomotopy π h l (φ ∘ g) s u := by
  induction l generalizing g s u with
  | nil => exact map_zero φ
  | cons x l ih =>
    simp only [slotHomotopy, map_add, map_mixedSum φ hφ, koszulSign, ← zsmul_eq_mul, map_zsmul,
      ih]
    rfl

omit [Algebra ℝ R] in
/-- A weight kept by `π` is kept by the sums. -/
theorem mixedSum_eq_zero (wt : ℕ → ℕ → ℂ) {w : W.Point → ℤ} (hπ : ∀ x, w (π x) = w x)
    (l : List W.Point) (g : List W.Point → R) (s u : ℕ)
    (hg : ∀ m, (m.map w).sum = (l.map w).sum → g m = 0) : mixedSum π wt l g s u = 0 := by
  induction l generalizing g s u with
  | nil => rw [mixedSum, hg [] rfl, mul_zero]
  | cons x l ih =>
    rw [mixedSum, ih (insertion x g) _ _ fun m hm => hg (x :: m) (by simp [hm]),
      ih (insertion (π x) g) _ _ fun m hm => hg (π x :: m) (by simp [hm, hπ x]), add_zero]

/-- A weight kept by `π` and shifted by `h` is shifted by the homotopy. -/
theorem slotHomotopy_eq_zero {w : W.Point → ℤ} {δ : ℤ} (hπ : ∀ x, w (π x) = w x)
    (hh : ∀ x, w (h x) = w x + δ ∨ ∀ g ∈ formalFunctionals W R, ∀ m, g (h x :: m) = 0)
    (hf : f ∈ formalFunctionals W R) (l : List W.Point) (s u : ℕ)
    (hg : ∀ m, (m.map w).sum = (l.map w).sum + δ → f m = 0) : slotHomotopy π h l f s u = 0 := by
  induction l generalizing f s u with
  | nil => rfl
  | cons x l ih =>
    have hins : mixedSum π betaWeight l (insertion (h x) f) s u = 0 := by
      rcases hh x with hx | hx
      · refine mixedSum_eq_zero betaWeight hπ l _ s u fun m hm => hg (h x :: m) ?_
        simp only [List.map_cons, List.sum_cons, hx, hm]
        ring
      · rw [show insertion (h x) f = 0 from funext fun m => hx f hf m, mixedSum_zero]
    rw [slotHomotopy, hins,
      ih (insertion_mem hf x) _ _ fun m hm => hg (x :: m) (by simp [hm, add_assoc]),
      ih (insertion_mem hf (π x)) _ _ fun m hm => hg (π x :: m) (by simp [hm, hπ x, add_assoc]),
      add_zero, mul_zero, add_zero]

omit [Algebra ℝ R] in
/-- A symmetry in one entry that `π` keeps stays in the sums. -/
theorem mixedSum_relation (wt : ℕ → ℕ → ℂ) (Q : W.Point → W.Point → Prop)
    (hπ : ∀ x x', Q x x' → Q (π x) (π x')) {c : R} (g : List W.Point → R)
    (hg : ∀ pre post x x', Q x x' → g (pre ++ x :: post) = c * g (pre ++ x' :: post))
    (pre post : List W.Point) {x x' : W.Point} (hx : Q x x') (s u : ℕ) :
    mixedSum π wt (pre ++ x :: post) g s u = c * mixedSum π wt (pre ++ x' :: post) g s u := by
  induction pre generalizing g s u with
  | nil =>
    simp only [List.nil_append, mixedSum,
      show insertion x g = c • insertion x' g from funext fun m => hg [] m x x' hx,
      show insertion (π x) g = c • insertion (π x') g from
        funext fun m => hg [] m _ _ (hπ x x' hx), mixedSum_smul]
    ring
  | cons z pre ih =>
    simp only [List.cons_append, mixedSum, ih (insertion z g) fun p => hg (z :: p),
      ih (insertion (π z) g) fun p => hg (π z :: p)]
    ring

omit [Algebra ℝ R] in
/-- **A symmetry in one entry that `π` and `h` keep stays under the homotopy.** -/
theorem slotHomotopy_relation (Q : W.Point → W.Point → Prop)
    (hπ : ∀ x x', Q x x' → Q (π x) (π x')) (hh : ∀ x x', Q x x' → Q (h x) (h x'))
    (hdeg : ∀ x x', Q x x' → W.degree x.1 = W.degree x'.1) {c : R} (g : List W.Point → R)
    (hg : ∀ pre post x x', Q x x' → g (pre ++ x :: post) = c * g (pre ++ x' :: post))
    (pre post : List W.Point) {x x' : W.Point} (hx : Q x x') (s u : ℕ) :
    slotHomotopy π h (pre ++ x :: post) g s u =
      c * slotHomotopy π h (pre ++ x' :: post) g s u := by
  induction pre generalizing g s u with
  | nil =>
    simp only [List.nil_append, slotHomotopy, hdeg x x' hx,
      show insertion x g = c • insertion x' g from funext fun m => hg [] m x x' hx,
      show insertion (π x) g = c • insertion (π x') g from
        funext fun m => hg [] m _ _ (hπ x x' hx),
      show insertion (h x) g = c • insertion (h x') g from
        funext fun m => hg [] m _ _ (hh x x' hx), mixedSum_smul, slotHomotopy_smul]
    ring
  | cons z pre ih =>
    simp only [List.cons_append, slotHomotopy, ih (insertion z g) fun p => hg (z :: p),
      ih (insertion (π z) g) fun p => hg (π z :: p),
      mixedSum_relation betaWeight Q hπ (insertion (h z) g) (fun p => hg (h z :: p)) pre post hx]
    ring

end Values

end QuantisationTheory.BVBFV.RegularPrimitive

end
