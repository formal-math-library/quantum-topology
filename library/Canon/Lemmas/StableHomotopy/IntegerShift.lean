import Canon.Lemmas.StableHomotopy.BinaryProduct
import Canon.Lemmas.StableHomotopy.HomotopyGroupAdditive
import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence

/-!
# Shifts of a spectrum by an integer

The `m`-fold shift of a spectrum `X`, for an integer `m`, is the `m`-fold suspension of `X` when
`m` is not negative and the `-m`-fold loop spectrum otherwise; both cases are covered by the
expression `suspension^[m.toNat] (loop^[(-m).toNat] X)`.  In the homotopy category the suspension
of the `m`-fold shift is the `(m + 1)`-fold shift and its loop spectrum is the `(m - 1)`-fold
shift.  A spectrum is isomorphic to the point spectrum in the homotopy category exactly when all
its homotopy groups are trivial, and this holds for a shift of `X` exactly when it holds for `X`:
the `m`-fold shift raises the indices of the homotopy groups by `m`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u})

/-- The map from a spectrum with trivial homotopy groups to the point spectrum is a weak
equivalence. -/
theorem weakEquivalences_toPoint (h : ∀ n : ℤ, Subsingleton (X.homotopyGroup n)) :
    weakEquivalences (toPoint X) := fun n =>
  have := h n
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- A spectrum is isomorphic to the point spectrum in the homotopy category if and only if all
its homotopy groups are trivial. -/
theorem nonempty_iso_point_iff :
    Nonempty (toHomotopyCategory.obj X ≅ toHomotopyCategory.obj point.{u}) ↔
      ∀ n : ℤ, Subsingleton (X.homotopyGroup n) := by
  constructor
  · rintro ⟨e⟩ n
    exact (homotopyGroupEquivOfIso e n).subsingleton
  · intro h
    have : IsIso (toHomotopyCategory.map (toPoint X)) :=
      weakEquivalences.Q_inverts _ (X.weakEquivalences_toPoint h)
    exact ⟨asIso (toHomotopyCategory.map (toPoint X))⟩

/-- The homotopy groups of the loop spectrum are all trivial if and only if those of the spectrum
are. -/
theorem subsingleton_homotopyGroup_loop_iff :
    (∀ n : ℤ, Subsingleton (X.loop.homotopyGroup n)) ↔
      ∀ n : ℤ, Subsingleton (X.homotopyGroup n) := by
  constructor
  · intro h n
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k + 1 := ⟨n - 1, by omega⟩
    have := h k
    exact (X.loopHomotopyGroupEquiv k).symm.toEquiv.subsingleton
  · intro h n
    have := h (n + 1)
    exact (X.loopHomotopyGroupEquiv n).toEquiv.subsingleton

/-- The homotopy groups of the suspension are all trivial if and only if those of the spectrum
are. -/
theorem subsingleton_homotopyGroup_suspension_iff :
    (∀ n : ℤ, Subsingleton (X.suspension.homotopyGroup n)) ↔
      ∀ n : ℤ, Subsingleton (X.homotopyGroup n) := by
  constructor
  · intro h n
    have := h (n + 1)
    exact (X.suspensionHomotopyGroupEquiv n).toEquiv.subsingleton
  · intro h n
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k + 1 := ⟨n - 1, by omega⟩
    have := h k
    exact (X.suspensionHomotopyGroupEquiv k).symm.toEquiv.subsingleton

/-- The homotopy groups of an iterated suspension of an iterated loop spectrum are all trivial if
and only if those of the spectrum are. -/
theorem subsingleton_homotopyGroup_iterate_iff (a b : ℕ) :
    (∀ n : ℤ, Subsingleton ((suspension^[a] (loop^[b] X)).homotopyGroup n)) ↔
      ∀ n : ℤ, Subsingleton (X.homotopyGroup n) := by
  induction a with
  | zero =>
    induction b with
    | zero => exact Iff.rfl
    | succ b ih =>
      rw [Function.iterate_zero, id] at ih ⊢
      rw [Function.iterate_succ_apply']
      exact (subsingleton_homotopyGroup_loop_iff _).trans ih
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact (subsingleton_homotopyGroup_suspension_iff _).trans ih

/-- Homotopy groups of equal indices are isomorphic. -/
theorem nonempty_mulEquiv_homotopyGroup_of_eq {k k' : ℤ} (h : k = k') :
    Nonempty (X.homotopyGroup k ≃* X.homotopyGroup k') := by
  subst h
  exact ⟨MulEquiv.refl _⟩

/-- The `a`-fold suspension raises the indices of the homotopy groups by `a`. -/
theorem nonempty_mulEquiv_homotopyGroup_iterate_suspension (a : ℕ) (k : ℤ) :
    Nonempty ((suspension^[a] X).homotopyGroup (k + a) ≃* X.homotopyGroup k) := by
  induction a with
  | zero => exact nonempty_mulEquiv_homotopyGroup_of_eq X (by simp)
  | succ a ih =>
    obtain ⟨e⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (suspension^[a] X).suspension
      (show k + ((a + 1 : ℕ) : ℤ) = k + a + 1 by push_cast; ring)
    exact ⟨c.trans (((suspension^[a] X).suspensionHomotopyGroupEquiv (k + a)).symm.trans e)⟩

/-- The `b`-fold loop spectrum lowers the indices of the homotopy groups by `b`. -/
theorem nonempty_mulEquiv_homotopyGroup_iterate_loop (b : ℕ) (k : ℤ) :
    Nonempty ((loop^[b] X).homotopyGroup (k - b) ≃* X.homotopyGroup k) := by
  induction b with
  | zero => exact nonempty_mulEquiv_homotopyGroup_of_eq X (by simp)
  | succ b ih =>
    obtain ⟨e⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (loop^[b] X)
      (show k - ((b + 1 : ℕ) : ℤ) + 1 = k - b by push_cast; ring)
    exact ⟨((loop^[b] X).loopHomotopyGroupEquiv (k - ((b + 1 : ℕ) : ℤ))).trans (c.trans e)⟩

/-- The `m`-fold shift of a spectrum raises the indices of the homotopy groups by `m`. -/
theorem nonempty_mulEquiv_homotopyGroup_shift (m k : ℤ) :
    Nonempty ((suspension^[m.toNat] (loop^[(-m).toNat] X)).homotopyGroup (k + m) ≃*
      X.homotopyGroup k) := by
  rcases le_or_gt 0 m with hm | hm
  · have e₁ : (-m).toNat = 0 := by omega
    rw [e₁, Function.iterate_zero, id]
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (suspension^[m.toNat] X)
      (show k + m = k + (m.toNat : ℤ) by omega)
    obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_iterate_suspension X m.toNat k
    exact ⟨c.trans e⟩
  · have e₁ : m.toNat = 0 := by omega
    rw [e₁, Function.iterate_zero, id]
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq (loop^[(-m).toNat] X)
      (show k + m = k - ((-m).toNat : ℤ) by omega)
    obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_iterate_loop X (-m).toNat k
    exact ⟨c.trans e⟩

/-- In the homotopy category the suspension of the `m`-fold shift of a spectrum is its
`(m + 1)`-fold shift. -/
theorem nonempty_iso_suspension_shift (m : ℤ) :
    Nonempty (toHomotopyCategory.obj (suspension^[m.toNat] (loop^[(-m).toNat] X)).suspension ≅
      toHomotopyCategory.obj (suspension^[(m + 1).toNat] (loop^[(-(m + 1)).toNat] X))) := by
  rcases le_or_gt 0 m with hm | hm
  · have e₁ : (m + 1).toNat = m.toNat + 1 := by omega
    have e₂ : (-(m + 1)).toNat = 0 := by omega
    have e₃ : (-m).toNat = 0 := by omega
    rw [e₁, e₂, e₃, Function.iterate_succ_apply']
    exact ⟨Iso.refl _⟩
  · have e₁ : m.toNat = 0 := by omega
    have e₂ : (m + 1).toNat = 0 := by omega
    have e₃ : (-m).toNat = (-(m + 1)).toNat + 1 := by omega
    rw [e₁, e₂, e₃, Function.iterate_zero, id, id, Function.iterate_succ_apply']
    have : IsIso (toHomotopyCategory.map (loop^[(-(m + 1)).toNat] X).loopCounit) :=
      weakEquivalences.Q_inverts _ (weakEquivalences_loopCounit _)
    exact ⟨asIso (toHomotopyCategory.map (loop^[(-(m + 1)).toNat] X).loopCounit)⟩

/-- In the homotopy category the loop spectrum of the `m`-fold shift of a spectrum is its
`(m - 1)`-fold shift. -/
theorem nonempty_iso_loop_shift (m : ℤ) :
    Nonempty (toHomotopyCategory.obj (suspension^[m.toNat] (loop^[(-m).toNat] X)).loop ≅
      toHomotopyCategory.obj (suspension^[(m - 1).toNat] (loop^[(-(m - 1)).toNat] X))) := by
  rcases le_or_gt m 0 with hm | hm
  · have e₁ : m.toNat = 0 := by omega
    have e₂ : (m - 1).toNat = 0 := by omega
    have e₃ : (-(m - 1)).toNat = (-m).toNat + 1 := by omega
    rw [e₁, e₂, e₃, Function.iterate_zero, id, id, Function.iterate_succ_apply']
    exact ⟨Iso.refl _⟩
  · have e₁ : m.toNat = (m - 1).toNat + 1 := by omega
    have e₂ : (-m).toNat = 0 := by omega
    have e₃ : (-(m - 1)).toNat = 0 := by omega
    rw [e₁, e₂, e₃, Function.iterate_succ_apply']
    have : IsIso (toHomotopyCategory.map (suspension^[(m - 1).toNat] (loop^[0] X)).loopUnit) :=
      weakEquivalences.Q_inverts _ (weakEquivalences_loopUnit _)
    exact ⟨(asIso (toHomotopyCategory.map
      (suspension^[(m - 1).toNat] (loop^[0] X)).loopUnit)).symm⟩

end SequentialSpectrum
