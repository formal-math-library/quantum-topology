import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.AdaptedLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorRoots

/-!
# Roots on tensor powers and twists of a flat connection

Let an element `ξ` of a Lie–Rinehart ring over `A` carry `A` to an ideal `m`, and let it act on the
fibre of a flat connection `E` at `m` with integral generalised eigenvalues of absolute value at
most `w`.  Then its eigenvalues on the fibre of the tensor power of exponent `j`, changed by a
closed form `χ` with `χ ξ` equal to an integer `n` modulo `m`, differ from `n` by at most `j w`.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exists_applyRoots_twist_tensorPower`
-/

universe u v w

open ClassicalLanglands

namespace SatakeTheory.CoarseFunctor.Point

/-- Adding an integer to an operator adds it to the roots. -/
theorem applyRoots_map_add {M : Type*} [AddCommGroup M] {T U : M →+ M} {n : ℤ}
    (h : ∀ v, U v = T v + n • v) (l : List ℤ) (v : M) :
    applyRoots U (l.map (· + n)) v = applyRoots T l v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, applyRoots, applyRoots, ih, h, add_smul]
    congr 1
    abel

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {m : Ideal A} {ξ : L}

section Twist

variable {M : Type w} [AddCommGroup M] [Module A M] [LieRingModule L M] [IsFlatConnection A L M]

/-- An element that carries `A` to an ideal keeps the ideal times a flat connection. -/
theorem lie_mem_smul_top (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {e : M} (he : e ∈ (m • ⊤ : Submodule A M)) :
    ⁅ξ, e⁆ ∈ (m • ⊤ : Submodule A M) := by
  induction he using Submodule.smul_induction_on' with
  | smul a ha e _ =>
    rw [IsFlatConnection.lie_smul]
    exact add_mem (Submodule.smul_mem_smul (hξ a) trivial) (Submodule.smul_mem_smul ha trivial)
  | add x _ y _ hx hy => rw [lie_add]; exact add_mem hx hy

/-- **Roots on a twist**: a closed form that is an integer at a point moves the roots by it. -/
theorem applyRoots_twist_mem (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {χ : closedForms A L} {n : ℤ}
    (hn : χ.1 ξ - n ∈ m) {l : List ℤ}
    (h : ∀ e : M, applyRoots (lieHom M ξ) l e ∈ (m • ⊤ : Submodule A M)) (e : Twist χ M) :
    applyRoots (lieHom (Twist χ M) ξ) (l.map (· + n)) e ∈ (m • ⊤ : Submodule A (Twist χ M)) := by
  have h₁ := applyRoots_sub_mem (M := M) (K := ⊤) (W := (m • ⊤ : Submodule A M).toAddSubgroup)
    (T := lieHom (Twist χ M) ξ) (U := lieHom M ξ + n • AddMonoidHom.id M)
    (fun x hx ↦ add_mem (lie_mem_smul_top hξ hx) ((m • ⊤ : Submodule A M).smul_mem (χ.1 ξ) hx))
    (fun _ _ ↦ trivial) (fun x _ ↦ by
      have : ⁅ξ, x⁆ + χ.1 ξ • x - (⁅ξ, x⁆ + n • x) = (χ.1 ξ - n) • x := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        abel
      exact this ▸ Submodule.smul_mem_smul hn trivial) (l.map (· + n)) (x := e) (y := e) trivial
    ((sub_self e).symm ▸ zero_mem _)
  have h₂ : applyRoots (lieHom M ξ + n • AddMonoidHom.id M) (l.map (· + n)) e =
      applyRoots (lieHom M ξ) l e := applyRoots_map_add (fun _ ↦ rfl) l e
  exact ((m • ⊤ : Submodule A M).sub_mem_iff_left (h₂ ▸ h e)).1 h₁

end Twist

variable {E : Type u} [AddCommGroup E] [Module A E] [LieRingModule L E] [IsFlatConnection A L E]

/-- The roots on a tensor power. -/
theorem exists_applyRoots_tensorPower (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {l : List ℤ} {w : ℤ}
    (hl : ∀ a ∈ l, |a| ≤ w)
    (h : ∀ e : E, applyRoots (lieHom E ξ) l e ∈ (m • ⊤ : Submodule A E)) (j : ℕ) :
    ∃ l' : List ℤ, (∀ a ∈ l', |a| ≤ j * w) ∧ ∀ t : TensorPower A L E j,
      applyRoots (lieHom _ ξ) l' t ∈ (m • ⊤ : Submodule A (TensorPower A L E j)) := by
  induction j with
  | zero =>
    refine ⟨[0], by simp, fun (t : A) ↦ ?_⟩
    have h₀ : ⁅ξ, t⁆ - (0 : ℤ) • t ∈ (m • ⊤ : Submodule A A) := by simpa using hξ t
    exact h₀
  | succ j ih =>
    obtain ⟨l', hl', h'⟩ := ih
    exact exists_applyRoots_tensor (S := {a | |a| ≤ (j + 1 : ℕ) * w}) (fun a ha b hb ↦
      ((abs_add_le a b).trans (add_le_add (hl a ha) (hl' b hb))).trans_eq (by push_cast; ring)) h h'

/-- **Roots on a twist of a tensor power.** -/
theorem exists_applyRoots_twist_tensorPower (hξ : ∀ a : A, ⁅ξ, a⁆ ∈ m) {l : List ℤ} {w : ℤ}
    (hl : ∀ a ∈ l, |a| ≤ w)
    (h : ∀ e : E, applyRoots (lieHom E ξ) l e ∈ (m • ⊤ : Submodule A E)) (j : ℕ)
    {χ : closedForms A L} {n : ℤ} (hn : χ.1 ξ - n ∈ m) :
    ∃ l' : List ℤ, (∀ a ∈ l', |a - n| ≤ j * w) ∧ ∀ t : Twist χ (TensorPower A L E j),
      applyRoots (lieHom _ ξ) l' t ∈ (m • ⊤ : Submodule A (Twist χ (TensorPower A L E j))) := by
  obtain ⟨l', hl', h'⟩ := exists_applyRoots_tensorPower hξ hl h j
  exact ⟨l'.map (· + n), by simpa using hl', applyRoots_twist_mem hξ hn h'⟩

end SatakeTheory.CoarseFunctor.Point
