/-
Changes of standard tuples that carry one twist curve to another.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistFlow

/-!
# Changes of tuples between the twist curves

Two changes of a tuple of a surface group keep the product of the commutators and reduce all twist
curves to the second generator of a handle. In the first, `(a, b)` becomes `(a b a⁻¹, a⁻¹)`, so
the first generator becomes the second one. In the second, two consecutive handles `(a, b)`,
`(a', b')` become `(a a', b')` and `(b' a c⁻¹ a⁻¹ b'⁻¹, b' a⁻¹ b'⁻¹)`, where
`c = b⁻¹ a' b' a'⁻¹` is the curve joining them, so that curve becomes a first generator up to
conjugation and inversion.

## Main definitions

* `SU2Rep.flipHandle`, `SU2Rep.mergeHandles`: the changes, with inverses `SU2Rep.unflipHandle`,
  `SU2Rep.splitHandles`.

## Main results

* `SU2Rep.relator_flipHandle`, `SU2Rep.relator_mergeHandles`: the relator is kept;
* `SU2Rep.curveValue_flipHandle`, `SU2Rep.curveValue_mergeHandles`: the curves correspond.
-/

open Function WittenVolume

namespace SU2Rep

variable {G H : Type*} [Group G] [Group H] {g : ℕ}

/-- The handle `(a, b)` becomes `(a b a⁻¹, a⁻¹)`. -/
def flipHandle (i : Fin g) (v : Fin g × Fin 2 → G) : Fin g × Fin 2 → G :=
  update (update v (i, 0) (v (i, 0) * v (i, 1) * (v (i, 0))⁻¹)) (i, 1) (v (i, 0))⁻¹

/-- The inverse of `flipHandle`. -/
def unflipHandle (i : Fin g) (v : Fin g × Fin 2 → G) : Fin g × Fin 2 → G :=
  update (update v (i, 0) (v (i, 1))⁻¹) (i, 1) (v (i, 1) * v (i, 0) * (v (i, 1))⁻¹)

/-- Two handles `(a, b)`, `(a', b')` joined by the curve `c` become `(a a', b')` and
`(b' a c⁻¹ a⁻¹ b'⁻¹, b' a⁻¹ b'⁻¹)`. -/
def mergeHandles (i j : Fin g) (v : Fin g × Fin 2 → G) : Fin g × Fin 2 → G :=
  update (update (update (update v (i, 0) (v (i, 0) * v (j, 0))) (i, 1) (v (j, 1))) (j, 0)
    (v (j, 1) * v (i, 0) * (mixValue i j v)⁻¹ * (v (i, 0))⁻¹ * (v (j, 1))⁻¹))
    (j, 1) (v (j, 1) * (v (i, 0))⁻¹ * (v (j, 1))⁻¹)

/-- The inverse of `mergeHandles`. -/
def splitHandles (i j : Fin g) (w : Fin g × Fin 2 → G) : Fin g × Fin 2 → G :=
  let a := ((w (i, 1))⁻¹ * w (j, 1) * w (i, 1))⁻¹
  let a' := a⁻¹ * w (i, 0)
  update (update (update (update w (i, 0) a) (i, 1)
    (a' * w (i, 1) * a'⁻¹ * (a⁻¹ * (w (i, 1))⁻¹ * w (j, 0) * w (i, 1) * a))) (j, 0) a')
    (j, 1) (w (i, 1))

/-- `flipHandle` commutes with homomorphisms. -/
theorem map_flipHandle (φ : G →* H) (i : Fin g) (v : Fin g × Fin 2 → G) :
    φ ∘ flipHandle i v = flipHandle i (φ ∘ v) := by
  simp [flipHandle, comp_update]

/-- `mergeHandles` commutes with homomorphisms. -/
theorem map_mergeHandles (φ : G →* H) (i j : Fin g) (v : Fin g × Fin 2 → G) :
    φ ∘ mergeHandles i j v = mergeHandles i j (φ ∘ v) := by
  simp [mergeHandles, comp_update, mixValue]

/-- `unflipHandle` commutes with homomorphisms. -/
theorem map_unflipHandle (φ : G →* H) (i : Fin g) (v : Fin g × Fin 2 → G) :
    φ ∘ unflipHandle i v = unflipHandle i (φ ∘ v) := by
  simp [unflipHandle, comp_update]

/-- `splitHandles` commutes with homomorphisms. -/
theorem map_splitHandles (φ : G →* H) (i j : Fin g) (v : Fin g × Fin 2 → G) :
    φ ∘ splitHandles i j v = splitHandles i j (φ ∘ v) := by
  simp [splitHandles, comp_update]

/-- `unflipHandle` is a left inverse of `flipHandle`. -/
theorem unflipHandle_flipHandle (i : Fin g) (v : Fin g × Fin 2 → G) :
    unflipHandle i (flipHandle i v) = v := by
  funext ⟨k, e⟩
  rcases eq_or_ne k i with rfl | hk
  · fin_cases e <;> simp [unflipHandle, flipHandle, mul_assoc]
  · simp [unflipHandle, flipHandle, hk]

/-- `unflipHandle` is a right inverse of `flipHandle`. -/
theorem flipHandle_unflipHandle (i : Fin g) (v : Fin g × Fin 2 → G) :
    flipHandle i (unflipHandle i v) = v := by
  funext ⟨k, e⟩
  rcases eq_or_ne k i with rfl | hk
  · fin_cases e <;> simp [unflipHandle, flipHandle, mul_assoc]
  · simp [unflipHandle, flipHandle, hk]

/-- `splitHandles` is a left inverse of `mergeHandles`. -/
theorem splitHandles_mergeHandles {i j : Fin g} (hne : i ≠ j) (v : Fin g × Fin 2 → G) :
    splitHandles i j (mergeHandles i j v) = v := by
  funext ⟨k, e⟩
  rcases eq_or_ne k i with rfl | hi
  · fin_cases e <;> (simp [splitHandles, mergeHandles, mixValue, hne]; group)
  rcases eq_or_ne k j with rfl | hj
  · fin_cases e <;> simp [splitHandles, mergeHandles, mixValue, hne]
    group
  · simp [splitHandles, mergeHandles, hi, hj]

/-- `splitHandles` is a right inverse of `mergeHandles`. -/
theorem mergeHandles_splitHandles {i j : Fin g} (hne : i ≠ j) (v : Fin g × Fin 2 → G) :
    mergeHandles i j (splitHandles i j v) = v := by
  funext ⟨k, e⟩
  rcases eq_or_ne k i with rfl | hi
  · fin_cases e <;> simp [splitHandles, mergeHandles, mixValue, hne]
    group
  rcases eq_or_ne k j with rfl | hj
  · fin_cases e <;>
      simp [splitHandles, mergeHandles, mixValue, hne] <;> group
  · simp [splitHandles, mergeHandles, hi, hj]

/-- `flipHandle` keeps every product of commutators. -/
theorem relator_flipHandle (i : Fin g) (v : Fin g × Fin 2 → G) (k : ℕ) :
    relator (flipHandle i v) k = relator v k := by
  have : handle (flipHandle i v) = handle v := by
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp [handle, flipHandle]; group
    · simp [handle, flipHandle, hl]
  rw [relator, relator, this]

/-- `mergeHandles` keeps the product of all the commutators. -/
theorem relator_mergeHandles {i j : Fin g} (hij : (j : ℕ) = i + 1) (v : Fin g × Fin 2 → G) :
    relator (mergeHandles i j v) g = relator v g := by
  have hne : i ≠ j := TwistCurve.ne_of_mix hij
  have hpair : handle (mergeHandles i j v) i * handle (mergeHandles i j v) j =
      handle v i * handle v j := by
    simp [handle, mergeHandles, mixValue, hne]
    group
  have hoff : ∀ k : Fin g, k ≠ i → k ≠ j →
      handle (mergeHandles i j v) k = handle v k := fun k hi hj => by
    simp [handle, mergeHandles, hi, hj]
  have hk : ∀ k : ℕ, k ≤ i → relator (mergeHandles i j v) k = relator v k := by
    intro k
    induction k with
    | zero => simp [relator_zero]
    | succ k ih =>
      intro hk
      have hkg : k < g := by omega
      rw [show k + 1 = ((⟨k, hkg⟩ : Fin g) : ℕ) + 1 from rfl, relator_succ, relator_succ,
        ih (by omega), hoff _ (fun h => absurd (congrArg Fin.val h) (by simp; omega))
          fun h => absurd (congrArg Fin.val h) (by simp; omega)]
  have hlast : ∀ k : ℕ, (j : ℕ) + 1 ≤ k → k ≤ g →
      relator (mergeHandles i j v) k = relator v k := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      rw [relator_succ, relator_succ, hij, relator_succ, relator_succ, hk _ le_rfl, mul_assoc,
        hpair, mul_assoc]
    | succ k hk1 ih =>
      intro hkg
      rw [show k + 1 = ((⟨k, hkg⟩ : Fin g) : ℕ) + 1 from rfl, relator_succ, relator_succ,
        ih (by omega), hoff _ (fun h => absurd (congrArg Fin.val h) (by simp; omega))
          fun h => absurd (congrArg Fin.val h) (by simp; omega)]
  exact hlast g (Nat.succ_le_of_lt j.isLt) le_rfl

/-- The first generator is the inverse of the second one of the flipped handle. -/
theorem curveValue_flipHandle (i : Fin g) (v : Fin g × Fin 2 → G) :
    curveValue (.second i) (flipHandle i v) = (curveValue (.first i) v)⁻¹ := by
  simp [curveValue, flipHandle]

/-- The joining curve is conjugate to the inverse of the first generator of the second of the
merged handles. -/
theorem curveValue_mergeHandles {i j : Fin g} (hij : (j : ℕ) = i + 1) (v : Fin g × Fin 2 → G) :
    curveValue (.first j) (mergeHandles i j v) =
      v (j, 1) * v (i, 0) * (curveValue (.mix i j hij) v)⁻¹ * (v (j, 1) * v (i, 0))⁻¹ := by
  simp [curveValue, mergeHandles, mul_assoc]

end SU2Rep
