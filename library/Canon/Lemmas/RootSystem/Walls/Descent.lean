/-
The descent of a weight towards a weight through the walls of the linkage relation.
-/
import Canon.Lemmas.RootSystem.Walls.Maps
import Canon.Lemmas.RootSystem.Walls.Reflection

/-!
# The descent through the walls

Let `C` be a Cartan datum of finite type and `ℓ` a natural number.  The maps of the linkage
relation at `ℓ` act on the weights by the dot action, and the reflection in a wall that
separates the points `x + ρ` and `z + ρ` strictly brings `z + ρ` nearer to `x + ρ`.  As the
square distance is a natural number, finitely many such reflections end at a weight that no
wall separates from `x`.

* `QuantumGroup.CartanDatum.dotAction_dotAction`: the dot action of a composition.
* `QuantumGroup.CartanDatum.exists_mem_linkageMaps_notSeparatedAt`: the descent.  Every weight
  `z` is moved by a map of the linkage relation to a weight that no wall separates strictly
  from a given weight `x` and that is not farther from `x`; it is nearer, unless nothing has
  moved.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The dot action of a composition of two maps of the weight lattice is the composition of
the dot actions. -/
theorem dotAction_dotAction (g h : (I → ℤ) → (I → ℤ)) (x : I → ℤ) :
    C.dotAction g (C.dotAction h x) = C.dotAction (fun v => g (h v)) x := by
  simp only [dotAction, sub_add_cancel]

variable [Fintype I] [DecidableEq I] {C}

/-- **Descent.**  Every weight `z` is moved by a map of the linkage relation at `ℓ` to a
weight that no wall separates strictly from `x` and that is not farther from `x` than `z`; if
it is at the same distance, nothing has moved.  While a wall separates the two points
strictly, the reflection in it brings `z + ρ` nearer to `x + ρ`. -/
theorem exists_mem_linkageMaps_notSeparatedAt (hC : C.IsFiniteType) (ℓ : ℕ) (x z : I → ℤ) :
    ∃ g ∈ C.linkageMaps ℓ, C.NotSeparatedAt ℓ x (C.dotAction g z) ∧
      C.scaledWeightForm (C.dotAction g z - x) (C.dotAction g z - x) ≤
        C.scaledWeightForm (z - x) (z - x) ∧
      (C.scaledWeightForm (C.dotAction g z - x) (C.dotAction g z - x) =
        C.scaledWeightForm (z - x) (z - x) → C.dotAction g z = z) := by
  suffices H : ∀ (k : ℕ) (z : I → ℤ), C.scaledWeightForm (z - x) (z - x) < k →
      ∃ g ∈ C.linkageMaps ℓ, C.NotSeparatedAt ℓ x (C.dotAction g z) ∧
        C.scaledWeightForm (C.dotAction g z - x) (C.dotAction g z - x) ≤
          C.scaledWeightForm (z - x) (z - x) ∧
        (C.scaledWeightForm (C.dotAction g z - x) (C.dotAction g z - x) =
          C.scaledWeightForm (z - x) (z - x) → C.dotAction g z = z) by
    refine H ((C.scaledWeightForm (z - x) (z - x)).toNat + 1) z ?_
    have h := Int.self_le_toNat (C.scaledWeightForm (z - x) (z - x))
    push_cast
    linarith
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [Nat.cast_zero] at hz
    exact absurd hz (not_lt.2 (scaledWeightForm_self_nonneg hC (z - x)))
  | succ k ih =>
    intro z hz
    have hid : C.dotAction (fun v : I → ℤ => v) z = z := by
      simp only [dotAction, add_sub_cancel_right]
    by_cases hsep : C.NotSeparatedAt ℓ x z
    · refine ⟨fun v => v, id_mem_linkageMaps, ?_, ?_, fun _ => hid⟩
      · rw [hid]
        exact hsep
      · rw [hid]
    · -- a wall separates `x + ρ` and `z + ρ` strictly: reflect `z + ρ` in it
      obtain ⟨β, n, hw, hβ⟩ : ∃ β n, C.IsWallAt ℓ β n ∧
          ((C.corootPairing β (x + C.rho) < n ∧ n < C.corootPairing β (z + C.rho)) ∨
            (C.corootPairing β (z + C.rho) < n ∧ n < C.corootPairing β (x + C.rho))) := by
        by_contra hcon
        exact hsep fun β n hw => ⟨fun h => hcon ⟨β, n, hw, Or.inl h⟩,
          fun h => hcon ⟨β, n, hw, Or.inr h⟩⟩
      have hs : C.wallReflection β n ∈ C.linkageMaps ℓ :=
        wallReflection_mem_linkageMaps hw.1.1 hw.2
      have hz' : C.dotAction (C.wallReflection β n) z + C.rho =
          C.wallReflection β n (z + C.rho) := sub_add_cancel _ _
      have hlt := C.scaledWeightForm_wallReflection_sub_lt hC hw hz' hβ
      obtain ⟨g, hg, hns, hle, -⟩ := ih (C.dotAction (C.wallReflection β n) z) (by
        push_cast at hz
        linarith)
      rw [dotAction_dotAction] at hns hle
      exact ⟨fun v => g (C.wallReflection β n v), comp_mem_linkageMaps hg hs, hns,
        hle.trans hlt.le, fun h => absurd (h ▸ hle) (not_le.2 hlt)⟩

end QuantumGroup.CartanDatum
