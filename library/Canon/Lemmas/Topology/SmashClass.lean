import Canon.Topology.Constructions.SmashProduct

/-!
# The classes of the smash product of two based spaces

The class `x ∧ y` is the base point exactly when `x` or `y` is a base point, and the other
classes are the classes of one pair each.
-/

universe u v

namespace SmashProduct

variable {X : Type u} {Y : Type v} {x₀ : X} {y₀ : Y}

/-- The class `x ∧ y` is the base point exactly when `x` or `y` is a base point. -/
theorem mk_eq_base_iff {x : X} {y : Y} : mk x₀ y₀ x y = base x₀ y₀ ↔ x = x₀ ∨ y = y₀ := by
  refine ⟨fun h => ?_, fun h => Quot.sound ⟨h, Or.inl rfl⟩⟩
  let φ : SmashProduct x₀ y₀ → Prop :=
    Quot.lift (fun q => q.1 = x₀ ∨ q.2 = y₀) fun q q' h => propext ⟨fun _ => h.2, fun _ => h.1⟩
  exact cast (congrArg φ h).symm (Or.inl rfl)

/-- For `x ≠ x₀` and `y ≠ y₀`, the class `x ∧ y` is the class of no other pair. -/
theorem mk_eq_mk_iff {x x' : X} {y y' : Y} (hx : x ≠ x₀) (hy : y ≠ y₀) :
    mk x₀ y₀ x y = mk x₀ y₀ x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  let φ : SmashProduct x₀ y₀ → Prop :=
    Quot.lift (fun q => x = q.1 ∧ y = q.2) fun q q' h => by
      have e (r : X × Y) (hr : r.1 = x₀ ∨ r.2 = y₀) : (x = r.1 ∧ y = r.2) = False :=
        propext ⟨fun h' => hr.elim (fun h₁ => hx (h'.1.trans h₁)) fun h₂ => hy (h'.2.trans h₂),
          False.elim⟩
      rw [e q h.1, e q' h.2]
  exact cast (congrArg φ h) ⟨rfl, rfl⟩

end SmashProduct
