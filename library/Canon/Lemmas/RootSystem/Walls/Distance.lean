/-
The distance lemma for the walls of the linkage relation.
-/
import Canon.Lemmas.RootSystem.Walls.Descent
import Canon.Lemmas.RootSystem.Walls.Unique

/-!
# The distance lemma

Let `C` be a simple Cartan datum and `ℓ` a natural number whose Weyl alcove contains `0`.  The
maps of the linkage relation at `ℓ` permute the walls, and a weight `y` has at most one linked
weight in a closed alcove.  The distance lemma says which weights linked to `y` are as near
to a weight `x` as `y`, when no wall separates `x + ρ` and `y + ρ`: only `y`, and its mirror
image in the wall through `x + ρ` if there is one.

* `QuantumGroup.CartanDatum.NotSeparatedAt.of_isRegularAt_of_forall`: two weights that no wall
  separates from `x`, the first of them regular, are separated by no wall, as soon as no wall
  through `x + ρ` separates them.
* `QuantumGroup.CartanDatum.IsSimple.eq_or_eq_wallReflection_of_scaledWeightForm_le`: the
  distance lemma.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable {C} in
/-- Let no wall separate `x + ρ` strictly from `y + ρ` or from `z + ρ`, and let `y` be
regular.  If no wall through `x + ρ` separates `y + ρ` and `z + ρ` strictly, then no wall
does: a wall that misses `x + ρ` has `y + ρ` strictly, and `z + ρ` weakly, on the side of
`x + ρ`. -/
theorem NotSeparatedAt.of_isRegularAt_of_forall {ℓ : ℕ} {x y z : I → ℤ}
    (hxy : C.NotSeparatedAt ℓ x y) (hxz : C.NotSeparatedAt ℓ x z) (hy : C.IsRegularAt ℓ y)
    (h : ∀ β n, C.IsWallAt ℓ β n → C.corootPairing β (x + C.rho) = n →
      ¬ (C.corootPairing β (y + C.rho) < n ∧ n < C.corootPairing β (z + C.rho)) ∧
      ¬ (C.corootPairing β (z + C.rho) < n ∧ n < C.corootPairing β (y + C.rho))) :
    C.NotSeparatedAt ℓ y z := by
  intro β n hw
  rcases lt_trichotomy (C.corootPairing β (x + C.rho)) n with hlt | heq | hgt
  · have h1 := (hxy.le_of_gt hw hlt).lt_of_ne (hy β n hw)
    have h2 := hxz.le_of_gt hw hlt
    exact ⟨fun h' => absurd h'.2 (not_lt.2 h2), fun h' => absurd h'.2 (not_lt.2 h1.le)⟩
  · exact h β n hw heq
  · have h1 := (hxy.le_of_lt hw hgt).lt_of_ne (hy β n hw).symm
    have h2 := hxz.le_of_lt hw hgt
    exact ⟨fun h' => absurd h'.1 (not_lt.2 h1.le), fun h' => absurd h'.1 (not_lt.2 h2)⟩

variable [DecidableEq I]

/-- (G2.2) **The distance lemma.**  Let no wall separate `x + ρ` and `y + ρ` strictly, let
`x + ρ` lie on at most one wall, and let `x` or `y` be regular.  If `z` is linked to `y` and
`z + ρ` is not farther from `x + ρ` than `y + ρ`, then `z = y`, or `z` is the dot reflection
of `y` in the wall through `x + ρ`. -/
theorem IsSimple.eq_or_eq_wallReflection_of_scaledWeightForm_le (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {x y z : I → ℤ} (hxy : C.NotSeparatedAt ℓ x y)
    (hx : ∀ β n β' n', C.IsWallAt ℓ β n → C.IsWallAt ℓ β' n' →
      C.corootPairing β (x + C.rho) = n → C.corootPairing β' (x + C.rho) = n' → β = β')
    (hreg : C.IsRegularAt ℓ x ∨ C.IsRegularAt ℓ y) (hz : C.IsLinkedAt ℓ y z)
    (hle : C.scaledWeightForm (z - x) (z - x) ≤ C.scaledWeightForm (y - x) (y - x)) :
    z = y ∨ ∃ β n, C.IsWallAt ℓ β n ∧ C.corootPairing β (x + C.rho) = n ∧
      z + C.rho = C.wallReflection β n (y + C.rho) := by
  have hF : C.IsFiniteType := hC.1
  obtain ⟨g, hg, rfl⟩ := isLinkedAt_iff_exists_mem_linkageMaps.1 hz
  -- the descent from `z` towards `x` ends at a weight `z₁` linked to `y`
  obtain ⟨g', hg', hns, hle', heq⟩ :=
    exists_mem_linkageMaps_notSeparatedAt hF ℓ x (C.dotAction g y)
  have hlink : C.IsLinkedAt ℓ y (C.dotAction g' (C.dotAction g y)) :=
    isLinkedAt_iff_exists_mem_linkageMaps.2
      ⟨_, comp_mem_linkageMaps hg' hg, C.dotAction_dotAction g' g y⟩
  generalize C.dotAction g' (C.dotAction g y) = z₁ at hns hle' heq hlink
  -- the end of the descent is `y` or its mirror image in the wall through `x + ρ`
  have key : z₁ = y ∨ ∃ β n, C.IsWallAt ℓ β n ∧ C.corootPairing β (x + C.rho) = n ∧
      z₁ + C.rho = C.wallReflection β n (y + C.rho) := by
    by_cases hxr : C.IsRegularAt ℓ x
    · exact Or.inl (hC.eq_of_notSeparatedAt_of_isLinkedAt C h0 hxr hxy hns hlink)
    · have hyr : C.IsRegularAt ℓ y := hreg.resolve_left hxr
      obtain ⟨β, n, hw, hX⟩ : ∃ β n, C.IsWallAt ℓ β n ∧ C.corootPairing β (x + C.rho) = n := by
        by_contra hcon
        exact hxr fun β n hw hn => hcon ⟨β, n, hw, hn⟩
      have hone : ∀ β' n', C.IsWallAt ℓ β' n' → C.corootPairing β' (x + C.rho) = n' →
          β' = β ∧ n' = n := by
        intro β' n' hw' hX'
        have e := hx β n β' n' hw hw' hX hX'
        subst e
        exact ⟨rfl, hX'.symm.trans hX⟩
      by_cases hsep : (C.corootPairing β (y + C.rho) < n ∧ n < C.corootPairing β (z₁ + C.rho)) ∨
          (C.corootPairing β (z₁ + C.rho) < n ∧ n < C.corootPairing β (y + C.rho))
      · -- the wall through `x + ρ` separates `y` and `z₁`: pass to the mirror image of `z₁`
        have hs : C.wallReflection β n ∈ C.linkageMaps ℓ :=
          wallReflection_mem_linkageMaps hw.1.1 hw.2
        have hz₂ : C.dotAction (C.wallReflection β n) z₁ + C.rho =
            C.wallReflection β n (z₁ + C.rho) := sub_add_cancel _ _
        have hxz₂ : C.NotSeparatedAt ℓ x (C.dotAction (C.wallReflection β n) z₁) := by
          have h1 := hns.dotAction hF hs
          have e : C.dotAction (C.wallReflection β n) x = x := by
            rw [dotAction, wallReflection_of_corootPairing_eq hX, add_sub_cancel_right]
          rwa [e] at h1
        have hside := corootPairing_wallReflection hw.1.1 n (z₁ + C.rho)
        have hyz₂ : C.NotSeparatedAt ℓ y (C.dotAction (C.wallReflection β n) z₁) := by
          refine NotSeparatedAt.of_isRegularAt_of_forall hxy hxz₂ hyr fun β' n' hw' hX' => ?_
          obtain ⟨rfl, rfl⟩ := hone β' n' hw' hX'
          rw [hz₂]
          constructor <;> rintro ⟨h1, h2⟩ <;> rcases hsep with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
        have hlink₂ : C.IsLinkedAt ℓ y (C.dotAction (C.wallReflection β n) z₁) := by
          obtain ⟨g₁, hg₁, rfl⟩ := isLinkedAt_iff_exists_mem_linkageMaps.1 hlink
          exact isLinkedAt_iff_exists_mem_linkageMaps.2
            ⟨_, comp_mem_linkageMaps hs hg₁, C.dotAction_dotAction _ g₁ y⟩
        have e₂ := hC.eq_of_notSeparatedAt_of_isLinkedAt C h0 hyr (NotSeparatedAt.refl ℓ y) hyz₂
          hlink₂
        refine Or.inr ⟨β, n, hw, hX, ?_⟩
        rw [← e₂, hz₂, wallReflection_wallReflection hw.1.1]
      · -- the wall through `x + ρ` does not separate them: no wall separates `y` and `z₁`
        have hyz₁ : C.NotSeparatedAt ℓ y z₁ := by
          refine NotSeparatedAt.of_isRegularAt_of_forall hxy hns hyr fun β' n' hw' hX' => ?_
          obtain ⟨rfl, rfl⟩ := hone β' n' hw' hX'
          exact ⟨fun h => hsep (Or.inl h), fun h => hsep (Or.inr h)⟩
        exact Or.inl (hC.eq_of_notSeparatedAt_of_isLinkedAt C h0 hyr (NotSeparatedAt.refl ℓ y)
          hyz₁ hlink)
  -- both are as far from `x` as `y`, so the descent has not moved `z`
  have hN : C.scaledWeightForm (z₁ - x) (z₁ - x) = C.scaledWeightForm (y - x) (y - x) := by
    rcases key with rfl | ⟨β, n, hw, hX, hs⟩
    · rfl
    · have h1 := scaledWeightForm_apply_sub_apply
        (wallReflection_mem_linkageMaps (ℓ := ℓ) hw.1.1 hw.2) (y + C.rho) (x + C.rho)
      rw [wallReflection_of_corootPairing_eq hX, ← hs, add_sub_add_right_eq_sub,
        add_sub_add_right_eq_sub] at h1
      exact h1
  have e : z₁ = C.dotAction g y := heq (le_antisymm hle' (hN ▸ hle))
  rw [← e]
  exact key

end QuantumGroup.CartanDatum
