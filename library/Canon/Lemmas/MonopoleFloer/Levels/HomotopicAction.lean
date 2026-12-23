/-
Complexes with levels and homotopic actions.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Supported
import Canon.Lemmas.MonopoleFloer.Levels.Chains
import Canon.Lemmas.MonopoleFloer.Levels.ClusterMaps

/-!
# Homotopic actions

A homotopy changes the action of a complex, but not its action on the homology. If the action is
homotopic to several maps, then on a part of the complex one can put together these maps, one for
each component.

## Main definition

* `MonopoleFloer.LevelComplex.changeAction hY`: the complex with its action changed by `Y`.

## Main results

* `MonopoleFloer.LevelComplex.isClose_changeAction`
* `MonopoleFloer.LevelComplex.exists_changeAction_apply`: **an action put together**.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K : LevelComplex N R} {S : Set ℤ}

section

variable {Y : Module.End R (K.Generator →₀ R)}
  (hY : ∀ x, Y (single x 1) ∈ supported R R {y | K.degree y = K.degree x - 1})
include hY

/-- The complex `K` with its action changed by the homotopy `Y`. -/
abbrev changeAction : LevelComplex N R where
  __ := K
  action := K.action - (K.differential ∘ₗ Y + Y ∘ₗ K.differential)
  action_mem x := by
    have h1 (k : ZMod N) : k - 2 = k - 1 - 1 := by rw [sub_sub, one_add_one_eq_two]
    refine sub_mem (K.action_mem x) (h1 _ ▸ add_mem (map_mem_supported (f := K.differential)
      (fun y hy => ?_) (hY x)) (map_mem_supported (f := Y) (fun y hy => ?_) (K.differential_mem x)))
    · exact (show K.degree y = K.degree x - 1 from hy) ▸ K.differential_mem y
    · exact (show K.degree y = K.degree x - 1 from hy) ▸ hY y
  action_differential x := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      K.differential_differential, K.action_differential, map_zero, add_zero, zero_add]

/-- A change of the action by a homotopy. -/
theorem isClose_changeAction (c : ℝ) : IsClose S c 0 K (changeAction hY) := by
  have h1 {k : ℤ} {x : K.Generator →₀ R} (hx : x ∈ K.chains k) : Y x ∈ K.chains (k - 1) := by
    refine map_mem_supported (fun y hy => ?_) hx
    have hy : K.degree y = k := hy
    have h2 := hY y
    rw [hy] at h2
    simpa [chains] using h2
  have h2 {k : ℤ} {x : K.Generator →₀ R} (hx : x ∈ K.cycles k) :
      K.action x - (changeAction hY).action x = K.differential (Y x) := by
    have h3 : K.differential x = 0 := hx.1
    simp [h3]
  refine ⟨.id, .id, 0, 0, ⟨fun _ _ hx => hx, fun _ _ _ _ => rfl, fun _ _ _ x hx =>
    ⟨Y x, h1 hx.2, h2 hx⟩, fun _ _ _ _ hx => by rwa [add_zero]⟩, ⟨fun _ _ hx => hx,
    fun _ _ _ _ => rfl, fun _ _ _ x hx => ⟨-Y x, neg_mem (h1 hx.2), ?_⟩,
    fun _ _ _ _ hx => by rwa [add_zero]⟩, ?_, ?_⟩
  · rw [map_neg, ← h2 hx, neg_sub]
    rfl
  · exact ⟨fun _ _ _ _ => zero_mem _, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => zero_mem _⟩
  · exact ⟨fun _ _ _ _ => zero_mem _, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => zero_mem _⟩

end

/-- **An action put together**: on a subcomplex, spanned by the generators in `T`, let the action of
`K` be homotopic to the map `V x` for each `x`, and choose an `x` for each component. -/
theorem exists_changeAction_apply {G : Type*} [Finite G]
    {V W : G → Module.End R (K.Generator →₀ R)}
    {T : Set K.Generator} (hV : ∀ x, ∀ q ∈ T, K.action (single q 1) - V x (single q 1) =
      K.differential (W x (single q 1)) + W x (K.differential (single q 1)))
    (hW : ∀ x, ∀ q ∈ T, W x (single q 1) ∈ supported R R T)
    {χ : K.Generator → G} (hχ : ∀ q ∈ T, ∀ r, K.differential (single q 1) r ≠ 0 → χ r = χ q) :
    ∃ (Y : Module.End R (K.Generator →₀ R))
      (hY : ∀ x, Y (single x 1) ∈ supported R R {y | K.degree y = K.degree x - 1}),
      ∀ q ∈ T, ∀ r, K.degree r = K.degree q - 2 →
        (changeAction hY).action (single q 1) r = V (χ r) (single q 1) r := by
  classical
  cases nonempty_fintype G
  let Y : Module.End R (K.Generator →₀ R) := linearCombination R fun q =>
    ∑ x, (W x (single q 1)).filter fun r => χ r = x ∧ K.degree r = K.degree q - 1
  have hY (q r : K.Generator) :
      Y (single q 1) r = if K.degree r = K.degree q - 1 then W (χ r) (single q 1) r else 0 := by
    simp [Y, filter_apply, Finsupp.finsetSum_apply, ite_and]
  refine ⟨Y, fun q r hr => by_contra fun h => mem_support_iff.1 hr ((hY q r).trans (if_neg h)),
    fun q hq r hr => ?_⟩
  have h0 {q r : K.Generator} (h : K.differential (single q 1) r ≠ 0) :
      K.degree r = K.degree q - 1 := K.differential_mem q (mem_support_iff.2 h)
  have h1 : K.differential (Y (single q 1)) r = K.differential (W (χ r) (single q 1)) r := by
    rw [← sub_eq_zero, ← sub_apply, ← map_sub]
    refine apply_eq_zero_of_forall fun r' h1 => by_contra fun h2 => h1 ?_
    have h3 : K.degree r' = K.degree q - 1 := by
      rw [← sub_add_cancel (K.degree r') 1, ← h0 h2, hr]
      ring
    rw [sub_apply, hY, if_pos h3, sub_eq_zero]
    by_cases h4 : r' ∈ T
    · rw [hχ r' h4 r h2]
    · rw [(mem_supported' R _).1 (hW _ q hq) r' h4, (mem_supported' R _).1 (hW _ q hq) r' h4]
  have h2 : Y (K.differential (single q 1)) r = W (χ r) (K.differential (single q 1)) r := by
    rw [← sub_eq_zero, ← sub_apply, ← LinearMap.sub_apply]
    refine apply_eq_zero_of_forall fun r' h2 => ?_
    have h3 : K.degree r = K.degree r' - 1 := by
      rw [h0 h2, hr]
      ring
    rw [LinearMap.sub_apply, sub_apply, hY, if_pos h3, sub_self]
  have h3 := congr($(hV (χ r) q hq) r)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, sub_apply, add_apply,
    h1, h2] at h3 ⊢
  rw [← h3, sub_sub_cancel]

end MonopoleFloer.LevelComplex
