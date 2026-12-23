/-
A map fixing one side of a separating circle and conjugating the other is a model twist.
-/
import Canon.Lemmas.StableMappingClass.SeparatingCurve.Amalgam
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy

/-!
# Twists in a basis cut along the curve

The change of base point commutes with induced maps.  An automorphism of the free group on
`h + k` handles which conjugates the first `h` handles by a power of their word and fixes the
others is that power of the model separating twist.

## Main results

* `StableMappingClass.mapOfEq_mulEquivOfPath`: naturality of the change of base point.
* `StableMappingClass.eq_sepTwist_zpow`: the automorphism.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass

open FundamentalGroup

/-- The change of base point commutes with the map induced by a continuous map. -/
theorem mapOfEq_mulEquivOfPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x x' : X} {y y' : Y} (hx : f x = y) (hx' : f x' = y') (q : Path x x')
    (p : FundamentalGroup X x) :
    mapOfEq f hx' (fundamentalGroupMulEquivOfPath q p) =
      fundamentalGroupMulEquivOfPath ((q.map f.continuous).cast hx.symm hx'.symm)
        (mapOfEq f hx p) := by
  subst hx
  subst hx'
  induction p using Path.Homotopic.Quotient.ind with | mk α => ?_
  rw [mapOfEq_apply, mapOfEq_apply]
  change ((Path.Homotopic.Quotient.mk (q.symm.trans (α.trans q))).map f).cast rfl rfl =
    (Path.Homotopic.Quotient.mk (q.map f.continuous)).symm.trans
      ((((Path.Homotopic.Quotient.mk α).map f).cast rfl rfl).trans
        (Path.Homotopic.Quotient.mk (q.map f.continuous)))
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine congrArg _ (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs <;> simp

/-- A map fixing a path pointwise commutes with the change of base point along it. -/
theorem mapOfEq_mulEquivOfPath_self {X : Type*} [TopologicalSpace X] (f : C(X, X)) {x x' : X}
    (hx : f x = x) (hx' : f x' = x') (q : Path x x') (hq : ∀ t, f (q t) = q t)
    (p : FundamentalGroup X x) :
    mapOfEq f hx' (fundamentalGroupMulEquivOfPath q p) =
      fundamentalGroupMulEquivOfPath q (mapOfEq f hx p) := by
  rw [mapOfEq_mulEquivOfPath f hx hx' q p,
    show (q.map f.continuous).cast hx.symm hx'.symm = q from Path.ext (funext hq)]

open Surface Torelli

/-- The word of the first `h` handles as a segment. -/
theorem firstHandles_surfaceRelator (h k : ℕ) :
    firstHandles h k (surfaceRelator h) = seg (h + k) 0 h := by
  rw [← seg_zero_eq, seg, seg, map_list_prod, List.map_map, Nat.sub_zero]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have hih : i < h := by
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.1 hi
    omega
  simp [firstHandles, handleA, handleB, hih, show i < h + k by omega,
    Surface.Johnson.genA, Surface.Johnson.genB, commutatorElement_def]

/-- **The model twist.**  An automorphism of the group of `h + k` handles which conjugates the
first `h` handles by the power `n = ±1` of their word and fixes the other handles is that power of
the twist about them. -/
theorem eq_sepTwist_zpow {h k : ℕ} (β : MulAut (HandleFree (h + k))) (n : ℤˣ)
    (hfirst : ∀ a, β (firstHandles h k a) =
      firstHandles h k (surfaceRelator h) ^ (n : ℤ) * firstHandles h k a *
        (firstHandles h k (surfaceRelator h) ^ (n : ℤ))⁻¹)
    (hlast : ∀ u, β (lastHandles h k u) = lastHandles h k u) :
    β = ((sepTwist 0 h (Nat.le_add_right h k) ^ (n : ℤ) :
      Surface.Johnson.wordStabilizer (h + k)) : MulAut (HandleFree (h + k))) := by
  rw [firstHandles_surfaceRelator] at hfirst
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  have hsep := fun {i : ℕ} (hi : i < h) =>
    sepTwist_mem (g := h + k) (p := 0) (hq := Nat.le_add_right h k) (Nat.zero_le i) hi
  have hout := fun {i : ℕ} (hi : i < h + k) (hi' : h ≤ i) (x : ℕ → HandleFree (h + k))
      (hx : x = handleA (h + k) ∨ x = handleB (h + k)) =>
    show (sepTwist 0 h (Nat.le_add_right h k) : MulAut (HandleFree (h + k))) (x i) = x i ∧
        (sepTwist 0 h (Nat.le_add_right h k) : MulAut (HandleFree (h + k)))⁻¹ (x i) = x i by
      obtain ⟨h1, h2⟩ := blockMap_out (p := 0) (q := h) (hq := Nat.le_add_right h k)
        (fA := fun i => seg (h + k) 0 h * handleA (h + k) i * (seg (h + k) 0 h)⁻¹) (i := i) hi
        (Or.inr hi')
      rcases hx with rfl | rfl
      exacts [⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩]
  rcases x with x | x <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · have h1 := hfirst (FreeGroup.of (Sum.inl i))
    have h2 : handleA (h + k) i = FreeGroup.of (Sum.inl (Fin.castAdd k i)) := by
      simp [handleA, show (i : ℕ) < h + k by omega, Surface.Johnson.genA]; rfl
    simp only [firstHandles, FreeGroup.map.of, Sum.map_inl, ← h2] at h1
    show β (FreeGroup.of _) = _
    rw [← h2, h1]
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp only [Units.val_one, zpow_one]
      exact (hsep i.2).1.1.symm
    · simp only [Units.val_neg, Units.val_one, zpow_neg_one, inv_inv]
      exact (hsep i.2).2.1.symm
  · have h1 := hlast (FreeGroup.of (Sum.inl i))
    have h2 : handleA (h + k) (h + i) = FreeGroup.of (Sum.inl (Fin.natAdd h i)) := by
      simp [handleA, Surface.Johnson.genA]; rfl
    simp only [lastHandles, FreeGroup.map.of, Sum.map_inl, ← h2] at h1
    show β (FreeGroup.of _) = _
    rw [← h2, h1]
    have h3 := hout (i := h + i) (by omega) (by omega) _ (Or.inl rfl)
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp only [Units.val_one, zpow_one]
      exact h3.1.symm
    · simp only [Units.val_neg, Units.val_one, zpow_neg_one]
      exact h3.2.symm
  · have h1 := hfirst (FreeGroup.of (Sum.inr i))
    have h2 : handleB (h + k) i = FreeGroup.of (Sum.inr (Fin.castAdd k i)) := by
      simp [handleB, show (i : ℕ) < h + k by omega, Surface.Johnson.genB]; rfl
    simp only [firstHandles, FreeGroup.map.of, Sum.map_inr, ← h2] at h1
    show β (FreeGroup.of _) = _
    rw [← h2, h1]
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp only [Units.val_one, zpow_one]
      exact (hsep i.2).1.2.symm
    · simp only [Units.val_neg, Units.val_one, zpow_neg_one, inv_inv]
      exact (hsep i.2).2.2.symm
  · have h1 := hlast (FreeGroup.of (Sum.inr i))
    have h2 : handleB (h + k) (h + i) = FreeGroup.of (Sum.inr (Fin.natAdd h i)) := by
      simp [handleB, Surface.Johnson.genB]; rfl
    simp only [lastHandles, FreeGroup.map.of, Sum.map_inr, ← h2] at h1
    show β (FreeGroup.of _) = _
    rw [← h2, h1]
    have h3 := hout (i := h + i) (by omega) (by omega) _ (Or.inr rfl)
    rcases Int.units_eq_one_or n with rfl | rfl
    · simp only [Units.val_one, zpow_one]
      exact h3.1.symm
    · simp only [Units.val_neg, Units.val_one, zpow_neg_one]
      exact h3.2.symm

end StableMappingClass
