/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.SeamPairs

/-!
# Gluing a tangle whose ends are paired by crossings of the wall

Let `j : S₀ → S` cut the oriented surface `S` along a wall curve (`Skein.IsWallCut`), and let
the ends of a tangle of the cut surface be sorted by a map `cr` to a finite type of
*crossings*: every crossing is the value of `cr` at exactly two ends, and the middle points of
these two ends have the same image in `S × ℝ`.  Then the tangle is glued to a tangle `U` of `S`
without ends, and every linear map of stated skein modules which sends the class of a stated
tangle transverse to the wall to the sum of the classes of its lifts, as the map of the cut
theorem does, sends the class of `U` to the sum, over all states of the crossings, of the
classes of the given tangle with the state of its crossing at every end.

## Main statement

* `Skein.IsWallCut.exists_apply_mk_eq_finsum_crossings`: the glued tangle and the value of a cut
  map on it.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u v

namespace Skein

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₀ → S} {W : Set S} {n m : ℕ}
  {c₀ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₀ : Fin m → ℝ × ℝ → S₀ × ℝ}

/-- **Gluing a tangle whose ends are paired by crossings: the value of a cut map.**  Let
`j : S₀ → S` cut the oriented surface `S` along the wall curve `W`, and let `cr` send the ends
of the tangle `(c₀, a₀)` of the cut surface to a finite type of crossings, in such a way that
every crossing is the value of `cr` at exactly two ends and the middle points of two ends with
the same crossing have the same image in `S × ℝ`.  Then there is a stated tangle `U` of `S` with
the following property.  Every linear map `θ` of stated skein modules which sends the class of
each stated tangle transverse to the wall to the sum of the classes of its lifts sends the
class of `U` to the sum, over all states `κ` of the crossings, of the classes of `(c₀, a₀)` with
the state `κ (cr q)` at every end `q`. -/
theorem IsWallCut.exists_apply_mk_eq_finsum_crossings [T2Space S₀] (h : IsWallCut o₀ o j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {C : Type*} [Finite C]
    (cr : Fin m × Bool → C)
    (hmatch : ∀ q q', cr q = cr q' →
      Prod.map j (id : ℝ → ℝ) (a₀ q.1 (endParam q.2, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ q'.1 (endParam q'.2, 0)))
    (hpair : ∀ x : C, ∃ q q', q ≠ q' ∧ cr q = x ∧ cr q' = x ∧
      ∀ q'', cr q'' = x → q'' = q ∨ q'' = q') :
    ∃ U : StatedSurfaceTangle (𝓡∂ 2) S,
      ∀ {R : Type v} [CommRing R] {r : Rˣ} (θ : StatedSkein o R r →ₗ[R] StatedSkein o₀ R r),
        (∀ T : StatedSurfaceTangle (𝓡∂ 2) S, T.IsWallTransverse W →
          θ (StatedSkein.mk o R r T) =
            ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, StatedSkein.mk o₀ R r T₁) →
        θ (StatedSkein.mk o R r U) =
          ∑ᶠ κ : C → ℤˣ,
            StatedSkein.mk o₀ R r (StatedTangle.ofParam h₀ fun k e => κ (cr (k, e))) := by
  classical
  have := Fintype.ofFinite C
  choose eA eB hAB hA hB huniq using hpair
  obtain ⟨N, ⟨ε⟩⟩ : ∃ N, Nonempty (C ≃ Fin N) := ⟨_, ⟨Fintype.equivFin C⟩⟩
  obtain ⟨endsA, hendsA⟩ : ∃ endsA : Fin N → Fin m × Bool, ∀ i, endsA i = eA (ε.symm i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨endsB, hendsB⟩ : ∃ endsB : Fin N → Fin m × Bool, ∀ i, endsB i = eB (ε.symm i) :=
    ⟨_, fun _ => rfl⟩
  have hcrA : ∀ i, cr (endsA i) = ε.symm i := fun i => by rw [hendsA, hA]
  have hcrB : ∀ i, cr (endsB i) = ε.symm i := fun i => by rw [hendsB, hB]
  have hiA : Injective endsA := fun i i' hii => by
    have h1 := congrArg cr hii
    rw [hcrA, hcrA] at h1
    exact ε.symm.injective h1
  have hiB : Injective endsB := fun i i' hii => by
    have h1 := congrArg cr hii
    rw [hcrB, hcrB] at h1
    exact ε.symm.injective h1
  have hAB' : ∀ i i', endsA i ≠ endsB i' := fun i i' hii => by
    have h1 := congrArg cr hii
    rw [hcrA, hcrB] at h1
    obtain rfl : i = i' := ε.symm.injective h1
    rw [hendsA, hendsB] at hii
    exact hAB _ hii
  -- every end is listed
  have hall : ∀ q, q = endsA (ε (cr q)) ∨ q = endsB (ε (cr q)) := fun q => by
    rw [hendsA, hendsB, ε.symm_apply_apply]
    exact huniq (cr q) q rfl
  have hW : ∀ q : Fin m × Bool, j (a₀ q.1 (endParam q.2, 0)).1 ∈ W ↔
      q ∈ range endsA ∨ q ∈ range endsB := by
    intro q
    refine ⟨fun _ => (hall q).imp (fun hq => ⟨_, hq.symm⟩) fun hq => ⟨_, hq.symm⟩, fun _ => ?_⟩
    by_contra hw
    -- the other end of the crossing has the same middle point
    obtain ⟨q', hne, hcr⟩ : ∃ q', q' ≠ q ∧ cr q' = cr q := by
      rcases hall q with hq | hq
      · exact ⟨endsB (ε (cr q)), fun h1 => hAB' _ _ (hq.symm.trans h1.symm), by
          rw [hcrB, ε.symm_apply_apply]⟩
      · exact ⟨endsA (ε (cr q)), fun h1 => hAB' _ _ (h1.trans hq), by
          rw [hcrA, ε.symm_apply_apply]⟩
    have h1 := hmatch q q' hcr.symm
    have h2 : (a₀ q.1 (endParam q.2, 0)).1 = (a₀ q'.1 (endParam q'.2, 0)).1 :=
      h.isCutMap.eq_of_notMem_wall (congrArg (fun r : S × ℝ => r.1) h1) hw
    exact hne (h₀.end_eq_of_middle_eq
      (Prod.ext h2 (congrArg (fun r : S × ℝ => r.2) h1))).symm
  obtain ⟨c', a', h', n', m', c, a, hp, f, hiso, -, -, -, -, hlifts⟩ :=
    h.exists_isTangleParam_lifts_of_pairs h₀ hiA hiB hAB' hW fun i =>
      hmatch _ _ (by rw [hcrA, hcrB])
  obtain ⟨hl, hlinj⟩ := hlifts fun _ _ => 1
  refine ⟨StatedTangle.ofParam hp fun _ _ => 1, fun {R} _ {r} θ hθ => ?_⟩
  -- the states of the lifts
  have hstate : ∀ t : Fin N → ℤˣ, restate (restate (fun _ _ => 1) endsA t) endsB t =
      fun k e => t (ε (cr (k, e))) := by
    intro t
    funext k e
    rcases hall (k, e) with hq | hq
    · have h2 : (k, e) ∉ range endsB := fun ⟨i', hi'⟩ => hAB' _ _ (hq.symm.trans hi'.symm)
      have h3 := restate_apply_of_notMem (restate (fun _ _ => 1) endsA t) t h2
      have h4 := restate_apply_of_injective (fun _ _ => 1) hiA t (ε (cr (k, e)))
      rw [← hq] at h4
      exact h3.trans h4
    · have h4 := restate_apply_of_injective (restate (fun _ _ => 1) endsA t) hiB t
        (ε (cr (k, e)))
      rw [← hq] at h4
      exact h4
  have hne : (IsSplittingHom.lifts j (StatedTangle.ofParam hp fun _ _ => (1 : ℤˣ))).Nonempty := by
    rw [hl]
    exact ⟨_, 1, rfl⟩
  rw [h.apply_mk_eq_finsum_lifts_of_nonempty θ hθ _ hne, hl, finsum_mem_range hlinj,
    ← finsum_comp_equiv (Equiv.arrowCongr ε (Equiv.refl ℤˣ))]
  refine finsum_congr fun κ => ?_
  rw [hstate, ← StatedSkein.mk_eq_of_isotopic (hiso _)]
  congr 2
  funext k e
  simp

end Skein
