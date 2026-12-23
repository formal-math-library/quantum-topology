/-
Maps of cones with boundedly many pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.Port.Manifold.PL.ConeExtension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Maps of cones with boundedly many pieces

A map of a compact base with `K` pieces extends along the segments from an apex to a map of the
cone with `K * L` pieces, where at every point of the base one of `L` affine functionals is zero at
the apex and one there.  A bijection of bases gives a bijection of cones.

## Main results

* `LowDimensionalTopology.Tower.exists_coneOver_map`: **the extension**.
* `LowDimensionalTopology.Tower.bijOn_coneOver`: bijections of bases give bijections of cones.
-/

open Set Port

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {B : Set E} {B' : Set F} {φ : E → F} {v : E} {a : F}

/-- A continuous map with pieces is piecewise affine. -/
theorem HasPiecesOn.isPiecewiseAffineOn [FiniteDimensional ℝ E] {K : ℕ} {X : Set E}
    (h : HasPiecesOn K φ X) (hc : ContinuousOn φ X) : IsPiecewiseAffineOn φ X := by
  obtain ⟨A, hA⟩ := h
  refine ⟨hc, fun x _ => ⟨X, self_mem_nhdsWithin,
    range fun i => (⟨A i, (A i).continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] F),
    finite_range _, fun y hy => ?_⟩⟩
  obtain ⟨i, hi⟩ := hA y hy
  exact ⟨_, ⟨i, rfl⟩, hi⟩

/-- **The extension along the segments** from the apex, with the count of its pieces. -/
theorem exists_coneOver_map [FiniteDimensional ℝ E] {K L : ℕ} {ℓ : Fin L → E →ᵃ[ℝ] ℝ}
    (hB : IsCompact B) (hc : ContinuousOn φ B) (hφ : HasPiecesOn K φ B) (v : E) (a : F)
    (hℓ : ∀ y ∈ B, ∃ i, ℓ i v = 0 ∧ ℓ i y = 1)
    (huniq : ∀ y ∈ B, ∀ z ∈ B, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      v + s • (y - v) = v + t • (z - v) → y = z ∧ s = t) :
    ∃ h : E → F, HasPiecesOn (K * L) h (coneOver v B) ∧ ContinuousOn h (coneOver v B) ∧
      ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, h (v + t • (y - v)) = a + t • (φ y - a) := by
  obtain ⟨h, hh, hval⟩ := exists_isPiecewiseAffineOn_coneOver (φ := φ) hB
    (hφ.isPiecewiseAffineOn hc) v a
    (Λ := range fun i => (⟨ℓ i, (ℓ i).continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] ℝ))
    (finite_range _) (fun y hy => let ⟨i, hi⟩ := hℓ y hy; ⟨_, ⟨i, rfl⟩, hi⟩) huniq
  refine ⟨h, ?_, hh.1, hval⟩
  obtain ⟨A, hA⟩ := hφ
  refine ⟨fun p => A (finProdFinEquiv.symm p).1 +
    AffineMap.const ℝ E (a - A (finProdFinEquiv.symm p).1 v) +
      (LinearMap.toSpanSingleton ℝ F (A (finProdFinEquiv.symm p).1 v - a)).toAffineMap.comp
        (ℓ (finProdFinEquiv.symm p).2), ?_⟩
  rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
  obtain ⟨j, hj⟩ := hA y hy
  obtain ⟨i, h0, h1⟩ := hℓ y hy
  refine ⟨finProdFinEquiv (j, i), ?_⟩
  have hline : v + t • (y - v) = AffineMap.lineMap v y t := by
    rw [AffineMap.lineMap_apply_module', add_comm]
  have hℓt : ℓ i (v + t • (y - v)) = t := by
    rw [hline, AffineMap.apply_lineMap, h0, h1]
    simp [AffineMap.lineMap_apply_module]
  have hAt : A j (v + t • (y - v)) = A j v + t • (A j y - A j v) := by
    rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module', add_comm]
  simp only [Equiv.symm_apply_apply, AffineMap.coe_add, Pi.add_apply, AffineMap.coe_comp,
    Function.comp_apply, AffineMap.coe_const, Function.const_apply, LinearMap.coe_toAffineMap,
    LinearMap.toSpanSingleton_apply]
  rw [hval y hy t ht, hAt, hℓt, hj]
  simp only [smul_sub]
  abel

/-- **A bijection of bases gives one of cones**, if the segments from the apex of the target are
disjoint outside it. -/
theorem bijOn_coneOver {h : E → F} (hφ : BijOn φ B B') (ha : a ∉ B')
    (huniq' : ∀ y ∈ B', ∀ z ∈ B', ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      a + s • (y - a) = a + t • (z - a) → y = z ∧ s = t)
    (hval : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, h (v + t • (y - v)) = a + t • (φ y - a)) :
    BijOn h (coneOver v B) (coneOver a B') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [hval y hy t ht]
    exact add_smul_mem_coneOver (hφ.mapsTo hy) ht
  · rintro _ ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ he
    rw [hval y hy s hs, hval z hz t ht] at he
    dsimp only at hy hs hz ht
    have hne : ∀ {w}, w ∈ B → φ w - a ≠ 0 := fun {w} hw e =>
      ha (sub_eq_zero.1 e ▸ hφ.mapsTo hw)
    dsimp only
    rcases hs.1.eq_or_lt with hs0 | hs0 <;> rcases ht.1.eq_or_lt with ht0 | ht0
    · simp [← hs0, ← ht0]
    · simp [← hs0, ht0.ne', hne hz] at he
    · simp [← ht0, hs0.ne', hne hy] at he
    · obtain ⟨e, rfl⟩ := huniq' _ (hφ.mapsTo hy) _ (hφ.mapsTo hz) s ⟨hs0, hs.2⟩ t ⟨ht0, ht.2⟩ he
      rw [hφ.injOn hy hz e]
  · rintro _ ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hφ.surjOn hy'
    exact ⟨_, add_smul_mem_coneOver hy ht, hval y hy t ht⟩

end LowDimensionalTopology.Tower
