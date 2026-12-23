/-
The complexes of turned vector fields.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CloseTimes
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedLevels

/-!
# Complexes of turned fields

The field of the spin-c structure is turned by a map to the unit quaternions which is homotopic to a
constant map.  Then the complexes with levels are close to each other, after a change of the levels
by a constant.

## Main results

* `MonopoleFloer.LevelComplex.isClose_withLevel`: slightly different levels.
* `SeibergWitten.VortexSurface.exists_isClose_conjugate`: **turned fields**.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open MonopoleFloer.LevelComplex
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {S : Set ℤ} {c η : ℝ}

/-- A complex is close to the same complex with slightly different levels. -/
theorem isClose_withLevel (K : LevelComplex N R) {f : ℝ → ℝ} (hf : ∀ x, |f x - x| ≤ η) :
    IsClose S c η K (K.withLevel f) := by
  have h1 (K' : LevelComplex N R) : IsHomotopy K' S c (2 * η) (LinearMap.id ∘ₗ LinearMap.id) 0 :=
    ⟨fun _ _ _ _ => zero_mem _, fun _ _ _ x _ => by simp, fun _ _ _ _ _ _ => zero_mem _⟩
  have h2 (k : ℤ) (a : ℝ) : K.chainsBelow k a ≤ (K.withLevel f).chainsBelow k (a + η) :=
    Finsupp.supported_mono fun y hy => ⟨hy.1, by
      change f _ ≤ _
      linarith [le_abs_self (f (K.level y k) - K.level y k), hf (K.level y k), hy.2]⟩
  have h3 (k : ℤ) (a : ℝ) : (K.withLevel f).chainsBelow k a ≤ K.chainsBelow k (a + η) :=
    Finsupp.supported_mono fun y hy => ⟨hy.1, by
      have h4 : f (K.level y k) ≤ a := hy.2
      linarith [neg_abs_le (f (K.level y k) - K.level y k), hf (K.level y k)]⟩
  exact ⟨LinearMap.id, LinearMap.id, 0, 0, ⟨fun _ _ hx => hx, fun _ _ _ _ => rfl,
    fun _ _ _ x _ => ⟨0, zero_mem _, (sub_self (K.action x)).trans (map_zero _).symm⟩,
    fun _ _ _ _ hx => h2 _ _ hx⟩, ⟨fun _ _ hx => hx, fun _ _ _ _ => rfl,
    fun _ _ _ x _ => ⟨0, zero_mem _, (sub_self (K.action x)).trans (map_zero _).symm⟩,
    fun _ _ _ _ hx => h3 _ _ hx⟩, h1 K, h1 _⟩

end MonopoleFloer.LevelComplex

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P P' : DataPath Y}
  {N : ℕ} {h : Y → ℍ[ℝ]}

/-- **Turned fields** have complexes of the same levels. -/
theorem exists_isClose_conjugate (hf : P'.frame = P.frame) (hp : P'.form = P.form)
    (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P'.direction y) = star (h y) * imQ (P.direction y) * h y)
    {κ c : ℝ} {m : ℤ} {S : Set ℤ} (hS : S.Finite) (t a : ℝ)
    (hSm : HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field →
      N = 0 ∧ ∀ k ∈ S, k < m) (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ K ∈ (P.datum t).complexes κ c m N ℤ ρ,
      ∀ K' ∈ (P'.datum t).complexes κ (c - κ * turnShift P P' h t) m N ℤ ρ, IsClose S a η K K' := by
  obtain ⟨C, hC, h1⟩ := exists_withLevel_mem_complexes hf hp hh hd κ c t m N
  obtain ⟨ρ, hρ, h2⟩ := DataPath.exists_forall_isClose (P := P) (N := N) (κ := fun _ => κ)
    (c₀ := fun _ => c) (ν := fun _ => m) (t := t) continuous_const (fun _ => hκ) continuous_const
    (.of_forall fun _ => le_rfl) hS hSm a (half_pos hη)
  have hC1 : 0 < 1 + C := by positivity
  refine ⟨min ρ (η / 2 / (1 + C)), by positivity, fun K hK K' hK' => ?_⟩
  obtain ⟨s, hs, h3⟩ := h1 (min ρ (η / 2 / (1 + C))) (by positivity) K' hK'
  have h4 := h2 t (by simpa using hρ) K (SliceDatum.monotone_complexes _ _ _ _ _ _
    (min_le_left _ _) hK) _ (SliceDatum.monotone_complexes _ _ _ _ _ _ (min_le_left _ _) h3)
  refine (h4.trans (half_pos hη).le (half_pos hη).le (isClose_withLevel K' (f := (· + s))
    fun x => ?_).symm).mono subset_rfl le_rfl (add_halves η).le
  rw [add_sub_cancel_left]
  refine hs.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans ?_)
  rw [mul_div_left_comm]
  exact mul_le_of_le_one_right (half_pos hη).le
    ((div_le_one hC1).2 (le_add_of_nonneg_left zero_le_one))

end SeibergWitten.VortexSurface
