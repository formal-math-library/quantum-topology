/-
Functions that are bounded on a set up to derivatives of small functions.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.UnitPath

/-!
# Families of functions that are weakly bounded

For families of smooth functions of the time and the points of a three-manifold there are two kinds
of uniform bounds on given sets: the functions and their derivatives are bounded, or the functions
are bounded up to derivatives of small functions. The second property is a bound of the functions as
distributions.

## Main definitions

* `SeibergWitten.MovingPath.IsBoundedOn`: families whose derivatives have a common bound.
* `SeibergWitten.MovingPath.IsWeaklyBoundedOn`: families that are bounded up to derivatives of small
  functions.
-/

open Manifold FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {G : ι → Set (ℝ × Y)}

section Bounds

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k m : ℕ} {f f' : ι → ℝ → Y → V}
  {g : ι → ℝ → Y → W}

variable (e G) in
/-- The functions `f i` are smooth, and on the sets `G i` their derivatives up to the order `k` have
a common bound. -/
def IsBoundedOn (k : ℕ) (f : ι → ℝ → Y → V) : Prop :=
  (∀ i, IsSmoothFunctionFamily (f i)) ∧
    ∃ K, 0 ≤ K ∧ ∀ i, ∀ p ∈ G i, derivSize e k (f i) p.1 p.2 ≤ K

namespace IsBoundedOn

theorem mono (hf : IsBoundedOn e G k f) (h : m ≤ k) : IsBoundedOn e G m f := by
  obtain ⟨hs, K, hK, h1⟩ := hf
  exact ⟨hs, K, hK, fun i p hp => (derivSize_mono h _ _ _).trans (h1 i p hp)⟩

theorem exists_norm_le (hf : IsBoundedOn e G k f) :
    ∃ K, 0 ≤ K ∧ ∀ i, ∀ p ∈ G i, ‖f i p.1 p.2‖ ≤ K := by
  obtain ⟨-, K, hK, h1⟩ := hf.mono k.zero_le
  exact ⟨K, hK, h1⟩

theorem exists_norm_pathDeriv_le (hf : IsBoundedOn e G (k + 1) f) :
    ∃ K, 0 ≤ K ∧ ∀ i, ∀ p ∈ G i, ∀ j, ‖pathDeriv e j (f i) p.1 p.2‖ ≤ K := by
  obtain ⟨-, K, hK, h1⟩ := hf.mono (m := 1) (by simp)
  exact ⟨K, hK, fun i p hp j => (derivSize_pathDeriv_le 0 (f i) j _ _).trans (h1 i p hp)⟩

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
theorem add (hf : IsBoundedOn e G k f) (hf' : IsBoundedOn e G k f') :
    IsBoundedOn e G k fun i t y => f i t y + f' i t y := by
  obtain ⟨hs, K, hK, h1⟩ := hf
  obtain ⟨hs', K', hK', h1'⟩ := hf'
  exact ⟨fun i => (hs i).add (hs' i), K + K', add_nonneg hK hK', fun i p hp =>
    (derivSize_add_le he k (hs i) (hs' i) _ _).trans (add_le_add (h1 i p hp) (h1' i p hp))⟩

include he in
theorem bilin (B : V →L[ℝ] W →L[ℝ] Z) (hf : IsBoundedOn e G k f) (hg : IsBoundedOn e G k g) :
    IsBoundedOn e G k fun i t y => B (f i t y) (g i t y) := by
  obtain ⟨hs, K, hK, h1⟩ := hf
  obtain ⟨hs', K', hK', h1'⟩ := hg
  have h2 : (0 : ℝ) ≤ (2 ^ (k + 1) - 1) * ‖B‖ :=
    mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) B.opNorm_nonneg
  exact ⟨fun i => isSmoothFunctionFamily_bilin B (hs i) (hs' i), (2 ^ (k + 1) - 1) * ‖B‖ * (K * K'),
    by positivity, fun i p hp => (derivSize_bilin_le he B k (hs i) (hs' i) _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (h1 i p hp) (h1' i p hp) (derivSize_nonneg _ _ _ _) hK)
        h2)⟩

include he in
theorem clm (L : V →L[ℝ] W) (hf : IsBoundedOn e G k f) :
    IsBoundedOn e G k fun i t y => L (f i t y) := by
  obtain ⟨hs, K, hK, h1⟩ := hf
  exact ⟨fun i => (hs i).clm_comp L, ‖L‖ * K, by positivity, fun i p hp =>
    (derivSize_clm_le he L k (hs i) _ _).trans (mul_le_mul_of_nonneg_left (h1 i p hp)
      L.opNorm_nonneg)⟩

include he in
theorem const [CompactSpace Y] {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    IsBoundedOn e G k fun _ _ y => f y := by
  obtain ⟨C, hC, h1⟩ := exists_derivSize_const_le he hf k
  exact ⟨fun _ => LargeField.isSmoothFunctionFamily_const hf, C, hC, fun i p hp => h1 p.1 p.2⟩

theorem unitPath [CompactSpace Y] {q : ι → ℝ → Y → ℍ[ℝ]} (hq : IsBoundedOn e G (k + 1) q)
    (j : Option (Fin 3)) : IsBoundedOn e G k fun i => unitPath he j (q i) := by
  obtain ⟨hs, K, hK, h1⟩ := hq
  obtain ⟨C, hC, h2⟩ := exists_derivSize_unitPath_le he k
  exact ⟨fun i => isSmoothFunctionFamily_unitPath (hs i) j, C * K, by positivity, fun i p hp =>
    (h2 (q i) (hs i) j _ _).trans (mul_le_mul_of_nonneg_left (h1 i p hp) hC)⟩

end IsBoundedOn

end Bounds

variable (e G) in
/-- On the sets `G i` the functions `F i` are bounded, up to derivatives of functions that are at
most as large as `m i`. -/
def IsWeaklyBoundedOn (m F : ι → ℝ → Y → ℝ) : Prop :=
  ∃ C, ∀ i, ∃ c : Option (Fin 3) → ℝ → Y → ℝ, (∀ j, IsSmoothFunctionFamily (c j)) ∧ ∀ p ∈ G i,
    (∀ j, |c j p.1 p.2| ≤ C * m i p.1 p.2) ∧ |F i p.1 p.2 - ∑ j, pathDeriv e j (c j) p.1 p.2| ≤ C

namespace IsWeaklyBoundedOn

variable {m F F' : ι → ℝ → Y → ℝ}

theorem add (hF : IsWeaklyBoundedOn e G m F) (hF' : IsWeaklyBoundedOn e G m F') :
    IsWeaklyBoundedOn e G m fun i t y => F i t y + F' i t y := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨L, hL⟩ := hF'
  refine ⟨K + L, fun i => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hK i
  obtain ⟨d, hd, hd'⟩ := hL i
  refine ⟨fun j t y => c j t y + d j t y, fun j => (hc j).add (hd j), fun p hp => ⟨fun j => ?_, ?_⟩⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((hc' p hp).1 j) ((hd' p hp).1 j))
  · simp only [pathDeriv_add (hc _) (hd _), Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hc' p hp).2 (hd' p hp).2)

theorem const_mul (hF : IsWeaklyBoundedOn e G m F) (k : ℝ) :
    IsWeaklyBoundedOn e G m fun i t y => k * F i t y := by
  obtain ⟨K, hK⟩ := hF
  refine ⟨|k| * K, fun i => ?_⟩
  obtain ⟨c, hc, hc'⟩ := hK i
  refine ⟨fun j t y => k * c j t y, fun j => (hc j).const_smul k, fun p hp => ⟨fun j => ?_, ?_⟩⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hc' p hp).1 j) (abs_nonneg k)
  · simp only [pathDeriv_const_mul k (hc _), ← Finset.mul_sum]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc' p hp).2 (abs_nonneg k)

variable (hm : ∀ i, ∀ p ∈ G i, 0 ≤ m i p.1 p.2)

include hm in
/-- Bounded functions. -/
theorem of_abs_le (C : ℝ) (h : ∀ i, ∀ p ∈ G i, |F i p.1 p.2| ≤ C) : IsWeaklyBoundedOn e G m F := by
  refine ⟨|C|, fun i => ⟨fun _ _ _ => 0, fun _ => contMDiff_const, fun p hp => ⟨fun _ => ?_, ?_⟩⟩⟩
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg C) (hm i p hp)
  · simpa [pathDeriv_const] using (h i p hp).trans (le_abs_self C)

include hm in
/-- A bounded change. -/
theorem of_abs_sub_le (hF : IsWeaklyBoundedOn e G m F) (C : ℝ)
    (h : ∀ i, ∀ p ∈ G i, |F' i p.1 p.2 - F i p.1 p.2| ≤ C) : IsWeaklyBoundedOn e G m F' := by
  simpa using hF.add (.of_abs_le (F := fun i t y => F' i t y - F i t y) hm C h)

include hm in
theorem sum {J : Type*} (s : Finset J) {F : J → ι → ℝ → Y → ℝ}
    (hF : ∀ j ∈ s, IsWeaklyBoundedOn e G m (F j)) :
    IsWeaklyBoundedOn e G m fun i t y => ∑ j ∈ s, F j i t y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_abs_le hm 0 fun i p hp => by simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hF j (Finset.mem_insert_self j s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

include hm in
/-- A derivative of a small function. -/
theorem pathDeriv (j : Option (Fin 3)) (h : ∀ i, IsSmoothFunctionFamily (F i)) {C : ℝ}
    (hC : ∀ i, ∀ p ∈ G i, |F i p.1 p.2| ≤ C * m i p.1 p.2) :
    IsWeaklyBoundedOn e G m fun i => FurtherProofs.MonopoleKnot.pathDeriv e j (F i) := by
  refine ⟨|C|, fun i => ⟨fun k t y => if k = j then F i t y else 0, fun k => ?_,
    fun p hp => ⟨fun k => ?_, ?_⟩⟩⟩
  · by_cases hk : k = j
    · simpa [hk] using h i
    · simp only [hk, if_false]
      exact contMDiff_const
  · have h1 := (hC i p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hm i p hp))
    dsimp only
    split_ifs
    exacts [h1, abs_zero.trans_le ((abs_nonneg _).trans h1)]
  · rw [Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)]
    · simp
    · simp [hk, pathDeriv_const]

end IsWeaklyBoundedOn

end SeibergWitten.MovingPath
