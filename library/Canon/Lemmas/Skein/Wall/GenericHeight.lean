/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GenericTangency
import Canon.Lemmas.Skein.Wall.TangencyAdapter
import Canon.Lemmas.Skein.Wall.TangencyRun
import Canon.Lemmas.Skein.Wall.TransverseRun

/-!
# General position with respect to the wall in a wall chart

A family of germs of tangles which moves only over the unit disc of a wall chart, and whose two
ends have cores in good position with respect to the wall, has its two ends joined by a chain of
wall steps (`Skein.KRel.exists_chain_isWallStep_of_isLocalTangleFamily`).

General position of the shadows (`Skein.KRel.exists_family_tangencyEvents`) replaces the family
by one with the same ends whose cores cross the wall transversally except at finitely many times,
at each of which they have one nondegenerate tangency with the wall.  General position of the
heights, which is proved here, joins the two ends of such a family by a chain of wall steps.

The chain is made of vertical shifts of the germs of the family in the wall chart
(`Skein.KRel.vertShift`), which do not change the shadows of the cores.  Around every time of
tangency one shift makes the family a wall step with one tangency; between two times of tangency
the shifted germs at the two ends are joined by wall steps in good position throughout and by
exchanges of heights.

## Main results

* `Skein.KRel.exists_chain_isWallStep_vertShift_of_finite_isWallTangencyPoint`: the chain between
  vertical shifts of the germs at two times which are not times of tangency.
* `Skein.KRel.exists_chain_isWallStep_of_finite_isWallTangencyPoint`: the chain between the two
  ends of a family with finitely many tangency points.
* `Skein.KRel.exists_chain_isWallStep_of_isLocalTangleFamily`: the chain between the two ends of
  a family which moves only over the unit disc of a wall chart.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- **The chain between two times which are not times of tangency.**  In a family which moves
only over the unit disc of a wall chart, begins with distinct heights on the wall, and whose
cores cross the wall transversally except at the times of a finite set, at each of which they
have one nondegenerate tangency with the wall: vertical shifts, with distinct heights on the
wall, of the germs at two times `a ≤ b` which are not in the set are joined by a chain of wall
steps.  Induction on the number of times of tangency between `a` and `b`. -/
theorem exists_chain_isWallStep_vertShift_of_finite_isWallTangencyPoint [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (hW : IsWallCurve I W)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (hloc : IsLocalTangleFamily e C A) (h0 : HasDistinctWallHeights W (C 0) (A 0))
    (T : Finset ℝ) (htr : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ T → IsCoreTransverse o W (C u) (A u))
    (htan : ∀ u₀ ∈ T, ∃ k s₀, IsWallTangencyPoint o W e C A u₀ k s₀) (N : ℕ) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → a ∉ T → b ∉ T →
      (T.filter fun u => u ∈ Icc a b).card ≤ N →
      ∀ Da Db : EuclideanSpace ℝ (Fin 3) → ℝ, IsShiftDisp Da → IsShiftDisp Db →
      HasDistinctWallHeights W (fun i q => vertShift ψ Da (C a i q))
        (fun j q => vertShift ψ Da (A a j q)) →
      HasDistinctWallHeights W (fun i q => vertShift ψ Db (C b i q))
        (fun j q => vertShift ψ Db (A b j q)) →
      IsChain (IsWallStep o W X) (fun i q => vertShift ψ Da (C a i q))
        (fun i q => vertShift ψ Db (C b i q)) (fun j q => vertShift ψ Da (A a j q))
        (fun j q => vertShift ψ Db (A b j q)) := by
  induction N with
  | zero =>
    intro a b ha hab hb _ _ hcard Da Db hDa hDb hda hdb
    have hempty : (T.filter fun u => u ∈ Icc a b) = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    refine exists_chain_isWallStep_of_forall_isCoreTransverse hE o hW hψ hG hloc h0 ha hab hb
      (fun u hu => htr u ⟨ha.trans hu.1, hu.2.trans hb⟩ fun huT => ?_) hDa hDb hda hdb
    have : u ∈ T.filter fun u => u ∈ Icc a b := Finset.mem_filter.2 ⟨huT, hu⟩
    rw [hempty] at this
    exact Finset.notMem_empty u this
  | succ N ih =>
    intro a b ha hab hb haT hbT hcard Da Db hDa hDb hda hdb
    by_cases hempty : (T.filter fun u => u ∈ Icc a b) = ∅
    · refine exists_chain_isWallStep_of_forall_isCoreTransverse hE o hW hψ hG hloc h0 ha hab hb
        (fun u hu => htr u ⟨ha.trans hu.1, hu.2.trans hb⟩ fun huT => ?_) hDa hDb hda hdb
      have : u ∈ T.filter fun u => u ∈ Icc a b := Finset.mem_filter.2 ⟨huT, hu⟩
      rw [hempty] at this
      exact Finset.notMem_empty u this
    · -- a time of tangency strictly between `a` and `b`
      obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.2 hempty
      obtain ⟨hu₀T, hu₀ab⟩ := Finset.mem_filter.1 hu₀
      have hau₀ : a < u₀ := lt_of_le_of_ne hu₀ab.1 fun h => haT (h ▸ hu₀T)
      have hu₀b : u₀ < b := lt_of_le_of_ne hu₀ab.2 fun h => hbT (h ▸ hu₀T)
      obtain ⟨k, s₀, htp⟩ := htan u₀ hu₀T
      obtain ⟨D, hD, δ₀, hδ₀, hstep⟩ :=
        htp.exists_isShiftDisp_isWallStep (X := X) hE hW hψ hG hloc h0 T htr
      -- a small interval around the time of tangency, inside `(a, b)`
      set δ : ℝ := min δ₀ (min ((u₀ - a) / 2) ((b - u₀) / 2)) with hδ
      have hδpos : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
      have hδ1 : δ ≤ (u₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ2 : δ ≤ (b - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      obtain ⟨h0δ, hδ1', hiso, hdm, hdp, hws⟩ := hstep δ hδpos (min_le_left _ _)
      have hmT : u₀ - δ ∉ T := fun h => by
        have := hiso (u₀ - δ) ⟨le_rfl, by linarith⟩ h
        linarith
      have hpT : u₀ + δ ∉ T := fun h => by
        have := hiso (u₀ + δ) ⟨by linarith, le_rfl⟩ h
        linarith
      -- fewer times of tangency on the two sides
      have hsub : ∀ a' b' : ℝ, a ≤ a' → b' ≤ b → u₀ ∉ Icc a' b' →
          (T.filter fun u => u ∈ Icc a' b').card ≤ N := by
        intro a' b' ha' hb' hu₀'
        have hss : (T.filter fun u => u ∈ Icc a' b') ⊂ T.filter fun u => u ∈ Icc a b := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun h => ?_⟩
          · obtain ⟨huT, hu'⟩ := Finset.mem_filter.1 hu
            exact Finset.mem_filter.2 ⟨huT, ha'.trans hu'.1, hu'.2.trans hb'⟩
          · rw [← h] at hu₀
            exact hu₀' (Finset.mem_filter.1 hu₀).2
        exact Nat.lt_succ_iff.1 ((Finset.card_lt_card hss).trans_le hcard)
      have hleft := ih a (u₀ - δ) ha (by linarith) (by linarith) haT hmT
        (hsub a (u₀ - δ) le_rfl (by linarith) fun h => by linarith [h.2]) Da D hDa hD hda hdm
      have hright := ih (u₀ + δ) b (by linarith) (by linarith) hb hpT hbT
        (hsub (u₀ + δ) b (by linarith) le_rfl fun h => by linarith [h.1]) D Db hD hDb hdp hdb
      have hsingle : IsChain (IsWallStep o W X)
          (fun i q => vertShift ψ D (C (u₀ - δ + 0 * (2 * δ)) i q))
          (fun i q => vertShift ψ D (C (u₀ - δ + 1 * (2 * δ)) i q))
          (fun j q => vertShift ψ D (A (u₀ - δ + 0 * (2 * δ)) j q))
          (fun j q => vertShift ψ D (A (u₀ - δ + 1 * (2 * δ)) j q)) := IsChain.single hws
      have e0 : u₀ - δ + 0 * (2 * δ) = u₀ - δ := by ring
      have e1 : u₀ - δ + 1 * (2 * δ) = u₀ + δ := by ring
      rw [e0, e1] at hsingle
      exact (hleft.trans hsingle).trans hright

/-- **General position of the heights.**  A family of germs of tangles which moves only over the
unit disc of a wall chart, whose two ends have cores in good position and whose cores cross the
wall transversally except at finitely many times, at each of which they have one nondegenerate
tangency with the wall, has its two ends joined by a chain of wall steps. -/
theorem exists_chain_isWallStep_of_finite_isWallTangencyPoint [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (hW : IsWallCurve I W)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (hloc : IsLocalTangleFamily e C A) (h0 : IsCoreGood o W (C 0) (A 0))
    (h1 : IsCoreGood o W (C 1) (A 1)) (T : Finset ℝ)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ T → IsCoreTransverse o W (C u) (A u))
    (htan : ∀ u₀ ∈ T, ∃ k s₀, IsWallTangencyPoint o W e C A u₀ k s₀) :
    IsChain (IsWallStep o W X) (C 0) (C 1) (A 0) (A 1) := by
  have h0T : (0 : ℝ) ∉ T := fun h => by
    obtain ⟨k, s₀, hk⟩ := htan 0 h
    exact lt_irrefl _ hk.mem.1
  have h1T : (1 : ℝ) ∉ T := fun h => by
    obtain ⟨k, s₀, hk⟩ := htan 1 h
    exact lt_irrefl _ hk.mem.2
  have key := exists_chain_isWallStep_vertShift_of_finite_isWallTangencyPoint (X := X) hE o hW hψ
    hG hloc h0.2 T htr htan T.card 0 1 le_rfl zero_le_one le_rfl h0T h1T
    (Finset.card_filter_le _ _) (fun _ => 0) (fun _ => 0) isShiftDisp_zero isShiftDisp_zero
    (by simpa only [vertShift_zero] using h0.2) (by simpa only [vertShift_zero] using h1.2)
  simpa only [vertShift_zero] using key

/-- **General position in a wall chart.**  A family of germs of tangles which moves only over
the unit disc of a wall chart and whose two ends have cores in good position with respect to the
wall is replaced by a chain of wall steps with the same ends. -/
theorem exists_chain_isWallStep_of_isLocalTangleFamily [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (hW : IsWallCurve I W)
    (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (hloc : IsLocalTangleFamily e C A) (h0 : IsCoreGood o W (C 0) (A 0))
    (h1 : IsCoreGood o W (C 1) (A 1)) :
    IsChain (IsWallStep o W X) (C 0) (C 1) (A 0) (A 1) := by
  obtain ⟨K, L, T, hG', hK0, hL0, hK1, hL1, hloc', hT, hdist, hcomplete⟩ :=
    exists_family_tangencyEvents hψ hG hloc h0.1 h1.1
  obtain ⟨e₁, ψ₁, T', hψ₁, hloc₁, htr, htan⟩ :=
    exists_isWallChart_forall_isWallTangencyPoint hψ hG' hloc' T
      (fun p hp => ⟨hT p hp, (hT p hp).shadow⟩) hdist hcomplete
  have h := exists_chain_isWallStep_of_finite_isWallTangencyPoint (X := X) hE o hW hψ₁ hG' hloc₁
    (by rw [hK0, hL0]; exact h0) (by rw [hK1, hL1]; exact h1) T' htr htan
  rwa [hK0, hL0, hK1, hL1] at h

end Skein.KRel
