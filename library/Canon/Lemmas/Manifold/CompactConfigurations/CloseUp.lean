/-
The points of a set of a nested family, seen from near.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Central

/-!
# The points of a set seen from near

In the coordinates near a stratum the differences of the points of a set `T` of the family are the
product of the scales of the sets that contain `T` times those of a configuration that depends
smoothly on the coordinates: the points seen from near.  Where all scales are zero, this is the
screen of `T`.

## Main definitions

* `Manifold.closeUp`: the points of a set seen from near.

## Main results

* `Manifold.ScreenFamily.placement_sub_placement_of_mem`: the differences of the points.
* `Manifold.ScreenFamily.scale_closeUp`, `Manifold.ScreenFamily.screenProjection_closeUp`: the
  scales and the screen of the set in terms of the points seen from near.
-/

open Set Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))}

theorem scaleRatio_self (t : ↥𝒮 → ℝ) (A : Finset (Fin m)) : scaleRatio t A A = 1 :=
  Finset.prod_eq_one fun _ _ => if_neg fun h => h.2 h.1

/-- The points of the set `T` seen from near: the sum of the screens of the sets of the family in
`T`, scaled by the sets between them and `T`. -/
def closeUp (T : Finset (Fin m)) (q : StratumParameters 𝒮) (i : Fin m) : E3 :=
  ∑ R : ↥𝒮, (if R.1 ⊆ T then scaleRatio q.2.2 T R.1 else 0) • q.2.1 R i

/-- The points seen from near depend smoothly on the coordinates. -/
theorem contDiff_closeUp (T : Finset (Fin m)) :
    ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => closeUp T q := by
  refine contDiff_pi.2 fun i => ContDiff.sum fun R _ => ?_
  have h : ContDiff ℝ ∞ fun q : StratumParameters 𝒮 =>
      if R.1 ⊆ T then scaleRatio q.2.2 T R.1 else 0 := by
    split_ifs
    · exact (contDiff_scaleRatio T R.1).comp (contDiff_snd.comp contDiff_snd)
    · exact contDiff_const
  exact h.smul ((contDiff_apply_apply ℝ E3 R i).comp (contDiff_fst.comp contDiff_snd))

/-- When all scales are zero, the points seen from near are the screen of the set. -/
theorem closeUp_zero (T : ↥𝒮) (p : Fin m → E3) (u : ↥𝒮 → Fin m → E3) :
    closeUp T.1 ((p, u, 0) : StratumParameters 𝒮) = u T := by
  funext i
  refine (Finset.sum_eq_single T (fun R _ hR => ?_) fun h => absurd (Finset.mem_univ T) h).trans ?_
  · split_ifs with h
    · refine smul_eq_zero_of_left ((scaleRatio_zero _ _).trans (if_neg fun h1 => hR ?_)) _
      exact Subtype.ext (h.antisymm (h1 R.1 R.2 Finset.Subset.rfl))
    · exact zero_smul _ _
  · rw [if_pos Finset.Subset.rfl, scaleRatio_self, one_smul]

/-- Each scale of a nested family is the product of the scales of all sets that contain its set, or
of those that contain its set but not a given larger set of the family. -/
theorem exists_scale_eq (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (R : ↥𝒮)
    (hR : R.1.Nonempty) : (∀ t : ↥𝒮 → ℝ, scaleProduct t R = t R) ∨
      ∃ S : ↥𝒮, R.1 ⊆ S.1 ∧ ∀ t : ↥𝒮 → ℝ, scaleRatio t S.1 R.1 = t R := by
  have h1 : ∀ (p : ↥𝒮 → Prop) [DecidablePred p], p R → (∀ T, p T → T = R) →
      ∀ t : ↥𝒮 → ℝ, (∏ T, if p T then t T else 1) = t R := fun p _ hp h t => by
    rw [Finset.prod_eq_single R (fun T _ hT => if_neg fun e => hT (h T e))
      fun e => absurd (Finset.mem_univ R) e, if_pos hp]
  by_cases hm : ∃ S : ↥𝒮, R.1 ⊂ S.1
  · obtain ⟨S, hS, hmin⟩ := (Finset.univ.filter fun S : ↥𝒮 => R.1 ⊂ S.1).exists_min_image
      (fun S => S.1.card) (hm.imp fun S hS => Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
    have hRS := (Finset.mem_filter.1 hS).2
    refine Or.inr ⟨S, hRS.subset, h1 _ ⟨Finset.Subset.rfl, fun h => hRS.2 h⟩ fun T hT => ?_⟩
    by_contra hne
    have hRT : R.1 ⊂ T.1 := hT.1.ssubset_of_ne fun e => hne (Subtype.ext e.symm)
    rcases hn S.1 S.2 T.1 T.2 with h | h | h
    · exact hT.2 h
    · exact absurd (hmin T (Finset.mem_filter.2 ⟨Finset.mem_univ T, hRT⟩))
        (not_le.2 (Finset.card_lt_card (h.ssubset_of_ne fun e => hT.2 e.ge)))
    · exact Finset.disjoint_left.1 h (hRS.subset hR.choose_spec) (hT.1 hR.choose_spec)
  · exact Or.inl (h1 _ Finset.Subset.rfl fun T hT => by_contra fun hne =>
      hm ⟨T, hT.ssubset_of_ne fun e => hne (Subtype.ext e.symm)⟩)

namespace ScreenFamily

/-- The component along the screen of a set sees the differences of its points alone. -/
theorem scale_of_eq_add (F : ScreenFamily m) {R : ↥F.sets} {v w : Fin m → E3} {a : E3} {κ : ℝ}
    (h : ∀ j ∈ R.1, w j = a + κ • v j) : F.scale R w = κ * F.scale R v := by
  have h1 : F.scale R (w - κ • v) = 0 := by
    rw [scale_apply]
    refine (F.isScreen R).sum_inner_eq_zero_of_const fun i hi j hj => ?_
    rw [Pi.sub_apply, Pi.sub_apply, h i hi, h j hj, Pi.smul_apply, Pi.smul_apply,
      add_sub_cancel_right, add_sub_cancel_right]
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1

variable {F : ScreenFamily m} {q : StratumParameters F.sets} (hq : F.IsCoordinates q)

include hq

/-- **The differences of the points of a set** of the family. -/
theorem placement_sub_placement_of_mem (T : ↥F.sets) {i k : Fin m} (hi : i ∈ T.1) (hk : k ∈ T.1) :
    placement q i - placement q k = scaleProduct q.2.2 T • (closeUp T.1 q i - closeUp T.1 q k) := by
  have h1 : ∀ R : ↥F.sets, scaleProduct q.2.2 R • (q.2.1 R i - q.2.1 R k) = scaleProduct q.2.2 T •
      (if R.1 ⊆ T.1 then scaleRatio q.2.2 T.1 R.1 else 0) • (q.2.1 R i - q.2.1 R k) := fun R => by
    split_ifs with h
    · rw [smul_smul]
      exact congrArg (· • _) (commonScale_mul_scaleRatio q.2.2 fun _ _ hT => h.trans hT).symm
    · have h2 : q.2.1 R i = q.2.1 R k := by
        rcases F.nested T.1 T.2 R.1 R.2 with h3 | h3 | h3
        · exact (hq.isScreen R).constant T.1 T.2 (h3.ssubset_of_ne fun e => h e.ge) i hi k hk
        · exact absurd h3 h
        · rw [(hq.isScreen R).eq_zero i (Finset.disjoint_left.1 h3 hi),
            (hq.isScreen R).eq_zero k (Finset.disjoint_left.1 h3 hk)]
      rw [h2, sub_self, smul_zero, smul_zero, smul_zero]
  have h2 := Finset.sum_congr rfl fun R (_ : R ∈ Finset.univ) => h1 R
  simp only [smul_sub, Finset.sum_sub_distrib] at h2
  simp only [placement, closeUp, hq.constant T.1 T.2 i hi k hk, add_sub_add_left_eq_sub, smul_sub,
    Finset.smul_sum]
  exact h2

/-- The scale of a smaller set in the points seen from near. -/
theorem scale_closeUp {T R : ↥F.sets} (hR : R.1 ⊆ T.1) :
    F.scale R (closeUp T.1 q) = scaleRatio q.2.2 T.1 R.1 := by
  have h1 := scale_sum_screens (F := F) (b := 0) (fun _ _ _ _ _ _ => rfl)
    (v := fun R => (if R.1 ⊆ T.1 then scaleRatio q.2.2 T.1 R.1 else 0) • q.2.1 R)
    (fun R => (hq.isScreen R).smul _) R
  simp only [Pi.zero_apply, zero_add] at h1
  refine h1.trans ?_
  rw [if_pos hR, map_smul, hq.scale_eq_one, smul_eq_mul, mul_one]

/-- The screen of the set in the points seen from near. -/
theorem screenProjection_closeUp (T : ↥F.sets) :
    screenProjection F.sets T.1 (closeUp T.1 q) = q.2.1 T := by
  have h1 := screenProjection_sum_screens (b := 0) F.nested (fun _ _ _ _ _ _ => rfl)
    (v := fun R => (if R.1 ⊆ T.1 then scaleRatio q.2.2 T.1 R.1 else 0) • q.2.1 R)
    (fun R => (hq.isScreen R).smul _) T
  simp only [Pi.zero_apply, zero_add] at h1
  rw [if_pos Finset.Subset.rfl, scaleRatio_self, one_smul] at h1
  exact h1

end ScreenFamily

end Manifold

end
