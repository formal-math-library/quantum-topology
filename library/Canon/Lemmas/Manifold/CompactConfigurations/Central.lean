/-
Pieces centred at a point of a stratum.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Pieces

/-!
# Pieces centred at a point of a stratum

Every point of a stratum of the compactified configurations lies in a piece in which exactly the
scales of its sets vanish.

## Main definitions

* `Manifold.IsStratumPoint.piece`: the piece of a point of a stratum.

## Main results

* `Manifold.IsStratumPoint.exists_mem_domain_piece`: the point lies in its piece.
-/

open Set Jacobi.PointClusters FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe v

variable {m : ℕ} {M : Type v} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M} {u : ↥𝒮 → Fin m → E3}

/-- When all scales are zero, the scales of the sets that contain `B` but not `A` have product zero,
if there are such sets. -/
theorem scaleRatio_zero (A B : Finset (Fin m)) :
    scaleRatio (0 : ↥𝒮 → ℝ) A B = if ∀ T ∈ 𝒮, B ⊆ T → A ⊆ T then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun T _ => if_neg fun e => e.2 (h T.1 T.2 e.1)
  · push Not at h
    obtain ⟨T, hT, hB, hA⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨T, hT⟩) (if_pos ⟨hB, hA⟩)

/-- When all scales are zero, the points are at their positions. -/
theorem placement_zero (p : Fin m → E3) (v : ↥𝒮 → Fin m → E3) (i : Fin m) :
    placement ((p, v, 0) : StratumParameters 𝒮) i = p i :=
  (congrArg (p i + ·) (Finset.sum_eq_zero fun S _ => by
    rw [scaleProduct_zero, zero_smul])).trans (add_zero _)

namespace IsStratumPoint

/-- The screens of a point of a stratum. -/
def screenFamily (h : IsStratumPoint 𝒮 x u) : ScreenFamily m where
  sets := 𝒮
  two_le_card := h.two_le_card
  nested := h.nested
  screen := u
  isScreen := h.isScreen
  sum_norm_sq S := by
    rw [← h.norm_eq_one S]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simp [h.eq_zero S i hi]).symm

/-- Positions that agree where the points agree, the screens of the point and any scales are
coordinates. -/
theorem isCoordinates (h : IsStratumPoint 𝒮 x u) {p : Fin m → E3}
    (hp : ∀ i j, x i = x j → p i = p j) (t : ↥𝒮 → ℝ) : h.screenFamily.IsCoordinates (p, u, t) :=
  ⟨fun S hS i hi j hj => hp i j ((h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)), h.isScreen,
    h.screenFamily.scale_screen⟩

/-- Two points of a configuration at the stratum are apart except for their common scales. -/
theorem placementGap_ne_zero (h : IsStratumPoint 𝒮 x u) {p : Fin m → E3} {i k : Fin m} (hik : i ≠ k)
    (hp : p i = p k ↔ x i = x k) : placementGap ((p, u, 0) : StratumParameters 𝒮) i k ≠ 0 := by
  simp only [placementGap, scaleRatio_zero, ite_smul, one_smul, zero_smul]
  by_cases hx : x i = x k
  · obtain ⟨R, hR, hiR, hkR⟩ := ((h.eq_iff i k).1 hx).resolve_left hik
    obtain ⟨S, hS, hmin⟩ := (𝒮.filter fun T => i ∈ T ∧ k ∈ T).exists_min_image Finset.card
      ⟨R, Finset.mem_filter.2 ⟨hR, hiR, hkR⟩⟩
    obtain ⟨hS, hiS, hkS⟩ := Finset.mem_filter.1 hS
    have hle : ∀ T ∈ 𝒮, i ∈ T → k ∈ T → S ⊆ T := fun T hT hi hk => by
      rcases h.nested S hS T hT with h1 | h1 | h1
      · exact h1
      · exact (Finset.eq_of_subset_of_card_le h1
          (hmin T (Finset.mem_filter.2 ⟨hT, hi, hk⟩))).ge
      · exact absurd hi (Finset.disjoint_left.1 h1 hiS)
    rw [hp.2 hx, sub_self, zero_add, Finset.sum_eq_single (⟨S, hS⟩ : ↥𝒮) (fun T _ hT => ?_)
      fun e => absurd (Finset.mem_univ _) e, if_pos fun T _ hST => ?_]
    · intro e
      rcases h.separates ⟨S, hS⟩ i hiS k hkS (sub_eq_zero.1 e) with e | ⟨T, hT, hTS, hi, hk⟩
      · exact hik e
      · exact hTS.not_subset (hle T hT hi hk)
    · exact fun j hj => hST (by
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hiS
        · exact Finset.mem_singleton.1 hj ▸ hkS)
    · split_ifs with h1
      · have h2 := h1 T.1 T.2 subset_rfl
        have hST := hle T.1 T.2 (h2 (by simp)) (h2 (by simp))
        exact sub_eq_zero.2 (h.constant T S hS
          (hST.ssubset_of_ne fun e => hT (Subtype.ext e.symm)) i hiS k hkS)
      · rfl
  · rw [Finset.sum_eq_zero fun T _ => if_neg fun h1 => hx ((h.eq_iff i k).2 (Or.inr
      ⟨T.1, T.2, h1 T.1 T.2 subset_rfl (by simp), h1 T.1 T.2 subset_rfl (by simp)⟩)), add_zero]
    exact sub_ne_zero.2 fun e => hx (hp.1 e)

variable {c : Fin m → M}

/-- The piece of a point of a stratum, in the charts at `c`. -/
def piece (h : IsStratumPoint 𝒮 x u) (hc : ∀ i j, x i = x j → c i = c j)
    (χ : h.screenFamily.Chart) : ConfigurationPiece m M :=
  ⟨h.screenFamily, c, fun S hS i hi j hj => hc i j ((h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)), χ⟩

variable [TopologicalSpace M] [ChartedSpace E3 M]

/-- **A point of a stratum lies in its piece**, where exactly the scales of its sets vanish. -/
theorem exists_mem_domain_piece (h : IsStratumPoint 𝒮 x u) (hc : ∀ i j, x i = x j → c i = c j)
    (hx : ∀ i, x i ∈ (chartAt E3 (c i)).source) :
    ∃ (χ : h.screenFamily.Chart), ∃ z ∈ (h.piece hc χ).domain,
      χ.toFun z = (fun i => extChartAt (𝓡 3) (c i) (x i), u, 0) ∧ (h.piece hc χ).points z = x := by
  have hx' : ∀ i, x i ∈ (extChartAt (𝓡 3) (c i)).source := fun i => by
    rw [extChartAt_source]
    exact hx i
  set p : Fin m → E3 := fun i => extChartAt (𝓡 3) (c i) (x i)
  have hp : ∀ i j, x i = x j → p i = p j := fun i j e => by simp only [p, e, hc i j e]
  obtain ⟨χ, hχ⟩ := h.screenFamily.exists_chart (p, u, 0)
  have hq : χ.toFun (χ.invFun (p, u, 0)) = (p, u, 0) := χ.right_inv _ (h.isCoordinates hp 0)
  have hpl : ∀ i, placement (χ.toFun (χ.invFun (p, u, 0))) i = p i := fun i => by
    rw [hq]
    exact placement_zero (𝒮 := 𝒮) p u i
  have hpt : (h.piece hc χ).points (χ.invFun (p, u, 0)) = x := funext fun i => by
    show (extChartAt (𝓡 3) (c i)).symm (placement (χ.toFun (χ.invFun (p, u, 0))) i) = x i
    rw [hpl, (extChartAt (𝓡 3) (c i)).left_inv (hx' i)]
  refine ⟨χ, χ.invFun (p, u, 0),
    ⟨hχ, fun i => ?_, fun i k hik => ⟨fun hb => ?_, fun hb e => hb ?_⟩⟩, hq, hpt⟩
  · show placement (χ.toFun (χ.invFun (p, u, 0))) i ∈ (extChartAt (𝓡 3) (c i)).target
    rw [hpl]
    exact (extChartAt (𝓡 3) (c i)).map_source (hx' i)
  · show placementGap (χ.toFun (χ.invFun (p, u, 0))) i k ≠ 0
    rw [hq]
    refine h.placementGap_ne_zero hik ⟨fun e => ?_, hp i k⟩
    have hb : c i = c k := hb
    refine (extChartAt (𝓡 3) (c k)).injOn (hb ▸ hx' i) (hx' k) ?_
    rw [← show p k = extChartAt (𝓡 3) (c k) (x k) from rfl, ← e]
    simp only [p, hb]
  · rw [hpt] at e
    exact hc i k e

end IsStratumPoint

end Manifold

end
