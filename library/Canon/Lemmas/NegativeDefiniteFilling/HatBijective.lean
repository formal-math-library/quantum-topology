/-
Maps of towers whose parts of multiplicity zero are bijective, and their bottoms.
-/
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra
import Canon.Lemmas.NegativeDefiniteFilling.DegreeShift

/-!
# Maps that are bijective at multiplicity zero

A map given by coefficients without negative multiplicities whose part of multiplicity zero is
bijective is bijective on the plus chains, as an acyclic hat complex gives an acyclic plus one.
When it is homogeneous it therefore carries the bottom of the first tower to a class of the second,
and the second bottom is at most the first plus the shift of the degrees.  The part of multiplicity
zero is bijective when it is one on a bijection of the generators and has no cycle off it, as the
triangles of a large surgery do at an extreme structure.

## Main results

* `FloerAnalysis.GradedTower.bijective_levelMap_plus`: bijective on the plus chains.
* `FloerAnalysis.GradedTower.IsTowerMap.bottom_le`: the inequality of the bottoms.
* `FloerAnalysis.GradedTower.bottom_le_of_degree`: the inequality for a rational degree.
* `FloerAnalysis.GradedTower.bijective_levelMap_hat_of_acyclic`: triangular parts are bijective.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis.GradedTower

open FlavourLevels PolynomialHomology

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G] [Finite G']
  {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {M : G → ℤ} {M' : G' → ℤ} {t : ℤ}
  {f : G → G' → ℤ → R}

/-- **A map that is bijective at multiplicity zero is bijective on the plus chains.** -/
theorem bijective_levelMap_plus (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hhat : Function.Bijective (levelMap f Flavour.hat.levels)) :
    Function.Bijective (levelMap f Flavour.plus.levels) := by
  have hG : ∀ (L : Set ℤ) v, levelMap (0 : G → G → ℤ → R) L v = 0 := fun L v => by
    simp [levelMap, Finsupp.linearCombination_apply]
  have hG' : ∀ (L : Set ℤ) v, levelMap (0 : G' → G' → ℤ → R) L v = 0 := fun L v => by
    simp [levelMap, Finsupp.linearCombination_apply]
  have hbdd : BddBelow Flavour.plus.levels := ⟨0, fun _ h => h⟩
  obtain ⟨hi, hs⟩ := quasiIso_of_hat (c := (0 : G → G → ℤ → R))
    (c' := (0 : G' → G' → ℤ → R)) hbdd (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) hneg (fun v => hG _ _) (fun v => hG' _ _)
    (fun v => by rw [hG', hG, map_zero]) (fun v => by rw [hG', hG, map_zero])
    (fun v _ hv => by
      obtain ⟨u, hu⟩ := hv
      rw [hG'] at hu
      exact ⟨0, (map_zero _).trans (hhat.1 (hu.symm.trans (map_zero _).symm)).symm⟩)
    (fun w _ => by
      obtain ⟨v, rfl⟩ := hhat.2 w
      exact ⟨v, hG _ _, 0, by rw [map_zero, sub_self]⟩)
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨u, hu⟩ := hi v (hG _ _) ⟨0, (map_zero _).trans hv.symm⟩
    rw [← hu, hG]
  · obtain ⟨v, -, u, hu⟩ := hs w (hG' _ _)
    rw [hG'] at hu
    exact ⟨v, sub_eq_zero.1 hu.symm⟩

/-- **The inequality of the bottoms**: a homogeneous map that is bijective at multiplicity zero
carries the bottom of the first tower into the second. -/
theorem IsTowerMap.bottom_le (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M') (hhat : Function.Bijective (levelMap f Flavour.hat.levels))
    {a a' d d' : ℚ} (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') :
    d' ≤ d + (t + a' - a) := by
  classical
  obtain ⟨k, g, hg, hi, hne, rfl⟩ := hd.1
  obtain ⟨h, hh, hhg⟩ := exists_mem_infinityPiece H hg hi
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
  have hv' : levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels v) = 0 := by rw [hf.comm, hv, map_zero]
  have hw' : levelDifferential c' Flavour.plus.levels
      (plusProjection R G' (levelMap f Flavour.infinity.levels v)) = 0 := by
    rw [← projection_differential H', hv', map_zero]
  have hpiece : cycleClass (H'.commute Flavour.plus) _ hw' ∈ levelPlusPiece c' M' (k + t) := by
    refine cycleClass_mem_piece (H'.commute Flavour.plus) ?_
    have e : v.filter (fun p => levelDegree M p = k) = v :=
      (Finsupp.filter_eq_self_iff _ _).2 fun p hp => by
        by_contra hne'
        exact hp ((Finsupp.mem_supported' R _).1 hs p hne')
    rw [← e, hf.map_filter, projection_filter H']
    exact filter_mem_supported _ _
  have himage : cycleClass (H'.commute Flavour.plus) _ hw' ∈ levelInfinityImage c' :=
    Submodule.subset_span ⟨_, (mapsToPlus_iff H' _ hv' _).2 rfl⟩
  have hnz : ∀ r : R, r ≠ 0 → C r • cycleClass (H'.commute Flavour.plus) _ hw' ≠ 0 := by
    intro r hr h0
    rw [C_smul_cycleClass (H'.commute Flavour.plus) r _ hw'] at h0
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H'.commute Flavour.plus)).1 h0
    obtain ⟨u', rfl⟩ := (bijective_levelMap_plus hf.eq_zero_of_neg hhat).2 u
    apply hne r hr
    obtain rfl := (mapsToPlus_iff H v hv g).1 hhg
    refine (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans
      ((cycleClass_eq_zero (H.commute Flavour.plus)).2
        ⟨u', (bijective_levelMap_plus hf.eq_zero_of_neg hhat).1 ?_⟩)
    rw [← hf.comm_plus H H', hu, hf.projection_levelMap, map_smul]
  have := hd'.2 ⟨k + t, _, hpiece, himage, hnz, rfl⟩
  push_cast at this
  linarith

/-- **The inequality of a map of rational degree `r`** that is bijective at multiplicity zero. -/
theorem bottom_le_of_degree (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hcomm : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels v) =
        levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v))
    (hhat : Function.Bijective (levelMap f Flavour.hat.levels)) {a a' r d d' : ℚ}
    (hdeg : ∀ x y n, f x y n ≠ 0 → (M' y + a') - (M x + a) = r + 2 * n)
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') : d' ≤ d + r := by
  by_cases hne : ∃ x y n, f x y n ≠ 0
  · obtain ⟨x₀, y₀, n₀, h₀⟩ := hne
    have e₀ := hdeg x₀ y₀ n₀ h₀
    have hf : IsTowerMap c c' M M' (M' y₀ - M x₀ - 2 * n₀) f := by
      refine ⟨hneg, fun x y n hn => ?_, hcomm⟩
      have e := hdeg x y n hn
      have : ((M' y : ℤ) : ℚ) = ((M x + (M' y₀ - M x₀ - 2 * n₀) + 2 * n : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast this
    have := hf.bottom_le H H' hhat hd hd'
    push_cast at this
    linarith
  · have hf : IsTowerMap c c' M M' ⌊r + a - a'⌋ f :=
      ⟨hneg, fun x y n hn => (hne ⟨x, y, n, hn⟩).elim, hcomm⟩
    have h1 := hf.bottom_le H H' hhat hd hd'
    have h2 := Int.floor_le (r + a - a')
    linarith

/-- **A triangular part of multiplicity zero is bijective**: it is one on a bijection of the
generators and has no cycle off it. -/
theorem bijective_levelMap_hat_of_acyclic {φ : G → G' → ℤ → ZMod 2}
    (hneg : ∀ x y n, n < 0 → φ x y n = 0) (e : G ≃ G') (hdiag : ∀ x, φ x (e x) 0 = 1)
    (hacyc : ∀ x, ¬ Relation.TransGen (fun x y => x ≠ y ∧ φ x (e y) 0 ≠ 0) x x) :
    Function.Bijective (levelMap φ Flavour.hat.levels) := by
  have hb := HS.bijective_of_acyclic e (Surgery.Plus.hatMap φ)
    (fun x => by rw [Surgery.Plus.hatMap_single hneg, hdiag])
    (by simpa only [Surgery.Plus.hatMap_single hneg] using hacyc)
  have e' : ⇑(levelMap φ Flavour.hat.levels) = (Surgery.Plus.hatEquiv G').symm ∘
      Surgery.Plus.hatMap φ ∘ Surgery.Plus.hatEquiv G := by
    ext v : 1
    simp [Surgery.Plus.hatMap_hatEquiv]
  rw [e']
  exact ((Surgery.Plus.hatEquiv G').symm.bijective.comp hb).comp
    (Surgery.Plus.hatEquiv G).bijective

end FloerAnalysis.GradedTower

end
