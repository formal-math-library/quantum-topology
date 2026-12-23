/-
The Hogancamp–Mellit recursion at `(0^m, 0^n)` as a sum over rational Dyck paths.
-/
import Canon.Lemmas.TorusLinkHomology.DyckWeight
import Canon.Lemmas.TorusLinkHomology.DyckLevelSet
import Canon.Lemmas.TorusLinkHomology.DyckCrossings

/-!
# The recursion of Hogancamp and Mellit as a sum over Dyck paths

For coprime positive `m` and `n` the value `HogancampMellit.poly (0^m) (0^n)` of the recursion of
Hogancamp and Mellit is `(1 + a) / (1 - q)` times the sum over the `(m, n)`-Dyck paths of
`q ^ area * t ^ (h₊ - (m - 1) (n - 1) / 2) * ∏ (1 + a * t ^ (-k))`, the product over the outer
vertices other than the highest one: this is the combinatorial half of Mellit's formula for the
homology of the torus knots.

The recursion is a sum over the Dyck sets (`RationalDyck.poly_replicate_eq_sum_dyckSets`), the
Dyck sets are the sets of levels under the Dyck paths (`RationalDyck.image_levelSet_dyckPaths`,
`RationalDyck.levelSet_injOn`), and the weight of the set of levels under a path is the weight of
the path (`RationalDyck.prod_stepWeight_eq`, `RationalDyck.hPlus_add_sum_kLine`).

## Main results

* `RationalDyck.prod_stepWeight_levelSet`: the weight of the set of levels under a Dyck path.
* `RationalDyck.poly_replicate_eq_sum_dyckPaths`: the recursion as a sum over the Dyck paths.
-/

noncomputable section

namespace RationalDyck

open HogancampMellit

variable {m n : ℕ} {π : List (ℕ × ℕ)}

/-- The number `ell` of the set of levels under a Dyck path at the level of a lattice point of
nonnegative level is the crossing number of the point. -/
theorem ell_levelSet_eq_kLine (hm : 0 < m) (hmn : Nat.Coprime m n) (hπ : π ∈ dyckPaths m n)
    {p : ℕ × ℕ} (hl : 0 ≤ level m n p) :
    ell m n (levelSet m n π) (level m n p).toNat = kLine m n π p := by
  rw [ell_eq_card hm, kLine_eq_card_levelSet hm hmn hπ hl]

/-- **The weight of the set of levels under a Dyck path**, for coprime positive `m` and `n`: the
product of the step weights of the set of levels under `π` is
`(1 + a) * q ^ area * t ^ (h₊ - (m - 1) (n - 1) / 2) * ∏ (1 + a * t ^ (-k))`, the product over
the outer vertices of `π` other than the highest one. -/
theorem prod_stepWeight_levelSet (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    (hπ : π ∈ dyckPaths m n) :
    ∏ j ∈ Finset.Ioc 0 (m * n), stepWeight m n (levelSet m n π) j =
      (1 + a) * (q ^ area m n π *
        t ^ ((hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
          ∏ v ∈ vStar m n π, (1 + a * t ^ (-(kLine m n π v : ℤ)))) := by
  have ht := t_ne_zero
  have hS := isDyckSet_levelSet hm hmn hπ
  obtain ⟨hs, hsum, hlev⟩ := (Path.mem_dyckPaths_iff m n π).1 hπ
  rw [prod_stepWeight_eq hm hn hmn hS]
  -- the lattice points strictly below the path
  have h1 : ∏ j ∈ (Finset.Ioc 0 (m * n)).filter (fun j => j + m + n ∈ levelSet m n π),
      q * t⁻¹ ^ ell m n (levelSet m n π) j =
      q ^ area m n π * t ^ ((hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) := by
    rw [← image_level_area_squares hmn hπ, Finset.prod_image (injOn_level_area_squares hmn π)]
    rw [Finset.prod_congr rfl fun c hc => by
      rw [ell_levelSet_eq_kLine hm hmn hπ (Finset.mem_filter.1 hc).2.1]]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hT := hPlus_add_sum_kLine hm hn hmn hπ
    have hcard : ((Finset.range m ×ˢ Finset.range n).filter (fun c : ℕ × ℕ =>
      0 ≤ level m n (c.1 + 1, c.2) ∧
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2)).card =
        area m n π := rfl
    rw [hcard]
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  -- the outer vertices
  have h2 : ∏ j ∈ (Finset.Ioc 0 (m * n)).filter
        (fun j => j ∈ levelSet m n π ∧ j + m ∉ levelSet m n π ∧ j + n ∉ levelSet m n π),
      (1 + a * t⁻¹ ^ ell m n (levelSet m n π) j) =
      (1 + a) * ∏ v ∈ vStar m n π, (1 + a * t ^ (-(kLine m n π v : ℤ))) := by
    have hset : (Finset.Ioc 0 (m * n)).filter
        (fun j => j ∈ levelSet m n π ∧ j + m ∉ levelSet m n π ∧ j + n ∉ levelSet m n π) =
        (levelSet m n π).filter fun j => j + m ∉ levelSet m n π ∧ j + n ∉ levelSet m n π := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hS.pos h1, hS.le_mul hm hn hmn h1⟩, h1, h2⟩
    have hpos : ∀ v ∈ outerVertices π, 0 < level m n v := by
      intro v hv
      obtain ⟨i, hi1, -, rfl⟩ := (Path.mem_outerVertices_iff π v).1 hv
      rw [Path.level_vertex_succ_of_up m n hi1]
      have := hlev i
      have hm' : (0 : ℤ) < m := by exact_mod_cast hm
      omega
    rw [hset, ← image_level_outerVertices hn hmn hπ, Finset.prod_image]
    · rw [Finset.prod_congr rfl fun v hv => by
        rw [ell_levelSet_eq_kLine hm hmn hπ (hpos v hv).le]]
      have hsplit := Finset.prod_filter_mul_prod_filter_not (outerVertices π)
        (fun v => ∃ w ∈ outerVertices π, level m n v < level m n w)
        (fun v => 1 + a * t⁻¹ ^ kLine m n π v)
      have hvs : vStar m n π = (outerVertices π).filter
          fun v => ∃ w ∈ outerVertices π, level m n v < level m n w := rfl
      rw [← hsplit, ← hvs, mul_comm]
      congr 1
      · have hcard : ((outerVertices π).filter
            fun v => ¬∃ w ∈ outerVertices π, level m n v < level m n w).card = 1 := by
          have h1 := Path.card_vStar_add_one hm hn hmn hπ
          have h2 := Finset.card_filter_add_card_filter_not (s := outerVertices π)
            (fun v => ∃ w ∈ outerVertices π, level m n v < level m n w)
          rw [← hvs] at h2
          omega
        rw [Finset.prod_eq_pow_card (b := 1 + a), hcard, pow_one]
        intro v hv
        rw [Finset.mem_filter] at hv
        have hv' : v ∉ vStar m n π := by
          rw [hvs, Finset.mem_filter]
          exact fun h => hv.2 h.2
        rw [Path.kLine_eq_zero_of_not_mem_vStar hm hn hπ hv.1 hv', pow_zero, mul_one]
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [inv_pow, zpow_neg, zpow_natCast]
    · intro v hv w hw heq
      rw [Finset.mem_coe] at hv hw
      have h1 := hpos v hv
      have h2 := hpos w hw
      have heq' : (level m n v).toNat = (level m n w).toNat := heq
      exact Path.level_injOn_outerVertices hmn hπ hv hw (by omega)
  rw [h1, h2]
  ring

/-- **The recursion of Hogancamp and Mellit as a sum over Dyck paths**, for coprime positive `m`
and `n`: the value of the recursion at `(0^m, 0^n)` is `(1 + a) / (1 - q)` times the sum over the
`(m, n)`-Dyck paths `π` of `q ^ area π * t ^ (h₊ π - (m - 1) (n - 1) / 2)` times the product of
the factors `1 + a * t ^ (-k v)` over the outer vertices `v` of `π` other than the highest one,
`k v` being the number of vertical steps of `π` that the line of slope `n / m` through `v`
crosses. -/
theorem poly_replicate_eq_sum_dyckPaths (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    poly (List.replicate m false) (List.replicate n false) =
      (1 + a) * ((1 - q)⁻¹ * ∑ π ∈ dyckPaths m n, q ^ area m n π *
        t ^ ((hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
          ∏ v ∈ vStar m n π, (1 + a * t ^ (-(kLine m n π v : ℤ)))) := by
  rw [poly_replicate_eq_sum_dyckSets hm hn hmn, ← image_levelSet_dyckPaths hm hn hmn,
    Finset.sum_image (levelSet_injOn hn hmn), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun π hπ => prod_stepWeight_levelSet hm hn hmn hπ

end RationalDyck
