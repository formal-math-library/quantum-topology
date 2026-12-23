/-
Truncated expansions of the moved modes and their products.
-/
import Canon.Lemmas.TopologicalRecursion.LinearLoopEquation
import Canon.Lemmas.TopologicalRecursion.Local.LoopSolution

/-!
# Expansions of the moved modes

In a square root coordinate `ζ` the mode `i` moved by `R` has the even expansion
`∑ m, r m modeNum (i - m) ζ ^ (2 (m - i) - 2)`.  A function approximates it to the order `L` when
the difference is `ζ ^ L` times an analytic germ.  The product of two of them is, up to a germ that
vanishes at `0`, the sum over the levels `j` of `pairCoeff r j i i' ζ ^ (- 2 j)`.

## Main definitions

* `TopologicalRecursion.Local.modePoly`, `TopologicalRecursion.Local.IsApprox`.

## Main results

* `TopologicalRecursion.Local.vanishesAt_modePoly_mul`: the product of two moved modes.
* `TopologicalRecursion.Local.IsApprox.vanishesAt_mul_sub`: the product of two approximations.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Filter
open scoped Topology

/-- The expansion of the moved mode `i`, truncated after `L` steps. -/
def modePoly (r : ℕ → ℂ) (L : ℕ) (i : ℤ) (ζ : ℂ) : ℂ :=
  ∑ m ∈ Finset.range L, r m * modeNum (i - m) * ζ ^ (2 * ((m : ℤ) - i) - 2)

/-- The function `f` is `P` up to `ζ ^ L` times an analytic germ. -/
def IsApprox (L : ℕ) (f P : ℂ → ℂ) : Prop :=
  ∃ h, AnalyticAt ℂ h 0 ∧ f =ᶠ[𝓝[≠] 0] fun ζ => P ζ + ζ ^ L * h ζ

variable {L : ℕ} {f f' P P' : ℂ → ℂ}

theorem IsApprox.refl (L : ℕ) (P : ℂ → ℂ) : IsApprox L P P :=
  ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ζ => by simp⟩

theorem IsApprox.congr (h : IsApprox L f P) (he : f =ᶠ[𝓝[≠] 0] f') : IsApprox L f' P :=
  let ⟨g, hg, e⟩ := h
  ⟨g, hg, he.symm.trans e⟩

theorem IsApprox.add (h : IsApprox L f P) (h' : IsApprox L f' P') :
    IsApprox L (fun ζ => f ζ + f' ζ) fun ζ => P ζ + P' ζ := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  refine ⟨fun ζ => g ζ + g' ζ, hg.fun_add hg', ?_⟩
  filter_upwards [e, e'] with ζ a b
  rw [a, b]
  ring

theorem IsApprox.const_mul (h : IsApprox L f P) (c : ℂ) :
    IsApprox L (fun ζ => c * f ζ) fun ζ => c * P ζ := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨fun ζ => c * g ζ, analyticAt_const.fun_mul hg, ?_⟩
  filter_upwards [e] with ζ a
  rw [a]
  ring

theorem IsApprox.sum {ι : Type*} (s : Finset ι) {F G : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, IsApprox L (F i) (G i)) :
    IsApprox L (fun ζ => ∑ i ∈ s, F i ζ) fun ζ => ∑ i ∈ s, G i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsApprox.refl L fun _ => 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Products of approximations agree up to a germ that vanishes at `0`. -/
theorem IsApprox.vanishesAt_mul_sub (h : IsApprox L f P) (h' : IsApprox L f' P') {M : ℕ}
    (hML : M < L) (hP : ∃ q, AnalyticAt ℂ q 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ M * P ζ = q ζ)
    (hP' : ∃ q, AnalyticAt ℂ q 0 ∧ ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ M * P' ζ = q ζ) :
    VanishesAt (fun ζ => f ζ * f' ζ - P ζ * P' ζ) 0 := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨q, hq, eq⟩ := hP
  obtain ⟨q', hq', eq'⟩ := hP'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hML
  refine ⟨fun ζ => ζ ^ (d + 1) * (q ζ * g' ζ + q' ζ * g ζ) +
    ζ ^ (M + d + 1 + (M + d + 1)) * (g ζ * g' ζ), ?_, by simp, ?_⟩
  · exact ((analyticAt_id.pow (d + 1)).fun_mul ((hq.fun_mul hg').fun_add (hq'.fun_mul hg))).fun_add
      ((analyticAt_id.pow _).fun_mul (hg.fun_mul hg'))
  · filter_upwards [e, e', eq, eq'] with ζ a b c d'
    rw [a, b, ← c, ← d']
    ring

/-- The pole of a truncated mode has order at most `2 i + 2`. -/
theorem analyticAt_pow_mul_modePoly (r : ℕ → ℂ) (L : ℕ) {i : ℤ} {M : ℕ}
    (hM : 2 * i + 2 ≤ M) : ∃ h, AnalyticAt ℂ h 0 ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ζ ^ M * modePoly r L i ζ = h ζ := by
  refine ⟨fun ζ => ∑ m ∈ Finset.range L,
    r m * modeNum (i - m) * ζ ^ (2 * ((m : ℤ) - i) - 2 + M).toNat,
    Finset.analyticAt_fun_sum _ fun m _ => analyticAt_const.fun_mul (analyticAt_id.pow _), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
  rw [modePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← zpow_natCast ζ (2 * ((m : ℤ) - i) - 2 + M).toNat, Int.toNat_of_nonneg (by omega),
    zpow_add₀ hζ, zpow_natCast]
  ring

theorem vanishesAt_zpow {k : ℤ} (hk : 0 < k) (c : ℂ) :
    VanishesAt (fun ζ => c * ζ ^ k) 0 := by
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = (p + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
  exact ⟨fun ζ => c * ζ ^ (p + 1), analyticAt_const.fun_mul (analyticAt_id.pow _), by simp,
    Eventually.of_forall fun ζ => by simp only [zpow_natCast]⟩

/-- **The product of two moved modes**, modulo germs that vanish at `0`. -/
theorem vanishesAt_modePoly_mul (r : ℕ → ℂ) {L J : ℕ} {i i' : ℤ} (hL : i + i' + 2 < L)
    (hJ : i + i' + 2 < J) :
    VanishesAt (fun ζ => modePoly r L i ζ * modePoly r L i' ζ -
      ∑ j ∈ Finset.range J, pairCoeff r j i i' * ζ ^ (-2 * (j : ℤ))) 0 := by
  classical
  set e : ℕ × ℕ → ℤ := fun p => i + i' + 2 - (p.1 + p.2) with he
  set c : ℕ × ℕ → ℂ := fun p =>
    r p.1 * modeNum (i - p.1) * (r p.2 * modeNum (i' - p.2)) with hc
  set box := Finset.range L ×ˢ Finset.range L with hbox
  have hsplit : ∀ ζ : ℂ, ζ ≠ 0 → modePoly r L i ζ * modePoly r L i' ζ =
      ∑ p ∈ box, c p * ζ ^ (-2 * e p) := by
    intro ζ hζ
    rw [modePoly, modePoly, Finset.sum_mul_sum, hbox, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [show -2 * e (m, m') = (2 * ((m : ℤ) - i) - 2) + (2 * ((m' : ℤ) - i') - 2) by
      simp only [he]; ring, zpow_add₀ hζ]
    simp only [hc]
    ring
  have hlevel : ∀ j ∈ Finset.range J, pairCoeff r j i i' =
      ∑ p ∈ box with e p = (j : ℤ), c p := by
    intro j hj
    rw [pairCoeff]
    split_ifs with h
    · rw [levelCoeff]
      refine Finset.sum_bij' (fun m _ => (m, (i + i' + 2 - j).toNat - m)) (fun p _ => p.1)
        ?_ ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, hbox, Finset.mem_product, Finset.mem_range, he] at hm ⊢
        refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
      · intro p hp
        simp only [Finset.mem_filter, hbox, Finset.mem_product, Finset.mem_range, he] at hp ⊢
        omega
      · intro m hm
        rfl
      · intro p hp
        simp only [Finset.mem_filter, hbox, Finset.mem_product, Finset.mem_range, he] at hp
        refine Prod.ext rfl ?_
        simp only
        omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        simp only [hc]
        rw [show (j : ℤ) + ((i + i' + 2 - j).toNat : ℕ) - 2 - i = i' by omega]
        ring
    · symm
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, he] at hp
      exfalso
      omega
  have hrest : VanishesAt (fun ζ => ∑ p ∈ box with e p < 0, c p * ζ ^ (-2 * e p)) 0 :=
    VanishesAt.sum _ fun p hp => vanishesAt_zpow
      (by have := (Finset.mem_filter.1 hp).2; omega) (c p)
  refine hrest.congr ?_
  filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ 0)
  rw [hsplit ζ hζ, ← Finset.sum_filter_add_sum_filter_not box (fun p => e p < 0),
    eq_sub_iff_add_eq, add_right_inj]
  rw [Finset.sum_congr rfl fun j hj => by rw [hlevel j hj, Finset.sum_mul]]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun q _ => q.2) (fun p _ => (⟨(e p).toNat, p⟩ : (_ : ℕ) × (ℕ × ℕ)))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter] at hq ⊢
    exact ⟨hq.2.1, by omega⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, not_lt] at hp ⊢
    refine ⟨?_, hp.1, by omega⟩
    simp only [he] at hp ⊢
    omega
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter] at hq
    simp [hq.2.2]
  · intro p hp
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter] at hq
    rw [hq.2.2]

end TopologicalRecursion.Local
