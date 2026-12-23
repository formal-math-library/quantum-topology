/-
The local derivative estimate of Shi: one step of the induction on the order.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.DerivEvolution
import Canon.Lemmas.Riemannian.Surgery.Shi.Pointwise
import Canon.Lemmas.RicciFlow.Continuation.DerivBound

/-!
# Local derivative estimates from cutoffs with barriers

A cutoff `η` in time and space is described at each of its positive values by a smooth function in
the chart that lies below it near the point, in space and, at the point, in earlier times, and
touches it there. So a cutoff built from the distance is allowed, with barriers from curves.

* `Riemannian.Shi.IsBarrierCutoff`: such a cutoff, with `|dχ|² ≤ A χ` and `(∂ - Δ) χ ≤ A` for the
  barriers `χ`.
* `Riemannian.Shi.exists_le_of_lower_bounds`: if `|∇ʲRm|² ≤ B` on the support for `j < k`, then
  `(t - a) η |∇ᵏRm|²` is bounded in terms of `n`, `k`, `B`, `A` and the length of the time interval.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Shi

/-- A function of time that near `t`, at earlier times, is at most its value at `t` has a left
derivative that is not negative. -/
theorem deriv_nonneg_of_le_left {φ : ℝ → ℝ} {a t d : ℝ} (hat : a < t)
    (hd : HasDerivWithinAt φ d (Icc a t) t) (hle : ∀ᶠ r in 𝓝[Icc a t] t, φ r ≤ φ t) : 0 ≤ d := by
  have h := (hd.mono Ico_subset_Icc_self)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have : NeBot (𝓝[Ico a t] t) := by
    rw [nhdsWithin_Ico_eq_nhdsLT hat]
    infer_instance
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin, hle.filter_mono (nhdsWithin_mono t Ico_subset_Icc_self)]
    with r hr hr'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [hr.2])

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A continuous function `η` with values in `[0, 1]` and support in a compact set that has, at
every point and time after `a` where it is positive, a lower barrier `χ` in the preferred chart
with `|dχ|² ≤ A χ` and `(∂ - Δ) χ ≤ A`. -/
structure IsBarrierCutoff (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (a b A : ℝ) (η : ℝ → M → ℝ) : Prop where
  /-- It is continuous in time and point together. -/
  continuousOn : ContinuousOn (Function.uncurry η) (Icc a b ×ˢ univ)
  /-- It is nonnegative. -/
  nonneg : ∀ t ∈ Icc a b, ∀ x, 0 ≤ η t x
  /-- It is at most one. -/
  le_one : ∀ t ∈ Icc a b, ∀ x, η t x ≤ 1
  /-- Its support lies in a compact set. -/
  exists_support : ∃ K : Set M, IsCompact K ∧ ∀ t ∈ Icc a b, ∀ x, x ∉ K → η t x = 0
  /-- The barriers. -/
  exists_barrier : ∀ t ∈ Ioc a b, ∀ x, 0 < η t x →
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (χ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (χ' : ℝ),
      IsOpen V ∧ Global.chartPt x ∈ V ∧ ContDiffOn ℝ ∞ (χ t) V ∧
      χ t (Global.chartPt x) = η t x ∧
      (∀ᶠ z in 𝓝 (Global.chartPt x),
        χ t z ≤ η t ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z)) ∧
      (∀ᶠ r in 𝓝[Icc a t] t, χ r (Global.chartPt x) ≤ η r x) ∧
      HasDerivWithinAt (fun r => χ r (Global.chartPt x)) χ' (Icc a t) t ∧
      Coord.gradInner (Global.chartG (g t) x) (χ t) (χ t) (Global.chartPt x) ≤ A * η t x ∧
      χ' - Coord.lap (Global.chartG (g t) x) (χ t) (Global.chartPt x) ≤ A

/-- The reaction terms of the evolution of the order below the top one. -/
theorem sum_quad_le_of_lower {k : ℕ} (f : ℕ → ℝ) {S : ℝ} (hk : ∀ j ≤ k, √(f j) ≤ S) :
    (∑ i ∈ Finset.range (k + 1), √(f i) * √(f (k - i))) * √(f k) ≤ (k + 1) * S ^ 3 := by
  have hS : 0 ≤ S := (Real.sqrt_nonneg _).trans (hk k le_rfl)
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (S ^ 3) fun i hi => ?_).trans (le_of_eq (by simp))
  rw [Finset.mem_range] at hi
  rw [pow_succ, sq]
  exact mul_le_mul (mul_le_mul (hk i (by omega)) (hk _ (by omega)) (Real.sqrt_nonneg _) hS)
    (hk k le_rfl) (Real.sqrt_nonneg _) (by positivity)

/-- The reaction terms of the evolution of the top order. -/
theorem sum_quad_le_of_top {k : ℕ} (f : ℕ → ℝ) {S : ℝ} (hS : 1 ≤ S)
    (hk : ∀ j ≤ k, √(f j) ≤ S) (h0 : 0 ≤ f (k + 1)) :
    (∑ i ∈ Finset.range (k + 1 + 1), √(f i) * √(f (k + 1 - i))) * √(f (k + 1)) ≤
      (k + 2) * S ^ 2 * (f (k + 1) + 1) := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => quadTerm_le
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) f hS (fun j hj => hk j (Nat.lt_succ_iff.1 hj)) h0
    (Nat.succ_pos k)).trans (le_of_eq ?_)
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The step of Shi's local estimate.** Bounds of `|∇ʲRm|²`, `j ≤ k`, on the support of a cutoff
bound `(t - a) η |∇ᵏ⁺¹Rm|²`, with a constant that depends on `n`, `k`, the bounds and the length
of the interval alone. -/
theorem exists_le_of_lower_bounds (n k : ℕ) {B A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) :
    ∃ C : ℝ, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (a b : ℝ) (η : ℝ → M → ℝ),
      IsRicciFlowOn g (Icc a b) → b - a ≤ τ → IsBarrierCutoff g a b A η →
      (∀ j ≤ k, ∀ t ∈ Icc a b, ∀ x, 0 < η t x → Global.derivSq (g t) j x ≤ B) →
      ∀ t ∈ Icc a b, ∀ x, (t - a) * (η t x * Global.derivSq (g t) (k + 1) x) ≤ C := by
  set B' : ℝ := max B 0 with hB'
  set S : ℝ := √B' + 1 with hSdef
  have hS1 : 1 ≤ S := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  obtain ⟨c₁, hc₁, hkey₁⟩ := Coord.exists_heat_derivSq_le n (k + 1)
  obtain ⟨c₀, hc₀, hkey₀⟩ := Coord.exists_heat_derivSq_le n k
  set c : ℝ := c₁ * ((k + 2) * S ^ 2) + c₀ * ((k + 1) * S ^ 3) with hcdef
  have hc : 0 ≤ c := by positivity
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    Coord.exists_weighted_bound (n := n) (le_max_right B 0) hc hτ
  refine ⟨C₀ * (1 + A), ?_⟩
  intro M _ _ _ g a b η hg hab hη hlow t ht x
  set Λ : ℝ := 8 * B' + 1 with hΛ
  have hB0 : 0 ≤ B' := le_max_right _ _
  set W : ℝ × M → ℝ := fun p => (p.1 - a) * (η p.1 p.2 *
    ((Λ + Global.derivSq (g p.1) k p.2) * Global.derivSq (g p.1) (k + 1) p.2)) with hW
  have hd0 : ∀ j s z, 0 ≤ Global.derivSq (g s) j z := fun j s z => Global.derivSq_nonneg (g s) j z
  have hle : (t - a) * (η t x * Global.derivSq (g t) (k + 1) x) ≤ W (t, x) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hη.nonneg t ht x))
      (sub_nonneg.2 ht.1)
    refine le_mul_of_one_le_left (hd0 _ _ _) ?_
    linarith [hd0 k t x]
  rcases le_or_gt (W (t, x)) (C₀ * (1 + A)) with h | h
  · exact hle.trans h
  exfalso
  obtain ⟨K, hK, hKη⟩ := hη.exists_support
  have hcont : ContinuousOn W (Icc a b ×ˢ univ) :=
    ((continuousOn_fst.sub continuousOn_const).mul (hη.continuousOn.mul
      ((continuousOn_const.add (hg.continuousOn_derivSq k)).mul
        (hg.continuousOn_derivSq (k + 1)))))
  have hxK : x ∈ K := by
    by_contra hx
    simp [hW, hKη t ht x hx] at h
    nlinarith
  obtain ⟨⟨s, z⟩, ⟨hs, hzK⟩, hmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(t, x), ht, hxK⟩ (hcont.mono (prod_mono subset_rfl (subset_univ K)))
  have hglob : ∀ r ∈ Icc a b, ∀ w, W (r, w) ≤ W (s, z) := by
    intro r hr w
    by_cases hw : w ∈ K
    · exact hmax ⟨hr, hw⟩
    · have h1 : W (t, x) ≤ W (s, z) := hmax ⟨ht, hxK⟩
      have h2 : W (r, w) = 0 := by simp [hW, hKη r hr w hw]
      linarith [mul_nonneg hC₀ (add_nonneg zero_le_one hA)]
  have hpos : 0 < W (s, z) :=
    (mul_nonneg hC₀ (add_nonneg zero_le_one hA)).trans_lt (h.trans_le (hglob t ht x))
  have hsa : a < s := by
    rcases hs.1.eq_or_lt with h' | h'
    · simp only at h'
      subst h'
      simp [hW] at hpos
    · exact h'
  have hηz : 0 < η s z := by
    rcases (hη.nonneg s hs z).eq_or_lt with h' | h'
    · simp [hW, ← h'] at hpos
    · exact h'
  obtain ⟨V, χ, χ', hVo, hyV, hχs, hχy, hχspace, hχtime, hχ', hgχ, hheat⟩ :=
    hη.exists_barrier s ⟨hsa, hs.2⟩ z hηz
  set e := chartAt (EuclideanSpace ℝ (Fin n)) z with he
  have hea := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) z
  set y : Coord.Space n := Global.chartPt z with hy'
  have hyT : y ∈ e.target := Global.chartPt_mem z
  have hzy : e.symm y = z := e.left_inv (mem_chart_source _ z)
  set G : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ :=
    chartMetric (g s).inner e with hG
  have hmG : IsMetricOn G e.target := isMetricOn_chartMetric (g s) hea
  set U := e.target ∩ V with hU
  have hmU : IsMetricOn G U :=
    ⟨e.open_target.inter hVo, hmG.contDiffOn.mono inter_subset_left, hmG.symm,
      fun w hw => hmG.pos w hw.1⟩
  set f : ℕ → ℝ → Coord.Space n → ℝ := fun j r w => Coord.derivSq (chartMetric (g r).inner e) j w
  have hfz : ∀ j r, f j r y = Global.derivSq (g r) j z := fun j r => rfl
  have hfe : ∀ j r, ∀ w ∈ e.target, f j r w = Global.derivSq (g r) j (e.symm w) := fun j r w hw => by
    rw [Global.derivSq_eq (g r) hea (e.map_target hw), e.right_inv hw]
  have hfS : ∀ j ≤ k, √(f j s y) ≤ S := fun j hj => by
    have h1 : f j s y ≤ B' := (hlow j hj s hs z hηz).trans (le_max_left _ _)
    linarith [Real.sqrt_le_sqrt h1]
  have hflow := hg.isFlowOn_chart hea
  obtain ⟨f', hf', hle₁⟩ := hkey₁ _ _ _ hflow hg.ordConnected hg.nontrivial s hs y hyT
  obtain ⟨h', hh', hle₀⟩ := hkey₀ _ _ _ hflow hg.ordConnected hg.nontrivial s hs y hyT
  have hnn : ∀ j, 0 ≤ f j s y := fun j => (hfz j s).symm ▸ hd0 j s z
  have hf'' : f' - Coord.lap G (f (k + 1) s) y ≤ -2 * f (k + 2) s y + c * (f (k + 1) s y + 1) := by
    refine hle₁.trans (add_le_add le_rfl ?_)
    have h1 := mul_le_mul_of_nonneg_left (sum_quad_le_of_top (fun j => f j s y) hS1 hfS (hnn _)) hc₁
    rw [← mul_assoc] at h1
    refine le_trans h1 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by linarith [hnn (k + 1)])
  have hh'' : h' - Coord.lap G (f k s) y ≤ -2 * f (k + 1) s y + c := by
    refine hle₀.trans (add_le_add le_rfl ?_)
    have h1 := mul_le_mul_of_nonneg_left (sum_quad_le_of_lower (fun j => f j s y) hfS) hc₀
    rw [← mul_assoc] at h1
    exact h1.trans (le_add_of_nonneg_left (by positivity))
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
  have hval : W (s, z) = (s - a) * (χ s y * ((Λ + f k s y) * f (k + 1) s y)) := by
    simp only [hW, hχy, hfz]
  -- in space
  have hmax' : IsLocalMax (fun w => χ s w * ((Λ + f k s w) * f (k + 1) s w)) y := by
    filter_upwards [hχspace, e.open_target.mem_nhds hyT] with w hw hwT
    have h1 : χ s w * ((Λ + f k s w) * f (k + 1) s w) ≤ η s (e.symm w) *
        ((Λ + Global.derivSq (g s) k (e.symm w)) * Global.derivSq (g s) (k + 1) (e.symm w)) := by
      rw [hfe k s w hwT, hfe (k + 1) s w hwT]
      exact mul_le_mul_of_nonneg_right hw
        (mul_nonneg (by linarith [hd0 k s (e.symm w)]) (hd0 _ _ _))
    have h2 := hglob s hs (e.symm w)
    simp only [hW] at h2
    rw [mul_le_mul_iff_right₀ (sub_pos.2 hsa)] at h2
    rw [hχy, hfz, hfz]
    exact h1.trans h2
  -- in time
  have hrate : 0 ≤ χ s y * ((Λ + f k s y) * f (k + 1) s y) + (s - a) *
      (χ' * ((Λ + f k s y) * f (k + 1) s y) +
        χ s y * (h' * f (k + 1) s y + (Λ + f k s y) * f')) := by
    have hd := ((hasDerivWithinAt_id s (Icc a s)).sub_const a).mul
      (hχ'.mul (((hh'.mono hsub).const_add Λ).mul (hf'.mono hsub)))
    have := deriv_nonneg_of_le_left hsa hd ?_
    · simpa only [id_eq, one_mul, Pi.mul_apply] using this
    filter_upwards [hχtime, self_mem_nhdsWithin] with r hr hrI
    refine le_trans ?_ (le_trans (hglob r (hsub hrI) z) (le_of_eq hval))
    simp only [hW, ← hfz, Pi.mul_apply, id_eq]
    have p0 : 0 ≤ f k r y := (hd0 k r z).trans_eq (hfz k r).symm
    have p1 : 0 ≤ f (k + 1) r y := (hd0 (k + 1) r z).trans_eq (hfz (k + 1) r).symm
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr
      (mul_nonneg (by linarith) p1)) (sub_nonneg.2 hrI.1)
  have hbound := hpoint G U y (χ s) (f (k + 1) s) (f k s) χ' f' h' (f (k + 2) s y) (s - a) A hA
    hmU
    ⟨hyT, hyV⟩ (hχs.mono inter_subset_right)
    ((Coord.contDiffOn_derivSq hmG (k + 1)).mono inter_subset_left)
    ((Coord.contDiffOn_derivSq hmG k).mono inter_subset_left)
    (hnn _) (hnn _) ((hlow k le_rfl s hs z hηz).trans (le_max_left _ _)) (hnn _)
    (Coord.gradInner_derivSq_le hmG hyT (k + 1)) (Coord.gradInner_derivSq_le hmG hyT k)
    hf'' hh'' (hχy ▸ hηz) (hχy ▸ hη.le_one s hs z) (hχy ▸ hgχ) hheat (sub_nonneg.2 hs.1)
    (by linarith [hs.2]) hmax' hrate
  rw [← hval] at hbound
  linarith [hglob t ht x]

end Shi

end Riemannian
