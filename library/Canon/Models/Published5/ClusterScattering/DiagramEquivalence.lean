import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Canon.Models.Published5.ClusterScattering.DiagramConsistency

/-!
# Equivalent scattering diagrams

Two scattering diagrams have the same path-ordered products if and only if their families of wall
functions agree at the general points: a short path through a general point of a hyperplane crosses,
to a given order, only this hyperplane, and its product determines the wall function there.
-/

open Filter Topology Cluster MeasureTheory
open scoped ContDiff

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- To a given order the functions of a family are constant near a general point of a hyperplane. -/
theorem WallFamily.eventually_coeff_eq (F : WallFamily B k) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {x : ι → ℝ} (hnx : x ∈ wallHyperplane n) (hx : IsGeneral x)
    (N : ℕ) : ∀ᶠ y in 𝓝 x, y ∈ wallHyperplane n → IsGeneral y → ∀ j ≤ N,
      PowerSeries.coeff j (F.series n y) = PowerSeries.coeff j (F.series n x) := by
  classical
  obtain ⟨S, hS⟩ := F.finite_cones n hn N
  have h1 := hx.eventually_nonneg (ne_zero_of_gcd_eq_one hn) hnx
    (S := S.filter fun a => 0 ≤ intPairing a x) fun a ha => (Finset.mem_filter.1 ha).2
  have h2 : ∀ᶠ y in 𝓝 x, ∀ a ∈ S.filter fun a => ¬ 0 ≤ intPairing a x, intPairing a y < 0 :=
    (eventually_all_finset _).2 fun a ha =>
      (continuous_intPairing a).continuousAt.eventually_lt_const
        (not_le.1 (Finset.mem_filter.1 ha).2)
  filter_upwards [h1, h2] with y hy hy' hny hgy
  refine hS y hny x hnx hgy hx fun a ha => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h3
    exact (hy' a (Finset.mem_filter.2 ⟨ha, h3⟩)).not_ge h
  · exact hy hny a (Finset.mem_filter.2 ⟨ha, h⟩)

/-- **Short paths through a hyperplane.**  Near a general point `x` of the hyperplane `n ^⊥` there
is a generic path that crosses to a given order only this hyperplane, once and towards its positive
side. -/
theorem exists_isGenericPath_short {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hnx : x ∈ wallHyperplane n) (hx : IsGeneral x) (N : ℕ) {P : (ι → ℝ) → Prop}
    (hP : ∀ᶠ y in 𝓝 x, P y) : ∃ (γ : ℝ → ι → ℝ) (τ : ℝ), IsGenericPath (rationalHyperplanes ι) γ ∧
      (0 < τ ∧ τ < 1) ∧ (γ τ ∈ wallHyperplane n ∧ P (γ τ)) ∧
      0 < intPairing (wallNormal n) (deriv γ τ) ∧ ∀ t : ℝ, 0 < t → t < 1 → ∀ n' : ex →₀ ℕ,
        Finset.univ.gcd n' = 1 → n'.degree ≤ N → γ t ∈ wallHyperplane n' → n' = n ∧ t = τ := by
  set v : ι → ℝ := Int.cast ∘ wallNormal n with hv
  have hD : 0 < intPairing (wallNormal n) v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ?_
    exact wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)
      (funext fun i => by simpa [hv] using congrFun (dotProduct_self_eq_zero.1 h.symm) i)
  have hU : ∀ᶠ y in 𝓝 x, P y ∧ ∀ n' ∈ {n' : ex →₀ ℕ | n'.degree ≤ N}, Finset.univ.gcd n' = 1 →
      y ∈ wallHyperplane n' → n' = n := by
    refine hP.and ((eventually_all_finite (Finsupp.finite_of_degree_le N)).2 fun n' _ => ?_)
    by_cases h : Finset.univ.gcd n' = 1 ∧ n' ≠ n
    · have h1 : intPairing (wallNormal n') x ≠ 0 := fun h1 => h.2 (hx.eq_of_mem h.1 hn h1 hnx)
      filter_upwards [(continuous_intPairing (wallNormal n')).continuousAt.eventually_ne h1]
        with y hy _ h2
      exact absurd h2 hy
    · exact Eventually.of_forall fun y h1 _ => not_not.1 fun h2 => h ⟨h1, h2⟩
  have hcont : Continuous fun p : ℝ × (ι → ℝ) => x + p.1 • v + p.2 := by fun_prop
  have hW := (hcont.tendsto' (0, 0) x (by simp)).eventually hU
  rw [nhds_prod_eq, eventually_prod_iff] at hW
  obtain ⟨p, hp, q, hq, hpq⟩ := hW
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hp
  set w := δ • v with hw
  have hE : 0 < intPairing (wallNormal n) w := by
    rw [hw, intPairing_smul_right]
    exact mul_pos hδ hD
  set γ : ℝ → ι → ℝ := fun t => x + (t - 1 / 2) • w with hγ
  have hγd : ∀ t, HasDerivAt γ w t := fun t =>
    ((((hasDerivAt_id t).sub_const (1 / 2)).smul_const w).const_add x).congr_deriv (one_smul _ _)
  have hγs : ContDiff ℝ ∞ γ := by
    rw [hγ]
    fun_prop
  have hsmall : ∀ᶠ c : ι → ℝ in 𝓝 0,
      |intPairing (wallNormal n) c| < intPairing (wallNormal n) w / 2 :=
    (continuous_intPairing (wallNormal n)).abs.continuousAt.eventually_lt_const (by
      simpa [intPairing_zero_right] using hE)
  obtain ⟨c, hc, hqc, hcs⟩ := (Measure.dense_of_ae (ae_isGenericPath_add hγs fun t _ h => by
    rw [(hγd t).deriv] at h
    rw [h, intPairing_zero_right] at hE
    exact hE.false)).inter_nhds_nonempty (hq.and hsmall)
  rw [abs_lt] at hcs
  have hval : ∀ t, intPairing (wallNormal n) (γ t + c) =
      (t - 1 / 2) * intPairing (wallNormal n) w + intPairing (wallNormal n) c := fun t => by
    rw [intPairing_add_right, hγ, intPairing_add_right, intPairing_smul_right,
      show intPairing (wallNormal n) x = 0 from hnx, zero_add]
  set τ := 1 / 2 - intPairing (wallNormal n) c / intPairing (wallNormal n) w with hτ
  have hzero : ∀ t, γ t + c ∈ wallHyperplane n ↔ t = τ := fun t => by
    change intPairing (wallNormal n) (γ t + c) = 0 ↔ _
    rw [hval, hτ]
    constructor
    · intro h
      field_simp
      linarith
    · rintro rfl
      field_simp
      ring
  have hτ01 : 0 < τ ∧ τ < 1 := by
    have h1 : |intPairing (wallNormal n) c / intPairing (wallNormal n) w| < 1 / 2 := by
      rw [abs_div, abs_of_pos hE, div_lt_iff₀ hE, abs_lt]
      constructor <;> linarith
    rw [abs_lt] at h1
    constructor <;> linarith
  have hU' : ∀ t : ℝ, 0 < t → t < 1 → P (γ t + c) ∧ ∀ n' ∈ {n' : ex →₀ ℕ | n'.degree ≤ N},
      Finset.univ.gcd n' = 1 → γ t + c ∈ wallHyperplane n' → n' = n := fun t h0 h1 => by
    have h2 := hpq (hδp (y := (t - 1 / 2) * δ) ?_) hqc
    · simpa only [hγ, hw, smul_smul] using h2
    · rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ]
      refine mul_lt_of_lt_one_left hδ ?_
      rw [abs_lt]
      constructor <;> linarith
  refine ⟨fun t => γ t + c, τ, hc, hτ01, ⟨(hzero τ).2 rfl, (hU' τ hτ01.1 hτ01.2).1⟩, ?_,
    fun t h0 h1 n' hn' hN h => ?_⟩
  · rw [deriv_add_const, (hγd τ).deriv]
    exact hE
  · obtain rfl := (hU' t h0 h1).2 n' hN hn' h
    exact ⟨rfl, (hzero t).1 h⟩

/-- Across a wall towards its positive side, the image of a monomial of height `-1` has the
coefficients of the wall function. -/
theorem coeff_crossing_of_wallHeight_eq_neg_one [DecidableEq ι] (W : Wall B k) (q : kˣ)
    {m : ι → ℤ} (hm : wallHeight W.normal m = -1) (j : ℕ) :
    MvPowerSeries.coeff (j • W.normal) (W.crossing q 1 m) = PowerSeries.coeff j W.series := by
  have h : wallFactor q W.series (-1) = PowerSeries.rescale (q : k) W.series := by
    simp [wallFactor]
  rw [W.coeff_crossing_nsmul, hm, crossingSeries, if_neg (by decide), h, PowerSeries.coeff_rescale,
    ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_neg_one, zpow_neg, zpow_natCast,
    inv_mul_cancel, Units.val_one, one_mul]

/-- **Equivalence of scattering diagrams.**  Two scattering diagrams have the same path-ordered
products if and only if their families of wall functions agree at the general points. -/
theorem forall_coeff_eq_iff_diagramSeries_eq [DecidableEq ι] (hB : ∀ i j : ex, B i j = -B j i)
    (hI : Function.Injective B.mulVec) (𝔇 𝔇' : ScatteringDiagram B k) (q : kˣ) :
    (∀ γ : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇'.IsAdmissiblePath γ →
      ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)), 𝔇.IsCrossingList γ ν.degree l →
        𝔇'.IsCrossingList γ ν.degree l' → ∀ m : ι → ℤ,
          MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) =
            MvPowerSeries.coeff ν (pathOrderedProduct q γ l' m)) ↔
      ∀ (n : ex →₀ ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGeneral x → x ∈ wallHyperplane n →
        diagramSeries 𝔇 n x = diagramSeries 𝔇' n x := by
  constructor
  · intro h n x hn hx hnx
    ext j
    rcases j.eq_zero_or_pos with rfl | hj
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact ((diagramFamily hB hI 𝔇).series_constantCoeff n x).trans
        ((diagramFamily hB hI 𝔇').series_constantCoeff n x).symm
    obtain ⟨γ, τ, hγ, ⟨h0, h1⟩, ⟨hτ, he, he'⟩, hpos, hcross⟩ := exists_isGenericPath_short hn hnx hx
      (j • n).degree (((diagramFamily hB hI 𝔇).eventually_coeff_eq hn hnx hx j).and
        ((diagramFamily hB hI 𝔇').eventually_coeff_eq hn hnx hx j))
    have hL : ∀ F : WallFamily B k,
        F.IsCrossingList γ (j • n).degree [(τ, F.wall n hn (γ τ))] := fun F => by
      refine ⟨List.pairwise_singleton _ _, fun a => ?_⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨h0, h1, n, hn, ?_, hτ, rfl⟩
        rw [map_nsmul, smul_eq_mul]
        exact Nat.le_mul_of_pos_left _ hj
      · rintro ⟨ha0, ha1, n', hn', hN, hx', ha⟩
        obtain ⟨rfl, ht⟩ := hcross a.1 ha0 ha1 n' hn' hN hx'
        exact Prod.ext ht (ht ▸ ha)
    obtain ⟨m, hm⟩ := exists_wallHeight_eq_one (ι := ι) hn
    have hm' : wallHeight n (-m) = -1 := by
      rw [wallHeight, neg_dotProduct]
      exact congrArg Neg.neg hm
    have hcoeff : ∀ F : WallFamily B k, MvPowerSeries.coeff (j • n)
        (pathOrderedProduct q γ [(τ, F.wall n hn (γ τ))] (-m)) =
          PowerSeries.coeff j (F.series n (γ τ)) := fun F => by
      rw [pathOrderedProduct_cons, pathOrderedProduct_nil, crossingComp_one_left]
      change MvPowerSeries.coeff _ ((F.wall n hn (γ τ)).crossing q
        (SignType.sign (intPairing (wallNormal n) (deriv γ τ))) _) = _
      rw [sign_pos hpos]
      exact coeff_crossing_of_wallHeight_eq_neg_one (F.wall n hn (γ τ)) q hm' j
    obtain ⟨l, hl⟩ := exists_isCrossingList_diagram 𝔇 (j • n).degree hγ
    obtain ⟨l', hl'⟩ := exists_isCrossingList_diagram 𝔇' (j • n).degree hγ
    have h2 := h γ (hγ.isAdmissiblePath 𝔇) (hγ.isAdmissiblePath 𝔇') (j • n) l l' hl hl' (-m)
    rw [agreeTo_pathOrderedProduct hB hI 𝔇 q hγ hl (hL _) _ _ le_rfl,
      agreeTo_pathOrderedProduct hB hI 𝔇' q hγ hl' (hL _) _ _ le_rfl, hcoeff, hcoeff] at h2
    have hg := hγ.isGeneral τ ⟨h0.le, h1.le⟩
    exact (he hτ hg j le_rfl).symm.trans (h2.trans (he' hτ hg j le_rfl))
  · intro h γ hγ hγ' ν l l' hl hl' m
    obtain ⟨c, hc, ⟨l₁, hl₁, he₁⟩, ⟨l₂, hl₂, he₂⟩⟩ := (Measure.dense_of_ae
      (ae_isGenericPath_add hγ.1 hγ.2.1)).inter_nhds_nonempty
        ((eventually_exists_isCrossingList hγ hl q).and
          (eventually_exists_isCrossingList hγ' hl' q))
    obtain ⟨L, hL⟩ := hc.exists_isCrossingList (diagramFamily hB hI 𝔇) ν.degree
    rw [← he₁, ← he₂, agreeTo_pathOrderedProduct hB hI 𝔇 q hc hl₁ hL m ν le_rfl,
      agreeTo_pathOrderedProduct hB hI 𝔇' q hc hl₂ (hL.congr h hc) m ν le_rfl]

end Published5.Scattering
