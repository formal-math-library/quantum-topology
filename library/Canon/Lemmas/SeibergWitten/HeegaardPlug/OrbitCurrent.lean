/-
Currents that are sums of trajectories.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentFlow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VanishingCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle

/-!
# Sums of trajectories

The integral of one-forms along a line from a zero of the field to a zero, or along a closed orbit,
has the multiplicity one on this trajectory and zero off it. An invariant functional with the
multiplicities of a sum of such trajectories is equal to the sum, and its energy is the sum of
their lengths.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.IsOrbit`: trajectories that are invariant currents.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsTrajectory.isOrbit_univ`: lines from zero to zero.
* `SeibergWitten.HeegaardPlug.ExactField.IsTrajectory.isOrbit_Ioc`: closed orbits.
* `SeibergWitten.HeegaardPlug.ExactField.IsInvariant.eq_sum`: sums of trajectories.
* `SeibergWitten.HeegaardPlug.ExactField.IsCurrent.eq_sum_integral`: their energy.
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

private theorem mem_of_dotProduct_ne_zero {M : Type*} [TopologicalSpace M] {U : Set M}
    {η v : M → Fin 3 → ℝ} {x : M} (hη : tsupport η ⊆ U) (hx : η x ⬝ᵥ v x ≠ 0) : x ∈ U :=
  hη (subset_tsupport η fun h => hx (by rw [h, zero_dotProduct]))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}
  {Λ Λ' : (M → Fin 3 → ℝ) → ℝ} {γ γ' : ℝ → M} {m : ℕ} {x y z : M}

/-- There is a trajectory through each point of a closed manifold. -/
theorem exists_isTrajectory [T2Space M] [CompactSpace M] (G : ExactField o) (x : M) :
    ∃ γ, G.IsTrajectory γ ∧ γ 0 = x := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨γ, h, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
    (G.contMDiff_vector.of_le (by norm_num)) x
  exact ⟨γ, hγ, h⟩

/-- Trajectories through one point are equal, up to a shift of the time. -/
theorem IsTrajectory.eq_of_eq [T2Space M] (hγ : G.IsTrajectory γ) (hγ' : G.IsTrajectory γ')
    {s s' : ℝ} (h : γ s = γ' s') (t : ℝ) : γ (t + s) = γ' (t + s') := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  exact congrFun (isMIntegralCurve_eq_of_contMDiff (t₀ := 0)
    (fun _ => BoundarylessManifold.isInteriorPoint) (G.contMDiff_vector.of_le (by norm_num))
      (hγ.comp_add s) (hγ'.comp_add s') (by simpa)) t

/-- A trajectory that tends to a zero is injective. -/
theorem IsTrajectory.injective [T2Space M] (hγ : G.IsTrajectory γ) (hz : Tendsto γ atTop (𝓝 z))
    (hz0 : G.field z = 0) (h0 : G.field (γ 0) ≠ 0) : Function.Injective γ := by
  by_contra h
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  obtain ⟨T, hT, h⟩ := exists_pos_forall_eq_iff_of_isMIntegralCurve hγ
    (G.contMDiff_vector.of_le (by norm_num)) (fun h1 => h0 <| by
      simpa [h1] using (G.coord_vector (γ 0) (G.field (γ 0))).symm) h
  have h1 : Tendsto (fun n : ℕ => γ (n * T)) atTop (𝓝 z) :=
    hz.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  rw [← tendsto_nhds_unique (tendsto_const_nhds.congr fun n : ℕ =>
    (h 0 (n * T)).2 ⟨-n, by simp⟩) h1] at hz0
  exact h0 hz0

/-- A line from zero to zero does not return to its points. -/
private theorem IsTrajectory.exists_notMem [T2Space M] (hγ : G.IsTrajectory γ)
    (hy : Tendsto γ atBot (𝓝 y)) (hz : Tendsto γ atTop (𝓝 z)) {T : Set ℝ} (hT : IsClosed T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hx : x ∉ γ '' T) : ∃ U ∈ 𝓝 x, ∀ t ∈ T, γ t ∉ U := by
  obtain ⟨U, V, hU, hV, h1⟩ := t2_separation_nhds hxy
  obtain ⟨U', V', hU', hV', h2⟩ := t2_separation_nhds hxz
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hy.eventually hV)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hz.eventually hV')
  have hK : IsClosed (γ '' (Icc a b ∩ T)) := ((isCompact_Icc.inter_right hT).image
    hγ.continuous).isClosed
  refine ⟨U ∩ U' ∩ (γ '' (Icc a b ∩ T))ᶜ, inter_mem (inter_mem hU hU') (hK.isOpen_compl.mem_nhds
    fun h => hx (image_mono inter_subset_right h)), fun t ht h => ?_⟩
  rcases le_total t a with h3 | h3
  · exact disjoint_left.1 h1 h.1.1 (ha t h3)
  rcases le_total b t with h4 | h4
  · exact disjoint_left.1 h2 h.1.2 (hb t h4)
  · exact h.2 ⟨t, ⟨⟨h3, h4⟩, ht⟩, rfl⟩

variable (G) in
open Classical in
/-- The trajectory `γ` has no zeros. The integral of one-forms along it, over the times in `D`, is
carried along by the flow, and it has the multiplicity one on the trajectory and zero off it. -/
structure IsOrbit (D : Set ℝ) (γ : ℝ → M) : Prop where
  isTrajectory : G.IsTrajectory γ
  field_ne_zero : G.field (γ 0) ≠ 0
  isInvariant : G.IsInvariant fun η => ∫ t in D, η (γ t) ⬝ᵥ G.field (γ t)
  integrableOn {η : M → Fin 3 → ℝ} (hη : G.IsTestForm η) :
    IntegrableOn (fun t => η (γ t) ⬝ᵥ G.field (γ t)) D
  hasMultiplicity {x : M} (hx : G.field x ≠ 0) : G.HasMultiplicity
    (fun η => ∫ t in D, η (γ t) ⬝ᵥ G.field (γ t)) (if x ∈ range γ then 1 else 0) x

/-- **Lines from zero to zero.** -/
theorem IsTrajectory.isOrbit_univ [T2Space M] (hγ : G.IsTrajectory γ) (h0 : G.field (γ 0) ≠ 0)
    (hy : Tendsto γ atBot (𝓝 y)) (hz : Tendsto γ atTop (𝓝 z)) (hy0 : G.field y = 0)
    (hz0 : G.field z = 0) : G.IsOrbit univ γ := by
  refine ⟨hγ, h0, ?_, fun hη => (hη.integrable hγ hy hz hy0 hz0).integrableOn, fun {x} hx => ?_⟩
  · simpa using (isInvariant_integral hγ hy hz hy0 hz0).1
  rw [Measure.restrict_univ]
  have hxy : x ≠ y := fun h => hx (h ▸ hy0)
  have hxz : x ≠ z := fun h => hx (h ▸ hz0)
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    intro γ' hγ' h'
    have h1 (t : ℝ) : γ' t = γ (t + s) := by simpa using hγ'.eq_of_eq hγ h' t
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨U, hU, h2⟩ := hγ.exists_notMem hy hz (T := (Ioo (s - δ) (s + δ))ᶜ)
      isOpen_Ioo.isClosed_compl hxy hxz (by
        rintro ⟨t, ht, h⟩
        rw [hγ.injective hz hz0 h0 h] at ht
        exact ht ⟨by linarith [mem_Ioi.1 hδ], by linarith [mem_Ioi.1 hδ]⟩)
    refine ⟨U, hU, fun η hη hηU => ?_⟩
    simp only [h1, Nat.cast_one, one_mul]
    rw [intervalIntegral.integral_eq_integral_of_support_subset,
      integral_add_right_eq_self fun t => η (γ t) ⬝ᵥ G.field (γ t)]
    intro t ht
    by_contra h3
    exact h2 (t + s) (fun h => h3 ⟨by linarith [h.1], by linarith [h.2]⟩)
      (mem_of_dotProduct_ne_zero hηU ht)
  · obtain ⟨U, hU, h2⟩ := hγ.exists_notMem hy hz isClosed_univ hxy hxz (by rwa [image_univ])
    refine VanishesAt.hasMultiplicity_zero ⟨U, hU, fun η hη hηU => integral_eq_zero_of_ae
      (Eventually.of_forall fun t => ?_)⟩
    by_contra h3
    exact h2 t (mem_univ t) (mem_of_dotProduct_ne_zero hηU h3)

/-- **Closed orbits.** -/
theorem IsTrajectory.isOrbit_Ioc [T2Space M] {T : ℝ} (hγ : G.IsTrajectory γ)
    (h0 : G.field (γ 0) ≠ 0) (hT : 0 < T) (h : ∀ s t, γ s = γ t ↔ ∃ k : ℤ, t = s + k * T) :
    G.IsOrbit (Ioc 0 T) γ := by
  refine ⟨hγ, h0, ?_, fun hη => ((hγ.continuous_dotProduct hη.contMDiff).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self, fun {x} hx => ?_⟩
  · simpa only [intervalIntegral.integral_of_le hT.le] using
      (isInvariant_intervalIntegral hγ ((h 0 T).2 ⟨1, by simp⟩).symm).1
  simp only [← intervalIntegral.integral_of_le hT.le]
  have hp : Function.Periodic γ T := fun t => ((h t (t + T)).2 ⟨1, by simp⟩).symm
  split_ifs with hx
  · obtain ⟨s, rfl⟩ := hx
    intro γ' hγ' h'
    have h1 (t : ℝ) : γ' t = γ (t + s) := by simpa using hγ'.eq_of_eq hγ h' t
    filter_upwards [Ioo_mem_nhdsGT (half_pos hT)] with δ hδ
    have hK : IsClosed (γ '' (Icc (s - T / 2) (s + T / 2) ∩ (Ioo (s - δ) (s + δ))ᶜ)) :=
      ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image hγ.continuous).isClosed
    refine ⟨_, hK.isOpen_compl.mem_nhds ?_, fun η hη hηU => ?_⟩
    · rintro ⟨t, ⟨⟨h2, h3⟩, h4⟩, h5⟩
      obtain ⟨k, rfl⟩ := (h s t).1 h5.symm
      have h6 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      have h7 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
      exact h4 (by simp [h7, hδ.1])
    · have hf : Function.Periodic (fun t => η (γ t) ⬝ᵥ G.field (γ t)) T := fun t => by
        simp only [hp t]
      have h2 := hf.intervalIntegral_add_eq 0 (s - T / 2)
      rw [zero_add] at h2
      simp only [h1, Nat.cast_one, one_mul]
      rw [h2, intervalIntegral.integral_comp_add_right fun t => η (γ t) ⬝ᵥ G.field (γ t),
        intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
          (by linarith [hδ.1])]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
        (Ioc_subset_Ioc (by linarith [hδ.2]) (by linarith [hδ.2])) fun t ht => ?_
      by_contra h3
      exact mem_of_dotProduct_ne_zero hηU h3 ⟨t, ⟨⟨ht.1.1.le, by linarith [ht.1.2]⟩,
        fun h => ht.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩, rfl⟩
  · have hK : IsClosed (range γ) := by
      rw [← hp.image_Icc hT 0]
      exact (isCompact_Icc.image hγ.continuous).isClosed
    refine VanishesAt.hasMultiplicity_zero ⟨_, hK.isOpen_compl.mem_nhds hx, fun η hη hηU =>
      intervalIntegral.integral_zero_ae (Eventually.of_forall fun t _ => ?_)⟩
    by_contra h3
    exact mem_of_dotProduct_ne_zero hηU h3 (mem_range_self t)

/-- Two functionals with the same multiplicity at `x` agree near `x`. -/
private theorem HasMultiplicity.vanishesAt_sub [T2Space M] [CompactSpace M]
    (h : G.HasMultiplicity Λ m x) (h' : G.HasMultiplicity Λ' m x) : G.VanishesAt (Λ - Λ') x := by
  obtain ⟨γ, hγ, h0⟩ := G.exists_isTrajectory x
  obtain ⟨δ, ⟨U, hU, h1⟩, U', hU', h2⟩ := ((h γ hγ h0).and (h' γ hγ h0)).exists
  exact ⟨U ∩ U', inter_mem hU hU', fun η hη hηU => sub_eq_zero.2 <|
    (h1 η hη (hηU.trans inter_subset_left)).trans (h2 η hη (hηU.trans inter_subset_right)).symm⟩

/-- A functional vanishes where its multiplicity is zero. -/
theorem HasMultiplicity.vanishesAt [T2Space M] [CompactSpace M] (h : G.HasMultiplicity Λ 0 x) :
    G.VanishesAt Λ x := by
  obtain ⟨γ, hγ, h0⟩ := G.exists_isTrajectory x
  obtain ⟨δ, U, hU, h1⟩ := (h γ hγ h0).exists
  exact ⟨U, hU, fun η hη hηU => by simpa using h1 η hη hηU⟩

/-- Transport along trajectories, from any time to any other. -/
theorem IsInvariant.vanishesAt_apply [T2Space M] [CompactSpace M] (h : G.IsInvariant Λ)
    (hγ : G.IsTrajectory γ) {s : ℝ} (h1 : G.VanishesAt Λ (γ s)) (t : ℝ) : G.VanishesAt Λ (γ t) := by
  simpa using h.vanishesAt (hγ.comp_add s) (by simpa) (t - s)

variable {J : Type*} [Fintype J] {n : J → ℕ} {D : J → Set ℝ} {c : J → ℝ → M}

/-- Multiplicities of sums. -/
theorem HasMultiplicity.sum {m : J → ℕ} {Λ : J → (M → Fin 3 → ℝ) → ℝ}
    (h : ∀ j, G.HasMultiplicity (Λ j) (m j) x) :
    G.HasMultiplicity (fun η => ∑ j, n j * Λ j η) (∑ j, n j * m j) x := fun γ hγ h0 => by
  filter_upwards [eventually_all.2 fun j => h j γ hγ h0] with δ hδ
  choose U hU h1 using hδ
  refine ⟨⋂ j, U j, iInter_mem.2 hU, fun η hη hηU => ?_⟩
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [h1 j η hη (hηU.trans (iInter_subset U j)), mul_assoc]

open Classical in
/-- **Sums of trajectories.** If an invariant functional has the multiplicities of a sum of
trajectories, at one point of each trajectory, then it is equal to this sum. -/
theorem IsInvariant.eq_sum [T2Space M] [CompactSpace M] (h : G.IsInvariant Λ)
    (hc : ∀ j, G.IsOrbit (D j) (c j)) (hm : ∀ γ, G.IsTrajectory γ → G.field (γ 0) ≠ 0 →
      ∃ t, G.HasMultiplicity Λ (∑ j, n j * if γ t ∈ range (c j) then 1 else 0) (γ t)) :
    (∀ η, G.IsTestForm η → Λ η = ∑ j, n j * ∫ t in D j, η (c j t) ⬝ᵥ G.field (c j t)) ∧
      ∀ x, G.field x ≠ 0 →
        G.HasMultiplicity Λ (∑ j, n j * if x ∈ range (c j) then 1 else 0) x := by
  let Λ' (η : M → Fin 3 → ℝ) : ℝ := ∑ j, n j * ∫ t in D j, η (c j t) ⬝ᵥ G.field (c j t)
  have h1 : G.IsInvariant (Λ - Λ') :=
    { map_add := fun {η ζ} hη hζ => by
        have h2 : Λ' (η + ζ) = Λ' η + Λ' ζ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [(hc j).isInvariant.map_add hη hζ, mul_add]
        rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h.map_add hη hζ, h2]
        ring
      eq_zero_of_dotProduct := fun hη h0 => by
        rw [Pi.sub_apply, h.eq_zero_of_dotProduct hη h0, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun j _ => by
          rw [(hc j).isInvariant.eq_zero_of_dotProduct hη h0, mul_zero]
      map_gradient := fun hf h0 => by
        rw [Pi.sub_apply, h.map_gradient hf h0, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun j _ => by
          rw [(hc j).isInvariant.map_gradient hf h0, mul_zero] }
  have h2 (x : M) (hx : G.field x ≠ 0) :
      G.HasMultiplicity Λ' (∑ j, n j * if x ∈ range (c j) then 1 else 0) x :=
    .sum fun j => (hc j).hasMultiplicity hx
  have h3 (η : M → Fin 3 → ℝ) (hη : G.IsTestForm η) : Λ η = Λ' η := by
    refine sub_eq_zero.1 (h1.eq_zero (fun x hx => ?_) hη)
    obtain ⟨γ, hγ, rfl⟩ := G.exists_isTrajectory x
    obtain ⟨t, h4⟩ := hm γ hγ hx
    exact h1.vanishesAt_apply hγ (h4.vanishesAt_sub (h2 _ (hγ.field_ne_zero hx t))) 0
  refine ⟨h3, fun x hx γ hγ h0 => ?_⟩
  filter_upwards [h2 x hx γ hγ h0] with δ ⟨U, hU, h4⟩
  exact ⟨U, hU, fun η hη hηU => (h3 η hη).trans (h4 η hη hηU)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The parts of a one-form off its zeros. -/
private theorem exists_cutoff {l : M → Fin 3 → ℝ} (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) :
    ∃ χ : ℕ → M → ℝ, (∀ N, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (χ N)) ∧ (∀ N x, χ N x ∈ Icc 0 1) ∧
      (∀ N x, l x = 0 → χ N =ᶠ[𝓝 x] 0) ∧ (∀ N x, ‖((1 - χ N) • l) x‖ ≤ 1 / (N + 1)) ∧
        ∀ x, l x ≠ 0 → ∀ᶠ N in atTop, χ N x = 1 := by
  let q (x : M) : ℝ := l x ⬝ᵥ l x
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := contMDiff_finsetSum fun i _ =>
    (contMDiff_pi_space.1 hl i).mul (contMDiff_pi_space.1 hl i)
  refine ⟨fun N x => Real.smoothTransition (2 * (N + 1) ^ 2 * q x - 1), fun N =>
    Real.smoothTransition.contDiff.comp_contMDiff ((contMDiff_const.mul hq).sub contMDiff_const),
    fun N x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun N x hx => ?_,
    fun N x => ?_, fun x hx => ?_⟩
  · have h1 : ∀ᶠ y in 𝓝 x, 2 * (N + 1) ^ 2 * q y - 1 < 0 :=
      ((continuous_const.mul hq.continuous).sub continuous_const).continuousAt.eventually_lt_const
        (by simp [q, hx])
    filter_upwards [h1] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
  · have hN : (0 : ℝ) < N + 1 := by positivity
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    by_cases h1 : 1 ≤ (N + 1) ^ 2 * q x
    · have h2 := Real.smoothTransition.one_of_one_le
        (show 1 ≤ 2 * (N + 1) ^ 2 * q x - 1 by linarith)
      simp [h2, hN.le]
    · have h2 : l x k ^ 2 ≤ q x := (sq (l x k)).trans_le (Finset.single_le_sum
        (f := fun k => l x k * l x k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ k))
      have h3 : |l x k| ≤ 1 / (N + 1) := by
        rw [le_div_iff₀ hN, ← abs_of_pos hN, ← abs_mul]
        refine (sq_le_one_iff_abs_le_one _).1 ?_
        rw [mul_pow]
        nlinarith [sq_pos_of_pos hN]
      simp only [Pi.smul_apply', Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h3
      rw [abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
      exact sub_le_self _ (Real.smoothTransition.nonneg _)
  · have h1 : 0 < q x := (Finset.sum_nonneg fun k _ => mul_self_nonneg _).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 hx)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (1 / q x)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have h2 : 1 ≤ (N + 1) * q x := by
      rw [← div_le_iff₀ h1]
      exact hN₀.trans (by exact_mod_cast hN.trans N.le_succ)
    exact Real.smoothTransition.one_of_one_le (by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])

/-- **The energy of a sum of trajectories** is the sum of their lengths. -/
theorem IsCurrent.eq_sum_integral [T2Space M] {K : Type*} [Fintype K] {x y : K → M}
    (h : G.IsCurrent x y Λ) (hG : G.HasMildZeros) (hc : ∀ j, G.IsOrbit (D j) (c j))
    (hs : ∀ η, G.IsTestForm η → Λ η = ∑ j, n j * ∫ t in D j, η (c j t) ⬝ᵥ G.field (c j t)) :
    Λ (fun x k => G.form x fun _ => G.frame k x) = ∑ j, n j * ∫ t in D j, G.density (c j t) := by
  set l : M → Fin 3 → ℝ := fun x k => G.form x fun _ => G.frame k x
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l := G.contMDiff_form
  obtain ⟨χ, hχ, hχI, hχ0, hχl, hχ1⟩ := exists_cutoff hl
  have hχt (N : ℕ) : G.IsTestForm (χ N • l) := by
    refine ⟨(hχ N).smul hl, fun x hx => ?_⟩
    filter_upwards [hχ0 N x (funext fun k => by simp [l, hG.form_eq_zero x hx])] with y hy
    simp [hy]
  have h1 : Tendsto (fun N => Λ (χ N • l)) atTop (𝓝 (Λ l)) := by
    obtain ⟨C, hC⟩ := h.exists_abs_le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ((1 - χ N) • l) :=
      (contMDiff_const.sub (hχ N)).smul hl
    have h3 : Λ l = Λ (χ N • l) + Λ ((1 - χ N) • l) := by
      rw [← h.map_add (hχt N).contMDiff h2, ← add_smul, add_sub_cancel, one_smul]
    rw [h3, sub_add_cancel_left, norm_neg, ← one_div]
    exact hC _ _ h2 (hχl N)
  have h2 (N : ℕ) (j : J) (t : ℝ) : (χ N • l) (c j t) ⬝ᵥ G.field (c j t) =
      χ N (c j t) * G.density (c j t) := by
    rw [G.density_eq_dotProduct]
    exact smul_dotProduct (χ N (c j t)) (l (c j t)) _
  have hd (j : J) (t : ℝ) : 0 < G.density (c j t) :=
    hG.density_pos _ ((hc j).isTrajectory.field_ne_zero (hc j).field_ne_zero t)
  have h3 (j : J) (t : ℝ) : Tendsto (fun N => χ N (c j t)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (hχ1 _ fun h3 => (hd j t).ne' <| by
      rw [G.density_eq_dotProduct]
      exact (congrArg (· ⬝ᵥ G.field (c j t)) h3).trans (zero_dotProduct _)).mono fun N hN => hN.symm
  have h4 (j : J) : Tendsto (fun N => (n j : ℝ) * ∫ t in D j, (χ N • l) (c j t) ⬝ᵥ
      G.field (c j t)) atTop (𝓝 (n j * ∫ t in D j, G.density (c j t))) := by
    rcases Nat.eq_zero_or_pos (n j) with h5 | h5
    · simp [h5]
    have h6 (N : ℕ) : Integrable (fun t => χ N (c j t) * G.density (c j t))
        (volume.restrict (D j)) := ((hc j).integrableOn (hχt N)).congr (ae_of_all _ (h2 N j))
    have h7 := integrable_and_integral_le_of_cutoff (f := fun t => G.density (c j t))
      (G.continuous_density.comp (hc j).isTrajectory.continuous).aestronglyMeasurable
      (fun t => (hd j t).le) (fun N t => (hχI N (c j t)).1) (h3 j) h6 (b := fun N => Λ (χ N • l))
      (fun N => ?_) h1
    · refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence _
        (fun N => ((hc j).integrableOn (hχt N)).1) h7.1 (fun N => ae_of_all _ fun t => ?_)
          (ae_of_all _ fun t => ?_))
      · rw [h2, norm_mul, Real.norm_of_nonneg (hχI _ _).1, Real.norm_of_nonneg (hd j t).le]
        exact mul_le_of_le_one_left (hd j t).le (hχI _ _).2
      · simpa only [h2, one_mul] using (h3 j t).mul_const (G.density (c j t))
    · have h8 (i : J) : 0 ≤ ∫ t in D i, (χ N • l) (c i t) ⬝ᵥ G.field (c i t) :=
        integral_nonneg fun t => (h2 N i t).symm ▸ mul_nonneg (hχI _ _).1 (hd i t).le
      have h9 : (1 : ℝ) ≤ n j := by exact_mod_cast h5
      rw [hs _ (hχt N)]
      simp only [← h2]
      exact (le_mul_of_one_le_left (h8 j) h9).trans (Finset.single_le_sum (f := fun j =>
        (n j : ℝ) * ∫ t in D j, (χ N • l) (c j t) ⬝ᵥ G.field (c j t))
          (fun i _ => mul_nonneg (Nat.cast_nonneg _) (h8 i)) (Finset.mem_univ j))
  exact tendsto_nhds_unique (h1.congr fun N => hs _ (hχt N)) (tendsto_finsetSum _ fun j _ => h4 j)

end SeibergWitten.HeegaardPlug.ExactField
