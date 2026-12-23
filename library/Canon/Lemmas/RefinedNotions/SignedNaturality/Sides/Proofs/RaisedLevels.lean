/-
The ordered function of the complement of a lens, and a cut below its edge.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.HighCores

/-!
# Below the edge of a lens

The ordered function of the complement of a lens is the time but for a closed set, which holds the
points above the edge of the lens. A cut of the same field, which is the time plus a bump over the
low part of the surface, passes below this set.

## Main results

* `RefinedNotions.SignedNaturality.exists_isOrdered_side`: the ordered function;
* `RefinedNotions.SignedNaturality.IsLensIn.exists_isRaised`: the cut.
-/

open CategoryTheory Set Filter Function Canon FloerAnalysis Real
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {R : SideReading S T} {U : BasedSide X} {L : R.Lens U} {c : ℝ}
  {N : Set X.carrier}

/-- The points above the edge of a lens. -/
def aboveEdge (L : R.Lens U) : Set X.carrier :=
  {x | 4 ≤ L.time x} ∪ (fun z : ℝ × R.surface U => L.flow z.1 (R.incl U z.2)) ''
    {z | z.1 ∈ Icc (-4 : ℝ) 4 ∧ L.height z.2 + 1 / 2 ≤ z.1}

theorem IsLensIn.aboveEdge_subset (h : IsLensIn L c N) : aboveEdge L ⊆ N := by
  rintro x (hx | ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩)
  · exact h.mem_of_le x (le_trans (by norm_num) hx)
  · have hI : t ∈ Icc (-16 : ℝ) 16 := Icc_subset_Icc (by norm_num) (by norm_num) ht
    rcases le_total (1 / 4) t with h1 | h1
    · exact h.mem_of_le _ (by rwa [L.time_flow hI])
    · exact h.flow_mem z (by dsimp only at hz; linarith [h.pos]) t hI

/-- **The ordered function of the complement of a lens** is the time below the edge. -/
theorem exists_isOrdered_side (L : R.Lens U) : ∃ (g : X.carrier → ℝ) (Z : X.carrier → E3),
    IsOrdered g Z ∧ L.side.carrier = {x | g x < 0} ∧ ∀ x ∉ aboveEdge L, g =ᶠ[𝓝 x] L.time := by
  obtain ⟨g, Z, hg, hgs, h⟩ := L.exists_isOrdered_side
  exact ⟨g, Z, hg, hgs, fun x hx => h x (not_le.1 fun h1 => hx (.inl h1)) fun z t ht h1 h2 =>
    hx (.inr ⟨(t, z), ⟨ht, h1⟩, h2⟩)⟩

/-- The cut `k` of the field is not below the time, it is the time off a closed part of the set `N`,
and its level is below the edge of the lens. -/
structure IsRaised (L : R.Lens U) (N : Set X.carrier) (k : X.carrier → ℝ) : Prop where
  isSplitting : IsSplitting L.time L.field k
  time_le : ∀ x, L.time x ≤ k x
  pos : ∀ x ∈ aboveEdge L, 0 < k x
  exists_eq_time : ∃ G ⊆ N, IsClosed G ∧ X.basepoint ∉ G ∧ ∀ x ∉ G, k x = L.time x

/-- **Cuts below the edge.** -/
theorem IsLensIn.exists_isRaised (h : IsLensIn L c N) : ∃ k, IsRaised L N k := by
  have hs := L.isCollared.isOrdered.splitting
  have hΦ := L.isCollared.isFlowOf
  set σ : ℝ → ℝ := fun t => smoothTransition (t + 2) * smoothTransition (2 - t)
  set κ : ℝ → ℝ := fun s => smoothTransition (-8 * s - 1)
  set ν : X.carrier → ℝ := fun x => κ (L.height (L.foot x)) * σ (L.time x)
  have hσ : ContDiff ℝ ∞ σ := (smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))
  have hκ : ContDiff ℝ ∞ κ := smoothTransition.contDiff.comp (by fun_prop)
  have hσ0 : ∀ t, 2 ≤ |t| → σ t = 0 := fun t ht => by
    rcases le_abs.1 ht with h1 | h1
    · simp only [σ, smoothTransition.zero_of_nonpos (show 2 - t ≤ 0 by linarith), mul_zero]
    · simp only [σ, smoothTransition.zero_of_nonpos (show t + 2 ≤ 0 by linarith), zero_mul]
  have hν : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ν := fun x => by
    by_cases hx : L.time x ∈ Ioo (-16 : ℝ) 16
    · exact (hκ.contMDiff.contMDiffAt.comp x (L.isLensHeight.isMorseFunction.1.contMDiffAt.comp x
        (L.contMDiffAt_foot hx))).mul (hσ.contMDiff.contMDiffAt.comp x L.contMDiff_time.contMDiffAt)
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(isOpen_lt continuous_const L.contMDiff_time.continuous.abs).mem_nhds
        (show 2 < |L.time x| from lt_of_not_ge fun h1 => hx
          ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩)] with y hy
      simp only [ν, hσ0 _ (le_of_lt hy), mul_zero]
  have hσI : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t => ⟨mul_nonneg (smoothTransition.nonneg _)
    (smoothTransition.nonneg _), mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩
  have hν0 : ∀ x, 0 ≤ ν x := fun x => mul_nonneg (smoothTransition.nonneg _) (hσI _).1
  have hν1 : ∀ x, ν x ≤ 1 := fun x =>
    mul_le_one₀ (smoothTransition.le_one _) (hσI _).1 (hσI _).2
  have hfar : ∀ x, 2 ≤ |L.time x| → ν x = 0 := fun x hx => by simp only [ν, hσ0 _ hx, mul_zero]
  refine ⟨fun x => L.time x + ν x, ⟨hs.pseudoGradient, ⟨L.contMDiff_time.add hν, fun x hx => ?_⟩,
    fun p hp => ?_⟩, fun x => le_add_of_nonneg_right (hν0 x), ?_,
    {x | L.time x ∈ Icc (-6 : ℝ) 6 ∧ L.height (L.foot x) ≤ -1 / 8}, fun x hx => ?_, ?_, ?_,
    fun x hx => ?_⟩
  · -- along an orbit of the collar the sum rises
    have h1 := hν0 x
    have h2 := hν1 x
    have hI : L.time x ∈ Ioo (-16 : ℝ) 16 := ⟨by linarith, by linarith⟩
    have h3 := hΦ.hasDerivAt_comp ((L.contMDiff_time.add hν).mdifferentiable (by simp))
      (R.incl U (L.foot x)) (L.time x)
    rw [L.flow_foot (Ioo_subset_Icc_self hI)] at h3
    have h4 : (fun s => L.time (L.flow s (R.incl U (L.foot x))) +
        ν (L.flow s (R.incl U (L.foot x)))) =ᶠ[𝓝 (L.time x)]
          fun s => s + κ (L.height (L.foot x)) * smoothTransition (s + 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show L.time x ∈ Ioo (-16 : ℝ) 1 from
        ⟨hI.1, by linarith⟩)] with s hs
      have hsI : s ∈ Icc (-16 : ℝ) 16 := ⟨hs.1.le, by linarith [hs.2]⟩
      simp only [ν, σ, L.time_flow hsI, L.foot_flow hsI,
        smoothTransition.one_of_one_le (show 1 ≤ 2 - s by linarith [hs.2]), mul_one]
    have h5 : HasDerivAt (fun s => smoothTransition (s + 2)) _ (L.time x) :=
      ((smoothTransition.contDiff (n := 1)).comp (contDiff_id.add contDiff_const)).differentiable
        (by simp) _ |>.hasDerivAt
    have h6 := (h3.congr_of_eventuallyEq h4.symm).unique
      ((hasDerivAt_id _).add (h5.const_mul (κ (L.height (L.foot x)))))
    refine (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (smoothTransition.nonneg _) ?_)).trans_eq
      h6.symm
    exact (smoothTransition.monotone.comp fun _ _ h => add_le_add_left h 2).deriv_nonneg
  · have hp0 := hs.pseudoGradient.eq_zero p hp
    have h1 : L.time p ∉ Icc (-16 : ℝ) 16 := fun h1 => by
      have h2 := L.isCollared.apply_foot p h1
      rw [hΦ.eq_self_of_field_eq_zero hs.pseudoGradient.contMDiff_field hp0] at h2
      exact hs.cut.ne_zero_of_field_eq_zero hp0 h2
    rw [hfar p (le_of_not_gt fun h2 => h1 ⟨by linarith [(abs_lt.1 h2).1],
      by linarith [(abs_lt.1 h2).2]⟩), add_zero, hs.neg_iff p hp]
  · rintro x (hx | ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩)
    · exact add_pos_of_pos_of_nonneg (four_pos.trans_le hx) (hν0 x)
    · have hI : t ∈ Icc (-16 : ℝ) 16 := Icc_subset_Icc (by norm_num) (by norm_num) ht
      dsimp only at hz ⊢
      have h1 := (L.isLensHeight.mem_Icc z).1
      rcases lt_or_ge 0 t with h2 | h2
      · rw [L.time_flow hI]
        exact add_pos_of_pos_of_nonneg h2 (hν0 _)
      · simp only [ν, κ, σ, L.time_flow hI, L.foot_flow hI,
          smoothTransition.one_of_one_le (show 1 ≤ -8 * L.height z - 1 by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ t + 2 by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ 2 - t by linarith), mul_one]
        linarith
  · have hI : L.time x ∈ Icc (-16 : ℝ) 16 := Icc_subset_Icc (by norm_num) (by norm_num) hx.1
    rw [← L.flow_foot hI]
    exact h.flow_mem _ (by linarith [hx.2, h.pos]) _ hI
  · exact ((L.isLensHeight.isMorseFunction.1.continuous.comp_continuousOn L.continuousOn_foot).mono
      (preimage_mono (Icc_subset_Icc (by norm_num) (by norm_num)))).preimage_isClosed_of_isClosed
        (isClosed_Icc.preimage L.contMDiff_time.continuous) isClosed_Iic
  · rintro ⟨-, h1⟩
    have h2 := L.foot_flow (t := 0) (by norm_num) (R.surface U).point
    rw [hΦ.map_zero, R.incl_point] at h2
    rw [h2, L.isLensHeight.apply_point] at h1
    norm_num at h1
  · refine (add_eq_left (a := L.time x)).2 (by_contra fun h0 => ?_)
    have h1 : |L.time x| < 2 := not_le.1 fun h1 => h0 (hfar x h1)
    refine hx ⟨⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩,
      not_lt.1 fun h2 => h0 ?_⟩
    simp only [ν, κ, smoothTransition.zero_of_nonpos
      (show -8 * L.height (L.foot x) - 1 ≤ 0 by linarith), zero_mul]

/-- **A core of the side** below such a cut. -/
theorem IsRaised.exists_core {k : X.carrier → ℝ} (hk : IsRaised L N k) : ∃ a,
    IsSplitting L.time L.field a ∧ a X.basepoint = 0 ∧
      ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0 := by
  obtain ⟨G, -, -, hwG, hkG⟩ := hk.exists_eq_time
  have hs := hk.isSplitting
  have hp := hs.pseudoGradient
  obtain ⟨a, ha, -, haw, hak, hac⟩ := exists_thin_low hs.cut L.isCollared.isFlowOf
    ((hkG _ hwG).trans (R.incl_point U ▸ L.time_incl _)) isOpen_univ (subset_univ _)
    fun _ _ => trivial
  refine ⟨a, ⟨hp, ha, fun p hc => ?_⟩, haw, fun x hxw hx => hak x hx hxw⟩
  have hp0 := hp.eq_zero p hc
  rw [hac p ?_, hs.neg_iff p hc]
  rintro ⟨t, h0⟩
  rw [L.isCollared.isFlowOf.eq_self_of_field_eq_zero hp.contMDiff_field hp0] at h0
  exact hs.cut.ne_zero_of_field_eq_zero hp0 h0

end RefinedNotions.SignedNaturality

end
