/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.GermSlice
import Canon.Lemmas.Skein.Wall.TangencyFinite
import Canon.Lemmas.Skein.Wall.TangencyShiftAux
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The time of a tangency with a wall is shifted

Let `(K u, L u)` be a family of germs of tangles whose tangencies with a wall, read in a wall
chart, are finitely many tangency events (`Skein.KRel.IsTangencyEvent`).  The time of one of
them, at the time `u₀`, the component `k₀` and the parameter `s₀`, is moved to `u₀ + ε`, for
every small `ε`, without changing the other events, the ends of the family, or the set over
which it moves (`Skein.KRel.exists_family_shift_tangencyEvent`).

The new family is the given one *retimed along the cores*: its transversal at the parameter
`s` of the component `k`, at the time `u`, is the transversal of the given family at the time
`u - ε θ (u) ν k (s)`.  Here `θ` is a bump in time about `u₀` and `ν k₀` a bump about `s₀`, of
period `1`, while `ν k = 0` for the other components.  For small `ε` this is a family of germs
of tangles, by the slice lemma
`Skein.KRel.IsTangleGermFamily.exists_pos_forall_isTangleGerm_slice`.  Where one of the bumps
vanishes the family is not changed; where both are `1` it is delayed by `ε`; so tangencies
correspond there.  In the region where `ν k₀` varies and `θ` does not vanish the given family
has no tangency, the bumps being small, and the first coordinate of the cores has no zero
which is critical along the core: by compactness this survives the retiming
(`Skein.KRel.exists_pos_forall_fderiv_apply_ne`).

## Main results

* `Skein.KRel.exists_pos_forall_fderiv_apply_ne`: zeros of a function of two variables which
  are regular in one direction, on a compact set, are regular in the nearby directions.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_isTangleGermFamily_retime`: a family of
  germs of tangles retimed along its cores is a family of germs of tangles.
* `Skein.KRel.exists_family_shift_tangencyEvent`: the time of one tangency event is shifted.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace Skein.KRel

/-! ### Lemmas of analysis -/

/-- A real function on a finite set has a positive threshold below which its values are not
positive. -/
theorem exists_pos_forall_lt_imp_nonpos {α : Type*} (T : Finset α) (f : α → ℝ) :
    ∃ δ > 0, ∀ p ∈ T, f p < δ → f p ≤ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert a T _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases ha : 0 < f a
    · refine ⟨min δ (f a), lt_min hδ ha, fun p hp hlt => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact absurd (hlt.trans_le (min_le_right _ _)) (lt_irrefl _)
      · exact h p hp (hlt.trans_le (min_le_left _ _))
    · refine ⟨δ, hδ, fun p hp hlt => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact not_lt.1 ha
      · exact h p hp hlt

/-- **Zeros which are regular in one direction are regular in the nearby directions.**  Let `g`
be smooth at the points of a compact set `Q` of the plane, with `∂g/∂s ≠ 0` at its zeros in `Q`.
Then the differential of `g` at a zero in `Q` does not vanish on the vectors `(c, 1)`, for all
small `c`. -/
theorem exists_pos_forall_fderiv_apply_ne {g : ℝ × ℝ → ℝ} {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q)
    (hg : ∀ p ∈ Q, ContDiffAt ℝ ∞ g p)
    (hne : ∀ p ∈ Q, g p = 0 → fderiv ℝ g p (0, 1) ≠ 0) :
    ∃ δ > 0, ∀ p ∈ Q, ∀ c : ℝ, |c| < δ → g p = 0 → fderiv ℝ g p (c, 1) ≠ 0 := by
  have hgc : ContinuousOn g Q := fun p hp => (hg p hp).continuousAt.continuousWithinAt
  have hfd : ContinuousOn (fderiv ℝ g) Q := fun p hp =>
    ((hg p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (fun p => fderiv ℝ g p (1, 0)) Q := hfd.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun p => fderiv ℝ g p (0, 1)) Q := hfd.clm_apply continuousOn_const
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_forall_le_of_isCompact hQ
    (h := fun p => |g p| + |fderiv ℝ g p (0, 1)|) (hgc.abs.add h2.abs) fun p hp => by
      by_cases h0 : g p = 0
      · have := abs_pos.2 (hne p hp h0)
        positivity
      · have := abs_pos.2 h0
        positivity
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn h1
  refine ⟨c₀ / (|M| + 1), by positivity, fun p hp c hc h0 hd => ?_⟩
  have hsplit : fderiv ℝ g p (c, 1) = c * fderiv ℝ g p (1, 0) + fderiv ℝ g p (0, 1) := by
    simpa using clm_apply_eq_add (fderiv ℝ g p) (c, 1)
  have hle := hc₀le p hp
  simp only [h0, abs_zero, zero_add] at hle
  have hMp : |fderiv ℝ g p (1, 0)| ≤ |M| := (hM p hp).trans (le_abs_self M)
  have h3 : fderiv ℝ g p (0, 1) = -(c * fderiv ℝ g p (1, 0)) := by linarith [hsplit ▸ hd]
  have h4 : |fderiv ℝ g p (0, 1)| ≤ |c| * |M| := by
    rw [h3, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hMp (abs_nonneg c)
  have h5 : |c| * (|M| + 1) < c₀ := (lt_div_iff₀ (by positivity)).1 hc
  nlinarith [abs_nonneg c, abs_nonneg M]


/-- A smooth bump of the line with values in `[0, 1]`: it is `1` within `r` of `a` and `0` at
the distance `2 r` from `a` and beyond. -/
theorem exists_contDiff_bump_abs_sub (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ u, θ u ∈ Icc (0 : ℝ) 1) ∧ (∀ u, |u - a| ≤ r → θ u = 1) ∧
      ∀ u, 2 * r ≤ |u - a| → θ u = 0 := by
  let θ : ContDiffBump a := ⟨r, 2 * r, hr, by linarith⟩
  exact ⟨θ, θ.contDiff, fun u => ⟨θ.nonneg, θ.le_one⟩,
    fun u h => θ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]),
    fun u h => θ.zero_of_le_dist (by rwa [Real.dist_eq])⟩

/-- A smooth bump of period `1` with values in `[0, 1]`, in terms of the position
`cos (2 π (s - a))` of the parameter `s` on the circle: it is `1` where this is at least
`1 - η / 2` and `0` where it is at most `1 - η`. -/
theorem exists_contDiff_periodic_bump (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ν : ℝ → ℝ, ContDiff ℝ ∞ ν ∧ (∀ s, ν (s + 1) = ν s) ∧ (∀ s, ν s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s, 1 - η / 2 ≤ Real.cos (2 * π * (s - a)) → ν s = 1) ∧
      ∀ s, Real.cos (2 * π * (s - a)) ≤ 1 - η → ν s = 0 := by
  let b : ContDiffBump (1 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  refine ⟨fun s => b (Real.cos (2 * π * (s - a))), b.contDiff.comp (Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))), fun s => ?_,
    fun s => ⟨b.nonneg, b.le_one⟩, fun s h => b.one_of_mem_closedBall ?_,
    fun s h => b.zero_of_le_dist ?_⟩
  · show b (Real.cos (2 * π * (s + 1 - a))) = b (Real.cos (2 * π * (s - a)))
    rw [show 2 * π * (s + 1 - a) = 2 * π * (s - a) + 2 * π by ring, Real.cos_add_two_pi]
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (by linarith [Real.cos_le_one (2 * π * (s - a))])]
    show 1 - Real.cos _ ≤ η / 2
    linarith
  · rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (by linarith [Real.cos_le_one (2 * π * (s - a))])]
    show η ≤ 1 - Real.cos _
    linarith

/-- A number within `1 / 2` of `0` whose position on the circle is at least that of `ρ` is within
`ρ` of `0`. -/
theorem abs_le_of_cos_two_pi_le {x ρ : ℝ} (hρ : 0 ≤ ρ) (hx : |x| ≤ 1 / 2)
    (h : Real.cos (2 * π * ρ) ≤ Real.cos (2 * π * x)) : |x| ≤ ρ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : Real.cos (2 * π * |x|) < Real.cos (2 * π * ρ) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  rw [← Real.cos_abs (2 * π * x), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  linarith

/-- Two numbers of `[0, 1)` with the same position on the circle are equal. -/
theorem eq_of_cos_two_pi_sub_eq_one {s a : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ha : a ∈ Ico (0 : ℝ) 1)
    (h : Real.cos (2 * π * (s - a)) = 1) : s = a := by
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 h
  have hz' : (z : ℝ) = s - a := by
    have hpi : (2 * π) ≠ 0 := by positivity
    have : (z : ℝ) * (2 * π) = (s - a) * (2 * π) := by rw [hz]; ring
    exact mul_right_cancel₀ hpi this
  have h1 : (z : ℝ) < 1 := by rw [hz']; linarith [hs.2, ha.1]
  have h2 : (-1 : ℝ) < z := by rw [hz']; linarith [hs.1, ha.2]
  have hz0 : z = 0 := by
    have h1' : z < 1 := by exact_mod_cast h1
    have h2' : -1 < z := by exact_mod_cast h2
    omega
  rw [hz0, Int.cast_zero] at hz'
  linarith


/-- Parameters which are the same point of the tangle have the same position on the circle of
the parameters of a closed core. -/
theorem SameParam.cos_eq {n m : ℕ} {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam k k' s s')
    (a : ℝ) : Real.cos (2 * π * (s' - a)) = Real.cos (2 * π * (s - a)) := by
  obtain ⟨-, rfl | ⟨-, z, rfl⟩⟩ := h
  · rfl
  · rw [← Real.cos_add_int_mul_two_pi (2 * π * (s - a)) z]
    congr 1
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}
  {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-! ### A family retimed along its cores -/

/-- **A family retimed along its cores.**  Let `θ` be a smooth function of the time with values
in `[0, 1]` which vanishes off `[r, 1 - r]`, and `ν k` smooth functions of the parameters of the
cores with values in `[0, 1]`, of period `1`.  For every small `ε` the maps whose transversal at
the parameter `s` of the component `k`, at the time `u`, is the transversal of the given family
at the time `u - ε θ (u) ν k (s)`, are a family of germs of tangles. -/
theorem IsTangleGermFamily.exists_pos_forall_isTangleGermFamily_retime [T2Space S]
    [IsManifold I ∞ S] (hG : IsTangleGermFamily I X K L) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ01 : ∀ u, θ u ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r)
    (hθ0 : ∀ u, θ u ≠ 0 → u ∈ Icc r (1 - r)) {ν : Fin n ⊕ Fin m → ℝ → ℝ}
    (hν : ∀ k, ContDiff ℝ ∞ (ν k)) (hper : ∀ k s, ν k (s + 1) = ν k s)
    (hν01 : ∀ k s, ν k s ∈ Icc (0 : ℝ) 1) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      IsTangleGermFamily I X (fun u i q => K (u - ε * θ u * ν (Sum.inl i) q.1) i q)
        fun u j q => L (u - ε * θ u * ν (Sum.inr j) q.1) j q := by
  obtain ⟨wA, hwA, hA⟩ := hG.exists_pos_forall_isTangleGerm_slice
    (σ := fun _ i s => ν (Sum.inl i) s) (ρ := fun _ j s => ν (Sum.inr j) s)
    (fun i => (hν _).comp contDiff_snd) (fun _ i s => hper _ s) (fun _ _ i s => hν01 _ s)
    (fun j => (hν _).comp contDiff_snd) (fun _ _ j s _ => hν01 _ s)
  obtain ⟨wB, hwB, hB⟩ := hG.exists_pos_forall_isTangleGerm_slice
    (σ := fun _ i s => 1 - ν (Sum.inl i) s) (ρ := fun _ j s => 1 - ν (Sum.inr j) s)
    (fun i => contDiff_const.sub ((hν _).comp contDiff_snd)) (fun _ i s => by rw [hper])
    (fun _ _ i s => ⟨by linarith [(hν01 (Sum.inl i) s).2], by linarith [(hν01 (Sum.inl i) s).1]⟩)
    (fun j => contDiff_const.sub ((hν _).comp contDiff_snd))
    (fun _ _ j s _ => ⟨by linarith [(hν01 (Sum.inr j) s).2], by linarith [(hν01 (Sum.inr j) s).1]⟩)
  refine ⟨min (min wA wB) r, lt_min (lt_min hwA hwB) hr, fun ε hε => ?_⟩
  have hεA : |ε| < wA := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεB : |ε| < wB := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεr : |ε| < r := hε.trans_le (min_le_right _ _)
  have hmap : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q : ℝ × ℝ × ℝ => (q.1 - ε * θ q.1 * ν k q.2.1, q.2) := fun k =>
    contMDiff_iff_contDiff.2 ((contDiff_fst.sub ((contDiff_const.mul (hθ.comp contDiff_fst)).mul
      ((hν k).comp (contDiff_fst.comp contDiff_snd)))).prodMk contDiff_snd)
  refine ⟨fun i => (hG.1 i).comp (hmap (Sum.inl i)), fun j =>
    (hG.2.1 j).comp (hmap (Sum.inr j)).contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩, fun u hu => ?_⟩
  show IsTangleGerm I X (fun i q => K (u - ε * θ u * ν (Sum.inl i) q.1) i q)
    fun j q => L (u - ε * θ u * ν (Sum.inr j) q.1) j q
  have hθu := hθ01 u
  rcases le_or_gt 0 ε with hε0 | hε0
  · rw [abs_of_nonneg hε0] at hεB hεr
    have ha : 0 ≤ u - ε * θ u := by
      by_cases h0 : θ u = 0
      · rw [h0, mul_zero, sub_zero]
        exact hu.1
      · have h1 := (hθ0 u h0).1
        nlinarith [hθu.1, hθu.2]
    have hw : ε * θ u ≤ wB := by nlinarith [hθu.1, hθu.2]
    have h := hB (u - ε * θ u) (ε * θ u) 0 ha (mul_nonneg hε0 hθu.1) hw (by linarith [hu.2])
      ⟨le_rfl, zero_le_one⟩
    have hK : (fun i (q : ℝ × ℝ) => K (u - ε * θ u * ν (Sum.inl i) q.1) i q) =
        fun i q => K (u - ε * θ u + ε * θ u * (1 - ν (Sum.inl i) q.1)) i q := by
      funext i q
      rw [show u - ε * θ u * ν (Sum.inl i) q.1 =
        u - ε * θ u + ε * θ u * (1 - ν (Sum.inl i) q.1) by ring]
    have hL : (fun j (q : ℝ × ℝ) => L (u - ε * θ u * ν (Sum.inr j) q.1) j q) =
        fun j q => L (u - ε * θ u + ε * θ u * (1 - ν (Sum.inr j) q.1)) j q := by
      funext j q
      rw [show u - ε * θ u * ν (Sum.inr j) q.1 =
        u - ε * θ u + ε * θ u * (1 - ν (Sum.inr j) q.1) by ring]
    rw [hK, hL]
    exact h
  · rw [abs_of_neg hε0] at hεA hεr
    have hw : -ε * θ u ≤ wA := by nlinarith [hθu.1, hθu.2]
    have haw : u + -ε * θ u ≤ 1 := by
      by_cases h0 : θ u = 0
      · rw [h0, mul_zero, add_zero]
        exact hu.2
      · have h1 := (hθ0 u h0).2
        nlinarith [hθu.1, hθu.2]
    have h := hA u (-ε * θ u) 0 hu.1 (mul_nonneg (by linarith) hθu.1) hw haw ⟨le_rfl, zero_le_one⟩
    have hK : (fun i (q : ℝ × ℝ) => K (u - ε * θ u * ν (Sum.inl i) q.1) i q) =
        fun i q => K (u + -ε * θ u * ν (Sum.inl i) q.1) i q := by
      funext i q
      rw [show u - ε * θ u * ν (Sum.inl i) q.1 = u + -ε * θ u * ν (Sum.inl i) q.1 by ring]
    have hL : (fun j (q : ℝ × ℝ) => L (u - ε * θ u * ν (Sum.inr j) q.1) j q) =
        fun j q => L (u + -ε * θ u * ν (Sum.inr j) q.1) j q := by
      funext j q
      rw [show u - ε * θ u * ν (Sum.inr j) q.1 = u + -ε * θ u * ν (Sum.inr j) q.1 by ring]
    rw [hK, hL]
    exact h


/-! ### The shift -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **The time of one tangency event is shifted.**  `T` lists the tangencies of the family
(chart `e`), all of them events, parameters in `[0, 1)`.  For one event `p₀` and every small `ε`
there is a family with the same ends, moving where the given one does, whose tangencies are the
events of `T` other than `p₀`, unchanged, and one event at the time `p₀.1 + ε` at the place of
`p₀`. -/
theorem exists_family_shift_tangencyEvent [T2Space S] (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X K L) {T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ)}
    (hT : ∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2 ∧ p.2.2 ∈ Ico (0 : ℝ) 1)
    (hcomplete : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      IsTangentAt e K L u k s → ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s)
    {p₀ : ℝ × (Fin n ⊕ Fin m) × ℝ} (hp₀ : p₀ ∈ T) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ (K' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (L' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
        IsTangleGermFamily I X K' L' ∧ K' 0 = K 0 ∧ L' 0 = L 0 ∧ K' 1 = K 1 ∧ L' 1 = L 1 ∧
        (∀ D : Set S, IsLocalTangleFamilyOn D K L → IsLocalTangleFamilyOn D K' L') ∧
        (∀ p ∈ T.erase p₀, IsTangencyEvent e K' L' p.1 p.2.1 p.2.2) ∧
        IsTangencyEvent e K' L' (p₀.1 + ε) p₀.2.1 p₀.2.2 ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
          IsTangentAt e K' L' u k s →
          (∃ p ∈ T.erase p₀, p.1 = u ∧ SameParam p.2.1 k p.2.2 s) ∨
            (u = p₀.1 + ε ∧ SameParam p₀.2.1 k p₀.2.2 s) := by
  classical
  obtain ⟨u₀, k₀, s₀⟩ := p₀
  obtain ⟨hev₀, hs₀⟩ := hT _ hp₀
  have hu₀ : u₀ ∈ Ioo (0 : ℝ) 1 := hev₀.mem
  have hint₀ : s₀ ∈ interior (coreDom (n := n) (m := m) k₀) := hev₀.mem_dom
  have hsrc₀ : (core (K u₀) (L u₀) k₀ s₀).1 ∈ e.source := hev₀.tangent.1
  -- the other events are at other times, or at other places of the cores
  obtain ⟨r₁, hr₁, hsep₁⟩ := exists_pos_forall_lt_imp_nonpos T fun p => |p.1 - u₀|
  obtain ⟨δ, hδ, hsep₂⟩ := exists_pos_forall_lt_imp_nonpos T fun p =>
    1 - Real.cos (2 * π * (p.2.2 - s₀))
  have htime : ∀ p ∈ T, |p.1 - u₀| < r₁ → p.1 = u₀ := fun p hp h =>
    sub_eq_zero.1 (abs_nonpos_iff.1 (hsep₁ p hp h))
  have hsep : ∀ p ∈ T, |p.1 - u₀| < r₁ → p.2.1 = k₀ →
      1 - δ < Real.cos (2 * π * (p.2.2 - s₀)) → p = (u₀, k₀, s₀) := fun p hp h1 h2 h3 =>
    Prod.ext (htime p hp h1) (Prod.ext h2 (eq_of_cos_two_pi_sub_eq_one (hT p hp).2 hs₀
      (le_antisymm (Real.cos_le_one _) (by linarith [hsep₂ p hp (by linarith)]))))
  -- a box about the event over the domain of the chart
  obtain ⟨ρ₀, hρ₀, hbox⟩ : ∃ ρ₀ > 0, ∀ v s, |v - u₀| ≤ ρ₀ → |s - s₀| ≤ ρ₀ →
      s ∈ interior (coreDom (n := n) (m := m) k₀) ∧ (core (K v) (L v) k₀ s).1 ∈ e.source := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => (core (K q.1) (L q.1) k₀ q.2).1) (u₀, s₀) :=
      continuous_fst.continuousAt.comp (hG.contMDiffAt_core k₀ hint₀).continuousAt
    have h1 : ∀ᶠ q in 𝓝 (u₀, s₀), (core (K q.1) (L q.1) k₀ q.2).1 ∈ e.source :=
      hc.eventually (e.open_source.mem_nhds hsrc₀)
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), q.2 ∈ interior (coreDom (n := n) (m := m) k₀) :=
      continuous_snd.continuousAt.eventually (isOpen_interior.mem_nhds hint₀)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨ρ / 2, half_pos hρ, fun v s hv hs => ?_⟩
    have hd : dist ((v, s) : ℝ × ℝ) (u₀, s₀) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith) (by linarith)
    exact ⟨(hball hd).2, (hball hd).1⟩
  -- the sizes of the two bumps
  obtain ⟨r, hr, hr1, hrρ, hru, hru'⟩ : ∃ r > 0, 4 * r ≤ r₁ ∧ 4 * r ≤ ρ₀ ∧ 4 * r ≤ u₀ ∧
      4 * r ≤ 1 - u₀ := by
    refine ⟨min (min r₁ ρ₀) (min u₀ (1 - u₀)) / 4, by
      have := hu₀.1
      have := hu₀.2
      have : 0 < min (min r₁ ρ₀) (min u₀ (1 - u₀)) :=
        lt_min (lt_min hr₁ hρ₀) (lt_min hu₀.1 (by linarith))
      positivity, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left (min r₁ ρ₀) (min u₀ (1 - u₀)), min_le_left r₁ ρ₀]
    · linarith [min_le_left (min r₁ ρ₀) (min u₀ (1 - u₀)), min_le_right r₁ ρ₀]
    · linarith [min_le_right (min r₁ ρ₀) (min u₀ (1 - u₀)), min_le_left u₀ (1 - u₀)]
    · linarith [min_le_right (min r₁ ρ₀) (min u₀ (1 - u₀)), min_le_right u₀ (1 - u₀)]
  obtain ⟨ρ, hρ, hρle, hρ4⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ 1 / 4 :=
    ⟨min ρ₀ (1 / 4), lt_min hρ₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη, hηδ, hηρ⟩ : ∃ η > 0, η ≤ δ / 2 ∧ Real.cos (2 * π * ρ) ≤ 1 - η := by
    have hcos : Real.cos (2 * π * ρ) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
        (by nlinarith [Real.pi_pos] : 2 * π * ρ ≤ π) (by positivity)
      rwa [Real.cos_zero] at this
    exact ⟨min (δ / 2) (1 - Real.cos (2 * π * ρ)), lt_min (half_pos hδ) (by linarith),
      min_le_left _ _, by linarith [min_le_right (δ / 2) (1 - Real.cos (2 * π * ρ))]⟩
  -- the bump in time and the bump along the core
  obtain ⟨θ, hθsm, hθ01, hθ1, hθ0⟩ := exists_contDiff_bump_abs_sub u₀ hr
  obtain ⟨ν, hνsm, hνper, hν01, hν1, hν0⟩ := exists_contDiff_periodic_bump s₀ hη
  obtain ⟨νk, hνk, hνk'⟩ : ∃ νk : Fin n ⊕ Fin m → ℝ → ℝ, νk k₀ = ν ∧ ∀ k, k ≠ k₀ → νk k = 0 :=
    ⟨fun k => if k = k₀ then ν else 0, if_pos rfl, fun k hk => if_neg hk⟩
  have hνksm : ∀ k, ContDiff ℝ ∞ (νk k) := fun k => by
    by_cases hk : k = k₀
    · rw [hk, hνk]
      exact hνsm
    · rw [hνk' k hk]
      exact contDiff_const
  have hνkper : ∀ k s, νk k (s + 1) = νk k s := fun k s => by
    by_cases hk : k = k₀
    · rw [hk, hνk]
      exact hνper s
    · rw [hνk' k hk]
      rfl
  have hνk01 : ∀ k s, νk k s ∈ Icc (0 : ℝ) 1 := fun k s => by
    by_cases hk : k = k₀
    · rw [hk, hνk]
      exact hν01 s
    · rw [hνk' k hk]
      exact ⟨le_rfl, zero_le_one⟩
  have hθsupp : ∀ u, θ u ≠ 0 → |u - u₀| < 2 * r := fun u hu => by
    by_contra hle
    exact hu (hθ0 u (not_lt.1 hle))
  obtain ⟨ε₁, hε₁, hfam⟩ := hG.exists_pos_forall_isTangleGermFamily_retime hθsm hθ01
    (r := 2 * r) (by positivity) (fun u hu => by
      have h := abs_lt.1 (hθsupp u hu)
      exact ⟨by linarith, by linarith⟩) hνksm hνkper hνk01
  -- no tangency in the region where the bump along the core varies: the estimate
  set g : ℝ × ℝ → ℝ := fun p => e (core (K p.1) (L p.1) k₀ p.2).1 0 with hg
  set Q : Set (ℝ × ℝ) := Icc (u₀ - 3 * r) (u₀ + 3 * r) ×ˢ (Icc (s₀ - ρ) (s₀ + ρ) ∩
    (fun s => Real.cos (2 * π * (s - s₀))) ⁻¹' Icc (1 - η) (1 - η / 2)) with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod
    (isCompact_Icc.inter_right (isClosed_Icc.preimage (by fun_prop)))
  have hQbox : ∀ p ∈ Q, p.2 ∈ interior (coreDom (n := n) (m := m) k₀) ∧
      (core (K p.1) (L p.1) k₀ p.2).1 ∈ e.source := fun p hp =>
    hbox p.1 p.2 (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (abs_le.2 ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩)
  have hgQ : ∀ p ∈ Q, ContDiffAt ℝ ∞ g p := fun p hp =>
    hψ.contDiffAt_chart_core_family_zero hG k₀ (hQbox p hp).1 (hQbox p hp).2
  have hneQ : ∀ p ∈ Q, g p = 0 → fderiv ℝ g p (0, 1) ≠ 0 := by
    intro p hp h0 hd
    have hdiff : DifferentiableAt ℝ g p := (hgQ p hp).differentiableAt (by simp)
    have htan : IsTangentAt e K L p.1 k₀ p.2 :=
      ⟨(hQbox p hp).2, h0, (deriv_snd_eq_fderiv hdiff).trans hd⟩
    obtain ⟨q, hq, hq1, hq2⟩ := hcomplete p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ k₀ p.2
      (interior_subset (hQbox p hp).1) htan
    have hcos := hq2.cos_eq s₀
    have hq0 := hsep q hq (by
      rw [hq1]
      exact abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) hq2.1 (by
      rw [← hcos]
      linarith [hp.2.2.1])
    rw [hq0, sub_self, mul_zero, Real.cos_zero] at hcos
    linarith [hp.2.2.2]
  obtain ⟨δ₂, hδ₂, hest⟩ := exists_pos_forall_fderiv_apply_ne hQ hgQ hneQ
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := s₀ - ρ) (b := s₀ + ρ)).exists_bound_of_continuousOn
    (f := deriv ν) (hνsm.continuous_deriv (by simp)).continuousOn
  refine ⟨min (min ε₁ r) (δ₂ / (|N| + 1)), by positivity, fun ε hε => ?_⟩
  have hεfam := hfam ε (hε.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hεr : |ε| < r := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεN : |ε| * (|N| + 1) < δ₂ :=
    (lt_div_iff₀ (by positivity)).1 (hε.trans_le (min_le_right _ _))
  -- the retimed family
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → Fin n ⊕ Fin m → ℝ → ℝ, ∀ u k s, τ u k s = u - ε * θ u * νk k s :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ → Fin n → ℝ × ℝ → S × ℝ,
      ∀ u i q, K' u i q = K (τ u (Sum.inl i) q.1) i q := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ → Fin m → ℝ × ℝ → S × ℝ,
      ∀ u j q, L' u j q = L (τ u (Sum.inr j) q.1) j q := ⟨_, fun _ _ _ => rfl⟩
  have hcore : ∀ u k s, core (K' u) (L' u) k s = core (K (τ u k s)) (L (τ u k s)) k s := by
    intro u k s
    rcases k with i | j
    · rw [core_inl, core_inl, hK']
    · rw [core_inr, core_inr, hL']
  have helim : ∀ u k s t, Sum.elim (K' u) (L' u) k (s, t) =
      Sum.elim (K (τ u k s)) (L (τ u k s)) k (s, t) := by
    intro u k s t
    rcases k with i | j
    · rw [Sum.elim_inl, Sum.elim_inl, hK']
    · rw [Sum.elim_inr, Sum.elim_inr, hL']
  -- the times of the retimed family
  have hτθ : ∀ u, θ u = 0 → ∀ k s, τ u k s = u := fun u hu k s => by
    rw [hτ, hu, mul_zero, zero_mul, sub_zero]
  have hτk : ∀ u k, k ≠ k₀ → ∀ s, τ u k s = u := fun u k hk s => by
    rw [hτ, hνk' k hk, Pi.zero_apply, mul_zero, sub_zero]
  have hτ0 : ∀ u s, Real.cos (2 * π * (s - s₀)) ≤ 1 - η → τ u k₀ s = u := fun u s hs => by
    rw [hτ, hνk, hν0 s hs, mul_zero, sub_zero]
  have hτ1 : ∀ u s, 1 - η / 2 ≤ Real.cos (2 * π * (s - s₀)) → τ u k₀ s = u - ε * θ u :=
    fun u s hs => by rw [hτ, hνk, hν1 s hs, mul_one]
  have hτabs : ∀ u k s, |τ u k s - u| ≤ |ε| := fun u k s => by
    rw [hτ, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hθ01 u).1,
      abs_of_nonneg (hνk01 k s).1]
    calc |ε| * θ u * νk k s ≤ |ε| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hθ01 u).2 (abs_nonneg ε)) (hνk01 k s).2
            (hνk01 k s).1 (by positivity)
      _ = |ε| := by ring
  have hτ3 : ∀ u, θ u ≠ 0 → ∀ k s, |τ u k s - u₀| < 3 * r := fun u hu k s => by
    have h1 := abs_le.1 (hτabs u k s)
    have h2 := abs_lt.1 (hθsupp u hu)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hτ01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k s, τ u k s ∈ Icc (0 : ℝ) 1 := fun u hu k s => by
    by_cases hθu : θ u = 0
    · rw [hτθ u hθu]
      exact hu
    · have h := abs_lt.1 (hτ3 u hθu k s)
      exact ⟨by linarith, by linarith⟩
  have hθ_zero : θ 0 = 0 := hθ0 0 (by rw [zero_sub, abs_neg, abs_of_pos hu₀.1]; linarith)
  have hθ_one : θ 1 = 0 := hθ0 1 (by rw [abs_of_pos (by linarith [hu₀.2])]; linarith)
  have hK0 : K' 0 = K 0 := by
    funext i q
    rw [hK', hτθ 0 hθ_zero]
  have hL0 : L' 0 = L 0 := by
    funext j q
    rw [hL', hτθ 0 hθ_zero]
  have hK1 : K' 1 = K 1 := by
    funext i q
    rw [hK', hτθ 1 hθ_one]
  have hL1 : L' 1 = L 1 := by
    funext j q
    rw [hL', hτθ 1 hθ_one]
  have hfam' : IsTangleGermFamily I X K' L' := by
    have h1 : K' = fun u i q => K (u - ε * θ u * νk (Sum.inl i) q.1) i q := by
      funext u i q
      rw [hK', hτ]
    have h2 : L' = fun u j q => L (u - ε * θ u * νk (Sum.inr j) q.1) j q := by
      funext u j q
      rw [hL', hτ]
    rw [h1, h2]
    exact hεfam
  have hcosc : ∀ s : ℝ, ContinuousAt (fun s' : ℝ => Real.cos (2 * π * (s' - s₀))) s :=
    fun s => by fun_prop
  refine ⟨K', L', hfam', hK0, hL0, hK1, hL1, fun D hD k s hs => ?_, fun p hp => ?_, ?_,
    fun u hu k s hs ht => ?_⟩
  · -- the family moves where the given one does
    rcases hD k s hs with h | h
    · refine Or.inl fun u hu t => ?_
      rw [helim, hK0, hL0]
      exact h _ (hτ01 u hu k s) t
    · refine Or.inr fun u hu => ?_
      rw [hcore]
      exact h _ (hτ01 u hu k s)
  · -- the other events are unchanged
    obtain ⟨hpne, hpT⟩ := Finset.mem_erase.1 hp
    have hevp := (hT p hpT).1
    have key : ∀ᶠ q : ℝ × ℝ in 𝓝 (p.1, p.2.2), τ q.1 p.2.1 q.2 = q.1 := by
      by_cases hpu : p.1 = u₀
      · have hνz : ∀ᶠ s in 𝓝 p.2.2, ∀ u, τ u p.2.1 s = u := by
          by_cases hk : p.2.1 = k₀
          · have hlt : Real.cos (2 * π * (p.2.2 - s₀)) < 1 - η := by
              by_contra hge
              exact hpne (hsep p hpT (by rw [hpu, sub_self, abs_zero]; exact hr₁) hk
                (by linarith [not_lt.1 hge]))
            filter_upwards [(hcosc p.2.2).eventually (gt_mem_nhds hlt)] with s hs u
            rw [hk]
            exact hτ0 u s hs.le
          · exact Eventually.of_forall fun s u => hτk u _ hk s
        exact ((continuous_snd.tendsto (p.1, p.2.2)).eventually hνz).mono fun q hq => hq q.1
      · have hgt : 2 * r < |p.1 - u₀| := by
          by_contra hle
          exact hpu (htime p hpT (by linarith [not_lt.1 hle]))
        have hcont : ContinuousAt (fun u : ℝ => |u - u₀|) p.1 := by fun_prop
        have hθz : ∀ᶠ u in 𝓝 p.1, θ u = 0 := by
          filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with u hu
          exact hθ0 u hu.le
        exact ((continuous_fst.tendsto (p.1, p.2.2)).eventually hθz).mono fun q hq =>
          hτθ q.1 hq _ _
    exact hevp.of_eventuallyEq (by
      filter_upwards [key] with q hq
      rw [hcore, hq])
  · -- the event at the shifted time
    have hν1' : ∀ᶠ s in 𝓝 s₀, ∀ u, τ u k₀ s = u - ε * θ u := by
      have hlt : 1 - η / 2 < Real.cos (2 * π * (s₀ - s₀)) := by
        rw [sub_self, mul_zero, Real.cos_zero]
        linarith
      filter_upwards [(hcosc s₀).eventually (lt_mem_nhds hlt)] with s hs u
      exact hτ1 u s hs.le
    have hθ1' : ∀ᶠ u in 𝓝 (u₀ + ε), θ u = 1 := by
      have hcont : ContinuousAt (fun u : ℝ => |u - u₀|) (u₀ + ε) := by fun_prop
      have hlt : |u₀ + ε - u₀| < r := by rwa [add_sub_cancel_left]
      filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with u hu
      exact hθ1 u hu.le
    have hε' := abs_lt.1 hεr
    refine hev₀.of_eventuallyEq_shift ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩ ?_
    filter_upwards [(continuous_snd.tendsto (u₀ + ε, s₀)).eventually hν1',
      (continuous_fst.tendsto (u₀ + ε, s₀)).eventually hθ1'] with q h1 h2
    rw [hcore, h1, h2, mul_one]
  · -- the tangencies of the retimed family
    have hτmem := hτ01 u hu k s
    by_cases hθu : θ u = 0
    · have h1 : IsTangentAt e K L u k s :=
        ht.of_eventuallyEq (Eventually.of_forall fun s' => by
          rw [hcore, hτθ u hθu])
      obtain ⟨p, hp, hpu, hps⟩ := hcomplete u hu k s hs h1
      refine Or.inl ⟨p, Finset.mem_erase.2 ⟨fun hpe => ?_, hp⟩, hpu, hps⟩
      have huu : u = u₀ := by rw [← hpu, hpe]
      rw [huu, hθ1 u₀ (by rw [sub_self, abs_zero]; exact hr.le)] at hθu
      exact one_ne_zero hθu
    by_cases hk : k = k₀
    swap
    · have h1 : IsTangentAt e K L u k s :=
        ht.of_eventuallyEq (Eventually.of_forall fun s' => by
          rw [hcore, hτk u k hk])
      obtain ⟨p, hp, hpu, hps⟩ := hcomplete u hu k s hs h1
      exact Or.inl ⟨p, Finset.mem_erase.2 ⟨fun hpe => hk (by rw [← hps.1, hpe]), hp⟩, hpu, hps⟩
    subst hk
    rcases lt_or_ge (Real.cos (2 * π * (s - s₀))) (1 - η) with hy | hy
    · -- the bump along the core vanishes near the parameter
      have h1 : IsTangentAt e K L u k s :=
        ht.of_eventuallyEq (by
          filter_upwards [(hcosc s).eventually (gt_mem_nhds hy)] with s' hs'
          rw [hcore, hτ0 u s' hs'.le])
      obtain ⟨p, hp, hpu, hps⟩ := hcomplete u hu k s hs h1
      refine Or.inl ⟨p, Finset.mem_erase.2 ⟨fun hpe => ?_, hp⟩, hpu, hps⟩
      have hcos := hps.cos_eq s₀
      rw [hpe, sub_self, mul_zero, Real.cos_zero] at hcos
      linarith
    rcases lt_or_ge (1 - η / 2) (Real.cos (2 * π * (s - s₀))) with hy' | hy'
    · -- the bump along the core is `1` near the parameter
      have h1 : IsTangentAt e K L (u - ε * θ u) k s :=
        ht.of_eventuallyEq (by
          filter_upwards [(hcosc s).eventually (lt_mem_nhds hy')] with s' hs'
          rw [hcore, hτ1 u s' hs'.le])
      have hclose := hτ3 u hθu k s
      rw [hτ1 u s hy'.le] at hτmem hclose
      obtain ⟨p, hp, hpu, hps⟩ := hcomplete _ hτmem k s hs h1
      have hcos := hps.cos_eq s₀
      have hpe : p = (u₀, k, s₀) := hsep p hp (by rw [hpu]; linarith) hps.1
        (by rw [← hcos]; linarith)
      have hu₀' : u - ε * θ u = u₀ := by rw [← hpu, hpe]
      have hθ1u : θ u = 1 := hθ1 u (by
        have h2 : u - u₀ = ε * θ u := by linarith
        rw [h2, abs_mul, abs_of_nonneg (hθ01 u).1]
        nlinarith [abs_nonneg ε, (hθ01 u).1, (hθ01 u).2])
      refine Or.inr ⟨by rw [hθ1u, mul_one] at hu₀'; linarith, ?_⟩
      rw [hpe] at hps
      exact hps
    · -- the bump along the core varies: there is no tangency
      exfalso
      obtain ⟨z, hz⟩ : ∃ z : ℤ, |s - z - s₀| ≤ 1 / 2 := ⟨round (s - s₀), by
        have := abs_sub_round (s - s₀)
        rwa [show s - s₀ - (round (s - s₀) : ℝ) = s - (round (s - s₀) : ℝ) - s₀ by ring] at this⟩
      have hcosz : Real.cos (2 * π * (s - z - s₀)) = Real.cos (2 * π * (s - s₀)) := by
        rw [show 2 * π * (s - z - s₀) = 2 * π * (s - s₀) - z * (2 * π) by ring,
          Real.cos_sub_int_mul_two_pi]
      have hzρ : |s - z - s₀| ≤ ρ := abs_le_of_cos_two_pi_le hρ.le hz (by rw [hcosz]; linarith)
      have hclose := abs_lt.1 (hτ3 u hθu k (s - z))
      have hzρ' := abs_le.1 hzρ
      have hQmem : (τ u k (s - z), s - z) ∈ Q :=
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by
          rw [mem_preimage, hcosz]
          exact ⟨hy, hy'⟩⟩
      obtain ⟨hint, hsrc⟩ := hQbox _ hQmem
      -- the tangency is at the parameter `s - z` as well
      have ht' : IsTangentAt e K' L' u k (s - z) := by
        rcases k with i | j
        · have hper : ∀ x, core (K' u) (L' u) (Sum.inl i) (x + 1) =
              core (K' u) (L' u) (Sum.inl i) x := by
            intro x
            have hτx : τ u (Sum.inl i) (x + 1) = τ u (Sum.inl i) x := by rw [hτ, hτ, hνkper]
            rw [hcore, hcore, hτx, core_inl, core_inl]
            exact (hG.isTangleGerm (hτ01 u hu _ x)).closed.2.1 i x 0
          exact (isTangentAt_add_intCast hper z (s - z)).1 (by rwa [sub_add_cancel])
        · rw [coreDom_inr] at hs
          have hint' : s - z ∈ Ioo (0 : ℝ) 1 := by
            have := hint
            rwa [coreDom_inr, interior_Icc] at this
          have hz0 : z = 0 := by
            have h1 : (z : ℝ) < 1 := by linarith [hs.2, hint'.1]
            have h2 : (-1 : ℝ) < z := by linarith [hs.1, hint'.2]
            have h1' : z < 1 := by exact_mod_cast h1
            have h2' : -1 < z := by exact_mod_cast h2
            omega
          rw [hz0, Int.cast_zero, sub_zero]
          exact ht
      have hg0 : g (τ u k (s - z), s - z) = 0 := by
        have := ht'.2.1
        rwa [hcore] at this
      have hfun : (fun x => e (core (K' u) (L' u) k x).1 0) = fun x => g (τ u k x, x) :=
        funext fun x => by rw [hcore]
      have hτd : HasDerivAt (fun x => τ u k x) (-(ε * θ u * deriv ν (s - z))) (s - z) := by
        have hν' : HasDerivAt ν (deriv ν (s - z)) (s - z) :=
          ((hνsm.differentiable (by simp)) (s - z)).hasDerivAt
        have hfun' : (fun x => τ u k x) = fun x => u - ε * θ u * ν x :=
          funext fun x => by rw [hτ, hνk]
        rw [hfun']
        exact (hν'.const_mul (ε * θ u)).const_sub u
      have hgd := HasFDerivAt.comp_hasDerivAt (f := fun x => (τ u k x, x)) (s - z)
        ((hgQ _ hQmem).differentiableAt (by simp)).hasFDerivAt
        (hτd.prodMk (hasDerivAt_id' (s - z)))
      have h2 := ht'.2.2
      rw [hfun] at h2
      have hd0 : fderiv ℝ g (τ u k (s - z), s - z) (-(ε * θ u * deriv ν (s - z)), 1) = 0 :=
        hgd.deriv.symm.trans h2
      refine hest _ hQmem _ ?_ hg0 hd0
      have hN' : |deriv ν (s - z)| ≤ |N| :=
        (hN (s - z) ⟨by linarith, by linarith⟩).trans (le_abs_self N)
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hθ01 u).1]
      calc |ε| * θ u * |deriv ν (s - z)| ≤ |ε| * 1 * |N| :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hθ01 u).2 (abs_nonneg ε)) hN'
              (abs_nonneg _) (by positivity)
        _ < δ₂ := by nlinarith [abs_nonneg ε, abs_nonneg N]
end Skein.KRel
