/-
The half-twist number of a band germ does not change along a family with immersed shadows.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwistFraming
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Analysis.AxisCrossings

/-!
# Invariance of the half-twist number while the shadows stay immersed

Let `p : M → F` be a fibred map and `G u`, `0 ≤ u ≤ 1`, a smooth family of band germs of `M`
which moves only over a disc of the base chart of one fibre chart.  As long as the shadows of
the cores stay immersed, the vertical points of the bands move, are born and die in pairs of
opposite signs, and the signed number of them, the half-twist number, does not change.

In the fibre chart the twist function `D` and the vertical component `L` of the transverse
derivative form a path `s ↦ (D, L)` in the plane without the origin: where the band is vertical
the transverse derivative is not a multiple of the velocity of the core, since the differential
of the band is injective.  The vertical points are the crossings of the axis `D = 0`, and their
signed number is a homotopy invariant of the path (`AxisCrossings.sum_sign_eq_of_homotopy`).
Outside the disc nothing moves, and the line of parameters is swept by finitely many intervals
which lie over the chart or in the part which does not move.

## Main results

* `Skein.Fibred.eq_zero_of_additive_of_isOpen_cover`: an additive function of the subintervals
  of an interval with ends in the first of two open sets covering the line, which vanishes on
  the subintervals inside the first set and on those inside the second with ends in the first,
  vanishes on the interval.
* `Skein.Fibred.twistSign_eq_of_eventually_eventually_eq`,
  `Skein.Fibred.isVerticalAt_iff_of_eventually_eventually_eq`: the vertical points and their
  signs depend only on the germs of the transverse curves at the nearby points of the core.
* `Skein.Fibred.IsFibreChart.twistLift_ne_zero`: at a vertical point the vertical component of
  the transverse derivative does not vanish.
* `Skein.Fibred.IsFibreChart.continuousAt_twistDet_family`,
  `Skein.Fibred.IsFibreChart.continuousAt_twistLift_family`: the twist function and the vertical
  component depend continuously on the time and the parameter.
* `Skein.Fibred.IsHalfTwistNumber.eq_sum_finsum`: the half-twist number as a sum over the
  components of sums over the vertical points.
* `Skein.Fibred.IsFibreChart.sum_twistSign_eq_of_immersed_of_contMDiff`,
  `Skein.Fibred.IsFibreChart.sum_twistSign_eq_of_immersed`: invariance of the signed count over
  an interval of parameters which stays over a fibre chart, for a smooth family of maps of the
  strip which is immersed along the interval, and for a family of band germs.
* `Skein.Fibred.finsum_twistSign_sub_eq`: the change of the signed count of one component along
  a family, from its change on the intervals of parameters over the chart.
* `Skein.Fibred.IsHalfTwistNumber.eq_of_immersed`: the half-twist numbers of two regular germs
  of a family which moves only over a disc of a fibre chart, with immersed shadows in between,
  are equal.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

/-! ### Sweeping an interval covered by two open sets -/

/-- An additive function of the subintervals of `[x₀, y₀]` vanishes on `[x₀, y₀]`, if the ends
`x₀` and `y₀` lie in `U`, the open sets `U` and `W` cover the line, the function vanishes on the
subintervals inside `U`, and it vanishes on the subintervals inside `W` with ends in `U` and off
a set `Z` whose complement meets every interval. -/
theorem eq_zero_of_additive_of_isOpen_cover {Δ : ℝ → ℝ → ℤ} {U W Z : Set ℝ} (hU : IsOpen U)
    (hW : IsOpen W) (hUW : U ∪ W = univ) (hZ : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, z ∉ Z)
    {x₀ y₀ : ℝ} (h : x₀ ≤ y₀)
    (hadd : ∀ x y z, x₀ ≤ x → x ≤ y → y ≤ z → z ≤ y₀ → Δ x z = Δ x y + Δ y z)
    (h1 : ∀ x y, x₀ ≤ x → x ≤ y → y ≤ y₀ → Icc x y ⊆ U → Δ x y = 0)
    (h2 : ∀ x y, x₀ ≤ x → x < y → y ≤ y₀ → x ∈ U → y ∈ U → x ∉ Z → y ∉ Z → Icc x y ⊆ W →
      Δ x y = 0)
    (hx : x₀ ∈ U) (hy : y₀ ∈ U) : Δ x₀ y₀ = 0 := by
  -- the ends of an interval inside `W` may lie in `Z`
  have h2' : ∀ x y, x₀ ≤ x → x ≤ y → y ≤ y₀ → x ∈ U → y ∈ U → Icc x y ⊆ W → Δ x y = 0 := by
    intro x y hx₀ hxy hy₀ hxU hyU hsub
    rcases hxy.eq_or_lt with rfl | hlt
    · have := hadd x x x hx₀ le_rfl le_rfl hy₀
      omega
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 hU y hyU
    obtain ⟨x', hx', hx'Z⟩ := hZ x (min (x + ε) ((x + y) / 2)) (lt_min (by linarith) (by linarith))
    obtain ⟨y', hy', hy'Z⟩ := hZ (max (y - ε') ((x + y) / 2)) y
      (max_lt (by linarith) (by linarith))
    have hx'1 : x' < x + ε := hx'.2.trans_le (min_le_left _ _)
    have hx'2 : x' < (x + y) / 2 := hx'.2.trans_le (min_le_right _ _)
    have hy'1 : y - ε' < y' := (le_max_left _ _).trans_lt hy'.1
    have hy'2 : (x + y) / 2 < y' := (le_max_right _ _).trans_lt hy'.1
    have hsub1 : Icc x x' ⊆ U := fun z hz => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2])
    have hsub2 : Icc y' y ⊆ U := fun z hz => hball' (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2])
    have h3 : Δ x' y' = 0 :=
      h2 x' y' (hx₀.trans hx'.1.le) (by linarith) (hy'.2.le.trans hy₀)
        (hsub1 (right_mem_Icc.2 hx'.1.le)) (hsub2 (left_mem_Icc.2 hy'.2.le)) hx'Z hy'Z
        fun z hz => hsub ⟨hx'.1.le.trans hz.1, hz.2.trans hy'.2.le⟩
    have h4 := hadd x x' y hx₀ hx'.1.le (by linarith [hy'.2]) hy₀
    have h5 := hadd x' y' y (hx₀.trans hx'.1.le) (by linarith) hy'.2.le hy₀
    have h6 := h1 x x' hx₀ hx'.1.le (by linarith [hy'.2]) hsub1
    have h7 := h1 y' y (by linarith [hx'.1]) hy'.2.le hy₀ hsub2
    omega
  -- a Lebesgue number of the cover of the interval
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := x₀) (b := y₀))
    (c := fun b : Bool => if b then U else W) (fun b => by cases b <;> simp [hU, hW])
    (fun x _ => by
      have hx' : x ∈ U ∪ W := hUW ▸ mem_univ x
      rcases hx' with hx' | hx'
      · exact mem_iUnion.2 ⟨true, by simpa using hx'⟩
      · exact mem_iUnion.2 ⟨false, by simpa using hx'⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt ((y₀ - x₀) / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hN
  set η : ℝ := (y₀ - x₀) / N with hη
  have hη0 : 0 ≤ η := div_nonneg (by linarith) hN0.le
  have hηδ : η < δ := by
    rw [hη, div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  set X : ℕ → ℝ := fun j => x₀ + j * η with hX
  have hXN : X N = y₀ := by
    simp only [hX, hη]
    field_simp
    ring
  have hXmono : ∀ i j : ℕ, i ≤ j → X i ≤ X j := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    simp only [hX]
    nlinarith
  have hXmem : ∀ j : ℕ, j ≤ N → X j ∈ Icc x₀ y₀ := by
    intro j hj
    refine ⟨?_, hXN ▸ hXmono j N hj⟩
    have h0 : X 0 = x₀ := by simp [hX]
    exact h0 ▸ hXmono 0 j (Nat.zero_le j)
  have hstep : ∀ j : ℕ, j < N →
      Icc (X j) (X (j + 1)) ⊆ U ∨ Icc (X j) (X (j + 1)) ⊆ W := by
    intro j hj
    obtain ⟨b, hb⟩ := hleb (X j) (hXmem j hj.le)
    have hsub : Icc (X j) (X (j + 1)) ⊆ Metric.ball (X j) δ := by
      intro z hz
      have hz2 : z ≤ X j + η := by
        have := hz.2
        simp only [hX] at this ⊢
        push_cast at this
        linarith
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1]
    cases b
    · exact Or.inr fun z hz => by simpa using hb (hsub hz)
    · exact Or.inl fun z hz => by simpa using hb (hsub hz)
  have h00 : Δ x₀ x₀ = 0 := by
    have := hadd x₀ x₀ x₀ le_rfl le_rfl le_rfl h
    omega
  have hind : ∀ j : ℕ, j ≤ N → ∃ i : ℕ, i ≤ j ∧ X i ∈ U ∧ Δ x₀ (X i) = 0 ∧
      (i = j ∨ Icc (X i) (X j) ⊆ W) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨0, le_rfl, by simpa [hX] using hx, by simpa [hX] using h00, Or.inl rfl⟩
    | succ j ih =>
      intro hj
      have hjN : j ≤ N := Nat.le_of_succ_le hj
      obtain ⟨i, hij, hiU, hi0, hiW⟩ := ih hjN
      have hjj : X j ≤ X (j + 1) := hXmono j (j + 1) (Nat.le_succ j)
      rcases hstep j hj with hjU | hjW
      · have hjmem : X j ∈ U := hjU (left_mem_Icc.2 hjj)
        have hj0 : Δ x₀ (X j) = 0 := by
          rcases hiW with rfl | hiW
          · exact hi0
          · have h3 := h2' (X i) (X j) (hXmem i (hij.trans hjN)).1 (hXmono i j hij)
              (hXmem j hjN).2 hiU hjmem hiW
            have h4 := hadd x₀ (X i) (X j) le_rfl (hXmem i (hij.trans hjN)).1
              (hXmono i j hij) (hXmem j hjN).2
            omega
        have h5 := h1 (X j) (X (j + 1)) (hXmem j hjN).1 hjj (hXmem (j + 1) hj).2 hjU
        have h6 := hadd x₀ (X j) (X (j + 1)) le_rfl (hXmem j hjN).1 hjj (hXmem (j + 1) hj).2
        exact ⟨j + 1, le_rfl, hjU (right_mem_Icc.2 hjj), by omega, Or.inl rfl⟩
      · refine ⟨i, hij.trans (Nat.le_succ j), hiU, hi0, Or.inr ?_⟩
        rcases hiW with rfl | hiW
        · exact hjW
        · intro z hz
          rcases le_total z (X j) with hzj | hzj
          · exact hiW ⟨hz.1, hzj⟩
          · exact hjW ⟨hzj, hz.2⟩
  obtain ⟨i, hiN, hiU, hi0, hiW⟩ := hind N le_rfl
  rcases hiW with rfl | hiW
  · rwa [hXN] at hi0
  · rw [hXN] at hiW
    have h3 := h2' (X i) y₀ (hXmem i hiN).1 (hXmem i hiN).2 le_rfl hiU hy hiW
    have h4 := hadd x₀ (X i) y₀ le_rfl (hXmem i hiN).1 (hXmem i hiN).2 le_rfl
    omega

/-- The sum of a function over the points of a set of reals in an interval `[x, z)` is the sum
over `[x, y)` plus the sum over `[y, z)`, if the set has finitely many points in every bounded
interval. -/
theorem finsum_mem_inter_Ico_add {S : Set ℝ} (hS : ∀ x y, (S ∩ Icc x y).Finite) (τ : ℝ → ℤ)
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    ∑ᶠ s ∈ S ∩ Ico x z, τ s = ∑ᶠ s ∈ S ∩ Ico x y, τ s + ∑ᶠ s ∈ S ∩ Ico y z, τ s := by
  have hfin : ∀ x y, (S ∩ Ico x y).Finite := fun x y =>
    (hS x y).subset (inter_subset_inter_right S Ico_subset_Icc_self)
  rw [← Ico_union_Ico_eq_Ico hxy hyz, inter_union_distrib_left]
  exact finsum_mem_union (Set.disjoint_left.2 fun s hs hs' => absurd hs.2.2 (not_lt.2 hs'.2.1))
    (hfin x y) (hfin y z)

/-! ### The vertical component of a vector modulo another -/

/-- If the horizontal parts of two vectors of space are linearly dependent, the first does not
vanish, and the second vector is not a multiple of the first, then the vertical component of the
second modulo the first does not vanish. -/
theorem lift_ne_zero_of_planeDet_eq_zero {c n : EuclideanSpace ℝ (Fin 3)}
    (hdet : planeDet (shadowL c) (shadowL n) = 0) (hc : shadowL c ≠ 0)
    (hli : ∀ μ : ℝ, n ≠ μ • c) :
    n 2 - inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c) * c 2 ≠ 0 := by
  intro h0
  have hn := shadowL_eq_smul_of_planeDet_eq_zero hdet hc
  apply hli (inner ℝ (shadowL n) (shadowL c) / inner ℝ (shadowL c) (shadowL c))
  ext k
  fin_cases k
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hn
    simpa using this
  · have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hn
    simpa using this
  · exact sub_eq_zero.1 h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Bands with the same transverse germs along a piece of the core -/

section Germs

variable {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {n n' : ℕ} {g : Fin n → ℝ × ℝ → M}
  {g' : Fin n' → ℝ × ℝ → M} {i : Fin n} {j : Fin n'}

omit [TopologicalSpace M] in
/-- The twist function at a parameter is the same for two bands whose transverse curves
`t ↦ g (s', t)` have the same germ at `t = 0` for all parameters `s'` near the given one. -/
theorem twistDet_eq_of_eventually_eventually_eq {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g' j (s', t) = g i (s', t)) :
    twistDet p e g' j s = twistDet p e g i s := by
  have h1 : (fun s' => e (p (g' j (s', 0)))) =ᶠ[𝓝 s] fun s' => e (p (g i (s', 0))) := by
    filter_upwards [h] with s' hs'
    rw [hs'.self_of_nhds]
  have h2 : (fun t => e (p (g' j (s, t)))) =ᶠ[𝓝 0] fun t => e (p (g i (s, t))) := by
    filter_upwards [h.self_of_nhds] with t ht
    rw [ht]
  rw [twistDet, twistDet, h1.deriv_eq, h2.deriv_eq]

omit [TopologicalSpace M] in
/-- The vertical component of the transverse derivative at a parameter is the same for two bands
whose transverse curves have the same germ at `t = 0` for all parameters near the given one. -/
theorem twistLift_eq_of_eventually_eventually_eq {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g' j (s', t) = g i (s', t)) :
    twistLift p e ψ g' j s = twistLift p e ψ g i s := by
  have h1 : (fun s' => e (p (g' j (s', 0)))) =ᶠ[𝓝 s] fun s' => e (p (g i (s', 0))) := by
    filter_upwards [h] with s' hs'
    rw [hs'.self_of_nhds]
  have h2 : (fun t => e (p (g' j (s, t)))) =ᶠ[𝓝 0] fun t => e (p (g i (s, t))) := by
    filter_upwards [h.self_of_nhds] with t ht
    rw [ht]
  have h3 : (fun s' => chartHeight ψ (g' j (s', 0))) =ᶠ[𝓝 s]
      fun s' => chartHeight ψ (g i (s', 0)) := by
    filter_upwards [h] with s' hs'
    rw [hs'.self_of_nhds]
  have h4 : (fun t => chartHeight ψ (g' j (s, t))) =ᶠ[𝓝 0]
      fun t => chartHeight ψ (g i (s, t)) := by
    filter_upwards [h.self_of_nhds] with t ht
    rw [ht]
  rw [twistLift, twistLift, h1.deriv_eq, h2.deriv_eq, h3.deriv_eq, h4.deriv_eq]

omit [TopologicalSpace M] in
/-- The sign of a vertical point is the same for two bands whose transverse curves have the same
germ at `t = 0` for all parameters near the given one. -/
theorem twistSign_eq_of_eventually_eventually_eq {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g' j (s', t) = g i (s', t)) :
    twistSign p e ψ g' j s = twistSign p e ψ g i s := by
  have hd : twistDet p e g' j =ᶠ[𝓝 s] twistDet p e g i := by
    filter_upwards [h.eventually_nhds] with s' hs'
    exact twistDet_eq_of_eventually_eventually_eq hs'
  rw [twistSign, twistSign, twistLift_eq_of_eventually_eventually_eq h, hd.deriv_eq]

/-- Being vertical at a parameter is the same for two bands whose transverse curves have the
same germ at `t = 0` for all parameters near the given one. -/
theorem isVerticalAt_iff_of_eventually_eventually_eq {o : Manifold.Orientation I M} {s : ℝ}
    (h : ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), g' j (s', t) = g i (s', t)) :
    IsVerticalAt o p g' j s ↔ IsVerticalAt o p g i s := by
  have hpt : g' j (s, 0) = g i (s, 0) := h.self_of_nhds.self_of_nhds
  constructor
  · rintro ⟨e, ψ, hch, hsrc, h0⟩
    exact ⟨e, ψ, hch, hpt ▸ hsrc, (twistDet_eq_of_eventually_eventually_eq h).symm.trans h0⟩
  · rintro ⟨e, ψ, hch, hsrc, h0⟩
    exact ⟨e, ψ, hch, hpt.symm ▸ hsrc, (twistDet_eq_of_eventually_eventually_eq h).trans h0⟩

end Germs

/-! ### The vertical component at a vertical point -/

section Chart

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- At a vertical point of a band with injective differential whose core has nonzero horizontal
velocity, the vertical component of the transverse derivative does not vanish. -/
theorem IsFibreChart.twistLift_ne_zero (h : IsFibreChart o p e ψ)
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n) {s : ℝ}
    (hs : g i (s, 0) ∈ range ψ)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)))
    (hne : deriv (fun s => e (p (g i (s, 0)))) s ≠ 0) (h0 : twistDet p e g i s = 0) :
    twistLift p e ψ g i s ≠ 0 := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  rw [(h.deriv_comp_curve (hg i) h1 hs).1] at hne
  rw [h.twistDet_eq hg i hs] at h0
  rw [h.twistLift_eq hg i hs]
  refine lift_ne_zero_of_planeDet_eq_zero h0 hne fun μ hμ => ?_
  have hA := h.injective_fderiv_fibreInv_comp (hg i) hs hinj
  have h2 : ((0 : ℝ), (1 : ℝ)) = μ • ((1 : ℝ), (0 : ℝ)) := hA (by rw [hμ, map_smul])
  have h3 := congrArg Prod.snd h2
  simp at h3

end Chart

/-! ### A smooth family read in a fibre chart -/

section Family

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

omit [IsManifold I ∞ M] in
/-- Each map of a smooth family of maps of the strip is smooth. -/
theorem contMDiff_of_contMDiff_family
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (u : ℝ)
    (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G u i) :=
  (hG i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))

/-- A smooth family of maps of the strip, read in a fibre chart, is smooth at the times and
parameters which it maps into the image of the chart. -/
theorem IsFibreChart.contDiffAt_fibreInv_family (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {q : ℝ × ℝ × ℝ} (hq : G q.1 i q.2 ∈ range ψ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)) q :=
  contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hq).comp q (hG i).contMDiffAt)

/-- The derivative of one map of a smooth family read in a fibre chart is the derivative of the
family read in the chart, in the directions of the strip. -/
theorem IsFibreChart.fderiv_fibreInv_family (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u : ℝ} {x : ℝ × ℝ} (hx : G u i x ∈ range ψ) (v : ℝ × ℝ) :
    fderiv ℝ (fun y => fibreInv ψ (G u i y)) x v =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)) (u, x) (0, v) := by
  have hΦd : HasFDerivAt (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2))
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)) (u, x)) (u, x) :=
    ((h.contDiffAt_fibreInv_family hG i (q := (u, x)) hx).differentiableAt (by simp)).hasFDerivAt
  have hι : HasFDerivAt (fun y : ℝ × ℝ => ((u, y) : ℝ × ℝ × ℝ))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) x := hasFDerivAt_prodMk_right u x
  have hc : HasFDerivAt (fun y => fibreInv ψ (G u i y))
      ((fderiv ℝ (fun q : ℝ × ℝ × ℝ => fibreInv ψ (G q.1 i q.2)) (u, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x := hΦd.comp x hι
  rw [hc.fderiv]
  simp

/-- The derivative of the maps of a smooth family read in a fibre chart, at the points of the
cores and applied to a fixed vector, depends continuously on the time and the parameter. -/
theorem IsFibreChart.continuousAt_fderiv_fibreInv_family (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ) (v : ℝ × ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ (fun y => fibreInv ψ (G q.1 i y)) (q.2, 0) v)
      (u, s) := by
  set Φ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ (G q.1 i q.2) with hΦ
  have hcont : Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) :=
    (hG i).continuous.comp (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (by fun_prop)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, s), G q.1 i (q.2, 0) ∈ range ψ :=
    hcont.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)
  have hA : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ Φ (q.1, q.2, 0)) (u, s) :=
    ContinuousAt.comp (g := fderiv ℝ Φ) (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
      ((h.contDiffAt_fibreInv_family hG i (q := (u, s, 0)) hs).fderiv_right (m := ∞)
        (by simp)).continuousAt (by fun_prop)
  have hAv : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ Φ (q.1, q.2, 0) (0, v)) (u, s) :=
    hA.clm_apply continuousAt_const
  refine hAv.congr ?_
  filter_upwards [hev] with q hq
  exact (h.fderiv_fibreInv_family hG i hq v).symm

/-- The twist functions of the maps of a smooth family, in a fibre chart, depend continuously on
the time and the parameter, where the core point lies in the chart. -/
theorem IsFibreChart.continuousAt_twistDet_family (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ) :
    ContinuousAt (fun q : ℝ × ℝ => twistDet p e (G q.1) i q.2) (u, s) := by
  have hcont : Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) :=
    (hG i).continuous.comp (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (by fun_prop)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, s), G q.1 i (q.2, 0) ∈ range ψ :=
    hcont.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)
  have hT := h.continuousAt_fderiv_fibreInv_family hG i hs (1, 0)
  have hN := h.continuousAt_fderiv_fibreInv_family hG i hs (0, 1)
  have hF := continuousAt_planeDet_comp (shadowL.continuous.continuousAt.comp hT)
    (shadowL.continuous.continuousAt.comp hN)
  refine hF.congr ?_
  filter_upwards [hev] with q hq
  exact (h.twistDet_eq (fun i => contMDiff_of_contMDiff_family hG q.1 i) i hq).symm

/-- The vertical components of the transverse derivatives of the maps of a smooth family, in a
fibre chart, depend continuously on the time and the parameter, where the core point lies in the
chart and the core has nonzero horizontal velocity. -/
theorem IsFibreChart.continuousAt_twistLift_family (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {u s : ℝ} (hs : G u i (s, 0) ∈ range ψ)
    (hne : deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => twistLift p e ψ (G q.1) i q.2) (u, s) := by
  have hcont : Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) :=
    (hG i).continuous.comp (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (by fun_prop)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (u, s), G q.1 i (q.2, 0) ∈ range ψ :=
    hcont.continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hs)
  have hT := h.continuousAt_fderiv_fibreInv_family hG i hs (1, 0)
  have hN := h.continuousAt_fderiv_fibreInv_family hG i hs (0, 1)
  have hsT : ContinuousAt (fun q : ℝ × ℝ =>
      shadowL (fderiv ℝ (fun y => fibreInv ψ (G q.1 i y)) (q.2, 0) (1, 0))) (u, s) :=
    shadowL.continuous.continuousAt.comp hT
  have hsN : ContinuousAt (fun q : ℝ × ℝ =>
      shadowL (fderiv ℝ (fun y => fibreInv ψ (G q.1 i y)) (q.2, 0) (0, 1))) (u, s) :=
    shadowL.continuous.continuousAt.comp hN
  have hT2 : ContinuousAt (fun q : ℝ × ℝ =>
      fderiv ℝ (fun y => fibreInv ψ (G q.1 i y)) (q.2, 0) (1, 0) 2) (u, s) :=
    (PiLp.continuous_apply 2 _ 2).continuousAt.comp hT
  have hN2 : ContinuousAt (fun q : ℝ × ℝ =>
      fderiv ℝ (fun y => fibreInv ψ (G q.1 i y)) (q.2, 0) (0, 1) 2) (u, s) :=
    (PiLp.continuous_apply 2 _ 2).continuousAt.comp hN
  have h1 : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  rw [(h.deriv_comp_curve (contMDiff_of_contMDiff_family hG u i) h1 hs).1] at hne
  have hF := hN2.sub (((hsN.inner hsT).div (hsT.inner hsT) (inner_self_ne_zero.2 hne)).mul hT2)
  refine hF.congr ?_
  filter_upwards [hev] with q hq
  exact (h.twistLift_eq (fun i => contMDiff_of_contMDiff_family hG q.1 i) i hq).symm

end Family

/-! ### Signed counts of the vertical points of a band germ -/

section Count

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {g : Fin n → ℝ × ℝ → M}

/-- A regular band germ has finitely many vertical points with parameter in a bounded
interval. -/
theorem IsRegularGerm.finite_isVerticalAt_inter_Icc (hp : IsFibred o p)
    (hg : IsRegularGerm o p g) (i : Fin n) (x y : ℝ) :
    ({s | IsVerticalAt o p g i s} ∩ Icc x y).Finite := by
  choose N hN hNeq using fun s₀ : ℝ => hg.exists_mem_nhds_forall_isVerticalAt_eq hp i s₀
  obtain ⟨t, -, ht⟩ := (isCompact_Icc : IsCompact (Icc x y)).elim_nhds_subcover N
    fun s _ => hN s
  refine t.finite_toSet.subset fun s hs => ?_
  obtain ⟨z, hz, hsz⟩ := Set.mem_iUnion₂.1 (ht hs.2)
  have hsz' : s = z := hNeq z s hsz hs.1
  rw [hsz']
  exact hz

/-- The vertical points of a regular band germ have a sign which does not depend on the fibre
chart: there is a function of the parameters of the cores whose value at every vertical point is
the sign computed in any fibre chart. -/
theorem IsRegularGerm.exists_forall_eq_twistSign (hp : IsFibred o p)
    (hg : IsRegularGerm o p g) :
    ∃ τ : Fin n → ℝ → ℤ, ∀ i s, IsVerticalAt o p g i s → ∀ e ψ, IsFibreChart o p e ψ →
      p (g i (s, 0)) ∈ e.source → τ i s = twistSign p e ψ g i s := by
  choose eC ψC hC hsrcC using fun x : Fin n × ℝ => hp (g x.1 (x.2, 0)) (hg.1.2.2.2.2 x.1 x.2)
  refine ⟨fun i s => twistSign p (eC (i, s)) (ψC (i, s)) g i s, fun i s hv e' ψ' h' hsrc' => ?_⟩
  obtain ⟨e₁, ψ₁, h₁, hsrc₁, h0₁⟩ := hv
  have hint := hg.1.2.2.2.2 i s
  have hr := (hC (i, s)).mem_range _ hint (hsrcC (i, s))
  have hr' := h'.mem_range _ hint hsrc'
  have hr₁ := h₁.mem_range _ hint hsrc₁
  have h0 : twistDet p (eC (i, s)) g i s = 0 :=
    h₁.twistDet_eq_zero_of_twistDet_eq_zero (hC (i, s)) hg.1.1 i hr₁ hr h0₁
  have hne : deriv (fun s' => eC (i, s) (p (g i (s', 0)))) s ≠ 0 :=
    hg.2.1.1 (eC (i, s)) (ψC (i, s)) (hC (i, s)) i s (Set.mem_univ _) (hsrcC (i, s))
  exact ((hC (i, s)).twistSign_eq h' hg.1.1 i hr hr' h0 hne).symm

/-- The half-twist number of a band germ is the sum, over the components, of the signs of the
vertical points with parameter in `[0, 1)`, for any function which gives the sign of every
vertical point. -/
theorem IsHalfTwistNumber.eq_sum_finsum (hp : IsFibred o p)
    (hint : ∀ i s, I.IsInteriorPoint (g i (s, 0))) {k : ℤ} (hk : IsHalfTwistNumber o p g k)
    {τ : Fin n → ℝ → ℤ}
    (hτ : ∀ i s, IsVerticalAt o p g i s → ∀ e ψ, IsFibreChart o p e ψ →
      p (g i (s, 0)) ∈ e.source → τ i s = twistSign p e ψ g i s) :
    k = ∑ i, ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico (0 : ℝ) 1, τ i s := by
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hk
  rw [← Finset.sum_fiberwise V (fun x => x.1) σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn (fun s : ℝ => (i, s)) ⟨?_, ?_, ?_⟩ ?_).symm
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨(hV (i, s)).2 ⟨hs.2, hs.1⟩, rfl⟩
  · intro s _ s' _ hss
    exact (Prod.mk.inj hss).2
  · rintro ⟨j, s⟩ hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hxV, rfl⟩ := hx
    exact ⟨s, ⟨((hV (j, s)).1 hxV).2, ((hV (j, s)).1 hxV).1⟩, rfl⟩
  · intro s hs
    obtain ⟨e, ψ, h, hsrc⟩ := hp (g i (s, 0)) (hint i s)
    rw [hτ i s hs.1 e ψ h hsrc]
    exact (hσ (i, s) ((hV (i, s)).2 ⟨hs.2, hs.1⟩) e ψ h hsrc).symm

/-- The signed count of the vertical points of a band germ with parameter in an interval does
not change when the interval is moved by a period. -/
theorem finsum_isVerticalAt_add_one (hp : IsFibred o p) (hg : IsBandGerm I g) (i : Fin n)
    {τ : ℝ → ℤ}
    (hτ : ∀ s, IsVerticalAt o p g i s → ∀ e ψ, IsFibreChart o p e ψ →
      p (g i (s, 0)) ∈ e.source → τ s = twistSign p e ψ g i s) (x y : ℝ) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico (x + 1) (y + 1), τ s =
      ∑ᶠ s ∈ {s | IsVerticalAt o p g i s} ∩ Ico x y, τ s := by
  have hper := hg.2.1 i
  have hv : ∀ s, IsVerticalAt o p g i (s + 1) ↔ IsVerticalAt o p g i s := fun s => by
    have := isVerticalAt_add_intCast (o := o) (p := p) i hper 1 s
    simpa using this
  refine (finsum_mem_eq_of_bijOn (fun s : ℝ => s + 1) ⟨?_, ?_, ?_⟩ ?_).symm
  · intro s hs
    exact ⟨(hv s).2 hs.1, by linarith [hs.2.1], by linarith [hs.2.2]⟩
  · intro s _ s' _ hss
    exact add_right_cancel hss
  · intro z hz
    refine ⟨z - 1, ⟨(hv (z - 1)).1 (by rw [sub_add_cancel]; exact hz.1),
      by linarith [hz.2.1], by linarith [hz.2.2]⟩, sub_add_cancel z 1⟩
  · intro s hs
    obtain ⟨e, ψ, h, hsrc⟩ := hp (g i (s, 0)) (hg.2.2.2.2 i s)
    have hpt : g i (s + 1, 0) = g i (s, 0) := hper s 0
    rw [hτ s hs.1 e ψ h hsrc, hτ (s + 1) ((hv s).2 hs.1) e ψ h (hpt ▸ hsrc)]
    have := twistSign_add_intCast (p := p) (e := e) (ψ := ψ) i hper 1 s
    simpa using this.symm

end Count
/-! ### Invariance over the domain of a fibre chart -/

section Invariance

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

/-- Let a jointly smooth family of maps of the strip have, for the parameters of an interval
`[x, y]` and the times of `[a, b]`, injective differential at the points of its `i`-th core,
which are interior points lying over the domain of a fibre chart, and nonzero horizontal
velocity there.  If at the times `a` and `b` the zeros of the twist function in `[x, y]` are
simple and different from `x` and `y`, and if the twist function and the vertical component
either do not depend on the time at `x` and at `y` or take the same values at `x` and at `y` at
all times, then the sum of the signs of the vertical points of `[x, y]` is the same at the two
times.  Nothing is asked of the family away from the interval. -/
theorem IsFibreChart.sum_twistSign_eq_of_immersed_of_contMDiff (h : IsFibreChart o p e ψ)
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) (i : Fin n)
    {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y)
    (hinj : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G u i) (s, 0)))
    (hint : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, I.IsInteriorPoint (G u i (s, 0)))
    (hsrc : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source)
    (himm : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0)
    (hends : (∀ u ∈ Icc a b,
        (twistDet p e (G u) i x = twistDet p e (G a) i x ∧
          twistLift p e ψ (G u) i x = twistLift p e ψ (G a) i x) ∧
        twistDet p e (G u) i y = twistDet p e (G a) i y ∧
          twistLift p e ψ (G u) i y = twistLift p e ψ (G a) i y) ∨
      ∀ u ∈ Icc a b, twistDet p e (G u) i y = twistDet p e (G u) i x ∧
        twistLift p e ψ (G u) i y = twistLift p e ψ (G u) i x)
    (hsa : ∀ s ∈ Icc x y, twistDet p e (G a) i s = 0 → deriv (twistDet p e (G a) i) s ≠ 0)
    (hsb : ∀ s ∈ Icc x y, twistDet p e (G b) i s = 0 → deriv (twistDet p e (G b) i) s ≠ 0)
    (hxa : twistDet p e (G a) i x ≠ 0) (hya : twistDet p e (G a) i y ≠ 0)
    (hxb : twistDet p e (G b) i x ≠ 0) (hyb : twistDet p e (G b) i y ≠ 0) {Za Zb : Finset ℝ}
    (hZa : ∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ twistDet p e (G a) i s = 0)
    (hZb : ∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ twistDet p e (G b) i s = 0) :
    ∑ s ∈ Za, twistSign p e ψ (G a) i s = ∑ s ∈ Zb, twistSign p e ψ (G b) i s := by
  have hr : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, G u i (s, 0) ∈ range ψ := fun u hu s hs =>
    h.mem_range _ (hint u hu s hs) (hsrc u hu s hs)
  have key := AxisCrossings.sum_sign_eq_of_homotopy (D := fun u s => twistDet p e (G u) i s)
    (L := fun u s => twistLift p e ψ (G u) i s) hab hxy
    (fun q hq => (h.continuousAt_twistDet_family hG i
      (hr q.1 hq.1 q.2 hq.2)).continuousWithinAt)
    (fun q hq => (h.continuousAt_twistLift_family hG i (hr q.1 hq.1 q.2 hq.2)
      (himm q.1 hq.1 q.2 hq.2)).continuousWithinAt)
    (fun u hu s hs h0 => h.twistLift_ne_zero (contMDiff_of_contMDiff_family hG u) i
      (hr u hu s hs) (hinj u hu s hs) (himm u hu s hs) h0)
    hends hsa hsb hxa hya hxb hyb hZa hZb
  simp only [twistSign, neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg key

/-- Let the cores of a smooth family of band germs, for the parameters of an interval `[x, y]`
and the times of `[a, b]`, lie over the domain of a fibre chart and have nonzero horizontal
velocity there.  If at the times `a` and `b` the zeros of the twist function in `[x, y]` are
simple and different from `x` and `y`, and if either the twist function and the vertical
component at `x` and at `y` do not depend on the time or `[x, y]` is a period, then the sum of
the signs of the vertical points of `[x, y]` is the same at the two times. -/
theorem IsFibreChart.sum_twistSign_eq_of_immersed (h : IsFibreChart o p e ψ)
    (hG : IsGermFamily I G) (i : Fin n) {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hxy : x ≤ y) (hsrc : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source)
    (himm : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0)
    (hends : (∀ u ∈ Icc a b,
        (twistDet p e (G u) i x = twistDet p e (G a) i x ∧
          twistLift p e ψ (G u) i x = twistLift p e ψ (G a) i x) ∧
        twistDet p e (G u) i y = twistDet p e (G a) i y ∧
          twistLift p e ψ (G u) i y = twistLift p e ψ (G a) i y) ∨ y = x + 1)
    (hsa : ∀ s ∈ Icc x y, twistDet p e (G a) i s = 0 → deriv (twistDet p e (G a) i) s ≠ 0)
    (hsb : ∀ s ∈ Icc x y, twistDet p e (G b) i s = 0 → deriv (twistDet p e (G b) i) s ≠ 0)
    (hxa : twistDet p e (G a) i x ≠ 0) (hya : twistDet p e (G a) i y ≠ 0)
    (hxb : twistDet p e (G b) i x ≠ 0) (hyb : twistDet p e (G b) i y ≠ 0) {Za Zb : Finset ℝ}
    (hZa : ∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ twistDet p e (G a) i s = 0)
    (hZb : ∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ twistDet p e (G b) i s = 0) :
    ∑ s ∈ Za, twistSign p e ψ (G a) i s = ∑ s ∈ Zb, twistSign p e ψ (G b) i s := by
  have hIcc : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.trans hu.1, hu.2.trans hb⟩
  refine h.sum_twistSign_eq_of_immersed_of_contMDiff hG.1 i hab hxy
    (fun u hu s _ => (hG.2 u (hIcc u hu)).2.2.1 i s)
    (fun u hu s _ => (hG.2 u (hIcc u hu)).2.2.2.2 i s) hsrc himm ?_ hsa hsb hxa hya hxb hyb
    hZa hZb
  rcases hends with hends | rfl
  · exact Or.inl hends
  · refine Or.inr fun u hu => ⟨?_, ?_⟩
    · have := twistDet_add_intCast (p := p) (e := e) i ((hG.2 u (hIcc u hu)).2.1 i) 1 x
      simpa using this
    · have := twistLift_add_intCast (p := p) (e := e) (ψ := ψ) i
        ((hG.2 u (hIcc u hu)).2.1 i) 1 x
      simpa using this

end Invariance
/-! ### Invariance of the half-twist number -/

section HalfTwistNumber

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}

/-- **The change of the signed count of the vertical points of one component along a family.**
Let a smooth family of band germs move only over a disc of the base chart `e` of a fibre chart,
with regular germs at the times `a` and `b`, and let `J` be an additive function of intervals of
parameters, of period `1`, which vanishes on the intervals along which the `i`-th core does not
move.  Suppose that on every interval `[x, y]` of length at most `1` whose core points stay over
the domain of `e`, with ends off a given set `Q` which has finitely many points in every bounded
interval, and such that either the twist function and the vertical component at `x` and at `y`
do not depend on the time or `[x, y]` is a period, the sum of the signs of the vertical points
at the time `a` minus the sum at the time `b` is `J x y`.  Then the same holds for the sums over
the vertical points of the `i`-th component with parameter in `[0, 1)`. -/
theorem finsum_twistSign_sub_eq [T2Space F] (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b))
    (i : Fin n) {τa τb : ℝ → ℤ}
    (hτa : ∀ s, IsVerticalAt o p (G a) i s → ∀ e' ψ', IsFibreChart o p e' ψ' →
      p (G a i (s, 0)) ∈ e'.source → τa s = twistSign p e' ψ' (G a) i s)
    (hτb : ∀ s, IsVerticalAt o p (G b) i s → ∀ e' ψ', IsFibreChart o p e' ψ' →
      p (G b i (s, 0)) ∈ e'.source → τb s = twistSign p e' ψ' (G b) i s)
    {Q : Set ℝ} (hQ : ∀ x y, (Q ∩ Icc x y).Finite)
    {J : ℝ → ℝ → ℤ} (hJadd : ∀ x y z, x ≤ y → y ≤ z → J x z = J x y + J y z)
    (hJper : ∀ x y, J (x + 1) (y + 1) = J x y)
    (hJ0 : ∀ x y, x ≤ y → (∀ s ∈ Icc x y, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ᶠ s' in 𝓝 s, G u i (s', 0) = G 0 i (s', 0)) → J x y = 0)
    (key : ∀ x y, x < y → y ≤ x + 1 →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source) →
      ((∀ u ∈ Icc a b,
          (twistDet p e (G u) i x = twistDet p e (G a) i x ∧
            twistLift p e ψ (G u) i x = twistLift p e ψ (G a) i x) ∧
          twistDet p e (G u) i y = twistDet p e (G a) i y ∧
            twistLift p e ψ (G u) i y = twistLift p e ψ (G a) i y) ∨ y = x + 1) →
      twistDet p e (G a) i x ≠ 0 → twistDet p e (G a) i y ≠ 0 →
      twistDet p e (G b) i x ≠ 0 → twistDet p e (G b) i y ≠ 0 → x ∉ Q → y ∉ Q →
      ∀ Za Zb : Finset ℝ, (∀ s, s ∈ Za ↔ s ∈ Icc x y ∧ twistDet p e (G a) i s = 0) →
        (∀ s, s ∈ Zb ↔ s ∈ Icc x y ∧ twistDet p e (G b) i s = 0) →
        ∑ s ∈ Za, twistSign p e ψ (G a) i s - ∑ s ∈ Zb, twistSign p e ψ (G b) i s = J x y) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p (G a) i s} ∩ Ico (0 : ℝ) 1, τa s -
      ∑ᶠ s ∈ {s | IsVerticalAt o p (G b) i s} ∩ Ico (0 : ℝ) 1, τb s = J 0 1 := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hIcc : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.trans hu.1, hu.2.trans hb⟩
  have hga := hG.2 a haI
  have hgb := hG.2 b hbI
  set Sa : Set ℝ := {s | IsVerticalAt o p (G a) i s} with hSa
  set Sb : Set ℝ := {s | IsVerticalAt o p (G b) i s} with hSb
  have hfa := hra.finite_isVerticalAt_inter_Icc hp i
  have hfb := hrb.finite_isVerticalAt_inter_Icc hp i
  have hv1a : ∀ s, IsVerticalAt o p (G a) i (s + 1) ↔ IsVerticalAt o p (G a) i s := fun s => by
    have := isVerticalAt_add_intCast (o := o) (p := p) i (hga.2.1 i) 1 s
    simpa using this
  have hv1b : ∀ s, IsVerticalAt o p (G b) i (s + 1) ↔ IsVerticalAt o p (G b) i s := fun s => by
    have := isVerticalAt_add_intCast (o := o) (p := p) i (hgb.2.1 i) 1 s
    simpa using this
  -- every interval contains a parameter which is vertical at neither time
  have hZfin : ∀ x y : ℝ, ((Sa ∪ Sb ∪ Q) ∩ Icc x y).Finite := fun x y => by
    rw [union_inter_distrib_right, union_inter_distrib_right]
    exact ((hfa x y).union (hfb x y)).union (hQ x y)
  have hZ : ∀ x y : ℝ, x < y → ∃ z ∈ Ioo x y, z ∉ Sa ∪ Sb ∪ Q := by
    intro x y hxy
    obtain ⟨z, hz, hzn⟩ := (Ioo_infinite hxy).exists_notMem_finite (hZfin x y)
    exact ⟨z, hz, fun hzS => hzn ⟨hzS, Ioo_subset_Icc_self hz⟩⟩
  -- the parameters which leave the disc, and the parameters which stay over the chart
  set K : Set F := e.symm '' Metric.closedBall 0 r with hK
  have hKc : IsClosed K := (hψ.isCompact_symm_image (isCompact_closedBall 0 r)).isClosed
  have hKsrc : K ⊆ e.source := fun y hy => (hψ.mem_symm_image_iff.1 hy).1
  have hcG : Continuous fun q : ℝ × ℝ => G q.1 i (q.2, 0) :=
    (hG.1 i).continuous.comp (f := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (by fun_prop)
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      ContinuousAt (fun q : ℝ × ℝ => p (G q.1 i (q.2, 0))) (u, s) := fun u hu s =>
    ContinuousAt.comp (g := p) (f := fun q : ℝ × ℝ => G q.1 i (q.2, 0))
      (hp.continuousAt ((hG.2 u hu).2.2.2.2 i s)) hcG.continuousAt
  set U : Set ℝ := {s | ∃ u ∈ Icc (0 : ℝ) 1, p (G u i (s, 0)) ∉ K} with hU
  set W : Set ℝ := {s | ∀ u ∈ Icc (0 : ℝ) 1, p (G u i (s, 0)) ∈ e.source} with hW
  have hUo : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨u, hu, hs⟩
    have h1 : ContinuousAt (fun s' : ℝ => p (G u i (s', 0))) s :=
      ContinuousAt.comp (g := fun q : ℝ × ℝ => p (G q.1 i (q.2, 0))) (f := fun s' : ℝ => (u, s'))
        (hc u hu s) (by fun_prop)
    filter_upwards [h1.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hs)] with s' hs'
    exact ⟨u, hu, hs'⟩
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (P := fun s' u => p (G u i (s', 0)) ∈ e.source) fun u hu => ?_
    have h1 := (hc u hu s).preimage_mem_nhds (e.open_source.mem_nhds (hs u hu))
    exact (continuous_swap.tendsto (s, u)).eventually h1
  have hUW : U ∪ W = univ := by
    refine eq_univ_of_forall fun s => ?_
    by_cases hs : s ∈ U
    · exact Or.inl hs
    · refine Or.inr fun u hu => hKsrc ?_
      by_contra hcon
      exact hs ⟨u, hu, hcon⟩
  -- the transverse germs do not depend on the time at the parameters which leave the disc
  have hstat : ∀ s ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ᶠ s' in 𝓝 s, ∀ᶠ t in 𝓝 (0 : ℝ), G u i (s', t) = G u' i (s', t) := by
    intro s hs u hu u' hu'
    filter_upwards [hUo.mem_nhds hs] with s' hs'
    rcases hloc i s' with h | h
    · filter_upwards [h u hu, h u' hu'] with t ht ht'
      rw [ht, ht']
    · obtain ⟨u₁, hu₁, hn⟩ := hs'
      exact absurd (h u₁ hu₁) hn
  have hiff : ∀ s ∈ U, (IsVerticalAt o p (G a) i s ↔ IsVerticalAt o p (G b) i s) :=
    fun s hs => isVerticalAt_iff_of_eventually_eventually_eq (g' := G a) (g := G b)
      (hstat s hs a haI b hbI)
  -- the difference of the signed counts at the two times, as a function of intervals
  set Δ : ℝ → ℝ → ℤ := fun x y =>
    ∑ᶠ s ∈ Sa ∩ Ico x y, τa s - ∑ᶠ s ∈ Sb ∩ Ico x y, τb s - J x y with hΔ
  have hadd : ∀ x y z, x ≤ y → y ≤ z → Δ x z = Δ x y + Δ y z := by
    intro x y z hxy hyz
    simp only [hΔ]
    rw [finsum_mem_inter_Ico_add hfa τa hxy hyz, finsum_mem_inter_Ico_add hfb τb hxy hyz,
      hJadd x y z hxy hyz]
    ring
  have hshift : ∀ x y, Δ (x + 1) (y + 1) = Δ x y := by
    intro x y
    simp only [hΔ]
    rw [finsum_isVerticalAt_add_one hp hga i hτa, finsum_isVerticalAt_add_one hp hgb i hτb,
      hJper]
  have h1 : ∀ x y, x ≤ y → Icc x y ⊆ U → Δ x y = 0 := by
    intro x y hxy hsub
    have hU' : ∀ s ∈ Ico x y, s ∈ U := fun s hs => hsub (Ico_subset_Icc_self hs)
    have hE : J x y = 0 := hJ0 x y hxy fun s hs u hu =>
      (hstat s (hsub hs) u hu 0 h0I).mono fun s' hs' => hs'.self_of_nhds
    simp only [hΔ]
    rw [hE, sub_zero, sub_eq_zero]
    refine finsum_mem_congr ?_ fun s hs => ?_
    · ext s
      exact ⟨fun hs => ⟨(hiff s (hU' s hs.2)).1 hs.1, hs.2⟩,
        fun hs => ⟨(hiff s (hU' s hs.2)).2 hs.1, hs.2⟩⟩
    · obtain ⟨e', ψ', h', hsrc'⟩ := hp (G a i (s, 0)) (hga.2.2.2.2 i s)
      have hst := hstat s (hU' s hs.2) a haI b hbI
      have hpt : G a i (s, 0) = G b i (s, 0) := hst.self_of_nhds.self_of_nhds
      rw [hτa s ((hiff s (hU' s hs.2)).2 hs.1) e' ψ' h' hsrc',
        hτb s hs.1 e' ψ' h' (hpt ▸ hsrc')]
      exact twistSign_eq_of_eventually_eventually_eq hst
  -- an interval over the chart whose ends do not move, or which is a period
  have hkey : ∀ x y, x < y → y ≤ x + 1 → x ∉ Sa → x ∉ Sb → y ∉ Sa → y ∉ Sb → x ∉ Q → y ∉ Q →
      Icc x y ⊆ W → ((x ∈ U ∧ y ∈ U) ∨ y = x + 1) → Δ x y = 0 := by
    intro x y hxy hy1 hxa hxb hya hyb hxQ hyQ hsub hends
    have hsrc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source :=
      fun u hu s hs => hsub hs u hu
    have hva : ∀ s ∈ Icc x y, (IsVerticalAt o p (G a) i s ↔ twistDet p e (G a) i s = 0) :=
      fun s hs => hψ.isVerticalAt_iff hga.1 i (hga.2.2.2.2 i s) (hsrc a haI s hs)
    have hvb : ∀ s ∈ Icc x y, (IsVerticalAt o p (G b) i s ↔ twistDet p e (G b) i s = 0) :=
      fun s hs => hψ.isVerticalAt_iff hgb.1 i (hgb.2.2.2.2 i s) (hsrc b hbI s hs)
    have hxI : x ∈ Icc x y := left_mem_Icc.2 hxy.le
    have hyI : y ∈ Icc x y := right_mem_Icc.2 hxy.le
    have hsum := key x y hxy hy1 hsrc
      (by
        rcases hends with ⟨hxU, hyU⟩ | hy1
        · refine Or.inl fun u hu => ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · exact twistDet_eq_of_eventually_eventually_eq (hstat x hxU u (hIcc u hu) a haI)
          · exact twistLift_eq_of_eventually_eventually_eq (hstat x hxU u (hIcc u hu) a haI)
          · exact twistDet_eq_of_eventually_eventually_eq (hstat y hyU u (hIcc u hu) a haI)
          · exact twistLift_eq_of_eventually_eventually_eq (hstat y hyU u (hIcc u hu) a haI)
        · exact Or.inr hy1)
      (fun h0 => hxa ((hva x hxI).2 h0)) (fun h0 => hya ((hva y hyI).2 h0))
      (fun h0 => hxb ((hvb x hxI).2 h0)) (fun h0 => hyb ((hvb y hyI).2 h0)) hxQ hyQ
      (hfa x y).toFinset (hfb x y).toFinset
      (fun s => by
        rw [Set.Finite.mem_toFinset]
        exact ⟨fun hs => ⟨hs.2, (hva s hs.2).1 hs.1⟩, fun hs => ⟨(hva s hs.1).2 hs.2, hs.1⟩⟩)
      (fun s => by
        rw [Set.Finite.mem_toFinset]
        exact ⟨fun hs => ⟨hs.2, (hvb s hs.2).1 hs.1⟩, fun hs => ⟨(hvb s hs.1).2 hs.2, hs.1⟩⟩)
    have hca : ∑ᶠ s ∈ Sa ∩ Ico x y, τa s =
        ∑ s ∈ (hfa x y).toFinset, twistSign p e ψ (G a) i s := by
      have hset : Sa ∩ Ico x y = Sa ∩ Icc x y := by
        ext s
        constructor
        · exact fun hs => ⟨hs.1, Ico_subset_Icc_self hs.2⟩
        · rintro ⟨hs, hsI⟩
          exact ⟨hs, hsI.1, lt_of_le_of_ne hsI.2 fun hsy => hya (hsy ▸ hs)⟩
      rw [hset, finsum_mem_eq_finite_toFinset_sum _ (hfa x y)]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Set.Finite.mem_toFinset] at hs
      exact hτa s hs.1 e ψ hψ (hsrc a haI s hs.2)
    have hcb : ∑ᶠ s ∈ Sb ∩ Ico x y, τb s =
        ∑ s ∈ (hfb x y).toFinset, twistSign p e ψ (G b) i s := by
      have hset : Sb ∩ Ico x y = Sb ∩ Icc x y := by
        ext s
        constructor
        · exact fun hs => ⟨hs.1, Ico_subset_Icc_self hs.2⟩
        · rintro ⟨hs, hsI⟩
          exact ⟨hs, hsI.1, lt_of_le_of_ne hsI.2 fun hsy => hyb (hsy ▸ hs)⟩
      rw [hset, finsum_mem_eq_finite_toFinset_sum _ (hfb x y)]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Set.Finite.mem_toFinset] at hs
      exact hτb s hs.1 e ψ hψ (hsrc b hbI s hs.2)
    simp only [hΔ]
    rw [hca, hcb, hsum, sub_self]
  -- the interval `[0, 1)` may be replaced by any interval of length one which begins in it
  have hred : ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ 1 → Δ x₀ (x₀ + 1) = 0 → Δ 0 1 = 0 := by
    intro x₀ h0 h1' hx
    have e1 := hadd 0 x₀ 1 h0 h1'
    have e2 := hadd x₀ 1 (x₀ + 1) h1' (by linarith)
    have e3 := hshift 0 x₀
    rw [zero_add] at e3
    omega
  have hfinal : Δ 0 1 = 0 := by
    by_cases hne : U.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      have hUper : ∀ s ∈ U, ∀ k : ℤ, s + k ∈ U := by
        rintro s ⟨u, hu, hs⟩ k
        refine ⟨u, hu, ?_⟩
        rw [apply_add_int_of_periodic ((hG.2 u hu).2.1 i) k s 0]
        exact hs
      have hx₀ : Int.fract s₀ ∈ U := by
        have := hUper s₀ hs₀ (-⌊s₀⌋)
        rwa [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
      have hx₁ : Int.fract s₀ + 1 ∈ U := by
        have := hUper _ hx₀ 1
        rwa [Int.cast_one] at this
      refine hred (Int.fract s₀) (Int.fract_nonneg s₀) (Int.fract_lt_one s₀).le ?_
      exact eq_zero_of_additive_of_isOpen_cover hUo hWo hUW hZ (by linarith)
        (fun x y z _ hxy hyz _ => hadd x y z hxy hyz) (fun x y _ hxy _ hsub => h1 x y hxy hsub)
        (fun x y hx hxy hy hxU hyU hxZ hyZ hsub => hkey x y hxy (by linarith)
          (fun h => hxZ (Or.inl (Or.inl h))) (fun h => hxZ (Or.inl (Or.inr h)))
          (fun h => hyZ (Or.inl (Or.inl h))) (fun h => hyZ (Or.inl (Or.inr h)))
          (fun h => hxZ (Or.inr h)) (fun h => hyZ (Or.inr h)) hsub (Or.inl ⟨hxU, hyU⟩))
        hx₀ hx₁
    · have hWall : ∀ s, s ∈ W := fun s => by
        have hs : s ∈ U ∪ W := hUW ▸ mem_univ s
        rcases hs with hs | hs
        · exact absurd ⟨s, hs⟩ hne
        · exact hs
      have hfin : ((Sa ∪ Sb ∪ Q) ∩ Icc 0 1 ∪ (fun s : ℝ => s + 1) ⁻¹' (Q ∩ Icc 1 2)).Finite :=
        (hZfin 0 1).union ((hQ 1 2).preimage (add_left_injective (1 : ℝ)).injOn)
      obtain ⟨x₀, hx₀, hx₀Z⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite hfin
      have hx₀Z1 : x₀ ∉ Sa ∪ Sb ∪ Q := fun h => hx₀Z (Or.inl ⟨h, Ioo_subset_Icc_self hx₀⟩)
      have hx₀Z2 : x₀ + 1 ∉ Q := fun h =>
        hx₀Z (Or.inr ⟨h, by linarith [hx₀.1], by linarith [hx₀.2]⟩)
      exact hred x₀ hx₀.1.le hx₀.2.le (hkey x₀ (x₀ + 1) (by linarith) le_rfl
        (fun h => hx₀Z1 (Or.inl (Or.inl h))) (fun h => hx₀Z1 (Or.inl (Or.inr h)))
        (fun h => hx₀Z1 (Or.inl (Or.inl ((hv1a x₀).1 h))))
        (fun h => hx₀Z1 (Or.inl (Or.inr ((hv1b x₀).1 h)))) (fun h => hx₀Z1 (Or.inr h)) hx₀Z2
        (fun s _ => hWall s) (Or.inr rfl))
  simp only [hΔ] at hfinal
  exact sub_eq_zero.1 hfinal

/-- **The signed count of the vertical points of one component does not change while its shadow
stays immersed.**  Let a smooth family of band germs move only over a disc of the base chart `e`
of a fibre chart, and let the shadow of its `i`-th core be immersed over the domain of `e` at
all times of `[a, b]`.  If the germs at the times `a` and `b` are regular, the sums of the signs
of the vertical points of the `i`-th component with parameter in `[0, 1)` are the same at the
two times. -/
theorem finsum_twistSign_eq_of_immersed [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (i : Fin n)
    (himm : ∀ u ∈ Icc a b, ∀ s, p (G u i (s, 0)) ∈ e.source →
      deriv (fun s => e (p (G u i (s, 0)))) s ≠ 0)
    (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b)) {τa τb : ℝ → ℤ}
    (hτa : ∀ s, IsVerticalAt o p (G a) i s → ∀ e' ψ', IsFibreChart o p e' ψ' →
      p (G a i (s, 0)) ∈ e'.source → τa s = twistSign p e' ψ' (G a) i s)
    (hτb : ∀ s, IsVerticalAt o p (G b) i s → ∀ e' ψ', IsFibreChart o p e' ψ' →
      p (G b i (s, 0)) ∈ e'.source → τb s = twistSign p e' ψ' (G b) i s) :
    ∑ᶠ s ∈ {s | IsVerticalAt o p (G a) i s} ∩ Ico (0 : ℝ) 1, τa s =
      ∑ᶠ s ∈ {s | IsVerticalAt o p (G b) i s} ∩ Ico (0 : ℝ) 1, τb s := by
  have hIcc : ∀ u ∈ Icc a b, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨ha.trans hu.1, hu.2.trans hb⟩
  refine sub_eq_zero.1 (finsum_twistSign_sub_eq hp hψ hG hloc ha hab hb hra hrb i hτa hτb
    (Q := ∅) (fun _ _ => by simp) (J := fun _ _ => 0) (fun _ _ _ _ _ => (add_zero 0).symm)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) ?_)
  intro x y hxy _ hsrc hends hxa hya hxb hyb _ _ Za Zb hZa hZb
  have hsrc' : ∀ u ∈ Icc a b, ∀ s ∈ Icc x y, p (G u i (s, 0)) ∈ e.source :=
    fun u hu s hs => hsrc u (hIcc u hu) s hs
  rw [hψ.sum_twistSign_eq_of_immersed hG i ha hab hb hxy.le hsrc'
    (fun u hu s hs => himm u hu s (hsrc' u hu s hs)) hends
    (fun s hs h0 => hra.2.2 e ψ hψ i s (hsrc' a ⟨le_rfl, hab⟩ s hs) h0)
    (fun s hs h0 => hrb.2.2 e ψ hψ i s (hsrc' b ⟨hab, le_rfl⟩ s hs) h0) hxa hya hxb hyb hZa hZb,
    sub_self]

/-- **The half-twist number does not change while the shadows stay immersed**, over a fibred
map.  Let a smooth family of band germs move only over a disc of the base chart of a fibre
chart, and let the shadows of its cores be immersed at all times of `[a, b]`.  If the germs at
the times `a` and `b` are regular, they have the same half-twist number. -/
theorem IsHalfTwistNumber.eq_of_immersed_of_isFibred [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (himm : ∀ u ∈ Icc a b, ∀ e' ψ', IsFibreChart o p e' ψ' → ∀ i s,
      p (G u i (s, 0)) ∈ e'.source → deriv (fun s => e' (p (G u i (s, 0)))) s ≠ 0)
    (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b)) {ka kb : ℤ}
    (hka : IsHalfTwistNumber o p (G a) ka) (hkb : IsHalfTwistNumber o p (G b) kb) :
    ka = kb := by
  obtain ⟨τa, hτa⟩ := hra.exists_forall_eq_twistSign hp
  obtain ⟨τb, hτb⟩ := hrb.exists_forall_eq_twistSign hp
  rw [hka.eq_sum_finsum hp hra.1.2.2.2.2 hτa, hkb.eq_sum_finsum hp hrb.1.2.2.2.2 hτb]
  exact Finset.sum_congr rfl fun i _ =>
    finsum_twistSign_eq_of_immersed hp hψ hG hloc ha hab hb i
      (fun u hu s hs => himm u hu e ψ hψ i s hs) hra hrb (hτa i) (hτb i)

/-- **The half-twist number does not change while the shadows stay immersed.**  Let a smooth
family of band germs over a smoothly fibred map to a surface move only over a disc of the base
chart of a fibre chart, and let the shadows of its cores be immersed at all times of `[a, b]`.
If the germs at the times `a` and `b` are regular, they have the same half-twist number. -/
theorem IsHalfTwistNumber.eq_of_immersed [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hp : IsSmoothlyFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (himm : ∀ u ∈ Icc a b, ∀ e' ψ', IsFibreChart o p e' ψ' → ∀ i s,
      p (G u i (s, 0)) ∈ e'.source → deriv (fun s => e' (p (G u i (s, 0)))) s ≠ 0)
    (hra : IsRegularGerm o p (G a)) (hrb : IsRegularGerm o p (G b)) {ka kb : ℤ}
    (hka : IsHalfTwistNumber o p (G a) ka) (hkb : IsHalfTwistNumber o p (G b) kb) :
    ka = kb :=
  hka.eq_of_immersed_of_isFibred hp.1 hψ hG hloc ha hab hb himm hra hrb hkb

end HalfTwistNumber

end Skein.Fibred
