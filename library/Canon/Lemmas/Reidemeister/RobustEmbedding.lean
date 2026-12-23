/-
Polygons near a fine inscribed polygon of a link are embedded, uniformly along an isotopy.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Robust embeddedness of nearly inscribed polygons

A family of links `G i u : ℝ → E`, `i` the component and `u ∈ [0, 1]` the time of an isotopy, with
`t`-derivative `D i u t`, is recorded by the predicate `Reidemeister.IsCurveFamily G D`.

## Uniform estimates

The first part collects the estimates that compactness of `[0, 1] × circle` gives uniformly in the
time `u`:

* the speed `‖D i u t‖` is bounded above and below by positive constants;
* `D` is uniformly continuous in `t`;
* points of the curves that are close in `E` have close parameters on the same component;
* on short parameter intervals the curve moves monotonically in the direction of its velocity.

## Nearly inscribed polygons

For a family of links there are constants `h₀, κ > 0` such that, for every time `u ∈ [0, 1]` and
every mesh `h ≤ h₀`, every closed polygon whose vertices lie within `κ h` of points of the curves
at parameters of spacing between `h / 2` and `2 h` is embedded: two of its half-open edges meet
only if they are the same edge (`Reidemeister.IsCurveFamily.exists_robust_embedding`).

Polygons are given by their vertices `y i k`, indexed by the component `i` and by `k : ℤ`, with
`y i (k + M i) = y i k`; the `k`-th edge of component `i` runs from `y i k` to `y i (k + 1)`.
-/

open Set

namespace Reidemeister

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Curve families and their uniform estimates -/

/-- `IsCurveFamily G D` records a family of links moving in time: for each component `i` and each
time `u`, `G i u : ℝ → E` is a closed curve of period `2π` with velocity `D i u t`; `G` and `D` are
jointly continuous in `(u, t)`; and for every time `u` in `[0, 1]` the velocity vanishes nowhere and
the curves `G i u` are injective modulo the period and pairwise disjoint. -/
def IsCurveFamily (G D : ι → ℝ → ℝ → E) : Prop :=
  (∀ i, Continuous fun p : ℝ × ℝ => G i p.1 p.2) ∧
  (∀ i u t, HasDerivAt (G i u) (D i u t) t) ∧
  (∀ i, Continuous fun p : ℝ × ℝ => D i p.1 p.2) ∧
  (∀ i u, Function.Periodic (G i u) (2 * Real.pi)) ∧
  (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, D i u t ≠ 0) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, G i u s = G j u t →
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- In a curve family, `G i` is jointly continuous in time and parameter. -/
theorem IsCurveFamily.continuous {G D : ι → ℝ → ℝ → E} (hG : IsCurveFamily G D) (i : ι) :
    Continuous fun p : ℝ × ℝ => G i p.1 p.2 :=
  hG.1 i

/-- In a curve family, `D i u t` is the velocity of the curve `G i u` at `t`. -/
theorem IsCurveFamily.hasDerivAt {G D : ι → ℝ → ℝ → E} (hG : IsCurveFamily G D) (i : ι)
    (u t : ℝ) : HasDerivAt (G i u) (D i u t) t :=
  hG.2.1 i u t

/-- In a curve family, the velocity is jointly continuous in time and parameter. -/
theorem IsCurveFamily.continuous_deriv {G D : ι → ℝ → ℝ → E} (hG : IsCurveFamily G D) (i : ι) :
    Continuous fun p : ℝ × ℝ => D i p.1 p.2 :=
  hG.2.2.1 i

/-- In a curve family, each curve has period `2π`. -/
theorem IsCurveFamily.periodic {G D : ι → ℝ → ℝ → E} (hG : IsCurveFamily G D) (i : ι) (u : ℝ) :
    Function.Periodic (G i u) (2 * Real.pi) :=
  hG.2.2.2.1 i u

/-- In a curve family, the velocity does not vanish at times in `[0, 1]`. -/
theorem IsCurveFamily.deriv_ne_zero {G D : ι → ℝ → ℝ → E} (hG : IsCurveFamily G D) (i : ι)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : D i u t ≠ 0 :=
  hG.2.2.2.2.1 i u hu t

/-- In a curve family, at times in `[0, 1]` the curves form an embedded link: two parameters with
the same image lie on the same component and differ by a multiple of the period. -/
theorem IsCurveFamily.injective {G D : ι → ℝ → ℝ → E} (hG : IsCurveFamily G D) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (i j : ι) (s t : ℝ) (h : G i u s = G j u t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  hG.2.2.2.2.2 u hu i j s t h

/-- A continuous positive function on a compact set is bounded below by a positive constant. -/
theorem exists_pos_forall_le_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f : X → ℝ} (hf : ContinuousOn f s) (hpos : ∀ x ∈ s, 0 < f x) :
    ∃ c, 0 < c ∧ ∀ x ∈ s, c ≤ f x := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hf
    exact ⟨f x, hpos x hx, fun y hy => hmin hy⟩

/-- A continuous function on a compact set is bounded above by a positive constant. -/
theorem exists_pos_forall_ge_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f : X → ℝ} (hf : ContinuousOn f s) :
    ∃ c, 0 < c ∧ ∀ x ∈ s, f x ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, _, hmax⟩ := hs.exists_isMaxOn hne hf
    exact ⟨max (f x) 1, lt_max_of_lt_right one_pos, fun y hy => le_max_of_le_left (hmax hy)⟩

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem exists_pos_forall_le_of_finite {α : Type*} [Finite α] (c : α → ℝ) (hc : ∀ a, 0 < c a) :
    ∃ c₀, 0 < c₀ ∧ ∀ a, c₀ ≤ c a := by
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨1, one_pos, fun a => (h.false a).elim⟩
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_min c
    exact ⟨c a₀, hc a₀, ha₀⟩

/-- Finitely many numbers have a common positive upper bound. -/
theorem exists_pos_forall_ge_of_finite {α : Type*} [Finite α] (c : α → ℝ) :
    ∃ c₀, 0 < c₀ ∧ ∀ a, c a ≤ c₀ := by
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨1, one_pos, fun a => (h.false a).elim⟩
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max c
    exact ⟨max (c a₀) 1, lt_max_of_lt_right one_pos, fun a => le_max_of_le_left (ha₀ a)⟩

/-- Every real number is congruent modulo `2π` to a number in `[0, 2π)`. -/
theorem exists_sub_int_mul_mem_Ico (t : ℝ) :
    ∃ k : ℤ, t - k * (2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨toIcoDiv hp 0 t, ?_⟩
  have h := toIcoMod_mem_Ico hp 0 t
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
  exact h

namespace IsCurveFamily

variable {G D : ι → ℝ → ℝ → E}

/-- The curves are unchanged by a shift of the parameter by a multiple of the period. -/
theorem sub_int_mul (hG : IsCurveFamily G D) (i : ι) (u t : ℝ) (k : ℤ) :
    G i u (t - k * (2 * Real.pi)) = G i u t :=
  (hG.periodic i u).sub_int_mul_eq k

/-- The velocity has period `2π`. -/
theorem periodic_deriv (hG : IsCurveFamily G D) (i : ι) (u : ℝ) :
    Function.Periodic (D i u) (2 * Real.pi) := by
  intro t
  have h1 : HasDerivAt (fun x => G i u (x + 2 * Real.pi)) (D i u (t + 2 * Real.pi)) t :=
    HasDerivAt.comp_add_const t (2 * Real.pi) (hG.hasDerivAt i u (t + 2 * Real.pi))
  have h2 : (fun x => G i u (x + 2 * Real.pi)) = G i u := funext fun x => hG.periodic i u x
  rw [h2] at h1
  exact h1.unique (hG.hasDerivAt i u t)

/-- The velocity is unchanged by a shift of the parameter by a multiple of the period. -/
theorem deriv_sub_int_mul (hG : IsCurveFamily G D) (i : ι) (u t : ℝ) (k : ℤ) :
    D i u (t - k * (2 * Real.pi)) = D i u t :=
  (hG.periodic_deriv i u).sub_int_mul_eq k

/-- The speed is bounded below by a positive constant, uniformly in the component, the time in
`[0, 1]` and the parameter. -/
theorem exists_speed_lower (hG : IsCurveFamily G D) [Finite ι] :
    ∃ v, 0 < v ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, v ≤ ‖D i u t‖ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have key : ∀ i, ∃ v, 0 < v ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, v ≤ ‖D i u t‖ := by
    intro i
    obtain ⟨v, hv, hle⟩ := exists_pos_forall_le_of_continuousOn hK
      (f := fun p : ℝ × ℝ => ‖D i p.1 p.2‖) (hG.continuous_deriv i).norm.continuousOn
      (fun p hp => norm_pos_iff.2 (hG.deriv_ne_zero i p.1 hp.1 p.2))
    refine ⟨v, hv, fun u hu t => ?_⟩
    obtain ⟨k, hk⟩ := exists_sub_int_mul_mem_Ico t
    have := hle (u, t - k * (2 * Real.pi)) ⟨hu, Ico_subset_Icc_self hk⟩
    simpa [hG.deriv_sub_int_mul] using this
  choose v hv hle using key
  obtain ⟨v₀, hv₀, hv₀le⟩ := exists_pos_forall_le_of_finite v hv
  exact ⟨v₀, hv₀, fun i u hu t => (hv₀le i).trans (hle i u hu t)⟩

/-- The speed is bounded above, uniformly in the component, the time in `[0, 1]` and the
parameter. -/
theorem exists_speed_upper (hG : IsCurveFamily G D) [Finite ι] :
    ∃ V, 0 < V ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖D i u t‖ ≤ V := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have key : ∀ i, ∃ V, 0 < V ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ‖D i u t‖ ≤ V := by
    intro i
    obtain ⟨V, hV, hle⟩ := exists_pos_forall_ge_of_continuousOn hK
      (f := fun p : ℝ × ℝ => ‖D i p.1 p.2‖) (hG.continuous_deriv i).norm.continuousOn
    refine ⟨V, hV, fun u hu t => ?_⟩
    obtain ⟨k, hk⟩ := exists_sub_int_mul_mem_Ico t
    have := hle (u, t - k * (2 * Real.pi)) ⟨hu, Ico_subset_Icc_self hk⟩
    simpa [hG.deriv_sub_int_mul] using this
  choose V hV hle using key
  obtain ⟨V₀, hV₀, hV₀le⟩ := exists_pos_forall_ge_of_finite V
  exact ⟨V₀, hV₀, fun i u hu t => (hle i u hu t).trans (hV₀le i)⟩

/-- The velocity is uniformly continuous in the parameter, uniformly in the component and the time
in `[0, 1]`. -/
theorem exists_deriv_modulus (hG : IsCurveFamily G D) [Finite ι] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s - t| ≤ δ → ‖D i u s - D i u t‖ ≤ ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) (2 * Real.pi + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have key : ∀ i, ∃ δ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |s - t| ≤ δ →
      ‖D i u s - D i u t‖ ≤ ε := by
    intro i
    have huc := hK.uniformContinuousOn_of_continuous (hG.continuous_deriv i).continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    refine ⟨min δ 1 / 2, by positivity, fun u hu s t hst => ?_⟩
    obtain ⟨k, hk⟩ := exists_sub_int_mul_mem_Ico s
    have h1 : min δ 1 / 2 < δ := by
      have := min_le_left δ 1
      linarith
    have h2 : min δ 1 / 2 ≤ 1 / 2 := by
      have := min_le_right δ 1
      linarith
    have hst' := abs_le.1 hst
    have hs : ((u, s - k * (2 * Real.pi)) : ℝ × ℝ) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
      ⟨hu, by constructor <;> linarith [hk.1, hk.2]⟩
    have ht : ((u, t - k * (2 * Real.pi)) : ℝ × ℝ) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) (2 * Real.pi + 1) :=
      ⟨hu, by constructor <;> linarith [hk.1, hk.2]⟩
    have hd : dist ((u, s - k * (2 * Real.pi)) : ℝ × ℝ) (u, t - k * (2 * Real.pi)) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      have : s - k * (2 * Real.pi) - (t - k * (2 * Real.pi)) = s - t := by ring
      rw [this, max_eq_right (abs_nonneg _)]
      exact lt_of_le_of_lt hst h1
    have := hδ' _ hs _ ht hd
    rw [dist_eq_norm] at this
    simpa [hG.deriv_sub_int_mul] using this.le
  choose δ hδ hle using key
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_forall_le_of_finite δ hδ
  exact ⟨δ₀, hδ₀, fun i u hu s t hst => hle i u hu s t (hst.trans (hδ₀le i))⟩

/-- The curves are Lipschitz in the parameter with constant any bound of the speed. -/
theorem norm_sub_le_of_speed_le (hG : IsCurveFamily G D) {V : ℝ} {i : ι} {u : ℝ}
    (hV : ∀ t, ‖D i u t‖ ≤ V) (s t : ℝ) : ‖G i u t - G i u s‖ ≤ V * |t - s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G i u) (f' := D i u)
    (s := univ) (x := s) (y := t) (C := V) (fun x _ => (hG.hasDerivAt i u x).hasDerivWithinAt)
    (fun x _ => hV x) convex_univ (mem_univ _) (mem_univ _)
  simpa [Real.norm_eq_abs] using this

/-- Separation: points of the curves that are close in space lie on the same component and have
parameters that are close modulo the period, uniformly in the time in `[0, 1]`. -/
theorem exists_separation (hG : IsCurveFamily G D) [Finite ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, ‖G i u s - G j u t‖ < ε →
      i = j ∧ ∃ k : ℤ, |s - t - k * (2 * Real.pi)| < δ := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : ∀ i j, Continuous fun p : ℝ × ℝ × ℝ => ‖G i p.1 p.2.1 - G j p.1 p.2.2‖ := by
    intro i j
    have h1 : Continuous fun p : ℝ × ℝ × ℝ => G i p.1 p.2.1 :=
      (hG.continuous i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun p : ℝ × ℝ × ℝ => G j p.1 p.2.2 :=
      (hG.continuous j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h1.sub h2).norm
  have key : ∀ q : ι × ι, ∃ ε, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      ‖G q.1 u s - G q.2 u t‖ < ε → q.1 = q.2 ∧ ∃ k : ℤ, |s - t - k * (2 * Real.pi)| < δ := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      let C : Set (ℝ × ℝ × ℝ) := {p | δ ≤ |p.2.1 - p.2.2| ∧ δ ≤ |p.2.1 - p.2.2 - 2 * Real.pi| ∧
        δ ≤ |p.2.1 - p.2.2 + 2 * Real.pi|}
      have hC : IsClosed C := by
        have c1 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 - p.2.2 :=
          (continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)
        exact (isClosed_le continuous_const c1.abs).inter
          ((isClosed_le continuous_const (c1.sub continuous_const).abs).inter
            (isClosed_le continuous_const (c1.add continuous_const).abs))
      have hKC : IsCompact
          ((Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) ∩ C) :=
        hK.inter_right hC
      obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_continuousOn hKC (hcont i i).continuousOn (by
        rintro ⟨u, s, t⟩ ⟨⟨hu, hs, ht⟩, h1, h2, h3⟩
        simp only at hu hs ht h1 h2 h3
        refine norm_pos_iff.2 fun h0 => ?_
        obtain ⟨-, k, hk⟩ := hG.injective u hu i i s t (sub_eq_zero.1 h0)
        have hk1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) + 2 * Real.pi := by
          linarith [hs.2, ht.1]
        have hk2 : -(1 * (2 * Real.pi)) - 2 * Real.pi < (k : ℝ) * (2 * Real.pi) := by
          linarith [hs.1, ht.2]
        have hk3 : (k : ℝ) < 2 := by nlinarith
        have hk4 : (-2 : ℝ) < k := by nlinarith
        have hk5 : k < 2 := by exact_mod_cast hk3
        have hk6 : -2 < k := by exact_mod_cast hk4
        have hk7 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
        rcases hk7 with rfl | rfl | rfl
        · rw [hk] at h3
          norm_num at h3
          linarith
        · rw [hk] at h1
          norm_num at h1
          linarith
        · rw [hk] at h2
          norm_num at h2
          linarith)
      refine ⟨ε, hε, fun u hu s t hst => ⟨rfl, ?_⟩⟩
      obtain ⟨a, ha⟩ := exists_sub_int_mul_mem_Ico s
      obtain ⟨b, hb⟩ := exists_sub_int_mul_mem_Ico t
      have hnot : ((u, s - a * (2 * Real.pi), t - b * (2 * Real.pi)) : ℝ × ℝ × ℝ) ∉
          (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) ∩ C := by
        intro hmem
        have := hle _ hmem
        simp only [hG.sub_int_mul] at this
        exact absurd hst (not_lt.2 this)
      have hnotC : ((u, s - a * (2 * Real.pi), t - b * (2 * Real.pi)) : ℝ × ℝ × ℝ) ∉ C :=
        fun hc => hnot ⟨⟨hu, Ico_subset_Icc_self ha, Ico_subset_Icc_self hb⟩, hc⟩
      have hor : |s - a * (2 * Real.pi) - (t - b * (2 * Real.pi))| < δ ∨
          |s - a * (2 * Real.pi) - (t - b * (2 * Real.pi)) - 2 * Real.pi| < δ ∨
          |s - a * (2 * Real.pi) - (t - b * (2 * Real.pi)) + 2 * Real.pi| < δ := by
        by_contra hcon
        exact hnotC ⟨not_lt.1 fun h => hcon (Or.inl h), not_lt.1 fun h => hcon (Or.inr (Or.inl h)),
          not_lt.1 fun h => hcon (Or.inr (Or.inr h))⟩
      rcases hor with h | h | h
      · refine ⟨a - b, ?_⟩
        have : s - t - ((a - b : ℤ) : ℝ) * (2 * Real.pi) =
            s - a * (2 * Real.pi) - (t - b * (2 * Real.pi)) := by push_cast; ring
        rw [this]; exact h
      · refine ⟨a - b + 1, ?_⟩
        have : s - t - ((a - b + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            s - a * (2 * Real.pi) - (t - b * (2 * Real.pi)) - 2 * Real.pi := by push_cast; ring
        rw [this]; exact h
      · refine ⟨a - b - 1, ?_⟩
        have : s - t - ((a - b - 1 : ℤ) : ℝ) * (2 * Real.pi) =
            s - a * (2 * Real.pi) - (t - b * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [this]; exact h
    · obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_continuousOn hK (hcont i j).continuousOn (by
        rintro ⟨u, s, t⟩ ⟨hu, -, -⟩
        simp only at hu
        refine norm_pos_iff.2 fun h0 => ?_
        exact hij (hG.injective u hu i j s t (sub_eq_zero.1 h0)).1)
      refine ⟨ε, hε, fun u hu s t hst => ?_⟩
      exfalso
      obtain ⟨a, ha⟩ := exists_sub_int_mul_mem_Ico s
      obtain ⟨b, hb⟩ := exists_sub_int_mul_mem_Ico t
      have := hle (u, s - a * (2 * Real.pi), t - b * (2 * Real.pi))
        ⟨hu, Ico_subset_Icc_self ha, Ico_subset_Icc_self hb⟩
      simp only [hG.sub_int_mul] at this
      exact absurd hst (not_lt.2 this)
  choose ε hε hle using key
  obtain ⟨ε₀, hε₀, hε₀le⟩ := exists_pos_forall_le_of_finite ε hε
  exact ⟨ε₀, hε₀, fun u hu i j s t hst => hle (i, j) u hu s t (hst.trans_le (hε₀le (i, j)))⟩

/-- On a short parameter interval the curve advances in the direction of its velocity: if the
speed is at least `v` and the velocity varies by at most `v / 4` over parameter distances `≤ δ`,
then for `s ≤ t` within `δ` of `t₀` the displacement `G t - G s` has inner product at least
`3/4 * ‖D t₀‖² * (t - s)` with the velocity `D t₀`. -/
theorem mul_sub_le_inner (hG : IsCurveFamily G D) {i : ι} {u v δ : ℝ} (hv : ∀ t, v ≤ ‖D i u t‖)
    (hmod : ∀ s t, |s - t| ≤ δ → ‖D i u s - D i u t‖ ≤ v / 4) (t₀ : ℝ) {s t : ℝ}
    (hs : |s - t₀| ≤ δ) (ht : |t - t₀| ≤ δ) (hst : s ≤ t) :
    3 / 4 * ‖D i u t₀‖ ^ 2 * (t - s) ≤ inner ℝ (D i u t₀) (G i u t - G i u s) := by
  have hφ : ∀ r, HasDerivAt (fun r => inner ℝ (D i u t₀) (G i u r))
      (inner ℝ (D i u t₀) (D i u r)) r := by
    intro r
    have := (hasDerivAt_const r (D i u t₀)).inner ℝ (hG.hasDerivAt i u r)
    simpa using this
  have hmem : ∀ {x : ℝ}, |x - t₀| ≤ δ → x ∈ Icc (t₀ - δ) (t₀ + δ) := by
    intro x hx
    have := abs_le.1 hx
    constructor <;> linarith
  have hbound : ∀ x ∈ interior (Icc (t₀ - δ) (t₀ + δ)),
      3 / 4 * ‖D i u t₀‖ ^ 2 ≤ deriv (fun r => inner ℝ (D i u t₀) (G i u r)) x := by
    intro x hx
    have hx' := interior_subset hx
    rw [(hφ x).deriv]
    have h1 : ‖D i u x - D i u t₀‖ ≤ v / 4 := by
      apply hmod
      rw [abs_le]
      constructor <;> linarith [hx'.1, hx'.2]
    have h2 : inner ℝ (D i u t₀) (D i u x) =
        ‖D i u t₀‖ ^ 2 + inner ℝ (D i u t₀) (D i u x - D i u t₀) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    have h3 := (abs_le.1 (abs_real_inner_le_norm (D i u t₀) (D i u x - D i u t₀))).1
    have h4 : v ≤ ‖D i u t₀‖ := hv t₀
    rw [h2]
    nlinarith [mul_nonneg (norm_nonneg (D i u t₀)) (sub_nonneg.2 h1),
      mul_nonneg (norm_nonneg (D i u t₀)) (sub_nonneg.2 h4)]
  have := (convex_Icc (t₀ - δ) (t₀ + δ)).mul_sub_le_image_sub_of_le_deriv
    (f := fun r => inner ℝ (D i u t₀) (G i u r))
    (fun x _ => (hφ x).continuousAt.continuousWithinAt)
    (fun x _ => (hφ x).differentiableAt.differentiableWithinAt) hbound s (hmem hs) t (hmem ht) hst
  rw [inner_sub_right]
  exact this

end IsCurveFamily

/-! ### Nearly inscribed polygons -/

/-- A sequence indexed by the integers that does not decrease at each step from `k` to `k + n` is
at least as large at `k + n` as at `k`. -/
theorem le_add_natCast_of_forall_le_succ (a : ℤ → ℝ) (k : ℤ) (n : ℕ)
    (h : ∀ q, k ≤ q → q < k + n → a q ≤ a (q + 1)) : a k ≤ a (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a k ≤ a (k + n) := ih fun q hq hq' => h q hq (by push_cast; omega)
    have h2 := h (k + n) (by omega) (by push_cast; omega)
    have h3 : k + ((n + 1 : ℕ) : ℤ) = k + n + 1 := by push_cast; ring
    rw [h3]
    exact h1.trans h2

/-- A sequence indexed by the integers that does not decrease at each step from `k` to `l` is at
least as large at `l` as at `k`. -/
theorem le_of_forall_le_succ (a : ℤ → ℝ) {k l : ℤ} (hkl : k ≤ l)
    (h : ∀ q, k ≤ q → q < l → a q ≤ a (q + 1)) : a k ≤ a l := by
  obtain ⟨n, rfl⟩ := Int.le.dest hkl
  exact le_add_natCast_of_forall_le_succ a k n h

/-- A function on the integers that changes by `c` under a shift by `M` changes by `z • c` under a
shift by `z * M`. -/
theorem apply_add_int_mul {α : Type*} [AddCommGroup α] (f : ℤ → α) (M : ℤ) (c : α)
    (hf : ∀ k, f (k + M) = f k + c) (z k : ℤ) : f (k + z * M) = f k + z • c := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : k + ((n : ℤ) + 1) * M = k + n * M + M := by ring
    rw [h1, hf, ih, add_zsmul, one_zsmul, add_assoc]
  | pred n ih =>
    have h1 := hf (k + (-(n : ℤ) - 1) * M)
    have h2 : k + (-(n : ℤ) - 1) * M + M = k + -(n : ℤ) * M := by ring
    rw [h2, ih] at h1
    rw [sub_zsmul, one_zsmul]
    rw [eq_sub_of_add_eq h1.symm]
    abel

/-- If the vertices `y k, …, y (l + 1)` of a polygonal path advance strictly in the direction `w`,
then a point of the half-open `k`-th edge equals a point of the half-open `l`-th edge only if the
edges and the points coincide. -/
theorem eq_of_lineMap_eq_of_inner_lt {w : E} {y : ℤ → E} {k l : ℤ} (hkl : k ≤ l)
    (hmono : ∀ q, k ≤ q → q ≤ l → inner ℝ w (y q) < inner ℝ w (y (q + 1)))
    {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (h : AffineMap.lineMap (y k) (y (k + 1)) s = AffineMap.lineMap (y l) (y (l + 1)) s') :
    k = l ∧ s = s' := by
  have h1 := congrArg (fun x => inner ℝ w x) h
  simp only [AffineMap.lineMap_apply_module, inner_add_right, inner_smul_right] at h1
  have hk := hmono k le_rfl hkl
  have hl := hmono l hkl le_rfl
  have hkl' : k = l := by
    by_contra hne
    have hlt : k + 1 ≤ l := by omega
    have h2 : inner ℝ w (y (k + 1)) ≤ inner ℝ w (y l) :=
      le_of_forall_le_succ (fun q => inner ℝ w (y q)) hlt
        fun q hq hq' => (hmono q (by omega) (by omega)).le
    nlinarith [hs.1, hs.2, hs'.1, hs'.2, mul_nonneg hs'.1 (sub_nonneg.2 hl.le),
      mul_pos (sub_pos.2 hs.2) (sub_pos.2 hk)]
  subst hkl'
  refine ⟨rfl, ?_⟩
  have h3 : (s - s') * (inner ℝ w (y (k + 1)) - inner ℝ w (y k)) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · linarith

namespace IsCurveFamily

variable {G D : ι → ℝ → ℝ → E}

/-- **Robust embeddedness.**  For a family of links there are `h₀, κ > 0` such that for every time
`u ∈ [0, 1]` and mesh `0 < h ≤ h₀` the following holds.  Let `τ i k` be parameters on the `i`-th
circle, increasing in `k : ℤ` with steps between `h / 2` and `2 h` and with
`τ i (k + M i) = τ i k + 2π`, and let `y i k` be points with `y i (k + M i) = y i k` within `κ h`
of the curve points `G i u (τ i k)`.  Then the closed polygons with vertices `y i k` form an
embedded polygonal link: if a point of the half-open edge from `y i k` to `y i (k + 1)` equals a
point of the half-open edge from `y j l` to `y j (l + 1)`, then `i = j`, the two edges are the same
(`l = k + z * M i`) and the points have the same edge parameter. -/
theorem exists_robust_embedding [Finite ι] (hG : IsCurveFamily G D) :
    ∃ h₀, 0 < h₀ ∧ ∃ κ, 0 < κ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ h, 0 < h → h ≤ h₀ →
      ∀ (M : ι → ℤ) (τ : ι → ℤ → ℝ) (y : ι → ℤ → E),
        (∀ i k, τ i (k + M i) = τ i k + 2 * Real.pi) →
        (∀ i k, h / 2 ≤ τ i (k + 1) - τ i k) → (∀ i k, τ i (k + 1) - τ i k ≤ 2 * h) →
        (∀ i k, y i (k + M i) = y i k) →
        (∀ i k, ‖y i k - G i u (τ i k)‖ ≤ κ * h) →
        ∀ i j k l, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
          AffineMap.lineMap (y i k) (y i (k + 1)) s =
            AffineMap.lineMap (y j l) (y j (l + 1)) s' →
          i = j ∧ s = s' ∧ ∃ z : ℤ, l = k + z * M i := by
  obtain ⟨v, hv, hvle⟩ := hG.exists_speed_lower
  obtain ⟨V, hV, hVle⟩ := hG.exists_speed_upper
  obtain ⟨δ₁, hδ₁, hmod⟩ := hG.exists_deriv_modulus (ε := v / 4) (by positivity)
  obtain ⟨ε, hε, hsep⟩ := hG.exists_separation (δ := δ₁ / 2) (by positivity)
  refine ⟨min (δ₁ / 4) (ε / (2 * (3 * (v / 8) + 2 * V) + 1)), by positivity, v / 8,
    by positivity, ?_⟩
  intro u hu h hh hh₀ M τ y hτ hlo hhi hy hclose i j k l s hs s' hs' heq
  have hh₁ : h ≤ δ₁ / 4 := hh₀.trans (min_le_left _ _)
  have hh₂ : h * (2 * (3 * (v / 8) + 2 * V) + 1) ≤ ε := by
    have := hh₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  -- every point of an edge is close to the curve point of its initial vertex
  have hedge : ∀ i k, ∀ s ∈ Ico (0 : ℝ) 1,
      ‖AffineMap.lineMap (y i k) (y i (k + 1)) s - G i u (τ i k)‖ ≤
        h * (3 * (v / 8) + 2 * V) := by
    intro i k s hs
    have h1 : ‖G i u (τ i (k + 1)) - G i u (τ i k)‖ ≤ V * |τ i (k + 1) - τ i k| :=
      hG.norm_sub_le_of_speed_le (hVle i u hu) _ _
    have h2 : |τ i (k + 1) - τ i k| ≤ 2 * h := by
      rw [abs_of_nonneg (by linarith [hlo i k])]
      exact hhi i k
    have h1' : ‖G i u (τ i (k + 1)) - G i u (τ i k)‖ ≤ V * (2 * h) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hV.le)
    have h3 : ‖y i (k + 1) - y i k‖ ≤ 2 * (v / 8 * h) + V * (2 * h) := by
      have e : y i (k + 1) - y i k = (y i (k + 1) - G i u (τ i (k + 1))) +
          (G i u (τ i (k + 1)) - G i u (τ i k)) - (y i k - G i u (τ i k)) := by abel
      rw [e]
      have n1 := norm_sub_le ((y i (k + 1) - G i u (τ i (k + 1))) +
          (G i u (τ i (k + 1)) - G i u (τ i k))) (y i k - G i u (τ i k))
      have n2 := norm_add_le (y i (k + 1) - G i u (τ i (k + 1)))
          (G i u (τ i (k + 1)) - G i u (τ i k))
      have c1 := hclose i (k + 1)
      have c2 := hclose i k
      linarith
    have h4 : AffineMap.lineMap (y i k) (y i (k + 1)) s - G i u (τ i k) =
        s • (y i (k + 1) - y i k) + (y i k - G i u (τ i k)) := by
      rw [AffineMap.lineMap_apply_module]
      module
    rw [h4]
    have n3 := norm_add_le (s • (y i (k + 1) - y i k)) (y i k - G i u (τ i k))
    have n4 : ‖s • (y i (k + 1) - y i k)‖ ≤ ‖y i (k + 1) - y i k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    have c2 := hclose i k
    linarith
  have hnear : ‖G i u (τ i k) - G j u (τ j l)‖ < ε := by
    have e : G i u (τ i k) - G j u (τ j l) =
        (AffineMap.lineMap (y j l) (y j (l + 1)) s' - G j u (τ j l)) -
          (AffineMap.lineMap (y i k) (y i (k + 1)) s - G i u (τ i k)) := by
      rw [heq]
      abel
    rw [e]
    have n1 := norm_sub_le (AffineMap.lineMap (y j l) (y j (l + 1)) s' - G j u (τ j l))
      (AffineMap.lineMap (y i k) (y i (k + 1)) s - G i u (τ i k))
    have n2 := hedge j l s' hs'
    have n3 := hedge i k s hs
    nlinarith
  obtain ⟨rfl, z, hz⟩ := hsep u hu i j _ _ hnear
  have hτz : ∀ z k, τ i (k + z * M i) = τ i k + z * (2 * Real.pi) := fun z k => by
    have := apply_add_int_mul (τ i) (M i) (2 * Real.pi) (hτ i) z k
    rwa [zsmul_eq_mul] at this
  have hyz : ∀ z k, y i (k + z * M i) = y i k := fun z k => by
    have := apply_add_int_mul (y i) (M i) 0 (fun k => by rw [hy i k, add_zero]) z k
    rwa [smul_zero, add_zero] at this
  have hl' : |τ i k - τ i (l + z * M i)| < δ₁ / 2 := by
    rw [hτz]
    have : τ i k - (τ i l + z * (2 * Real.pi)) = τ i k - τ i l - z * (2 * Real.pi) := by ring
    rw [this]
    exact hz
  have heq' : AffineMap.lineMap (y i k) (y i (k + 1)) s =
      AffineMap.lineMap (y i (l + z * M i)) (y i (l + z * M i + 1)) s' := by
    have e1 : l + z * M i + 1 = l + 1 + z * M i := by ring
    rw [heq, hyz z l, e1, hyz z (l + 1)]
  have hτmono : ∀ a b : ℤ, a ≤ b → τ i a ≤ τ i b := fun a b hab =>
    le_of_forall_le_succ (τ i) hab fun q _ _ => by linarith [hlo i q]
  -- the vertices advance strictly in the direction of the velocity over a short window
  have hstep : ∀ a b : ℤ, a ≤ b → τ i b - τ i a < δ₁ / 2 → ∀ q, a ≤ q → q ≤ b →
      inner ℝ (D i u (τ i a)) (y i q) < inner ℝ (D i u (τ i a)) (y i (q + 1)) := by
    intro a b hab hwin q haq hqb
    have hq1 : τ i a ≤ τ i q := hτmono a q haq
    have hq2 : τ i q ≤ τ i b := hτmono q b hqb
    have hq3 := hlo i q
    have hq4 := hhi i q
    have hin := hG.mul_sub_le_inner (i := i) (u := u) (v := v) (δ := δ₁) (hvle i u hu)
      (hmod i u hu) (τ i a) (s := τ i q) (t := τ i (q + 1))
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
      (by linarith)
    have hwv : v ≤ ‖D i u (τ i a)‖ := hvle i u hu _
    have hw0 : 0 < ‖D i u (τ i a)‖ := lt_of_lt_of_le hv hwv
    have e : inner ℝ (D i u (τ i a)) (y i (q + 1)) - inner ℝ (D i u (τ i a)) (y i q) =
        inner ℝ (D i u (τ i a)) (G i u (τ i (q + 1)) - G i u (τ i q)) +
          inner ℝ (D i u (τ i a)) (y i (q + 1) - G i u (τ i (q + 1))) -
          inner ℝ (D i u (τ i a)) (y i q - G i u (τ i q)) := by
      simp only [inner_sub_right]
      ring
    have b1 := (abs_le.1 (abs_real_inner_le_norm (D i u (τ i a))
      (y i (q + 1) - G i u (τ i (q + 1))))).1
    have b2 := (abs_le.1 (abs_real_inner_le_norm (D i u (τ i a)) (y i q - G i u (τ i q)))).2
    have c1 := hclose i (q + 1)
    have c2 := hclose i q
    have d1 : 3 / 4 * ‖D i u (τ i a)‖ ^ 2 * (h / 2) ≤
        3 / 4 * ‖D i u (τ i a)‖ ^ 2 * (τ i (q + 1) - τ i q) :=
      mul_le_mul_of_nonneg_left hq3 (by positivity)
    have d2 : ‖D i u (τ i a)‖ * ‖y i (q + 1) - G i u (τ i (q + 1))‖ ≤
        ‖D i u (τ i a)‖ * (v / 8 * h) := mul_le_mul_of_nonneg_left c1 hw0.le
    have d3 : ‖D i u (τ i a)‖ * ‖y i q - G i u (τ i q)‖ ≤ ‖D i u (τ i a)‖ * (v / 8 * h) :=
      mul_le_mul_of_nonneg_left c2 hw0.le
    have d4 : ‖D i u (τ i a)‖ * (v / 8 * h) ≤ ‖D i u (τ i a)‖ * (‖D i u (τ i a)‖ / 8 * h) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hw0.le
    have d5 : 0 < ‖D i u (τ i a)‖ * ‖D i u (τ i a)‖ * h := mul_pos (mul_pos hw0 hw0) hh
    nlinarith
  rcases le_total k (l + z * M i) with hkl | hkl
  · obtain ⟨h1, h2⟩ := eq_of_lineMap_eq_of_inner_lt hkl
      (hstep k (l + z * M i) hkl (by have := abs_lt.1 hl'; linarith)) hs hs' heq'
    exact ⟨rfl, h2, -z, by rw [h1]; ring⟩
  · obtain ⟨h1, h2⟩ := eq_of_lineMap_eq_of_inner_lt hkl
      (hstep (l + z * M i) k hkl (by have := abs_lt.1 hl'; linarith)) hs' hs heq'.symm
    exact ⟨rfl, h2.symm, -z, by rw [← h1]; ring⟩

end IsCurveFamily

end Reidemeister
