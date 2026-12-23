import Canon.Other.Proofs.Lemmas.FiniteType.ImmersionDeformation
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Interpolation
import Mathlib.Topology.Separation.Hausdorff

/-!
# Windows around the double points of a singular link

At each double point one branch gets a window of parameters with a cutoff that is `1` at the
double point. The windows lie over disjoint neighbourhoods of the double points, away from the
boundary and from the other branch.

## Main result

* `Canon.SingularProperLink.exists_windows`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- The domain of a component is closed. -/
theorem isClosed_componentDomain : ∀ k : Fin c ⊕ Fin a, IsClosed (componentDomain k)
  | Sum.inl _ => isClosed_univ
  | Sum.inr _ => isClosed_Icc

namespace SingularProperLink

variable (S : SingularProperLink J M c a)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Each component of a singular link is smooth on its domain. -/
theorem contMDiffOn_component (k : Fin c ⊕ Fin a) :
    ContMDiffOn 𝓘(ℝ) J ∞ (Sum.elim S.circle S.arc k) (componentDomain k) := by
  rcases k with i | i
  · exact (S.isProperImmersionFamily.circle_smooth i).contMDiffOn
  · exact S.isProperImmersionFamily.arc_smooth i

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- The two branches at a double point. -/
theorem exists_branches (x : S.doublePoints) : ∃ p q : ComponentParam c a, p.IsValid ∧ q.IsValid ∧
    ¬p.IsSame q ∧ p.point S.circle S.arc = x ∧ q.point S.circle S.arc = x :=
  (Set.Finite.mem_toFinset S.finite_doublePoints).1 x.2

variable {S}

/-- Data that cut out, at each double point, a window on one of its two branches `p x`, missed by
the other branch `q x`. -/
structure IsWindows (p q : S.doublePoints → ComponentParam c a)
    (Q : S.doublePoints → Fin c ⊕ Fin a → Set ℝ) (β : S.doublePoints → Fin c ⊕ Fin a → ℝ → ℝ) :
    Prop where
  branches : ∀ x, (p x).IsValid ∧ (q x).IsValid ∧ ¬(p x).IsSame (q x) ∧
    (p x).point S.circle S.arc = x ∧ (q x).point S.circle S.arc = x
  isClosed : ∀ x k, IsClosed (Q x k)
  contDiff : ∀ x k, ContDiff ℝ ∞ (β x k)
  periodic : ∀ x i t, (t + 1 ∈ Q x (Sum.inl i) ↔ t ∈ Q x (Sum.inl i)) ∧
    β x (Sum.inl i) (t + 1) = β x (Sum.inl i) t
  eq_zero : ∀ x k t, t ∉ Q x k → β x k t = 0
  window : ∀ x k, ∀ t ∈ componentDomain k, t ∈ Q x k →
    J.IsInteriorPoint (Sum.elim S.circle S.arc k t) ∧
      Sum.elim S.circle S.arc k t ∈ (extChartAt J (x : M)).source ∧
        ∀ y, t ∈ Q y k ∨ Sum.elim S.circle S.arc k t = (y : M) → y = x
  eq_one : ∀ x (s : ComponentParam c a), s.IsValid → (p x).IsSame s →
    s.2 ∈ Q x s.1 ∧ β x s.1 s.2 = 1
  eq_empty : ∀ x (s : ComponentParam c a), s.IsValid → (q x).IsSame s → s.2 ∉ Q x s.1

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- A parameter near a given one, up to whole periods on a circle, names a point with a nearby
number. -/
theorem eventually_near_isSame (k : Fin c ⊕ Fin a) {t₀ : ℝ} (ht₀ : componentDomain k ∈ 𝓝 t₀) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t ∈ componentDomain k, ∀ n : ℤ, |t - n - t₀| < r →
      ComponentParam.IsSame ((k, t) : ComponentParam c a) (k, t - n) := by
  rcases k with i | i
  · exact Eventually.of_forall fun r t _ n _ => ⟨rfl, -n, by simp [sub_eq_add_neg]⟩
  · have hI : t₀ ∈ Ioo (0 : ℝ) 1 := by
      simpa [interior_Icc] using mem_interior_iff_mem_nhds.2 ht₀
    filter_upwards [eventually_lt_nhds hI.1, eventually_lt_nhds (sub_pos.2 hI.2)]
      with r hr hr' t ht n hn
    rw [abs_lt] at hn
    have h1 : (n : ℝ) < 1 := by linarith [ht.2]
    have h2 : (-1 : ℝ) < n := by linarith [ht.1]
    have : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    subst this
    exact ⟨rfl, by simp⟩

variable (S)

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Around a branch at a double point there is a radius within which the component stays in a
given neighbourhood and off the other branch. -/
theorem exists_radius {x : M} {p q : ComponentParam c a} (hp : p.IsValid)
    (hpx : p.point S.circle S.arc = x) (hx : J.IsInteriorPoint x) (hne : ¬p.IsSame q) {O : Set M}
    (hO : O ∈ 𝓝 x) :
    ∃ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ componentDomain p.1, ∀ n : ℤ, |t - n - p.2| < r →
      Sum.elim S.circle S.arc p.1 t ∈ O ∧ ¬q.IsSame (p.1, t) := by
  obtain ⟨k, t₀⟩ := p
  set γ := Sum.elim S.circle S.arc
  have ht₀ : t₀ ∈ componentDomain k := ComponentParam.isValid_iff.1 hp
  have hdom : componentDomain k ∈ 𝓝 t₀ := by
    rcases k with i | i
    · exact univ_mem
    · have hb : ¬J.IsBoundaryPoint (S.arc i t₀) :=
        (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((show S.arc i t₀ = x from hpx).symm ▸ hx)
      rw [S.isProperImmersionFamily.arc_boundary i t₀ ht₀, not_or] at hb
      exact Icc_mem_nhds (lt_of_le_of_ne ht₀.1 (Ne.symm hb.1)) (lt_of_le_of_ne ht₀.2 hb.2)
  have hq : ∀ᶠ s in 𝓝 t₀, ¬q.IsSame (k, s) := by
    obtain ⟨k', u⟩ := q
    by_cases hk : k' = k
    swap
    · exact Eventually.of_forall fun s h => hk h.1
    subst hk
    rcases k' with i | i
    · have hcl : IsClosed ((fun s : ℝ => s - u) ⁻¹' range ((↑) : ℤ → ℝ)) :=
        Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)
      have hnot : t₀ ∉ (fun s : ℝ => s - u) ⁻¹' range ((↑) : ℤ → ℝ) := by
        rintro ⟨n, hn⟩
        simp only at hn
        exact hne ⟨rfl, -n, by push_cast; linarith⟩
      filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with s hs h
      obtain ⟨n, hn⟩ := h.2
      exact hs ⟨n, by simp only at hn ⊢; linarith⟩
    · have hnot : t₀ ≠ u := fun e => hne ⟨rfl, e.symm⟩
      filter_upwards [isOpen_ne.mem_nhds hnot] with s hs h
      exact hs h.2
  have hev : ∀ᶠ s in 𝓝 t₀, s ∈ componentDomain k ∧ γ k s ∈ O ∧ ¬q.IsSame (k, s) :=
    eventually_and.2 ⟨hdom, eventually_and.2
      ⟨((S.contMDiffOn_component k).continuousOn.continuousAt hdom).eventually_mem
        (by rw [show Sum.elim S.circle S.arc k t₀ = x from hpx]; exact hO), hq⟩⟩
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r', hr'0, hr''⟩ : ∃ r' > 0, ∀ t ∈ componentDomain k, ∀ n : ℤ, |t - n - t₀| < r' →
      ComponentParam.IsSame ((k, t) : ComponentParam c a) (k, t - n) :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      (eventually_near_isSame k hdom)).and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, h.1⟩
  refine ⟨min (min r r') (1 / 4), ⟨lt_min (lt_min hr hr'0) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, fun t ht n hn => ?_⟩
  obtain ⟨-, h1, h2⟩ := hr' (y := t - n) (show dist (t - n) t₀ < r from
    lt_of_lt_of_le hn ((min_le_left _ _).trans (min_le_left _ _)))
  have hs := hr'' t ht n (lt_of_lt_of_le hn ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨?_, fun h => h2 (h.trans hs)⟩
  exact (show γ k t = γ k (t - n) from
    hs.point_eq (arc := S.arc) S.isProperImmersionFamily.circle_periodic) ▸ h1

omit [FiniteDimensional ℝ E] in
/-- There are windows around the double points. -/
theorem exists_windows : ∃ p q Q β, S.IsWindows p q Q β := by
  classical
  choose p q hp hq hne hpx hqx using S.exists_branches
  obtain ⟨N, hN, hNd⟩ := S.doublePoints.finite_toSet.t2_separation
  have hint : ∀ x : S.doublePoints, J.IsInteriorPoint (x : M) := fun x =>
    hpx x ▸ S.interior_of_double _ _ (hp x) (hq x) ((hpx x).trans (hqx x).symm) (hne x)
  set O : S.doublePoints → Set M := fun x =>
    N x ∩ ((extChartAt J (x : M)).source ∩ {y | J.IsInteriorPoint y})
  choose r hr hwin using fun x : S.doublePoints =>
    S.exists_radius (hp x) (hpx x) (hint x) (hne x) (O := O x)
      (inter_mem ((hN x).2.mem_nhds (hN x).1) (inter_mem
        ((isOpen_extChartAt_source (I := J) (x : M)).mem_nhds (mem_extChartAt_source _))
        ((J.isOpen_interior (show (∞ : WithTop ℕ∞) ≠ 0 by simp)).mem_nhds (hint x))))
  set cs : S.doublePoints → ℝ → ℝ := fun x t => Real.cos (2 * π * (t - (p x).2))
  set k₁ : S.doublePoints → ℝ := fun x => Real.cos (2 * π * (r x / 2))
  have hk : ∀ x, Real.cos (2 * π * r x) < k₁ x ∧ k₁ x < 1 := fun x => by
    have hπ := Real.pi_pos
    obtain ⟨h0, h2⟩ := hr x
    refine ⟨Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith), ?_⟩
    exact Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)
  have hcs : ∀ x, Periodic (cs x) 1 := fun x t => by
    show Real.cos (2 * π * (t + 1 - (p x).2)) = _
    rw [show 2 * π * (t + 1 - (p x).2) = 2 * π * (t - (p x).2) + 2 * π by ring,
      Real.cos_add_two_pi]
  have hbump : ∀ x, ContDiff ℝ ∞ fun t => Real.smoothTransition ((cs x t - k₁ x) / (1 - k₁ x)) :=
    fun x => Real.smoothTransition.contDiff.comp
      (((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
        contDiff_const).div_const _)
  have hin : ∀ x k, ∀ t ∈ componentDomain k, k = (p x).1 → k₁ x ≤ cs x t →
      Sum.elim S.circle S.arc k t ∈ O x ∧ ¬(q x).IsSame (k, t) := by
    rintro x k t ht rfl h
    obtain ⟨n, hn⟩ := exists_int_abs_sub_lt (hr x).1 (hr x).2 (lt_of_lt_of_le (hk x).1 h)
    exact hwin x t ht n hn
  refine ⟨p, q, fun x k => {t | k = (p x).1 ∧ k₁ x ≤ cs x t},
    fun x k t => if k = (p x).1 then Real.smoothTransition ((cs x t - k₁ x) / (1 - k₁ x)) else 0,
    fun x => ⟨hp x, hq x, hne x, hpx x, hqx x⟩, fun x k => ?_, fun x k => ?_, fun x i t => ?_,
    fun x k t h => ?_, fun x k t ht h => ?_, fun x s hs hps => ?_, fun x s hs hqs h => ?_⟩
  · by_cases h : k = (p x).1
    · simp only [h, true_and]
      exact isClosed_le continuous_const (by fun_prop)
    · simp [h]
  · split_ifs
    · exact hbump x
    · exact contDiff_const
  · simp only [mem_ofPred_eq, hcs x t, and_self]
  · by_cases hk' : k = (p x).1
    · rw [if_pos hk']
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 fun h' => h ⟨hk', h'⟩]) (by linarith [(hk x).2]))
    · rw [if_neg hk']
  · obtain ⟨⟨hN', hsrc, hi⟩, -⟩ := hin x k t ht h.1 h.2
    refine ⟨hi, hsrc, fun y hy => ?_⟩
    by_contra hxy
    have hd : Disjoint (N (y : M)) (N (x : M)) := hNd y.2 x.2 fun e => hxy (Subtype.ext e)
    refine Set.disjoint_left.1 hd ?_ hN'
    rcases hy with hy | hy
    · exact (hin y k t ht hy.1 hy.2).1.1
    · exact hy ▸ (hN y).1
  · obtain ⟨k, t⟩ := s
    obtain ⟨hk', ht⟩ := hps
    simp only at hk'
    have hc : cs x t = 1 := by
      rcases hk0 : (p x).1 with j | j <;> rw [hk0] at ht
      · obtain ⟨n, hn⟩ := ht
        simp only at hn
        have := (hcs x).int_mul n (p x).2
        rw [mul_one] at this
        rw [hn, this]
        simp [cs]
      · simp only [Sum.elim_inr] at ht
        simp [cs, ht]
    refine ⟨⟨hk'.symm, hc.symm ▸ (hk x).2.le⟩, ?_⟩
    simp only [hk'.symm, if_true, hc]
    exact Real.smoothTransition.one_of_one_le (by rw [div_self (by linarith [(hk x).2])])
  · exact (hin x s.1 s.2 (ComponentParam.isValid_iff.1 hs) h.1 h.2).2 hqs

end SingularProperLink

end Canon
