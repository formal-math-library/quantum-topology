/-
A rest with a trace at the seam diagonal grows at most like the inverse power of the distance.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CollarReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfReading

/-!
# The growth of a rest with a trace

On velocities of the size of a pair of feet and two heights a form with a trace at the diagonal
is bounded.  So on all velocities it grows at most like the inverse of its degree in this size, and
by chart changes up to one size of the collar on all of the seam.  With readings of less than half
the orders at distinct feet, and continuity at widths bounded below, a rest has so the growth at
the corner.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.HasPairTrace.exists_norm_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasCornerGrowth`
-/

open Set Filter Function Manifold Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Crude

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ} {O : Set (E × E)}
  {H : Set (ℝ × ℝ × ℝ)} {τ : E → E [⋀^Fin q]→L[ℝ] ℝ}
  {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

/-- **A form with a bounded trace** is bounded at small scales by the inverse power of the scale of
its degree. -/
theorem HasPairTrace.exists_norm_le (hD : HasPairTrace O H τ D) {K : ℝ}
    (hτ : ∀ v ∈ O, ‖τ v.2‖ ≤ K) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ v ∈ O, ∀ h ∈ H, 0 < h.2.2 → ‖v.1 - v.2‖ + ‖h‖ ≤ r →
      ‖D (v, h)‖ ≤ (1 + K) * ((‖v.1 - v.2‖ + ‖h‖) ^ q)⁻¹ := by
  obtain ⟨r, hr, hb⟩ := hD 2 1 one_pos
  refine ⟨min r 1, ⟨lt_min hr one_pos, min_le_right _ _⟩, fun v hv h hh hw hsmall => ?_⟩
  set ρ := ‖v.1 - v.2‖ + ‖h‖ with hρdef
  have hhw : h.2.2 ≤ ‖h‖ := (le_abs_self _).trans ((norm_snd_le h.2).trans (norm_snd_le h))
  have hρ : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) (hw.trans_le hhw)
  have hρ1 : ρ ≤ 1 := hsmall.trans (min_le_right _ _)
  have hK : 0 ≤ 1 + K := add_nonneg zero_le_one ((norm_nonneg _).trans (hτ v hv))
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  by_cases hzero : ∃ i, ξ i = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [(D (v, h)).map_coord_zero i hi, norm_zero]
    positivity
  push Not at hzero
  set ξ' : Fin q → (E × E) × (ℝ × ℝ × ℝ) := fun i => ‖ξ i‖⁻¹ • ξ i with hξ'
  have hn : ∀ i, ‖ξ' i‖ = 1 := fun i => norm_smul_inv_norm (𝕜 := ℝ) (hzero i)
  -- the velocities of the size of the pair
  set u : Fin q → (E × E) × (ℝ × ℝ × ℝ) := fun i => ρ • ξ' i
  have hu : ∀ i, ‖u i‖ = ρ := fun i => by
    rw [norm_smul, hn i, mul_one, Real.norm_of_nonneg hρ.le]
  have hfoot : ∀ i, ‖(u i).1.1‖ ≤ ρ ∧ ‖(u i).1.2‖ ≤ ρ := fun i =>
    ⟨((norm_fst_le (u i).1).trans (norm_fst_le (u i))).trans_eq (hu i),
      ((norm_snd_le (u i).1).trans (norm_fst_le (u i))).trans_eq (hu i)⟩
  have htame : IsPairTame 2 v h u := fun i => by
    refine ⟨((norm_fst_le (u i)).trans_eq (hu i)).trans (hρ1.trans one_le_two), 0, by simp,
      ?_, ?_⟩
    · rw [zero_smul, sub_zero]
      exact (norm_sub_le _ _).trans ((add_le_add (hfoot i).1 (hfoot i).2).trans_eq (two_mul ρ).symm)
    · rw [zero_smul, sub_zero]
      exact ((norm_snd_le (u i)).trans_eq (hu i)).trans (le_mul_of_one_le_left hρ.le one_le_two)
  have hDu : |D (v, h) u| ≤ 1 + K := by
    have h1 : |τ v.2 fun i => (u i).1.2| ≤ K := by
      refine ((τ v.2).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
        (hτ v hv))
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) fun i _ => (hfoot i).2.trans hρ1
    have h2 := hb v hv h hh hw (hsmall.trans (min_le_left _ _)) u htame
    have h3 := abs_add_le (D (v, h) u - τ v.2 fun i => (u i).1.2) (τ v.2 fun i => (u i).1.2)
    rw [sub_add_cancel] at h3
    linarith
  have e1 : D (v, h) u = ρ ^ q * D (v, h) ξ' := by
    refine ((D (v, h)).toContinuousMultilinearMap.map_smul_univ (fun _ => ρ) ξ').trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  have e2 : D (v, h) ξ = (∏ i, ‖ξ i‖) * D (v, h) ξ' := by
    have hscale : ξ = fun i => ‖ξ i‖ • ξ' i := funext fun i => by
      rw [hξ', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hzero i)), one_smul]
    conv_lhs => rw [hscale]
    exact (D (v, h)).toContinuousMultilinearMap.map_smul_univ (fun i => ‖ξ i‖) ξ'
  rw [e1, abs_mul, abs_of_nonneg (pow_nonneg hρ.le q), mul_comm,
    ← le_div_iff₀ (pow_pos hρ q), div_eq_mul_inv] at hDu
  rw [e2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right hDu (Finset.prod_nonneg fun i _ => norm_nonneg _)

end Crude

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S]

/-- In the chart at `s` at both feet a bound near the diagonal in the chart at `s₀` holds up to a
constant. -/
theorem exists_norm_chartReading_le (hq : q + 1 ≤ k) (s₀ : S) {O : Set (EuclideanSpace ℝ (Fin k))}
    {s : S} (hs : s ∈ (extChartAt (𝓡 k) s₀).source) (hO : O ∈ 𝓝 (extChartAt (𝓡 k) s₀ s))
    (Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
      TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    ∃ W ∈ 𝓝 (extChartAt (𝓡 k) s s), ∃ K : ℝ, 0 ≤ K ∧ ∀ (r : ℝ) (C : ℝ), r ≤ 1 → 0 ≤ C →
      ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ‖h‖ ≤ r / 2 →
      (∀ a ∈ O, ∀ b ∈ O, ‖a - b‖ ≤ r / 2 → ‖chartReading s₀ s₀ Φ ((a, b), h)‖ ≤
        C * ((‖a - b‖ + ‖h‖) ^ (q + 1))⁻¹) →
      ∀ u ∈ W, ∀ v ∈ W, ‖extChartAt (𝓡 k) s₀ ((extChartAt (𝓡 k) s).symm u) -
          extChartAt (𝓡 k) s₀ ((extChartAt (𝓡 k) s).symm v)‖ ≤ r / 2 →
        ‖chartReading s s Φ ((u, v), h)‖ ≤ C * K * ((‖u - v‖ + h.2.2) ^ k)⁻¹ := by
  set e := extChartAt (𝓡 k) s
  set e₀ := extChartAt (𝓡 k) s₀
  have hsymm : ContMDiffOn (𝓡 k) (𝓡 k) ∞ e.symm e.target := contMDiffOn_extChartAt_symm s
  have hes : e.symm (e s) = s := e.left_inv (mem_extChartAt_source s)
  -- the inverse change of charts is Lipschitz
  have hinv : ContDiffAt ℝ 1 (fun x => e (e₀.symm x)) (e₀ s) := by
    have h1 : ContMDiffAt (𝓡 k) (𝓡 k) ∞ (fun x => e (e₀.symm x)) (e₀ s) :=
      (contMDiffAt_extChartAt' (by
        rw [e₀.left_inv hs, ← extChartAt_source (𝓡 k)]; exact mem_extChartAt_source s)).comp _
        ((contMDiffOn_extChartAt_symm s₀).contMDiffAt
          ((isOpen_extChartAt_target s₀).mem_nhds (e₀.map_source hs)))
    exact (contMDiffAt_iff_contDiffAt.1 h1).of_le (by simp)
  obtain ⟨L, O₁, hO₁, hlip⟩ := hinv.exists_lipschitzOnWith
  obtain ⟨W₂, hW₂, K, hK, hWb⟩ := exists_nhds_norm_liftedForm_le (isOpen_extChartAt_target s)
    hsymm (y₀ := (e s, e s)) ⟨mem_extChartAt_target s, mem_extChartAt_target s⟩
    (s := s₀) (s' := s₀) (by rw [hes]; exact hs) (by rw [hes]; exact hs)
    (O := O ∩ O₁) (O' := O ∩ O₁) (by rw [hes]; exact inter_mem hO hO₁)
    (by rw [hes]; exact inter_mem hO hO₁) Φ
  obtain ⟨A, hA, A', hA', hAA⟩ := mem_nhds_prod_iff.1 hW₂
  refine ⟨A ∩ A', inter_mem hA hA', K * ((L : ℝ) + 1) ^ k, by positivity,
    fun r C hr hC h hw hh hb u hu v hv huv => ?_⟩
  obtain ⟨⟨⟨hut, hvt⟩, hu₀, hv₀, huO, hvO⟩, hle⟩ := hWb (u, v) (hAA ⟨hu.1, hv.2⟩)
  set a := e₀ (e.symm u)
  set b := e₀ (e.symm v)
  have hd : ‖u - v‖ ≤ L * ‖a - b‖ := by
    have h1 := hlip.dist_le_mul a huO.2 b hvO.2
    simp only [a, b, e₀.left_inv hu₀, e₀.left_inv hv₀, e.right_inv hut, e.right_inv hvt,
      dist_eq_norm] at h1
    exact h1
  set ρ := ‖a - b‖ + ‖h‖
  have hhw : h.2.2 ≤ ‖h‖ := (le_abs_self _).trans ((norm_snd_le h.2).trans (norm_snd_le h))
  have hρ : 0 < ρ := add_pos_of_nonneg_of_pos (norm_nonneg _) (hw.trans_le hhw)
  have hρ1 : ρ ≤ 1 := (add_le_add huv hh).trans (by linarith)
  have hlow : ‖u - v‖ + h.2.2 ≤ ((L : ℝ) + 1) * ρ := by
    nlinarith [mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg h), norm_nonneg (a - b)]
  have hpos : 0 < ‖u - v‖ + h.2.2 := add_pos_of_nonneg_of_pos (norm_nonneg _) hw
  have hpow : (ρ ^ (q + 1))⁻¹ ≤ ((L : ℝ) + 1) ^ k * ((‖u - v‖ + h.2.2) ^ k)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hρ _) (pow_pos hpos _),
      one_mul]
    refine (pow_le_pow_left₀ hpos.le hlow k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1 hq) (by positivity)
  calc ‖chartReading s s Φ ((u, v), h)‖ = ‖liftedForm e.symm Φ ((u, v), h)‖ := rfl
    _ ≤ K * (C * (ρ ^ (q + 1))⁻¹) :=
        (hle h).trans (mul_le_mul_of_nonneg_left (hb a huO.1 b hvO.1 huv) hK)
    _ ≤ K * (C * (((L : ℝ) + 1) ^ k * ((‖u - v‖ + h.2.2) ^ k)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) hK
    _ = _ := by ring

variable [CompactSpace S] [T2Space S] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ)

include h in
/-- **A rest with a trace at the diagonal and readings of less than half the orders off it** has
the growth at the corner, at all small sizes of the collar. -/
theorem IsSeamCollar.exists_hasCornerGrowth (hq : q + 1 ≤ k) (hR : IsSeamRegular seam t R R')
    (hboth : ∀ s s' : S, s ≠ s' → IsHalfReading ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (Prod.map p p)
      R R' (seam s, seam s') (![fun x => t x.1, fun x => t x.2] : Fin 2 → M × M → ℝ))
    (hdiag : ∀ s : S, ∃ (O : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)))
      (τ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin (q + 1)]→L[ℝ] ℝ),
      O ∈ 𝓝 (extChartAt (𝓡 k) s s, extChartAt (𝓡 k) s s) ∧
      ContinuousAt τ (extChartAt (𝓡 k) s s) ∧
      HasPairTrace O sideHeights τ (chartReading s s
        (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
          ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R))) :
    ∃ δ₀ ∈ Ioo 0 δ, ∀ d ∈ Ioc 0 δ₀, HasCornerGrowth B d R := by
  set Φ := Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R
  -- bounds in one chart near the diagonal
  have hloc : ∀ s₀ : S, ∃ (P : Set S) (O : Set (EuclideanSpace ℝ (Fin k))) (r C : ℝ),
      IsOpen P ∧ s₀ ∈ P ∧ IsOpen O ∧ 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      (∀ a ∈ O, ∀ b ∈ O, ‖a - b‖ ≤ r / 2) ∧
      (∀ s ∈ P, s ∈ (extChartAt (𝓡 k) s₀).source ∧ extChartAt (𝓡 k) s₀ s ∈ O) ∧
      ∀ h : ℝ × ℝ × ℝ, h ∈ sideHeights → 0 < h.2.2 → ‖h‖ ≤ r / 2 → ∀ a ∈ O, ∀ b ∈ O,
        ‖a - b‖ ≤ r / 2 → ‖chartReading s₀ s₀ Φ ((a, b), h)‖ ≤
          C * ((‖a - b‖ + ‖h‖) ^ (q + 1))⁻¹ := by
    intro s₀
    obtain ⟨O, τ, hO, hτ, htr⟩ := hdiag s₀
    set x₀ := extChartAt (𝓡 k) s₀ s₀
    set K := ‖τ x₀‖ + 1
    have hτ' : ∀ᶠ y in 𝓝 x₀, ‖τ y‖ ≤ K :=
      (hτ.norm.eventually (gt_mem_nhds (lt_add_one ‖τ x₀‖))).mono fun y hy => hy.le
    have hO' : O ∩ Prod.snd ⁻¹' {y | ‖τ y‖ ≤ K} ∈ 𝓝 (x₀, x₀) :=
      inter_mem hO (continuousAt_snd.preimage_mem_nhds hτ')
    have htr' : HasPairTrace (O ∩ Prod.snd ⁻¹' {y | ‖τ y‖ ≤ K}) sideHeights τ
        (chartReading s₀ s₀ Φ) := fun C ε hε =>
      (htr C ε hε).imp fun r hr => ⟨hr.1, fun v hv => hr.2 v hv.1⟩
    obtain ⟨r, hr, hb⟩ := htr'.exists_norm_le (K := K) fun v hv => hv.2
    obtain ⟨A, hA, A', hA', hAA⟩ := mem_nhds_prod_iff.1 hO'
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hA hA')
    set η' := min η (r / 4)
    have hη' : 0 < η' := lt_min hη (by linarith [hr.1])
    have hin : Metric.ball x₀ η' ⊆ A ∩ A' :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball
    refine ⟨(extChartAt (𝓡 k) s₀).source ∩ extChartAt (𝓡 k) s₀ ⁻¹' Metric.ball x₀ η',
      Metric.ball x₀ η', r, 1 + K, (continuousOn_extChartAt s₀).isOpen_inter_preimage
        (isOpen_extChartAt_source s₀) Metric.isOpen_ball,
      ⟨mem_extChartAt_source s₀, Metric.mem_ball_self hη'⟩, Metric.isOpen_ball, hr.1, hr.2,
      add_nonneg zero_le_one (add_nonneg (norm_nonneg _) zero_le_one), fun a ha b hb' => ?_,
      fun s hs => hs, fun h hh hw hsmall a ha b hb' hab => ?_⟩
    · rw [← dist_eq_norm]
      have h1 := Metric.mem_ball.1 ha
      have h2 := Metric.mem_ball.1 hb'
      have h3 : η' ≤ r / 4 := min_le_right _ _
      linarith [dist_triangle_right a b x₀]
    · exact hb (a, b) (hAA ⟨(hin ha).1, (hin hb').2⟩) h hh hw (by
        linarith [show ‖(a, b).1 - (a, b).2‖ ≤ r / 2 from hab])
  choose P O r C hP hsP hO hr0 hr1 hC0 hsize hPO hbd using hloc
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover P hP fun s _ => mem_iUnion.2 ⟨s, hsP s⟩
  obtain ⟨δ₀, hδ₀, hle⟩ : ∃ δ₀ ∈ Ioo 0 δ, ∀ x ∈ T, δ₀ ≤ r x / 2 :=
    ⟨T.fold min (δ / 2) fun x => r x / 2,
      ⟨Finset.lt_fold_min _ |>.2 ⟨half_pos h.pos, fun x _ => half_pos (hr0 x)⟩,
      (Finset.fold_min_le _).2 (Or.inl le_rfl) |>.trans_lt (half_lt_self h.pos)⟩,
      fun x hx => (Finset.fold_min_le _).2 (Or.inr ⟨x, hx, le_rfl⟩)⟩
  refine ⟨δ₀, hδ₀, fun d hd => ⟨fun s => ?_, fun s s' hne => ?_⟩⟩
  · obtain ⟨s₀, hs₀, hs⟩ := mem_iUnion₂.1 (hT (mem_univ s))
    obtain ⟨hsrc, hsO⟩ := hPO s₀ s hs
    obtain ⟨W, hW, K, hK, hKb⟩ := exists_norm_chartReading_le hq s₀ hsrc
      ((hO s₀).mem_nhds hsO) Φ
    set e := extChartAt (𝓡 k) s
    have hW' : ∀ᶠ u in 𝓝 (e s), extChartAt (𝓡 k) s₀ (e.symm u) ∈ O s₀ := by
      refine (((continuousAt_extChartAt' hsrc).comp_of_eq (continuousAt_extChartAt_symm s)
        (e.left_inv (mem_extChartAt_source s))).eventually_mem ?_)
      simpa [e] using (hO s₀).mem_nhds hsO
    refine ⟨W ∩ {u | extChartAt (𝓡 k) s₀ (e.symm u) ∈ O s₀}, C s₀ * K, 0, inter_mem hW hW',
      zero_lt_one, fun u hu v hv w hw a ha => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := ha
    have ha0 : 0 < a.2.2 := h3 ▸ hw.1
    have hna : ‖a‖ ≤ r s₀ / 2 := by
      have : 10 * w < r s₀ / 2 := by linarith [hw.2, hd.2, hle s₀ hs₀]
      refine norm_prod_le_iff.2 ⟨(h1.trans this.le), norm_prod_le_iff.2 ⟨h2.trans this.le, ?_⟩⟩
      rw [Real.norm_eq_abs, h3, abs_of_pos hw.1]
      linarith [hw.1]
    have hside : a ∈ sideHeights := by
      show a.2.2 < _ ∨ a.2.2 < _
      rw [h3]
      exact h4
    refine (hKb _ _ (hr1 s₀) (hC0 s₀) a ha0 hna (hbd s₀ a hside ha0 hna) u hu.1 v hv.1
      (hsize s₀ _ hu.2 _ hv.2)).trans ?_
    rw [h3]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hw.1.le _))
      (mul_nonneg (hC0 s₀) hK)
  · obtain ⟨m, φ, Ω, U, δΩ, δ', F, F', ⟨hΩ, hmem, -, -⟩, ⟨hφ, hmap, -⟩, ⟨hδ', hF, -⟩, -,
      hread, -⟩ :=
      hboth s s' hne
    have hpre := h.mem_nhds_feet hΩ (s, s') hmem
    obtain ⟨A, hA, A', hA', hsub⟩ := mem_nhds_prod_iff.1 hpre
    obtain ⟨P₁, P₂, hP₁, hsP₁, hP₂, hsP₂, hPP⟩ := mem_nhds_prod_iff'.1 hA
    obtain ⟨d₁, hd₁, hdA⟩ := (Metric.nhds_basis_closedBall (x := ((0 : ℝ), (0 : ℝ)))).mem_iff.1 hA'
    set d₀ := min d₁ (δ / 2)
    obtain ⟨W, W', C, θ, hW, hW', hθ, hb⟩ := h.exists_chartReading_le_of_halfOrder
      (δ₀ := d₀) (R := R)
      ((min_le_right _ _).trans_lt (half_lt_self h.pos)) hP₁ hP₂ hsP₁ hsP₂ hΩ hφ hmap
      (fun a ha b hb c c' hc hc' => hsub (mk_mem_prod (hPP (mk_mem_prod ha hb))
        (hdA (show (c, c') ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) d₁ by
          rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, mem_closedBall_zero_iff]
          exact max_le (hc.trans (min_le_left _ _)) (hc'.trans (min_le_left _ _))))))
      (fun T c w => hF.exists_halfOrder hδ' T c w) fun x hx => by
        rw [hread x hx, show (fun y : M × M => (φ y, fun i =>
            (![fun x => t x.1, fun x => t x.2] : Fin 2 → M × M → ℝ) i y)) =
          fun y => (φ y, ![t y.1, t y.2]) from funext fun y => Prod.ext rfl
            (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))]
    have hd₀ : 0 < d₀ := lt_min hd₁ (half_pos h.pos)
    -- widths bounded below
    obtain ⟨G, G', hG, hG', hsG, hsG', hGG⟩ := t2_separation hne
    set P₁' := (extChartAt (𝓡 k) s).target ∩ (extChartAt (𝓡 k) s).symm ⁻¹' G
    set P₂' := (extChartAt (𝓡 k) s').target ∩ (extChartAt (𝓡 k) s').symm ⁻¹' G'
    obtain ⟨Q, hQc, hsQ, hQ⟩ := exists_compact_subset ((continuousOn_extChartAt_symm s
      ).isOpen_inter_preimage (isOpen_extChartAt_target s) hG)
      (show extChartAt (𝓡 k) s s ∈ P₁' from
        ⟨mem_extChartAt_target s, by rwa [mem_preimage, extChartAt_to_inv]⟩)
    obtain ⟨Q', hQc', hsQ', hQ'⟩ := exists_compact_subset ((continuousOn_extChartAt_symm s'
      ).isOpen_inter_preimage (isOpen_extChartAt_target s') hG')
      (show extChartAt (𝓡 k) s' s' ∈ P₂' from
        ⟨mem_extChartAt_target s', by rwa [mem_preimage, extChartAt_to_inv]⟩)
    set Z : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) :=
      (Q ×ˢ Q') ×ˢ (Icc (-d) d ×ˢ (Icc (-d) d ×ˢ Icc (d₀ / 10) (d / 10)))
    set pc : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) →
        (S × S) × (ℝ × ℝ × ℝ) :=
      Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
    set D₀ : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) :=
      (P₁' ×ˢ P₂') ×ˢ heightDomain δ
    have hD₀ : IsOpen D₀ := (((continuousOn_extChartAt_symm s).isOpen_inter_preimage
      (isOpen_extChartAt_target s) hG).prod ((continuousOn_extChartAt_symm s'
        ).isOpen_inter_preimage (isOpen_extChartAt_target s') hG')).prod (isOpen_heightDomain δ)
    have hsymm : ∀ {a : S} {x : EuclideanSpace ℝ (Fin k)}, x ∈ (extChartAt (𝓡 k) a).target →
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (extChartAt (𝓡 k) a).symm x :=
      fun {a x} hx => (contMDiffOn_extChartAt_symm a).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds hx)
    have hsm : ∀ z ∈ D₀, ContDiffAt ℝ ∞ (chartReading s s' Φ) z :=
      isSmoothFormOn_self_iff.1 ((h.isSmoothFormOn_pullback_collarPoint hR).1.pullback hD₀
        (f := pc) (fun z hz => (((hsymm hz.1.1.1).comp z (f := fun z : (EuclideanSpace ℝ (Fin k) ×
            EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) => z.1.1)
          contDiffAt_fst.fst.contMDiffAt).prodMk ((hsymm hz.1.2.1).comp z
            (f := fun z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ) =>
              z.1.2) contDiffAt_fst.snd.contMDiffAt)).prodMk contDiffAt_snd.contMDiffAt)
        fun z hz => ⟨hz.2, Or.inl fun he => Set.disjoint_left.1 hGG hz.1.1.2
          (show (pc z).1.1 ∈ G' by rw [he]; exact hz.1.2.2)⟩)
    have hZ : Z ⊆ D₀ := fun z hz => by
      refine ⟨⟨hQ hz.1.1, hQ' hz.1.2⟩, (abs_le.2 hz.2.1).trans_lt (hd.2.trans_lt hδ₀.2),
        (abs_le.2 hz.2.2.1).trans_lt (hd.2.trans_lt hδ₀.2), by linarith [hz.2.2.2.1], ?_⟩
      linarith [hz.2.2.2.2, hd.1, hd.2, hδ₀.2]
    obtain ⟨C₁, hC₁⟩ := ((hQc.prod hQc').prod
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
          : IsCompact Z).exists_bound_of_continuousOn
      (f := fun z => ‖chartReading s s' Φ z‖ * z.2.2.2 ^ θ) fun z hz =>
        ((hsm z (hZ hz)).continuousAt.norm.mul (ContinuousAt.rpow_const (by fun_prop)
          (Or.inl (by linarith [hz.2.2.2.1] : 0 < z.2.2.2).ne'))).continuousWithinAt
    refine ⟨W ∩ Q, W' ∩ Q', |C| + |C₁|, θ, inter_mem hW (mem_interior_iff_mem_nhds.1 hsQ),
      inter_mem hW' (mem_interior_iff_mem_nhds.1 hsQ'), hθ, fun u hu v hv w hw a ha => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := ha
    rw [add_mul]
    rcases lt_or_ge w (d₀ / 10) with hlt | hge
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw.1.le _))
      rw [← h3]
      exact (hb u hu.1 v hv.1 a ⟨by linarith, by linarith, by rw [h3]; exact ⟨hw.1, by linarith⟩⟩
        ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (h3 ▸ hw.1.le) _))
    · refine le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw.1.le _)) ?_
      have hb' := (hC₁ ((u, v), a) ⟨⟨hu.2, hv.2⟩, abs_le.1 (by linarith [hw.2]),
        abs_le.1 (by linarith [hw.2]), by rw [h3]; exact ⟨hge, hw.2.le⟩⟩).trans (le_abs_self C₁)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), h3,
        abs_of_pos (Real.rpow_pos_of_pos hw.1 θ)] at hb'
      rw [Real.rpow_neg hw.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hw.1 θ)]
      exact hb'

end QuantisationTheory.BVBFV.SeamRegularisation

end
