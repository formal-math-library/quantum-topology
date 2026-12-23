/-
Standard solutions converge to the shrinking cylinder at infinity, with all derivatives.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.DerivBounds
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Dilation

/-!
# The cylinder at infinity

The dilations of a standard solution start, away from the origin, at the cylinder. If `|∇Rm|²`
tends to zero at infinity their limit is a flow whose Christoffel symbols do not depend on the
time, hence neither does its Ricci tensor: the limit is the shrinking cylinder. By compactness
the convergence is uniform in the standard solution once the curvature is bounded.

* `Riemannian.Coord.IsFlowOn.norm_gammaVal_sub_le`: the Christoffel symbols move by `|∇Ric|`.
* `Riemannian.Coord.IsFlowOn.apply_eq_of_gammaVal_eq`: with constant symbols a flow is linear in
  time.
* `Riemannian.StandardCap.shrinking`: the shrinking cylinder in these coordinates.
* `Riemannian.IsStandardSolution.exists_forall_dilate_close`: the convergence.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Form n} {U : Set (Space n)} {τ : ℝ} {y : Space n} {t : ℝ}

/-- The Christoffel symbols of a flow change at most at the size of `∇Ric`. -/
theorem IsFlowOn.norm_gammaVal_sub_le (hG : IsFlowOn G (Icc 0 τ) U) (hτ : 0 < τ) (hy : y ∈ U)
    {c Λ δ : ℝ} (hc : 0 < c) (hlo : ∀ s ∈ Icc 0 τ, ∀ v, c * ‖v‖ ^ 2 ≤ G s y v v)
    (hhi : ∀ s ∈ Icc 0 τ, ∀ v, G s y v v ≤ Λ * ‖v‖ ^ 2)
    (hR : ∀ s ∈ Icc 0 τ, compSq (G s) (covIter (G s) 1 (ricComp (G s))) y ≤ δ)
    (ht : t ∈ Icc 0 τ) :
    ‖gammaVal (G t) y - gammaVal (G 0) y‖ ≤ ‖rateMap n‖ * (n / c) * √(δ * Λ ^ 3) * τ := by
  have hI' : (Icc (0 : ℝ) τ).Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le) hτ.ne
  have hD := hG.bootstrapData ordConnected_Icc hI' (Ioo_subset_Icc_self)
  have hcont : ContinuousOn (fun s => gammaVal (G s) y) (Icc 0 τ) := by
    have h := contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      (hG.isMetricFamilyOn ordConnected_Icc hI').contDiffOn_gamma k i j
    exact (h.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, hy⟩)
  refine (SmoothLimit.norm_sub_le_of_hasDerivAt_interior hτ hcont
    (f' := fun s => rateMap n (ginvVal (G s) y) (ricJetVal (G s) 1 y))
    (C := ‖rateMap n‖ * (n / c) * √(δ * Λ ^ 3))
    (fun s hs => ((hG.bootstrapData ordConnected_Icc hI' Ioo_subset_Icc_self).timeΓ s hs y hy))
    (fun s hs => ?_) (left_mem_Icc.2 hτ.le) ht).trans ?_
  · have hs' := Ioo_subset_Icc_self hs
    refine ((rateMap n).le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a' => ?_) (norm_nonneg _)) ?_
      (norm_nonneg _) (by positivity))
    · exact abs_ginv_le (hG.isMetricOn s) hy hc (hlo s hs') a a'
    · exact exists_bound_ricJetVal (g := fun _ : Unit => G s) (fun _ => hG.isMetricOn s)
        (singleton_subset_iff.2 hy) (fun _ z hz => (mem_singleton_iff.1 hz) ▸ hhi s hs')
        (fun _ z hz => (mem_singleton_iff.1 hz) ▸ hR s hs') () y rfl
  · rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- **A flow with Christoffel symbols constant in time is linear in time.** -/
theorem IsFlowOn.apply_eq_of_gammaVal_eq (hG : IsFlowOn G (Icc 0 τ) U) (hτ : 0 < τ)
    (hΓ : ∀ s ∈ Icc 0 τ, ∀ z ∈ U, gammaVal (G s) z = gammaVal (G 0) z) (hy : y ∈ U)
    (ht : t ∈ Icc 0 τ) :
    G t y = G 0 y + t • ((-2 : ℝ) • tensorMap n (ricJetVal (G 0) 0 y)) := by
  have hric : ∀ s ∈ Icc 0 τ, ricJetVal (G s) 0 y = ricJetVal (G 0) 0 y := fun s hs => by
    have hg : ∀ l i j, ∀ z ∈ U, gamma (G s) l i j z = gamma (G 0) l i j z := fun l i j z hz =>
      congrFun (congrFun (congrFun (hΓ s hs z hz) l) i) j
    funext a
    show ric (G s) (a 0) (a 1) y = ric (G 0) (a 0) (a 1) y
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [riem_eq (hG.isMetricOn s) hy, riem_eq (hG.isMetricOn 0) hy,
      pd_congr (Filter.eventually_of_mem ((hG.isMetricOn 0).isOpen.mem_nhds hy) (hg i _ _)),
      pd_congr (Filter.eventually_of_mem ((hG.isMetricOn 0).isOpen.mem_nhds hy) (hg i _ _))]
    simp only [hg _ _ _ y hy]
  set c := (-2 : ℝ) • tensorMap n (ricJetVal (G 0) 0 y) with hc
  have hd : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun r => G r y - r • c) 0 (Icc 0 τ) s := fun s hs => by
    refine ((hG.hasDerivWithinAt_tensor hs hy).sub
      ((hasDerivWithinAt_id s _).smul_const c)).congr_deriv ?_
    rw [hric s hs, one_smul, sub_self]
  have h := SmoothLimit.norm_sub_le_of_hasDerivAt_interior (C := 0) hτ
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun s _ => by simp) (left_mem_Icc.2 hτ.le) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, zero_smul, sub_zero] at h
  exact sub_eq_iff_eq_add.1 h

end Coord

namespace StandardCap

open Coord in
/-- The shrinking cylinder `g_t = g₀ - 2 t Ric₀` in the coordinates of the cap. -/
noncomputable def shrinking (t : ℝ) (z : Coord.Space 3) : Coord.Form 3 :=
  Surgery.cylinder z + t • ((-2 : ℝ) • tensorMap 3 (ricJetVal Surgery.cylinder 0 z))

open Coord in
/-- The rate of the shrinking cylinder is smooth away from the origin. -/
theorem contDiffOn_shrinking_rate : ContDiffOn ℝ ∞
    (fun w : Coord.Space 3 => (-2 : ℝ) • tensorMap 3 (ricJetVal Surgery.cylinder 0 w)) {0}ᶜ :=
  ((tensorMap 3).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun b => contDiffOn_covIter Neck.isMetricOn_cylinder
      (contDiffOn_ricComp Neck.isMetricOn_cylinder) 0 b)).const_smul (-2 : ℝ)

open Coord in
/-- The derivatives of the shrinking cylinder are affine in the time. -/
theorem iteratedFDeriv_shrinking (l : ℕ) {z : Coord.Space 3} (hz : z ≠ 0) (t : ℝ) :
    iteratedFDeriv ℝ l (shrinking t) z = iteratedFDeriv ℝ l Surgery.cylinder z +
      t • iteratedFDeriv ℝ l
        (fun w => (-2 : ℝ) • tensorMap 3 (ricJetVal Surgery.cylinder 0 w)) z := by
  set A := fun w : Coord.Space 3 => (-2 : ℝ) • tensorMap 3 (ricJetVal Surgery.cylinder 0 w)
  have hA' : ContDiffAt ℝ l A z := (contDiffOn_shrinking_rate.contDiffAt
    (isOpen_compl_singleton.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hA'' : ContDiffAt ℝ l (t • A) z := hA'.const_smul t
  rw [show shrinking t = Surgery.cylinder + t • A from rfl,
    iteratedFDeriv_add_apply ((Neck.isMetricOn_cylinder.contDiffOn.contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)) hA'',
    iteratedFDeriv_const_smul_apply hA']

/-- The derivatives of the shrinking cylinder are continuous in the time. -/
theorem continuous_iteratedFDeriv_shrinking (l : ℕ) {z : Coord.Space 3} (hz : z ≠ 0) :
    Continuous fun t => iteratedFDeriv ℝ l (shrinking t) z := by
  simp only [iteratedFDeriv_shrinking l hz]
  fun_prop

end StandardCap

namespace IsStandardSolution

open Coord StandardCap

/-- On a compact set away from the origin the cylinder is bounded below and all its derivatives
are bounded. -/
theorem exists_cylinder_bounds {L : Set (Space 3)} (hL : L ⊆ {0}ᶜ) (hLc : IsCompact L) (j : ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ y ∈ L, ∀ v, c * ‖v‖ ^ 2 ≤ Surgery.cylinder y v v) ∧
      ∃ C, ∀ y ∈ L, ‖iteratedFDeriv ℝ j (Surgery.cylinder (E := Space 3)) y‖ ≤ C := by
  refine ⟨?_, hLc.exists_bound_of_continuousOn
    (((Neck.isMetricOn_cylinder.contDiffOn.continuousOn_iteratedFDerivWithin
      (WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤)) isOpen_compl_singleton.uniqueDiffOn).congr
        fun w hw => (iteratedFDerivWithin_of_isOpen j isOpen_compl_singleton hw).symm).mono hL)⟩
  obtain ⟨r, hr, hrL⟩ := hLc.exists_forall_le' (a := 0)
    (f := fun y => 2 / ‖y‖ ^ 2) (continuousOn_const.div ((continuous_norm.pow 2).continuousOn)
      fun y hy => pow_ne_zero 2 (norm_ne_zero_iff.2 (hL hy)))
    fun y hy => div_pos two_pos (pow_pos (norm_pos_iff.2 (hL hy)) 2)
  refine ⟨r, hr, fun y hy v => ?_⟩
  rw [Surgery.cylinder_apply, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (hrL y hy) (sq_nonneg _)

/-- The dilated cap is eventually the cylinder near each compact set away from the origin. -/
theorem eventually_dilate_capCoord_eq {ι : Type*} {f : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam f atTop) {L : Set (Space 3)} (hL : L ⊆ {0}ᶜ) (hLc : IsCompact L) :
    ∀ᶠ k in f, ∀ y ∈ L, dilate (lam k) capCoord =ᶠ[𝓝 y] Surgery.cylinder := by
  obtain ⟨r, hr, hrL⟩ := hLc.exists_forall_le' (f := fun y => ‖y‖) continuous_norm.continuousOn
    (a := 0) fun y hy => norm_pos_iff.2 (hL hy)
  filter_upwards [hlam.eventually_ge_atTop (2 / r)] with k hk y hy
  have hk0 : 0 < lam k := (div_pos two_pos hr).trans_le hk
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt
    (show r / 2 < ‖y‖ by linarith [hrL y hy])] with w hw
  rw [div_le_iff₀ hr] at hk
  rw [dilate_capCoord hk0 (by nlinarith)]
  rfl

/-- The dilations of a standard solution are flows away from the origin, with the curvature bounds
of the solution. -/
theorem isFlowOn_dilate {G : ℝ → Space 3 → Form 3} {T τ lam : ℝ} (h : IsStandardSolution G T)
    (hτT : τ < T) (hlam : lam ≠ 0) :
    IsFlowOn (fun s => dilate lam (G s)) (Icc 0 τ) ({0}ᶜ : Set (Space 3)) :=
  have hd := (h.isFlowOn_Icc hτT).dilate hlam
  { isMetricOn := fun s =>
      { isOpen := isOpen_compl_singleton
        contDiffOn := (hd.isMetricOn s).contDiffOn.mono (subset_univ _)
        symm := (hd.isMetricOn s).symm
        pos := fun w _ => (hd.isMetricOn s).pos w (mem_univ w) }
    contDiffOn := hd.contDiffOn.mono (prod_mono subset_rfl (subset_univ _))
    hasDerivWithinAt := fun s hs y _ i j => hd.hasDerivWithinAt s hs y (mem_univ _) i j }

/-- The derivatives of the Ricci tensor of a dilation are those of the solution. -/
theorem compSq_covIter_ric_dilate_le {g : Space 3 → Form 3} (hg : IsMetricOn g univ) {lam : ℝ}
    (hlam : lam ≠ 0) (m : ℕ) (y : Space 3) :
    compSq (dilate lam g) (covIter (dilate lam g) m (ricComp (dilate lam g))) y ≤
      9 * derivSq g m (lam • y) := by
  refine (compSq_covIter_ricComp_le (isMetricOn_dilate hg hlam) (mem_univ y) m).trans (le_of_eq ?_)
  rw [derivSq_dilate hg hlam]
  norm_num

/-- A limit of flows in which `∇Ric` tends to zero at a point has the same Christoffel symbols
there at all times. -/
theorem gammaVal_eq_of_tendsto {U : Set (Space 3)} {τ : ℝ} {F : ℕ → ℝ → Space 3 → Form 3}
    {H : ℝ → Space 3 → Form 3} (hτ : 0 < τ) (hF : ∀ k, IsFlowOn (F k) (Icc 0 τ) U)
    (hH : ∀ r, IsMetricOn (H r) U) {y : Space 3} (hy : y ∈ U) {c Λ : ℝ} (hc : 0 < c)
    (hlo : ∀ᶠ k in atTop, ∀ r ∈ Icc 0 τ, ∀ v, c * ‖v‖ ^ 2 ≤ F k r y v v)
    (hhi : ∀ᶠ k in atTop, ∀ r ∈ Icc 0 τ, ‖F k r y‖ ≤ Λ)
    (hval : ∀ r ∈ Icc 0 τ, Tendsto (fun k => (F k r y, fderiv ℝ (F k r) y)) atTop
      (𝓝 (H r y, fderiv ℝ (H r) y)))
    (hric : ∀ δ > 0, ∀ᶠ k in atTop, ∀ r ∈ Icc 0 τ,
      compSq (F k r) (covIter (F k r) 1 (ricComp (F k r))) y ≤ δ)
    {s : ℝ} (hs : s ∈ Icc 0 τ) : gammaVal (H s) y = gammaVal (H 0) y := by
  have hγ : ∀ g : Space 3 → Form 3, IsMetricOn g U →
      gammaVal g y = gammaOfJet (g y, fderiv ℝ g y) := fun g hg => by
    rw [gammaVal_eq hg hy]
    rfl
  have htend : ∀ r ∈ Icc 0 τ,
      Tendsto (fun k => gammaVal (F k r) y) atTop (𝓝 (gammaVal (H r) y)) := fun r hr => by
    rw [hγ _ (hH r), funext fun k => hγ _ ((hF k).isMetricOn r)]
    exact ((contDiffOn_gammaOfJet.continuousOn).continuousAt
      (((isOpen_formDomain 3).prod isOpen_univ).mem_nhds
        (show (H r y, fderiv ℝ (H r) y) ∈ formDomain 3 ×ˢ univ from
          ⟨(det_gram_pos (hH r) hy).ne', mem_univ _⟩))).tendsto.comp (hval r hr)
  refine sub_eq_zero.1 (tendsto_nhds_unique
    ((htend s hs).sub (htend 0 (left_mem_Icc.2 hτ.le))) (Metric.tendsto_nhds.2 fun η hη => ?_))
  set A := ‖rateMap 3‖ * ((3 : ℕ) / c) * τ with hA
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ > 0, A * √(δ * |Λ| ^ 3) < η := by
    have hlim : Tendsto (fun δ : ℝ => A * √(δ * |Λ| ^ 3)) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun δ : ℝ => A * √(δ * |Λ| ^ 3)).tendsto' 0 0 (by simp)
    obtain ⟨δ, h1, h2⟩ := ((hlim.eventually_lt_const hη).and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  filter_upwards [hlo, hhi, hric δ hδ] with k hk1 hk2 hk3
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((hF k).norm_gammaVal_sub_le hτ hy hc hk1 (Λ := |Λ|) (fun r hr v => ?_)
    hk3 hs) (lt_of_le_of_lt (le_of_eq ?_) hδη)
  · rw [pow_two]
    exact (le_abs_self _).trans (((F k r y).le_opNorm₂ v v).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hk2 r hr).trans (le_abs_self _)) (norm_nonneg _))
        (norm_nonneg _)).trans_eq (mul_assoc _ _ _)))
  · rw [hA]
    ring

/-- **The cylinder at infinity.** If `|∇Rm|²` tends to zero at infinity uniformly among the
standard solutions with `|Rm|² ≤ K` up to a time `τ' ≤ τ`, their dilations converge with all
derivatives to the shrinking cylinder up to those times, uniformly on compact sets away from the
origin, in the solution and in `τ'`. -/
theorem exists_forall_dilate_close {τ K : ℝ}
    (hdec : ∀ η > 0, ∃ D, ∀ (G : ℝ → Space 3 → Form 3) (T : ℝ), IsStandardSolution G T →
      ∀ τ' ≤ τ, τ' < T → (∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ t ∈ Icc 0 τ', ∀ y : Space 3, D ≤ ‖y‖ → derivSq (G t) 1 y ≤ η)
    {S : Set (Space 3)} (hS : IsCompact S) (hS0 : S ⊆ {0}ᶜ) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, ∀ (G : ℝ → Space 3 → Form 3) (T : ℝ), IsStandardSolution G T →
      ∀ τ' ≤ τ, τ' < T → (∀ t ∈ Icc 0 τ', ∀ y, derivSq (G t) 0 y ≤ K) →
      ∀ lam, D ≤ lam → ∀ t ∈ Icc 0 τ', ∀ z ∈ S,
        ‖iteratedFDeriv ℝ l (dilate lam (G t)) z - iteratedFDeriv ℝ l (shrinking t) z‖ ≤ ε := by
  by_contra! hcon
  choose G T hG τ' hτ' hT hK lam hlam t₁ ht₁ z₁ hz₁ hbad using fun k : ℕ => hcon ((k : ℝ) + 1)
  -- a subsequence of the times
  obtain ⟨tl, htl, σ, hσ, hσt⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).tendsto_subseq
    fun k => ⟨(ht₁ k).1, (ht₁ k).2.trans (hτ' k)⟩
  have hlam0 : ∀ k, 0 < lam k := fun k => (by positivity : (0 : ℝ) < k + 1).trans_le (hlam k)
  have hlamT : Tendsto (lam ∘ σ) atTop atTop :=
    (tendsto_atTop_mono (fun k => le_trans (by linarith) (hlam k))
      tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop
  have hU : IsOpen ({0}ᶜ : Set (Space 3)) := isOpen_compl_singleton
  set F : ℕ → ℝ → Space 3 → Form 3 := fun k s => dilate (lam (σ k)) (G (σ k) s) with hF
  set t : ℕ → ℝ := t₁ ∘ σ with htdef
  have ht0 : ∀ k, 0 ≤ t k := fun k => (ht₁ (σ k)).1
  have htτ : ∀ k, t k ≤ τ := fun k => (ht₁ (σ k)).2.trans (hτ' _)
  have htT : ∀ k, t k < T (σ k) := fun k => (ht₁ (σ k)).2.trans_lt (hT _)
  have hKt : ∀ k, ∀ s ∈ Icc 0 (t k), ∀ y, derivSq (G (σ k) s) 0 y ≤ K := fun k s hs =>
    hK (σ k) s ⟨hs.1, hs.2.trans (ht₁ (σ k)).2⟩
  have hFflow : ∀ k, IsFlowOn (F k) (Icc 0 (t k)) ({0}ᶜ : Set (Space 3)) := fun k =>
    isFlowOn_dilate (hG _) (htT k) (hlam0 _).ne'
  have hinit : ∀ L ⊆ ({0}ᶜ : Set (Space 3)), IsCompact L →
      ∀ᶠ k in atTop, ∀ y ∈ L, F k 0 =ᶠ[𝓝 y] Surgery.cylinder := fun L hL hLc =>
    (eventually_dilate_capCoord_eq hlamT hL hLc).mono fun k hk y hy => by
      simp only [hF, (hG (σ k)).initial]
      exact hk y hy
  have hlo0 : ∀ L ⊆ ({0}ᶜ : Set (Space 3)), IsCompact L →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ y ∈ L, ∀ v, c * ‖v‖ ^ 2 ≤ F k 0 y v v :=
    fun L hL hLc => by
      obtain ⟨r, hr, hrL⟩ := (exists_cylinder_bounds hL hLc 0).1
      exact ⟨r, hr, (hinit L hL hLc).mono fun k hk y hy v => by
        rw [(hk y hy).self_of_nhds]; exact hrL y hy v⟩
  have hb0 : ∀ L ⊆ ({0}ᶜ : Set (Space 3)), IsCompact L → ∀ j,
      ∃ C, ∀ᶠ k in atTop, ∀ y ∈ L, ‖iteratedFDeriv ℝ j (F k 0) y‖ ≤ C := fun L hL hLc j => by
    obtain ⟨C, hC⟩ := (exists_cylinder_bounds hL hLc j).2
    exact ⟨C, (hinit L hL hLc).mono fun k hk y hy => by
      rw [((hk y hy).iteratedFDeriv ℝ j).eq_of_nhds]; exact hC y hy⟩
  have hric : ∀ m, ∃ C, ∀ k, ∀ s ∈ Icc 0 (t k), ∀ y,
      compSq (F k s) (covIter (F k s) m (ricComp (F k s))) y ≤ C := fun m => by
    obtain ⟨C, hC⟩ := exists_derivSq_le 3 m K τ
    exact ⟨9 * C, fun k s hs y =>
      (compSq_covIter_ric_dilate_le ((hG _).isFlowOn.isMetricOn s) (hlam0 _).ne' m y).trans
        (mul_le_mul_of_nonneg_left (hC _ _ (hG _) (t k) (htτ k) (htT k) (hKt k) s hs _)
          (by norm_num))⟩
  -- the dilations are Lipschitz in time, uniformly
  obtain ⟨Λ, hΛ, hlip⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ k in atTop, ∀ z ∈ S,
      ∀ r ∈ Icc 0 (t k), ∀ s ∈ Icc 0 (t k),
        ‖iteratedFDeriv ℝ l (F k s) z - iteratedFDeriv ℝ l (F k r) z‖ ≤ Λ * |s - r| := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hinit S hS0 hS)
    obtain ⟨c, hc, hcS⟩ := (exists_cylinder_bounds hS0 hS 0).1
    obtain ⟨-, h⟩ := IsFlowOn.exists_bound_uniform (ι := {k : ℕ // N ≤ k ∧ 0 < t k})
      (G := fun k => F k.1) (T := fun k => t k.1) (len := τ) (t₀ := (0 : ℝ))
      (fun k => hFflow k.1) (fun _ => ordConnected_Icc) (fun k => k.2.2)
      (fun k => by linarith [htτ k.1]) (fun _ => subset_rfl) hS0
      (fun k => left_mem_Icc.2 (ht0 k.1))
      ⟨c, hc, fun k y hy v => by rw [(hN k.1 k.2.1 y hy).self_of_nhds]; exact hcS y hy v⟩
      (fun j => by
        obtain ⟨C, hC⟩ := (exists_cylinder_bounds hS0 hS j).2
        exact ⟨C, fun k y hy => by
          rw [((hN k.1 k.2.1 y hy).iteratedFDeriv ℝ j).eq_of_nhds]; exact hC y hy⟩)
      (fun m => (hric m).imp fun C hC k s hs y _ => hC k.1 s hs y)
    obtain ⟨C, hC⟩ := h l
    refine ⟨max C 0, le_max_right _ _, (eventually_ge_atTop N).mono fun k hk z hz r hr s hs => ?_⟩
    rcases (ht0 k).eq_or_lt with h0 | h0
    · rw [show r = s by linarith [hr.1, hr.2, hs.1, hs.2], sub_self, norm_zero, sub_self, abs_zero,
        mul_zero]
    exact ((hC ⟨k, hk, h0⟩ z hz).2 r hr s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  -- so is the shrinking cylinder
  set A : Space 3 → Form 3 := fun w =>
    (-2 : ℝ) • tensorMap 3 (ricJetVal Surgery.cylinder 0 w) with hA
  have hAc : ContDiffOn ℝ ∞ A {0}ᶜ := contDiffOn_shrinking_rate
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (((hAc.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top) hU.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen l hU hw).symm).mono hS0)
  have hshr : ∀ z ∈ S, ∀ r s : ℝ,
      ‖iteratedFDeriv ℝ l (shrinking s) z - iteratedFDeriv ℝ l (shrinking r) z‖ ≤
        M * |s - r| := fun z hz r s => by
    have he : ∀ u : ℝ, iteratedFDeriv ℝ l (shrinking u) z =
        iteratedFDeriv ℝ l Surgery.cylinder z + u • iteratedFDeriv ℝ l A z :=
      iteratedFDeriv_shrinking l (hS0 hz)
    rw [he, he, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM z hz) (abs_nonneg _)
  -- convergence at the times before the limit, and at the initial time
  have hconv : ∀ s, 0 ≤ s → s < tl ∨ s = 0 →
      ∀ η > 0, ∃ᶠ k in atTop, ∀ z ∈ S,
        ‖iteratedFDeriv ℝ l (F k s) z - iteratedFDeriv ℝ l (shrinking s) z‖ ≤ η := by
    intro s hs0 hs η hη
    rcases hs0.eq_or_lt with rfl | hspos
    · refine ((hinit S hS0 hS).mono fun k hk z hz => ?_).frequently
      have he : shrinking 0 = Surgery.cylinder := funext fun w => by simp [shrinking]
      rw [he, ((hk z hz).iteratedFDeriv ℝ l).eq_of_nhds, sub_self, norm_zero]
      exact hη.le
    have hstl : s < tl := hs.resolve_right hspos.ne'
    have hI : (Ico 0 tl).Nontrivial := nontrivial_of_mem_mem_ne (left_mem_Ico.2 (hspos.trans hstl))
      (show s ∈ Ico 0 tl from ⟨hs0, hstl⟩) hspos.ne
    have hbefore : ∀ b, b < tl → ∀ᶠ k in atTop, b ≤ t k := fun b hb =>
      (hσt.eventually (eventually_gt_nhds hb)).mono fun k hk => le_of_lt hk
    have hsub : ∀ b T, Icc b T ⊆ Ico 0 tl → b ≤ T → ∀ᶠ k in atTop, Icc b T ⊆ Icc 0 (t k) :=
      fun b T hsub hbT => (hbefore T (hsub (right_mem_Icc.2 hbT)).2).mono fun k hk =>
        Icc_subset_Icc (hsub (left_mem_Icc.2 hbT)).1 hk
    obtain ⟨φ, H, hφ, hH, hlim⟩ := IsFlowOn.exists_subseq_tendsto (G := F) (t₀ := (0 : ℝ))
      ordConnected_Ico hI hU
      (fun b T hbT hb => (hsub b T hb hbT.le).mono fun k hk => (hFflow k).mono hk)
      (left_mem_Ico.2 (hspos.trans hstl)) hlo0 hb0
      (fun b T hb L _ _ m => by
        obtain ⟨C, hC⟩ := hric m
        rcases le_or_gt b T with hbT | hbT
        · exact ⟨C, (hsub b T hb hbT).mono fun k hk r hr y _ => hC k r (hk hr) y⟩
        · exact ⟨C, Eventually.of_forall fun k r hr => absurd (hr.1.trans hr.2) hbT.not_ge⟩)
    have hsI : Icc 0 s ⊆ Ico 0 tl := Icc_subset_Ico_right hstl
    have hφflow : ∀ᶠ k in atTop, Icc 0 s ⊆ Icc 0 (t (φ k)) :=
      hφ.tendsto_atTop.eventually (hsub 0 s hsI hs0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hφflow
    -- the value and the first derivative converge
    have hval : ∀ r ∈ Icc 0 s, ∀ y ∈ ({0}ᶜ : Set (Space 3)),
        Tendsto (fun k => (F (φ k) r y, fderiv ℝ (F (φ k) r) y)) atTop
          (𝓝 (H r y, fderiv ℝ (H r) y)) := fun r hr y hy => by
      have hj := fun j => (hlim 0 s hspos hsI {y} (singleton_subset_iff.2 hy)
        isCompact_singleton j).tendsto_at (show (r, y) ∈ Icc 0 s ×ˢ {y} from ⟨hr, rfl⟩)
      have h0 := ((continuousMultilinearCurryFin0 ℝ (Space 3) (Form 3)).continuous.tendsto _).comp
        (hj 0)
      have h1 := ((continuousMultilinearCurryFin1 ℝ (Space 3) (Form 3)).continuous.tendsto _).comp
        (hj 1)
      have e : ∀ f : Space 3 → Form 3,
          continuousMultilinearCurryFin1 ℝ (Space 3) (Form 3) (iteratedFDeriv ℝ 1 f y) =
            fderiv ℝ f y := fun f => by
        ext v
        simp
      refine Tendsto.prodMk_nhds ?_ ?_
      · simpa [Function.comp_def] using h0
      · simpa only [Function.comp_def, e] using h1
    -- the initial value of the limit
    have hH0 : ∀ y ∈ ({0}ᶜ : Set (Space 3)), H 0 y = Surgery.cylinder y := fun y hy =>
      tendsto_nhds_unique ((hval 0 (left_mem_Icc.2 hs0) y hy).fst_nhds)
        (tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually (hinit {y}
          (singleton_subset_iff.2 hy) isCompact_singleton)).mono fun k hk =>
            ((hk y rfl).self_of_nhds).symm))
    -- the Christoffel symbols of the limit do not move
    have hΓ : ∀ r ∈ Icc 0 s, ∀ y ∈ ({0}ᶜ : Set (Space 3)),
        gammaVal (H r) y = gammaVal (H 0) y := fun r hr y hy => by
      have hk' : ∀ k, Icc 0 s ⊆ Icc 0 (t (φ (k + N))) := fun k => hN _ (Nat.le_add_left N k)
      have hN' : Tendsto (fun k => φ (k + N)) atTop atTop :=
        hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
      obtain ⟨⟨c, hc, hlo⟩, hb⟩ := exists_bound_flows (G := F) (I := Ico 0 tl) (t₀ := (0 : ℝ))
        ordConnected_Ico (fun b T hbT hb => (hsub b T hb hbT.le).mono fun k hk =>
          (hFflow k).mono hk) (left_mem_Ico.2 (hspos.trans hstl)) hlo0 hb0
        (fun b T hb L _ _ m => by
          obtain ⟨C, hC⟩ := hric m
          rcases le_or_gt b T with hbT | hbT
          · exact ⟨C, (hsub b T hb hbT).mono fun k hk r hr y _ => hC k r (hk hr) y⟩
          · exact ⟨C, Eventually.of_forall fun k r hr => absurd (hr.1.trans hr.2) hbT.not_ge⟩)
        hspos hsI (singleton_subset_iff.2 hy) isCompact_singleton
      obtain ⟨Λ', hΛ'⟩ := hb 0
      refine gammaVal_eq_of_tendsto hspos (fun k => (hFflow (φ (k + N))).mono (hk' k))
        hH.isMetricOn hy hc
        (hN'.eventually (hlo.mono fun k hk u hu => hk u hu y rfl))
        (Λ := Λ') (hN'.eventually (hΛ'.mono fun k hk u hu => by
          simpa using (hk y rfl).1 u hu))
        (fun u hu => (hval u hu y hy).comp (tendsto_add_atTop_nat N)) (fun δ hδ => ?_) hr
      obtain ⟨D, hD⟩ := hdec (δ / 9) (by positivity)
      filter_upwards [hN'.eventually (hlamT.eventually_ge_atTop (D / ‖y‖))] with k hk u hu
      refine (compSq_covIter_ric_dilate_le ((hG _).isFlowOn.isMetricOn u) (hlam0 _).ne' 1 y).trans
        ((mul_le_mul_of_nonneg_left (hD _ _ (hG _) (t (φ (k + N))) (htτ _) (htT _) (hKt _) u
          (hk' k hu) _ ?_) (by norm_num)).trans_eq (by ring))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hlam0 _)]
      exact (div_le_iff₀ (norm_pos_iff.2 hy)).1 hk
    -- hence the limit is the shrinking cylinder
    have hshrink : ∀ w ∈ ({0}ᶜ : Set (Space 3)), H s w = shrinking s w := by
      intro w hw
      have hr : ricJetVal (H 0) 0 w = ricJetVal Surgery.cylinder 0 w := by
        funext a
        exact Neck.ricci_congr (hH.isMetricOn 0) Neck.isMetricOn_cylinder hw hw
          (Filter.eventually_of_mem (hU.mem_nhds hw) hH0) (vec (a 0)) (vec (a 1))
      rw [(hH.mono hsI).apply_eq_of_gammaVal_eq hspos hΓ hw (right_mem_Icc.2 hs0), hH0 w hw, hr]
      rfl
    refine (hφ.tendsto_atTop.frequently ((Metric.tendstoUniformlyOn_iff.1
      (hlim 0 s hspos hsI S hS0 hS l) η hη).mono fun k hk z hz => ?_).frequently)
    have he : H s =ᶠ[𝓝 z] shrinking s :=
      Filter.eventually_of_mem (hU.mem_nhds (hS0 hz)) hshrink
    rw [← (he.iteratedFDeriv ℝ l).eq_of_nhds, ← dist_eq_norm, dist_comm]
    exact (hk (s, z) ⟨right_mem_Icc.2 hs0, hz⟩).le
  -- a time just before the limit serves
  set δ := ε / (4 * (Λ + |M| + 1))
  have hδ : 0 < δ := by positivity
  set s := max 0 (tl - δ)
  have hs0 : 0 ≤ s := le_max_left _ _
  obtain ⟨k, hks, hk, hkl⟩ := ((hconv s hs0
    (by rcases max_choice 0 (tl - δ) with h | h
        exacts [Or.inr h, Or.inl (by rw [show s = _ from h]; linarith)]) (ε / 4)
      (by positivity)).and_eventually (hlip.and (hσt.eventually
        (Metric.ball_mem_nhds tl hδ)))).exists
  have hkl' : |t k - tl| < δ := by simpa [Real.dist_eq, htdef] using hkl
  rw [abs_lt] at hkl'
  have hst : s ≤ t k := max_le (ht0 k) (by linarith)
  have hdist : |t k - s| ≤ 2 * δ := by
    rw [abs_of_nonneg (by linarith)]
    linarith [le_max_right 0 (tl - δ)]
  set z := z₁ (σ k)
  have h1 := hk z (hz₁ _) s ⟨hs0, hst⟩ (t k) (right_mem_Icc.2 (ht0 k))
  have h2 := hks z (hz₁ _)
  have h3 := hshr z (hz₁ _) (t k) s
  have hb := hbad (σ k)
  have htri := (norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ l (F k (t k)) z)
    (iteratedFDeriv ℝ l (F k s) z) (iteratedFDeriv ℝ l (shrinking (t k)) z)).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (iteratedFDeriv ℝ l (F k s) z)
      (iteratedFDeriv ℝ l (shrinking s) z) (iteratedFDeriv ℝ l (shrinking (t k)) z)))
  rw [abs_sub_comm s (t k)] at h3
  have h4 : (Λ + |M|) * |t k - s| ≤ (Λ + |M|) * (2 * δ) :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  have h5 : (Λ + |M| + 1) * δ = ε / 4 := by
    simp only [δ]
    field_simp
  have h6 : M * |t k - s| ≤ |M| * |t k - s| :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _)
  simp only [hF, htdef, Function.comp_apply] at htri hb h1 h2 h3 h4 h6
  linarith

end IsStandardSolution

end Riemannian
