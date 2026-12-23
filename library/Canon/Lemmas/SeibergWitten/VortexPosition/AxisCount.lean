/-
Zeros on a disc across a surface that is the limit of the zeros.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RaisedForm
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartLimit

/-!
# One zero on each disc across a surface

Subsets of the product of the line with a contact three-manifold tend to a surface with multiplicity
one. In convergent coordinates along surfaces these subsets are near `ℂ × {0}`, and the two-forms
that count intersections with them have the integral one on the unit disc of `{0} × ℂ`.

## Main results

* `SeibergWitten.VortexPosition.eventually_norm_snd_lt`: the subsets are near `ℂ × {0}`.
* `SeibergWitten.VortexPosition.eventually_integral_eq_one`: the integrals of the two-forms.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsReebFrame leftMul)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y}

/-- **Changes of coordinates** tend to the identity uniformly on smaller balls. -/
theorem TendstoAxisChart.exists_change (hΨ : TendstoAxisChart he v Z Z' Ψ Ψ') :
    ∃ T : ℕ → ℂ × ℂ → ℂ × ℂ, ∀ s < 2, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) s,
      ContDiffAt ℝ ∞ (T n) p ∧ Ψ' (T n p) = Ψ n p ∧ ‖T n p - p‖ < ε := by
  obtain ⟨K, J, J', h', h, hlim⟩ := hΨ
  obtain ⟨T, hT⟩ := exists_tendsto_change h' h hlim
  refine ⟨T, fun s hs ε hε => ?_⟩
  have h1 : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝ˢ (closedBall 0 s),
      ContDiffAt ℝ ∞ (T x.1) x.2 ∧ Ψ' (T x.1 x.2) = Ψ x.1 x.2 ∧ ‖T x.1 x.2 - x.2‖ < ε := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) s).mem_prod_nhdsSet_of_forall fun p hp => ?_
    obtain ⟨h2, h3, -⟩ := hT p (closedBall_subset_ball hs hp)
    have h4 := (h3.sub tendsto_snd).norm
    rw [sub_self, norm_zero] at h4
    filter_upwards [h2, h4.eventually_lt_const hε] with x h5 h6 using ⟨h5.1, h5.2.2, h6⟩
  exact eventually_prod_principal_iff.1 (h1.filter_mono (prod_mono le_rfl principal_le_nhdsSet))

section Count

variable {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {Ω : Set (ℝ × Y)} {S : ℕ → Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {a : ℕ → ℝ} {m : ℝ × Y → ℕ}
  (hlim : TendstoCurve α (leftMul he v) Ω S c a m)
  (hm : ∀ p ∈ Ω, (p ∈ Z' → m p = 1) ∧ (p ∉ Z' → m p = 0))
  (hΨ : TendstoAxisChart he v Z Z' Ψ Ψ') (hΩ : MapsTo Ψ' (ball 0 2) Ω)

include hlim hm hΨ hΩ

omit [CompactSpace Y] [T2Space Y] in
/-- The subsets are near the surface in the limit of the coordinates. -/
private theorem eventually_forall_notMem {s δ : ℝ} (hs : s < 2) (hδ : 0 < δ) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) s, δ ≤ ‖p.2‖ → raise (a n) (Ψ' p) ∉ S n := by
  obtain ⟨K, J, J', h', -⟩ := hΨ
  let Q : Set (ℂ × ℂ) := {p | p ∈ closedBall 0 s ∧ δ ≤ ‖p.2‖}
  have hQ : Q ⊆ ball 0 2 := fun p hp => closedBall_subset_ball hs hp.1
  have h1 : IsCompact Q := (isCompact_closedBall (0 : ℂ × ℂ) s).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  filter_upwards [hlim.eventually_notMem (Ψ' '' Q)
    (h1.image_of_continuousOn (h'.isBox.contMDiffOn.continuousOn.mono hQ))
    (hΩ.mono_left hQ).image_subset (by
      rintro _ ⟨p, hp, rfl⟩
      refine (hm _ (hΩ (hQ hp))).2 fun h2 => ?_
      have h3 := hp.2
      rw [(h'.mem_iff p (hQ hp)).1 h2, norm_zero] at h3
      linarith)] with n hn p hp hpδ
  exact hn _ (mem_image_of_mem Ψ' ⟨hp, hpδ⟩)

/-- **The zeros are near the surface**, in coordinates along it. -/
theorem eventually_norm_snd_lt {s δ : ℝ} (hs : s < 2) (hδ : 0 < δ) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) s, raise (a n) (Ψ n p) ∈ S n → ‖p.2‖ < δ := by
  obtain ⟨T, hT⟩ := hΨ.exists_change
  filter_upwards [hT s hs (min (δ / 2) ((2 - s) / 2)) (lt_min (half_pos hδ) (by linarith)),
    eventually_forall_notMem hlim hm hΨ hΩ (s := (s + 2) / 2) (by linarith) (half_pos hδ)]
    with n h1 h2 p hp hpS
  obtain ⟨-, h3, h4⟩ := h1 p hp
  rw [lt_min_iff] at h4
  have h5 := norm_snd_le (T n p - p)
  by_contra! h6
  refine h2 (T n p) (mem_closedBall_zero_iff.2 ?_) ?_ (by rwa [h3])
  · linarith [norm_le_norm_add_norm_sub' (T n p) p, mem_closedBall_zero_iff.1 hp]
  · rw [Prod.snd_sub] at h5
    linarith [norm_le_norm_add_norm_sub (T n p).2 p.2]

omit [CompactSpace Y] [T2Space Y] in
/-- A disc across the surface meets the subsets once, in the limit of the coordinates. -/
private theorem eventually_count_eq_one (hα : IsReebFrame o he α v) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hg2 : ∀ z, g z ∈ ball 0 2) (hg1 : ∀ z, ‖z‖ ≤ 1 → g =ᶠ[𝓝 z] id) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (Ψ' (0, g z))) = 1 := by
  obtain ⟨K, J, J', h', -⟩ := hΨ
  have hB := IsAxisChart.isBox h'
  have hX := isTamedStructure_leftMul hα
  have h0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hb (z : ℂ) (hz : ‖z‖ < 2) : ((z, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := by simpa using hz
  have hb' (z : ℂ) : ((0, g z) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := by simpa using hg2 z
  have hb0 := isOpen_ball.mem_nhds (hb 0 (by simp))
  have hm' (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : m (Ψ' p) = if p.2 = 0 then 1 else 0 := by
    split_ifs with h1
    · exact (hm _ (hΩ hp)).1 ((h'.mem_iff p hp).2 h1)
    · exact (hm _ (hΩ hp)).2 fun h2 => h1 ((h'.mem_iff p hp).1 h2)
  have hφ : IsHolomorphicMap (leftMul he v) (ball 0 1) fun z => Ψ' (z, 0) := by
    refine hB.isHolomorphicMap isOpen_ball h'.isAlongAxis.isNearlyStandard.apply_apply
      isOpen_ball (F := fun z => (z, 0)) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz => hb z ((mem_ball_zero_iff.1 hz).trans one_lt_two)) fun z hz => ?_
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)).fderiv
    rw [h'.isAlongAxis.apply_eq z ((mem_ball_zero_iff.1 hz).trans one_lt_two)]
    simp only [id] at h1
    rw [h1]
    simp
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => Ψ' (0, g z) :=
    contMDiffOn_univ.1 (h'.isBox.contMDiffOn.comp
      (contDiff_const.prodMk hg).contMDiff.contMDiffOn fun z _ => hb' z)
  have hs : intersectionSign α (fun z => Ψ' (z, 0)) (fun z => Ψ' (0, g z)) 0 0 = 1 := by
    refine (hB.intersectionSign_eq (φ := fun z => Ψ' (z, 0)) hX h0 rfl one_ne_zero
      (A := (0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
      (fun w => ⟨?_, hφ.2 0 (mem_ball_self one_pos) w⟩) (fun w => ?_) ?_).trans ?_
    · rw [h'.isBox.pairDeriv_eq (g := fun z => (z, 0)) (z := 0) hb0
        ((hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const 0 0)) .rfl w]
      simp [Prod.mk_zero_zero]
    · have h4 := h'.isBox.pairDeriv_eq (g := fun z : ℂ => (0, z)) (z := 0)
        (D := fun z => Ψ' (0, g z)) hb0
        ((hasFDerivAt_const 0 0).prodMk (hasFDerivAt_id (0 : ℂ)))
        ((hg1 0 (by simp)).fun_comp fun z => Ψ' (0, z)) w
      simpa [Prod.mk_zero_zero] using h4
    · have h4 := h'.isAlongAxis.apply_eq 0 (by simp) (0, 1)
      rw [Prod.mk_zero_zero] at h4
      rw [h4]
      simp
    · simp
  refine (hlim.eventually_eq (fun z => Ψ' (z, 0)) (fun z => Ψ' (0, g z)) hφ hD
    (fun z _ => hΩ (hb' z)) ?_ (fun U hU => ?_) (fun z hz => ?_) ?_).mono fun n hn => ?_
  · rw [(hg1 0 (by simp)).self_of_nhds, id]
  · change ∀ᶠ q in 𝓝 (Ψ' 0), _
    rw [← h'.isBox.map_nhds isOpen_ball h0, eventually_map]
    filter_upwards [isOpen_ball.mem_nhds h0, continuous_fst.continuousAt hU] with p hp hpU hp0
    have h5 := hm' p hp
    have h6 : p.2 = 0 := by_contra fun h => hp0 (h5.trans (if_neg h))
    exact ⟨(h5.trans (if_pos h6)).trans ((hm' 0 h0).trans (if_pos rfl)).symm, p.1, hpU,
      by rw [← h6]⟩
  · rw [hm' _ (hb' z), (hg1 z (mem_closedBall_zero_iff.1 hz)).self_of_nhds]
    simp
  · rw [hs]
    exact one_ne_zero
  · rw [hs, hm' _ (hb 0 (by simp))] at hn
    simpa using hn

/-- **The number of zeros** on a disc across the surface is one. -/
theorem eventually_integral_eq_one (hα : IsReebFrame o he α v) (hc : ∀ n, IsDiscCount (S n) (c n))
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsCountingForm (S n) (c n) (τ n)) : ∀ᶠ n in atTop,
      ∫ z in ball (0 : ℂ) 1, boxForm (fun p => raise (a n) (Ψ n p)) (τ n) (0, z)
        ![(0, 1), (0, I)] = 1 := by
  obtain ⟨T, hT⟩ := hΨ.exists_change
  obtain ⟨g, hg, hg2, hg1⟩ := exists_contDiff_eventuallyEq_id
    (isOpen_ball (x := (0 : ℂ)) (ε := 3 / 2)) (closedBall_subset_ball (by norm_num))
  have h1 := eventually_count_eq_one hlim hm hΨ hΩ hα hg
    (fun z => ball_subset_ball (by norm_num) (hg2 z)) hg1
  have h2 := eventually_forall_notMem hlim hm hΨ hΩ (s := 3 / 2) (δ := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨K, J, J', h', h, -⟩ := hΨ
  -- the limit of the coordinates as a map of the whole space
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨7 / 4, 15 / 8, by norm_num, by norm_num⟩
  let P (p : ℂ × ℂ) : ℂ × ℂ := χ p • p
  have hP : ContDiff ℝ ∞ P := χ.contDiff.smul contDiff_id
  have hP2 (p : ℂ × ℂ) : P p ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hp : ‖p‖ < 15 / 8
    · exact (mul_le_of_le_one_left (norm_nonneg p) χ.le_one).trans_lt (by linarith)
    · rw [χ.zero_of_le_dist (by simpa using hp)]
      simp
  have hP1 (p : ℂ × ℂ) (hp : ‖p‖ ≤ 7 / 4) : P p = p := by
    simp [P, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp)]
  filter_upwards [h1, h2, hT (3 / 2) (by norm_num) (1 / 4) (by norm_num), h] with n h1 h2 h3 hn
  have hgb (z : ℂ) : ‖((0, g z) : ℂ × ℂ)‖ < 3 / 2 := by simpa using hg2 z
  have h4 (z : ℂ) := h3 (0, g z) (mem_closedBall_zero_iff.2 (hgb z).le)
  have h5 (z : ℂ) : ‖T n (0, g z)‖ ≤ 7 / 4 := by
    linarith [norm_le_norm_add_norm_sub' (T n (0, g z)) (0, g z), hgb z, (h4 z).2.2]
  have hF : ContDiff ℝ ∞ fun z : ℂ => ((0, g z) : ℂ × ℂ) := contDiff_const.prodMk hg
  have hTF : ContDiff ℝ ∞ fun z => T n (0, g z) :=
    contDiff_iff_contDiffAt.2 fun z => (h4 z).1.comp z hF.contDiffAt
  -- the motion of the disc
  let H (y : ℝ × ℂ) : ℂ × ℂ := (0, g y.2) + y.1 • (T n (0, g y.2) - (0, g y.2))
  have hH : ContDiff ℝ ∞ H := (hF.comp contDiff_snd).add
    (contDiff_fst.smul ((hTF.comp contDiff_snd).sub (hF.comp contDiff_snd)))
  have hbd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : ‖z‖ = 1) :
      ‖H (t, z)‖ ≤ 3 / 2 ∧ 1 / 2 ≤ ‖(H (t, z)).2‖ := by
    have h6 : g z = z := (hg1 z hz.le).self_of_nhds
    have h7 : ‖H (t, z) - (0, z)‖ ≤ 1 / 4 := by
      have h8 : H (t, z) - (0, z) = t • (T n (0, g z) - (0, g z)) := by simp [H, h6]
      rw [h8, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h4 z).2.2.le
    have h8 := norm_snd_le (H (t, z) - (0, z))
    have h9 : ‖((0, z) : ℂ × ℂ)‖ = 1 := by simp [hz]
    rw [Prod.snd_sub] at h8
    constructor
    · linarith [norm_le_norm_add_norm_sub' (H (t, z)) (0, z)]
    · linarith [norm_le_norm_add_norm_sub (H (t, z)).2 z]
  have hraise : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun p : ℝ × Y => raise (a n) p) := by
    have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × Y → ℝ) :=
      contMDiff_fst
    have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Prod.snd : ℝ × Y → Y) :=
      contMDiff_snd
    have hadd (b : ℝ) : ContDiff ℝ ∞ fun t : ℝ => t + b := contDiff_id.add contDiff_const
    have hr (b : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun p : ℝ × Y => (p.1 + b, p.2)) := ((hadd b).contMDiff.comp hfst).prodMk hsnd
    first
      | exact hr (a n)
      | (have h6 : (fun p : ℝ × Y => raise (a n) p) = fun p => (p.1 + a n, p.2) := by
          funext p
          simp [raise, add_comm]
         rw [h6]
         exact hr (a n))
      | (have h6 : (fun p : ℝ × Y => raise (a n) p) = fun p => (p.1 + -a n, p.2) := by
          funext p
          simp [raise, sub_eq_add_neg, add_comm]
         rw [h6]
         exact hr (-a n))
  have h6 := (hc n).eq_of_homotopy (fun y => raise (a n) (Ψ' (P (H y))))
    (hraise.comp (contMDiffOn_univ.1 (h'.isBox.contMDiffOn.comp
      (hP.comp hH).contMDiff.contMDiffOn fun y _ => hP2 _))) fun t ht z hz => by
        obtain ⟨h7, h8⟩ := hbd t ht z hz
        rw [hP1 _ (by linarith)]
        exact h2 _ (mem_closedBall_zero_iff.2 h7) h8
  have h7 (z : ℂ) : Ψ' (P (H (0, z))) = Ψ' (0, g z) := by
    have h8 : H (0, z) = (0, g z) := by simp [H]
    rw [h8, hP1 _ (by linarith [hgb z])]
  have h8 (z : ℂ) : Ψ' (P (H (1, z))) = Ψ n (0, g z) := by
    have h8 : H (1, z) = T n (0, g z) := by simp [H]
    rw [h8, hP1 _ (h5 z), (h4 z).2.1]
  simp only [h7, h8] at h6
  have hn' := hn.isBox.contMDiffOn
  have hb (z : ℂ) : ((0, g z) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 :=
    mem_ball_zero_iff.2 ((hgb z).trans (by norm_num))
  have h9 := ((hτ n).comp_raise (a n)).eq_integral (fun z => Ψ n (0, g z))
    (contMDiffOn_univ.1 (hn'.comp hF.contMDiff.contMDiffOn fun z _ => hb z)) fun z hz => ?_
  · rw [← h6, h1, Int.cast_one] at h9
    rw [boxForm_raise]
    refine (setIntegral_congr_fun measurableSet_ball fun z hz => ?_).trans h9.symm
    have hgz := hg1 z (mem_ball_zero_iff.1 hz).le
    have h10 := curveDeriv_planeMap_comp isOpen_ball hn' (F := fun z => (0, g z)) (hb z)
      (hF.differentiable (by simp) z)
    have h11 : HasFDerivAt (fun z : ℂ => ((0, g z) : ℂ × ℂ))
        ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
      (hasFDerivAt_const 0 z).prodMk ((hasFDerivAt_id z).congr_of_eventuallyEq hgz)
    rw [h11.fderiv, hgz.self_of_nhds] at h10
    beta_reduce
    rw [boxForm_apply, hgz.self_of_nhds]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => τ n (raise (a n) (Ψ n (0, z))) ![L 1, L I])
      h10).symm
  · have h10 := h2 (T n (0, g z)) (mem_closedBall_zero_iff.2 ?_) ?_
    · rwa [(h4 z).2.1] at h10
    · simpa [H] using (hbd 1 (by simp) z hz).1
    · simpa [H] using (hbd 1 (by simp) z hz).2

end Count

end SeibergWitten.VortexPosition
