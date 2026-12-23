/-
Small normal discs of a holomorphic curve do not cross boundaries on which the section is large.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs

/-!
# Normal discs and regions

Let `σ` be a normal coordinate of a curve on a part `Ω` of the product. If `|σ|` is bounded below on
the boundary of a region in `Ω`, then small normal discs are in the region if their centres are, and
the centres of those that meet the region are in it.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_foot_mem`
-/

open Filter Manifold MonopoleFloer FurtherProofs.InstantonKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

include he in
/-- Where the derivative of `σ` is large along `σ`, there are points near by with smaller `|σ|`. -/
private theorem frequently_norm_lt
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {q : ℝ × Y}
    (h0 : σ q.1 q.2 ≠ 0) (h : ∀ᶠ x in 𝓝 q,
      ‖σ x.1 x.2‖ ^ 2 ≤ 2 * ‖normalVector e σ x.1 x.2 (σ x.1 x.2)‖ ^ 2) :
    ∃ᶠ x in 𝓝 q, ‖σ x.1 x.2‖ < ‖σ q.1 q.2‖ ∧
      |x.1 - q.1| ≤ 2 * (‖σ q.1 q.2‖ - ‖σ x.1 x.2‖) := by
  let N : ℝ × Y → ℍ[ℝ] := fun x => normalVector e σ x.1 x.2 (σ x.1 x.2)
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ N := by
    have h1 (k : Fin 4) : ContDiff ℝ ∞ fun z : ℍ[ℝ] × ℍ[ℝ] => ⟪z.1, z.2⟫ • unit k :=
      (contDiff_fst.inner ℝ contDiff_snd).smul contDiff_const
    have h2 (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x : ℝ × Y =>
        ⟪pathDeriv e σ x.1 x.2 (unit k), σ x.1 x.2⟫ • unit k :=
      (h1 k).comp_contMDiff (f := fun x : ℝ × Y => (pathDeriv e σ x.1 x.2 (unit k), σ x.1 x.2))
        ((contMDiff_pathDeriv_unit (he := he) hσ k).prodMk_space hσ)
    exact ContMDiff.sum fun k _ => h2 k
  have hne {x : ℝ × Y} (hx : σ x.1 x.2 ≠ 0)
      (hx' : ‖σ x.1 x.2‖ ^ 2 ≤ 2 * ‖N x‖ ^ 2) : 0 < ‖N x‖ := by
    refine norm_pos_iff.2 fun h1 => ?_
    rw [h1, norm_zero] at hx'
    have h2 := norm_pos_iff.2 hx
    nlinarith
  let X : ℝ × Y → ℍ[ℝ] := fun x => -(‖σ x.1 x.2‖ ^ 2 / ‖N x‖ ^ 2) • N x
  have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ X q := by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] × ℍ[ℝ] => ‖z.1‖ ^ 2 / ‖z.2‖ ^ 2) (σ q.1 q.2, N q) :=
      (contDiff_fst.norm_sq ℝ).contDiffAt.div (contDiff_snd.norm_sq ℝ).contDiffAt
        (pow_ne_zero 2 (hne h0 h.self_of_nhds).ne')
    exact (h1.neg.smul contDiffAt_snd).comp_contMDiffAt (f := fun x => (σ x.1 x.2, N x))
      ((hσ q).prodMk_space (hN q))
  refine (exists_mem_nhds_of_radial (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (σ := fun p : ℝ × Y => σ p.1 p.2)
    (τ := Prod.fst) (F := fun _ => q) ((contMDiffAt_tangentVector he hX).of_le (by simp)) h0
      ?_).mono fun x hx => hx.2
  filter_upwards [h, hσ.continuous.continuousAt.eventually_ne h0] with x hx hx0
  have hx1 := hne hx0 hx
  refine ⟨hσ.mdifferentiable (by simp) x, mdifferentiableAt_fst, mdifferentiableAt_const, ?_, ?_,
    ?_⟩
  · rw [mfderiv_const]
    rfl
  · have h4 : derivMap e σ x (X x) =
        mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => σ p.1 p.2) x (tangentVector e x (X x)) := by
      rw [derivMap_apply]
      exact pathDeriv_eq_mfderiv_apply (hσ.mdifferentiable (by simp) x) _
    refine (congrArg (fun w => ⟪σ x.1 x.2, w⟫) h4.symm).trans ?_
    rw [← inner_normalVector, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h5 := hx1.ne'
    show -(‖σ x.1 x.2‖ ^ 2 / ‖N x‖ ^ 2) * ‖N x‖ ^ 2 = _
    field_simp
  · have h4 : mvfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.fst : ℝ × Y → ℝ) x (tangentVector e x (X x)) =
        (X x).re := by
      unfold mvfderiv
      rw [mfderiv_fst]
      rfl
    refine (congrArg abs h4).trans_le ?_
    rw [← (inner_unit_left _).1, ← unitBasis_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [unitBasis.norm_eq_one, one_mul, norm_smul, norm_neg, norm_div, norm_pow, norm_pow,
      norm_norm, norm_norm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h5 : ‖σ x.1 x.2‖ ≤ 2 * ‖N x‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [sq_nonneg ‖N x‖]
    have h6 := norm_nonneg (σ x.1 x.2)
    calc ‖σ x.1 x.2‖ ^ 2 * ‖N x‖ = ‖σ x.1 x.2‖ * ‖N x‖ * ‖σ x.1 x.2‖ := by ring
      _ ≤ ‖σ x.1 x.2‖ * ‖N x‖ * (2 * ‖N x‖) := by gcongr
      _ = _ := by ring

variable [T2Space Y] [CompactSpace Y]

section Disc

variable (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {C : ℝ} (hC0 : 0 ≤ C)
  (hC : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖)
include hσ hσm hn hn1 hv hv1 hd hC0 hC

/-- The centre of a disc is in a region if a point of the disc is, for discs with regular
centres. -/
private theorem foot_mem_of_mem_regularSet {O : Set (ℝ × Y)} {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
    (hf : foot p ∈ regularSet e σ) (hO : ∀ q ∈ frontier O, |q.1 - p.1| ≤ 2 * C * ‖σ p.1 p.2‖ →
      ‖σ p.1 p.2‖ < ‖σ q.1 q.2‖) (hpO : p ∈ O) : foot p ∈ O := by
  have hK := isCompact_disc hσ hσm hn hn1 hv hv1 hd hC0 hC (isCompact_singleton (x := foot p))
    (singleton_subset_iff.2 hf) hp
  obtain ⟨q, hq, hm⟩ := (hK.inter_right (isClosed_closure (s := O))).exists_isMinOn
    ⟨p, ⟨le_rfl, rfl⟩, subset_closure hpO⟩ hσ.continuous.norm.continuousOn
  have hq1 : ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖ := hq.1.1
  have hq2 : foot q = foot p := hq.1.2
  have hqf : foot q ∈ regularSet e σ := hq2 ▸ hf
  have h1 : |q.1 - p.1| ≤ 2 * C * ‖σ p.1 p.2‖ := by
    have h2 := abs_fst_sub_foot_le hσ hσm hn hn1 hv hv1 hd hC0 hC (hq1.trans_lt hp) hqf
    have h3 := abs_fst_sub_foot_le hσ hσm hn hn1 hv hv1 hd hC0 hC hp hf
    have h4 := mul_le_mul_of_nonneg_left hq1 hC0
    rw [hq2] at h2
    rw [abs_sub_comm] at h3
    linarith [abs_sub_le q.1 (foot p).1 p.1]
  have h2 : q ∈ interior O := by
    by_contra h2
    exact (hO q ⟨hq.2, h2⟩ h1).not_ge hq1
  have h0 : σ q.1 q.2 = 0 := by
    by_contra h0
    obtain ⟨x, ⟨hx1, hx2, -⟩, hx3⟩ := ((frequently_foot_eq hσ hσm hn hn1 hv hv1 hd hC0 hC
      (hq1.trans_lt hp) hqf h0).and_eventually (isOpen_interior.mem_nhds h2)).exists
    exact (hm ⟨⟨hx2.le.trans hq1, hx1.trans hq2⟩, subset_closure (interior_subset hx3)⟩ :
      ‖σ q.1 q.2‖ ≤ ‖σ x.1 x.2‖).not_gt hx2
  rw [← hq2, hd.eq_self q h0]
  exact interior_subset h2

/-- The centres of discs that meet the region are regular. -/
private theorem foot_mem_regularSet {O : Set (ℝ × Y)} {p : ℝ × Y} {D δ : ℝ} (hδ : δ ≤ d)
    (hp : ‖σ p.1 p.2‖ < δ)
    (hN : ∀ q ∈ O, |q.1 - p.1| ≤ D → ‖σ q.1 q.2‖ < δ →
      ‖σ q.1 q.2‖ ^ 2 ≤ 2 * ‖normalVector e σ q.1 q.2 (σ q.1 q.2)‖ ^ 2)
    (hr : ∀ q ∈ O, |q.1 - p.1| ≤ D → σ q.1 q.2 = 0 → q ∈ regularSet e σ)
    (hO : ∀ q ∈ frontier O, |q.1 - p.1| ≤ D → ‖σ p.1 p.2‖ < ‖σ q.1 q.2‖)
    (hD : (2 + 3 * C) * ‖σ p.1 p.2‖ < D) (hpO : p ∈ O) : foot p ∈ regularSet e σ := by
  by_contra hf
  have hc : Continuous fun q : ℝ × Y => ‖σ q.1 q.2‖ := hσ.continuous.norm
  have hp0 := norm_nonneg (σ p.1 p.2)
  have hCp := mul_nonneg hC0 hp0
  let T : Set (ℝ × Y) := {q | ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖}
  have hT : IsClosed T := isClosed_le hc continuous_const
  have hTd (q : ℝ × Y) (hq : ‖σ q.1 q.2‖ ≤ ‖σ p.1 p.2‖) : ‖σ q.1 q.2‖ < d :=
    (hq.trans_lt hp).trans_le hδ
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hc continuous_const
  let S : Set (ℝ × Y) := (T ∩ foot ⁻¹' (regularSet e σ)ᶜ) ∩
    ({q | |q.1 - p.1| ≤ 2 * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖)} ∩ closure O)
  have hS : IsClosed S := by
    refine IsClosed.inter ((hd.contMDiffOn.continuousOn.mono hTd).preimage_isClosed_of_isClosed hT
      (isOpen_regularSet (he := he) hσ).isClosed_compl) (IsClosed.inter (isClosed_le ?_ ?_)
        isClosed_closure)
    · exact (continuous_fst.sub continuous_const).abs
    · exact continuous_const.mul (continuous_const.sub hc)
  have hle {q : ℝ × Y} (hq : |q.1 - p.1| ≤ 2 * (‖σ p.1 p.2‖ - ‖σ q.1 q.2‖)) :
      |q.1 - p.1| ≤ 2 * ‖σ p.1 p.2‖ := hq.trans (by linarith [norm_nonneg (σ q.1 q.2)])
  have hSc : IsCompact S := by
    refine (isCompact_Icc (a := p.1 - 2 * ‖σ p.1 p.2‖) (b := p.1 + 2 * ‖σ p.1 p.2‖)).prod
      (isCompact_univ (X := Y)) |>.of_isClosed_subset hS fun q hq => ⟨?_, mem_univ _⟩
    have h1 := abs_le.1 (hle hq.2.1)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3, hq4⟩, hm⟩ := hSc.exists_isMinOn
    ⟨p, ⟨le_refl ‖σ p.1 p.2‖, hf⟩, by simp, subset_closure hpO⟩ hc.continuousOn
  have hqD : |q.1 - p.1| < D := (hle hq3).trans_lt (by linarith)
  have h1 : q ∈ interior O := by
    by_contra h1
    exact (hO q ⟨hq4, h1⟩ hqD.le).not_ge hq1
  have h0 : σ q.1 q.2 ≠ 0 := fun h0 =>
    hq2 (by rw [hd.eq_self q h0]; exact hr q (interior_subset h1) hqD.le h0)
  have h2 : ∀ᶠ x in 𝓝 q, x ∈ O ∧ |x.1 - p.1| < D := by
    filter_upwards [isOpen_interior.mem_nhds h1, (continuous_fst.sub continuous_const
      ).abs.continuousAt.eventually_lt_const hqD] with x hx hx' using ⟨interior_subset hx, hx'⟩
  have h3 : ∀ᶠ x in 𝓝 q, ‖σ x.1 x.2‖ ^ 2 ≤
      2 * ‖normalVector e σ x.1 x.2 (σ x.1 x.2)‖ ^ 2 := by
    filter_upwards [h2, hc.continuousAt.eventually_lt_const (lt_of_le_of_lt hq1 hp)] with x hx hx'
      using hN x hx.1 hx.2.le hx'
  have h4 : ∃ᶠ x in 𝓝 q, foot x ∈ O ∩ {x | |x.1 - p.1| ≤ D} := by
    refine ((frequently_norm_lt (he := he) hσ h0 h3).and_eventually h2).mono ?_
    rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩
    have hx5 : ‖σ x.1 x.2‖ ≤ ‖σ p.1 p.2‖ := hx1.le.trans hq1
    have hx6 : |x.1 - p.1| ≤ 2 * (‖σ p.1 p.2‖ - ‖σ x.1 x.2‖) :=
      (abs_sub_le _ q.1 _).trans (by linarith [show |q.1 - p.1| ≤ _ from hq3])
    have hx7 : foot x ∈ regularSet e σ := by
      by_contra hx7
      exact (hm ⟨⟨hx5, hx7⟩, hx6, subset_closure hx3⟩ : ‖σ q.1 q.2‖ ≤ ‖σ x.1 x.2‖).not_gt hx1
    have hx8 := mul_le_mul_of_nonneg_left hx5 hC0
    have hx9 := hle hx6
    refine ⟨foot_mem_of_mem_regularSet hσ hσm hn hn1 hv hv1 hd hC0 hC (hTd x hx5) hx7
      (fun y hy hy' => hx5.trans_lt (hO y hy ((abs_sub_le _ x.1 _).trans ?_))) hx3,
      (abs_sub_le _ x.1 _).trans ?_⟩
    · linarith
    · have h5 := abs_fst_sub_foot_le hσ hσm hn hn1 hv hv1 hd hC0 hC (hTd x hx5) hx7
      rw [abs_sub_comm] at h5
      linarith
  have hqd := hTd q hq1
  have h5 := mem_closure_of_frequently_of_tendsto h4
    (hd.contMDiffOn.continuousOn.continuousAt (hU.mem_nhds hqd)).tendsto
  have h6 : |(foot q).1 - p.1| ≤ D := closure_minimal inter_subset_right
    (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const) h5
  have h7 : σ (foot q).1 (foot q).2 = 0 := hd.eq_zero q hqd
  refine hq2 (hr _ ?_ h6 h7)
  by_contra h8
  have h9 := hO (foot q) ⟨closure_mono inter_subset_left h5, fun h => h8 (interior_subset h)⟩ h6
  rw [h7, norm_zero] at h9
  exact h9.not_ge (norm_nonneg _)

end Disc

/-- **Small normal discs do not cross** boundaries on which the section is large. -/
theorem IsNormalSection.exists_foot_mem (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R)
    (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ], ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)) {c : ℝ} (hc0 : 0 < c) :
    ∃ δ > 0, ∀ (t : ℝ) (O : Set (ℝ × Y)),
      (∀ q ∈ frontier O, |q.1 - t| ≤ 1 → c ≤ ‖σ q.1 q.2‖) → (∀ q ∈ O, |q.1 - t| ≤ 1 → q ∈ Ω) →
      ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < δ → (p.1 = t → p ∈ O → |(foot p).1 - t| ≤ 1 ∧ foot p ∈ O) ∧
        ((foot p).1 = t → foot p ∈ O → |p.1 - t| ≤ 1 ∧ p ∈ O) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  obtain ⟨C', hC'⟩ := hσ.exists_normalVector_le
  refine ⟨min (min d c) (min (1 / (2 + 3 * C)) (1 / (2 * |C'| + 1))),
    lt_min (lt_min hd.pos hc0) (by positivity), fun t O hO hΩ p hp => ?_⟩
  set δ := min (min d c) (min (1 / (2 + 3 * C)) (1 / (2 * |C'| + 1)))
  have hδd : δ ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hδc : δ ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have hpC : (2 + 3 * C) * ‖σ p.1 p.2‖ < 1 := by
    rw [← lt_div_iff₀' (by positivity)]
    exact hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hp0 := norm_nonneg (σ p.1 p.2)
  have hCp := mul_nonneg hC0 hp0
  have hpd := hp.trans_le hδd
  have hr (q : ℝ × Y) (hq : q ∈ O) (hq' : |q.1 - t| ≤ 1) (h0 : σ q.1 q.2 = 0) :
      q ∈ regularSet e σ := hσ.mem_regularSet hn1 hv1 (hΩ q hq hq') h0
  constructor
  · rintro rfl hpO
    have hf := foot_mem_regularSet hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC (D := 1) hδd hp
      (fun q hq hq1 hq2 => ?_) hr (fun q hq hq' => (hp.trans_le hδc).trans_le (hO q hq hq')) hpC hpO
    · have h1 := abs_fst_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hpd hf
      rw [abs_sub_comm] at h1
      refine ⟨by linarith, foot_mem_of_mem_regularSet hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0
        hC hpd hf (fun q hq hq' => (hp.trans_le hδc).trans_le (hO q hq ?_)) hpO⟩
      linarith
    · have h1 := (abs_le.1 (hC' q.1 q.2 (hΩ q hq hq1) _ (hσ.imQ_mul q.1 q.2))).1
      have h2 : ‖σ q.1 q.2‖ < 1 / (2 * |C'| + 1) :=
        hq2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ (by positivity)] at h2
      have h3 := norm_nonneg (σ q.1 q.2)
      have h4 := abs_nonneg C'
      have h5 : C' * ‖σ q.1 q.2‖ ^ 2 ≤ 1 / 2 := by
        have h6 := mul_le_mul_of_nonneg_right (le_abs_self C') (sq_nonneg ‖σ q.1 q.2‖)
        nlinarith [mul_nonneg h4 h3]
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖σ q.1 q.2‖)]
  · rintro rfl hfO
    have hf := hr (foot p) hfO (by simp) (hd.eq_zero p hpd)
    have h1 := abs_fst_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hpd hf
    refine ⟨by linarith, ?_⟩
    by_contra hpO
    refine foot_mem_of_mem_regularSet hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC (O := Oᶜ) hpd
      hf (fun q hq hq' => (hp.trans_le hδc).trans_le (hO q (by rwa [frontier_compl] at hq) ?_)) hpO
        hfO
    linarith [abs_sub_le q.1 p.1 (foot p).1]

end SeibergWitten.VortexSurface
