/-
The smooth collapse of finitely many flat discs in the interior of a four-manifold.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.TopologicalFour.HCobordism.SmoothCollapse
import Canon.Lemmas.TopologicalFour.Immersion.ArcChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collapsing flat discs

Let disjoint open embeddings `Ψ j : ℂ × ℂ → M` be given.  Pulling the first coordinate by a
factor which vanishes on the unit disc of the axis `w = 0`, and only there, and is `1` outside a
bounded set gives a smooth map of `M` which collapses each disc `Ψ j ({‖z‖ ≤ 1} × 0)` to the
point `Ψ j (0, 0)` and is an orientation-preserving diffeomorphism off the discs.  This is the
collapse of the spanning discs in the recognition of a surgery on contractible circles.

## Main definitions and results

* `TopologicalFour.CutPaste.discPull`: the model map, `discFactor` its factor.
* `TopologicalFour.CutPaste.exists_isSmoothCollapse_discs`: the collapse in the manifold.
-/

open Function Set Metric Filter Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour.CutPaste

/-- The factor of the model collapse: zero on the closed unit disc of the axis, positive
elsewhere, and `1` where `‖z‖² ≥ 2` or `‖w‖² ≥ 2`. -/
def discFactor (p : ℂ × ℂ) : ℝ :=
  1 - (1 - Real.smoothTransition (‖p.1‖ ^ 2 - 1)) * (1 - Real.smoothTransition (‖p.2‖ ^ 2 / 2))

/-- The model collapse of the unit disc of the axis. -/
def discPull (p : ℂ × ℂ) : ℂ × ℂ :=
  (discFactor p • p.1, p.2)

/-- The closed unit disc of the axis. -/
def flatDisc : Set (ℂ × ℂ) :=
  closedBall 0 1 ×ˢ {0}

theorem mem_flatDisc {p : ℂ × ℂ} : p ∈ flatDisc ↔ ‖p.1‖ ≤ 1 ∧ p.2 = 0 := by
  simp [flatDisc]

theorem isCompact_flatDisc : IsCompact flatDisc :=
  (isCompact_closedBall 0 1).prod isCompact_singleton

theorem discFactor_nonneg (p : ℂ × ℂ) : 0 ≤ discFactor p :=
  sub_nonneg.2 (mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _))
    (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (sub_le_self _ (Real.smoothTransition.nonneg _)))

theorem discFactor_eq_zero_iff {p : ℂ × ℂ} : discFactor p = 0 ↔ p ∈ flatDisc := by
  have ha := Real.smoothTransition.le_one (‖p.1‖ ^ 2 - 1)
  have hb := Real.smoothTransition.le_one (‖p.2‖ ^ 2 / 2)
  have ha' := Real.smoothTransition.nonneg (‖p.1‖ ^ 2 - 1)
  have hb' := Real.smoothTransition.nonneg (‖p.2‖ ^ 2 / 2)
  rw [mem_flatDisc, discFactor, sub_eq_zero, eq_comm]
  constructor
  · intro h
    have h1 : Real.smoothTransition (‖p.1‖ ^ 2 - 1) = 0 := by nlinarith
    have h2 : Real.smoothTransition (‖p.2‖ ^ 2 / 2) = 0 := by nlinarith
    rw [Real.smoothTransition.zero_iff_nonpos] at h1 h2
    exact ⟨by nlinarith [norm_nonneg p.1], norm_eq_zero.1 (by nlinarith [norm_nonneg p.2])⟩
  · rintro ⟨h1, h2⟩
    rw [h2, Real.smoothTransition.zero_of_nonpos (x := ‖p.1‖ ^ 2 - 1)
      (by nlinarith [norm_nonneg p.1]), Real.smoothTransition.zero_of_nonpos (by simp)]
    norm_num

theorem discFactor_pos {p : ℂ × ℂ} (hp : p ∉ flatDisc) : 0 < discFactor p :=
  (discFactor_nonneg p).lt_of_ne' fun h => hp (discFactor_eq_zero_iff.1 h)

theorem discFactor_mono {z z' : ℂ} (w : ℂ) (h : ‖z‖ ≤ ‖z'‖) :
    discFactor (z, w) ≤ discFactor (z', w) := by
  have hle : Real.smoothTransition (‖z‖ ^ 2 - 1) ≤ Real.smoothTransition (‖z'‖ ^ 2 - 1) :=
    Real.smoothTransition.monotone (by nlinarith [norm_nonneg z])
  simp only [discFactor]
  nlinarith [Real.smoothTransition.le_one (‖w‖ ^ 2 / 2)]

/-- Outside the box of radius `2` the model collapse is the identity. -/
theorem discPull_of_notMem {p : ℂ × ℂ} (hp : p ∉ closedBall (0 : ℂ × ℂ) 2) : discPull p = p := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or] at hp
  have h : discFactor p = 1 := by
    rcases hp with h | h <;> simp only [discFactor, sub_eq_self]
    · rw [Real.smoothTransition.one_of_one_le (x := ‖p.1‖ ^ 2 - 1) (by nlinarith)]; simp
    · rw [Real.smoothTransition.one_of_one_le (x := ‖p.2‖ ^ 2 / 2) (by nlinarith)]; simp
  simp [discPull, h]

theorem discPull_of_mem {p : ℂ × ℂ} (hp : p ∈ flatDisc) : discPull p = 0 := by
  simp [discPull, discFactor_eq_zero_iff.2 hp, (mem_flatDisc.1 hp).2]

theorem surjective_discPull : Surjective discPull := by
  rintro ⟨u, w⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨(0, w), by simp [discPull]⟩
  have hc : Continuous fun t : ℝ => t * discFactor (t • u, w) := by unfold discFactor; fun_prop
  set T : ℝ := max 1 (3 / ‖u‖)
  have hT : discFactor (T • u, w) = 1 := by
    have h : 3 ≤ ‖T • u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
      exact (div_le_iff₀ (norm_pos_iff.2 hu)).1 (le_max_right _ _)
    simp only [discFactor, sub_eq_self]
    rw [Real.smoothTransition.one_of_one_le (x := ‖T • u‖ ^ 2 - 1) (by nlinarith)]
    simp
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_left 1 (3 / ‖u‖)))
    hc.continuousOn (show (1 : ℝ) ∈ Icc _ _ from
      ⟨by simp, by simp only [show max 1 (3 / ‖u‖) = T from rfl, hT, mul_one]; exact le_max_left _ _⟩)
  refine ⟨(t • u, w), Prod.ext ?_ rfl⟩
  simp only [discPull, smul_smul]
  rw [mul_comm, show t * discFactor (t • u, w) = 1 from ht, one_smul]

/-- The model collapse collapses the disc and nothing else. -/
theorem discPull_eq_iff {p q : ℂ × ℂ} :
    discPull p = discPull q ↔ p = q ∨ p ∈ flatDisc ∧ q ∈ flatDisc := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [discPull] at h1 h2
    by_cases hp : p ∈ flatDisc <;> by_cases hq : q ∈ flatDisc
    · exact Or.inr ⟨hp, hq⟩
    · rw [discFactor_eq_zero_iff.2 hp, zero_smul, eq_comm,
        smul_eq_zero_iff_right (discFactor_pos hq).ne'] at h1
      exact absurd (mem_flatDisc.2 ⟨by simp [h1], h2 ▸ (mem_flatDisc.1 hp).2⟩) hq
    · rw [discFactor_eq_zero_iff.2 hq, zero_smul,
        smul_eq_zero_iff_right (discFactor_pos hp).ne'] at h1
      exact absurd (mem_flatDisc.2 ⟨by simp [h1], h2.symm ▸ (mem_flatDisc.1 hq).2⟩) hp
    · have hnp := discFactor_pos hp
      have hnq := discFactor_pos hq
      have hn := congrArg norm h1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hnp.le, Real.norm_of_nonneg hnq.le] at hn
      have he : ‖p.1‖ = ‖q.1‖ := by
        rcases lt_trichotomy ‖p.1‖ ‖q.1‖ with hlt | he | hlt
        · have := discFactor_mono p.2 hlt.le
          rw [show discFactor (q.1, p.2) = discFactor q by rw [h2]] at this
          nlinarith [norm_nonneg p.1]
        · exact he
        · have := discFactor_mono q.2 hlt.le
          rw [show discFactor (p.1, q.2) = discFactor p by rw [← h2]] at this
          nlinarith [norm_nonneg q.1]
      have hm : discFactor p = discFactor q := by simp only [discFactor, he, h2]
      rw [hm] at h1
      exact Or.inl (Prod.ext (smul_right_injective ℂ hnq.ne' h1) h2)
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · rw [discPull_of_mem hp, discPull_of_mem hq]

theorem contDiff_discFactor : ContDiff ℝ ∞ discFactor := by
  unfold discFactor
  exact contDiff_const.sub ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_fst.norm_sq ℝ).sub contDiff_const))).mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_snd.norm_sq ℝ).div_const 2))))

theorem contDiff_discPull : ContDiff ℝ ∞ discPull :=
  (contDiff_discFactor.smul contDiff_fst).prodMk contDiff_snd

/-- The factor does not decrease outwards along the radii. -/
theorem fderiv_discFactor_nonneg (p : ℂ × ℂ) : 0 ≤ fderiv ℝ discFactor p (p.1, 0) := by
  have hd : HasDerivAt (fun t : ℝ => discFactor (Real.exp t • p.1, p.2))
      (fderiv ℝ discFactor p (p.1, 0)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (Real.exp t • p.1, p.2)) (p.1, (0 : ℂ)) 0 := by
      simpa using ((Real.hasDerivAt_exp 0).smul_const p.1).prodMk (hasDerivAt_const (0 : ℝ) p.2)
    exact (contDiff_discFactor.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
  have hm : Monotone fun t : ℝ => discFactor (Real.exp t • p.1, p.2) := fun s t hst => by
    refine discFactor_mono _ ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le,
      Real.norm_of_nonneg (Real.exp_pos t).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hst) (norm_nonneg _)
  exact hd.deriv ▸ hm.deriv_nonneg

/-- Off the disc the Jacobian of the model collapse is positive. -/
theorem det_fderiv_discPull_pos {p : ℂ × ℂ} (hp : p ∉ flatDisc) :
    0 < (fderiv ℝ discPull p).det := by
  set d := fderiv ℝ discFactor p
  have hD : HasFDerivAt discPull ((discFactor p • ContinuousLinearMap.fst ℝ ℂ ℂ +
      d.smulRight p.1).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    ((contDiff_discFactor.differentiable (by simp) p).hasFDerivAt.smul hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  rw [hD.fderiv]
  set L := (discFactor p • ContinuousLinearMap.fst ℝ ℂ ℂ +
      d.smulRight p.1).prod (ContinuousLinearMap.snd ℝ ℂ ℂ) with hL
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1,
      Injective ((1 - t) • ContinuousLinearMap.id ℝ (ℂ × ℂ) + t • L) := by
    intro t ht
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    simp only [hL, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero] at h
    obtain ⟨ha, hb⟩ := h
    obtain rfl : b = 0 := by rw [← add_smul, sub_add_cancel, one_smul] at hb; exact hb
    have hc : 0 < (1 - t) + t * discFactor p := by
      rcases ht.1.eq_or_lt with rfl | h0
      · norm_num
      · nlinarith [mul_pos h0 (discFactor_pos hp), ht.2]
    have ha' : ((1 - t) + t * discFactor p) • a = -((t * d (a, 0)) • p.1) := by
      rw [eq_neg_iff_add_eq_zero]; linear_combination (norm := module) ha
    obtain ⟨l, rfl⟩ : ∃ l : ℝ, a = l • p.1 := ⟨((1 - t) + t * discFactor p)⁻¹ * -(t * d (a, 0)),
      by rw [mul_smul, neg_smul, ← ha', inv_smul_smul₀ hc.ne']⟩
    have hl : d (l • p.1, (0 : ℂ)) = l * d (p.1, 0) := by
      rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]
    rw [hl, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at ha'
    rcases ha' with h | h
    · have h2 : l * (1 - t + t * discFactor p + t * d (p.1, 0)) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with rfl | h3
      · simp
      · have := mul_nonneg ht.1 (fderiv_discFactor_nonneg p)
        linarith
    · simp [h]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - t) • ContinuousLinearMap.id ℝ (ℂ × ℂ) + t • L).det ≠ 0 := fun t ht =>
    (LinearEquiv.ofInjectiveEndo _ (hinj t ht)).isUnit_det'.ne_zero
  have hcont : Continuous fun t : ℝ =>
      ((1 - t) • ContinuousLinearMap.id ℝ (ℂ × ℂ) + t • L).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  by_contra hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by convert not_lt.1 hle using 2; ext x <;> simp, by simp [ContinuousLinearMap.det]⟩)
  exact hne t ht ht0

theorem isLocalDiffeomorphAt_discPull {p : ℂ × ℂ} (hp : p ∉ flatDisc) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ discPull p :=
  isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun _ => contDiff_discPull.contDiffAt)
    (contDiff_discPull.differentiable (by simp) p).hasFDerivAt
    (LinearMap.equivOfDetNeZero _ (det_fderiv_discPull_pos hp).ne').bijective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {ι : Type*}

/-- Finitely many flat discs are collapsed to their centres by a smooth map which is the identity
off compact neighbourhoods of them and the model collapse in their coordinates. -/
theorem exists_isSmoothCollapse_discs [Finite ι] (o : Manifold.Orientation I M)
    {Ψ : ι → ℂ × ℂ → M} (hΨ : ∀ j, IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ (Ψ j))
    (hinj : ∀ j k p q, Ψ j p = Ψ k q → j = k ∧ p = q) :
    ∃ c : M → M, HCobordism.IsSmoothCollapse o o (fun j => Ψ j '' flatDisc) c ∧
      (∀ j p, c (Ψ j p) = Ψ j (discPull p)) ∧
      ∀ x, x ∉ (⋃ j, Ψ j '' closedBall 0 2) → c x = x := by
  have hi : ∀ j, InjOn (Ψ j) univ := fun j p _ q _ h => (hinj j j p q h).2
  classical
  let c : M → M := fun x => if h : ∃ j, x ∈ range (Ψ j) then
    implantOn (Ψ h.choose) univ discPull x else x
  have hcΨ : ∀ j p, c (Ψ j p) = Ψ j (discPull p) := fun j p => by
    have h : ∃ k, Ψ j p ∈ range (Ψ k) := ⟨j, p, rfl⟩
    obtain ⟨q, hq⟩ := h.choose_spec
    have hk : h.choose = j := (hinj _ _ _ _ hq).1
    simp only [c, dif_pos h, hk]
    exact implantOn_apply (hi j) _ (mem_univ p)
  have hcout : ∀ x, x ∉ (⋃ j, Ψ j '' closedBall 0 2) → c x = x := by
    intro x hx
    by_cases h : ∃ j, x ∈ range (Ψ j)
    · obtain ⟨j, p, rfl⟩ := h
      rw [hcΨ, discPull_of_notMem fun hp => hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)]
    · exact dif_neg h
  have hK : IsClosed (⋃ j, Ψ j '' closedBall (0 : ℂ × ℂ) 2) :=
    isClosed_iUnion_of_finite fun j =>
      ((isCompact_closedBall 0 2).image (hΨ j).contMDiff.continuous).isClosed
  have hev : ∀ j p, c ∘ Ψ j =ᶠ[𝓝 p] Ψ j ∘ discPull := fun j p => Eventually.of_forall (hcΨ j)
  have hevx : ∀ j p, c =ᶠ[𝓝 (Ψ j p)] implantOn (Ψ j) univ discPull := fun j p => by
    filter_upwards [(hΨ j).isOpen_range.mem_nhds (mem_range_self p)] with x ⟨q, hq⟩
    rw [← hq, hcΨ, implantOn_apply (hi j) _ (mem_univ q)]
  have hevid : ∀ x, x ∉ (⋃ j, Ψ j '' closedBall (0 : ℂ × ℂ) 2) → c =ᶠ[𝓝 x] id := fun x hx =>
    (hK.isOpen_compl.eventually_mem hx).mono hcout
  have hcases : ∀ x, (∃ j p, x = Ψ j p) ∨ x ∉ (⋃ j, Ψ j '' closedBall (0 : ℂ × ℂ) 2) := fun x => by
    by_cases h : x ∈ ⋃ j, Ψ j '' closedBall (0 : ℂ × ℂ) 2
    · obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 h
      exact Or.inl ⟨j, p, rfl⟩
    · exact Or.inr h
  have hdisc : ∀ j p, Ψ j p ∈ (⋃ k, Ψ k '' flatDisc) → p ∈ flatDisc := fun j p h => by
    obtain ⟨k, q, hq, e⟩ := mem_iUnion.1 h
    exact (hinj k j q p e).2 ▸ hq
  have hint : ∀ j p, I.IsInteriorPoint (Ψ j p) := fun j p =>
    ((hΨ j p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  refine ⟨c, ⟨⟨continuous_iff_continuousAt.2 fun x => ?_, fun y => ?_, fun x y => ?_⟩,
    fun j => isCompact_flatDisc.image (hΨ j).contMDiff.continuous, ?_, ?_, fun x hx => ?_,
    fun x hx => ?_⟩, hcΨ, hcout⟩
  · rcases hcases x with ⟨j, p, rfl⟩ | h
    · refine ContinuousAt.congr ?_ (hevx j p).symm
      refine ContinuousAt.congr ?_ (implantOn_eventuallyEq isOpen_univ (fun z _ => hΨ j z) _
        ⟨p, trivial, rfl⟩).symm
      exact (hΨ j).contMDiff.continuous.continuousAt.comp
        (contDiff_discPull.continuous.continuousAt.comp
          (isLocalDiffeomorphAt_invFunOn isOpen_univ (hi j) trivial
            (hΨ j p)).contMDiffAt.continuousAt)
    · exact continuousAt_id.congr (hevid x h).symm
  · rcases hcases y with ⟨j, p, rfl⟩ | h
    · obtain ⟨q, rfl⟩ := surjective_discPull p
      exact ⟨Ψ j q, hcΨ j q⟩
    · exact ⟨y, hcout y h⟩
  · constructor
    · intro h
      rcases hcases x with ⟨j, p, rfl⟩ | hx <;> rcases hcases y with ⟨k, q, rfl⟩ | hy
      · rw [hcΨ, hcΨ] at h
        obtain ⟨rfl, h'⟩ := hinj _ _ _ _ h
        exact (discPull_eq_iff.1 h').imp (fun e => by rw [e])
          fun e => ⟨j, mem_image_of_mem _ e.1, mem_image_of_mem _ e.2⟩
      · rw [hcΨ, hcout y hy] at h
        subst h
        refine Or.inl (congrArg (Ψ j) ((discPull_eq_iff (p := p) (q := discPull p) |>.1
          (discPull_of_notMem fun hp => hy (mem_iUnion.2 ⟨j, _, hp, rfl⟩)).symm |>.resolve_right
          fun e => hy (mem_iUnion.2 ⟨j, discPull p, by rw [discPull_of_mem e.1]; simp, rfl⟩))))
      · rw [hcΨ, hcout x hx] at h
        subst h
        refine Or.inl (congrArg (Ψ k) ((discPull_eq_iff (p := q) (q := discPull q) |>.1
          (discPull_of_notMem fun hp => hx (mem_iUnion.2 ⟨k, _, hp, rfl⟩)).symm |>.resolve_right
          fun e => hx (mem_iUnion.2 ⟨k, discPull q, by rw [discPull_of_mem e.1]; simp, rfl⟩))).symm)
      · exact Or.inl ((hcout x hx).symm.trans (h.trans (hcout y hy)))
    · rintro (rfl | ⟨j, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩)
      · rfl
      · rw [hcΨ, hcΨ, discPull_of_mem hp, discPull_of_mem hq]
  · rintro j _ ⟨p, -, rfl⟩
    exact hint j p
  · rintro j _ ⟨p, -, rfl⟩
    rw [hcΨ]
    exact hint j _
  · rcases hcases x with ⟨j, p, rfl⟩ | h
    · have hp : p ∉ flatDisc := fun hp => hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
      have h1 := isLocalDiffeomorphAt_invFunOn isOpen_univ (hi j) trivial (hΨ j p)
      have h2 : invFunOn (Ψ j) univ (Ψ j p) = p := (hi j).leftInvOn_invFunOn trivial
      have h3 : IsLocalDiffeomorphAt I I ∞ (Ψ j ∘ (discPull ∘ invFunOn (Ψ j) univ)) (Ψ j p) :=
        IsLocalDiffeomorphAt.comp I M (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) h1
          (by rw [h2]; exact isLocalDiffeomorphAt_discPull hp)) (hΨ j _)
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ((hevx j p).trans
        (implantOn_eventuallyEq isOpen_univ (fun z _ => hΨ j z) _ ⟨p, trivial, rfl⟩)).symm
    · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl I M ∞).isLocalDiffeomorph x) (hevid x h).symm
  · rcases hcases x with ⟨j, p, rfl⟩ | h
    · have hp : p ∉ flatDisc := fun hp => hx (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
      obtain ⟨oE, hoE⟩ := exists_orientation_preservesAt o isOpen_univ isPreconnected_univ
        (mem_univ p) ((hΨ j).contMDiff.of_le (by simp)).contMDiffOn
        (fun z _ => ((hΨ j z).mfderivToContinuousLinearEquiv (by simp)).bijective)
      have hfp : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) discPull p :=
        (contDiff_discPull.differentiable (by simp) p).mdifferentiableAt
      have hcomp := (hoE (discPull p) trivial).comp (Orientation.preservesAt_ofModel_of_det_pos oE
        (det_fderiv_discPull_pos hp)) ((hΨ j _).contMDiffAt.mdifferentiableAt (by simp)) hfp
      have h1 := isLocalDiffeomorphAt_invFunOn isOpen_univ (hi j) trivial (hΨ j p)
      have hcd : MDifferentiableAt I I c (Ψ j p) :=
        (((hevx j p).trans (implantOn_eventuallyEq isOpen_univ (fun z _ => hΨ j z) _
          ⟨p, trivial, rfl⟩)).mdifferentiableAt_iff).2
          (((hΨ j _).contMDiffAt.mdifferentiableAt (by simp)).comp _
            ((contDiff_discPull.differentiable (by simp) _).mdifferentiableAt.comp _
              (h1.contMDiffAt.mdifferentiableAt (by simp))))
      exact (hoE p trivial).of_comp_right (hcomp.congr_of_eventuallyEq (hev j p).symm) hcd
        ((hΨ j p).contMDiffAt.mdifferentiableAt (by simp))
    · exact (Orientation.preservesAt_id o x).congr_of_eventuallyEq (hevid x h).symm

end TopologicalFour.CutPaste

end
