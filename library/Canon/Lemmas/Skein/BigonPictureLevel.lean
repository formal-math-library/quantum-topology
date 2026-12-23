/-
A regular level of a framed tangle close to a picture.
-/
import Canon.Lemmas.Skein.BigonPictureMove
import Canon.Lemmas.Skein.BigonBoxReverse
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.WordBranches

/-!
# A regular level close to a picture

A level a little above the centre of a picture chart becomes a regular level of a framed tangle
whose column is regular, by one rule which does not touch the column:
`Skein.Bigon.exists_move_isLevelWord`.

The critical values of the height on a tangle are a null set (Sard's theorem in dimension one),
so some level in a given interval has no critical point (`TangleB.exists_regular_level`); a
tangle has finitely many points at such a level, and a shear
`(x, y, z) ↦ (x + ε λ x μ z ψ y, y, z)` with `λ = 0` exactly over the column
(`Skein.Bigon.sideShear`) makes their first coordinates different for all but finitely many
`ε`.
-/

open Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace TangleB

variable {a c : ℕ}

/-- **A regular level.**  Every open interval contains a level at which the height has no
critical point on the tangle. -/
theorem exists_regular_level (T : TangleB a c) {p q : ℝ} (hpq : p < q) :
    ∃ z ∈ Ioo p q, ∀ j ∈ T.jets, j.1.2.2 = z → j.2.2.2 ≠ 0 := by
  have hnull : volume (⋃ κ : Fin a ⊕ Fin c, (fun τ => (T.comp κ τ).2.2) ''
      {t | t ∈ (univ : Set ℝ) ∧ fderiv ℝ (fun τ => (T.comp κ τ).2.2) t = 0}) = 0 :=
    measure_iUnion_null fun κ =>
      Sard.volume_image_setOf_fderiv_eq_zero isOpen_univ (T.contDiff_comp_height κ).contDiffOn
  have hnot : ¬ Ioo p q ⊆ ⋃ κ : Fin a ⊕ Fin c, (fun τ => (T.comp κ τ).2.2) ''
      {t | t ∈ (univ : Set ℝ) ∧ fderiv ℝ (fun τ => (T.comp κ τ).2.2) t = 0} := fun hsub => by
    have h1 := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  obtain ⟨z, hz, hzn⟩ := not_subset.1 hnot
  refine ⟨z, hz, fun j hj hjz h0 => hzn ?_⟩
  obtain ⟨κ, t, -, rfl⟩ := T.mem_jets_iff_comp.1 hj
  refine mem_iUnion.2 ⟨κ, t, ⟨mem_univ t, ?_⟩, hjz⟩
  have hd : deriv (fun τ => (T.comp κ τ).2.2) t = 0 := by
    rw [T.deriv_comp_height]
    exact h0
  exact ContinuousLinearMap.ext_ring hd

/-- Two tangles in one box with the same image have, at each point, proportional velocities. -/
theorem exists_smul_mem_jets_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T'.jets) :
    ∃ l : ℝ, l ≠ 0 ∧ ∃ v, (j.1, v) ∈ T.jets ∧ j.2 = l • v := by
  obtain ⟨s, r, hrep⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  obtain ⟨l, hl, v, hv, e⟩ := hrep.exists_mem_jets hj
  obtain ⟨v', hv', e'⟩ := T.exists_mem_jets_of_mem_jets_reverse_neg s r hv
  rcases e' with e' | e'
  · exact ⟨l, hl, v', hv', by rw [e]; exact congrArg _ e'⟩
  · refine ⟨-l, neg_ne_zero.2 hl, v', hv', ?_⟩
    rw [e, show v = -v' from e', smul_neg, neg_smul]

/-- A level of a tangle at which the height has no critical point and the points of the tangle
have different first coordinates is a regular level of the diagram. -/
theorem exists_isLevelWord_of_regular (T : TangleB a c) {z : ℝ}
    (hreg : ∀ j ∈ T.jets, j.1.2.2 = z → j.2.2.2 ≠ 0)
    (hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2.2 = z → q.2.2 = z → p.1 = q.1 → p = q) :
    ∃ l, T.IsLevelWord 0 T.width z l := by
  have hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := by
    refine T.finite_jets_height_eq_of_nondegenerate fun κ t ht hz h0 => ?_
    exact absurd h0 (hreg _ (T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩) hz)
  refine exists_isLevelWord_of_finite (T.isClearLevel_zero_width z)
    (hfin.subset fun j hj => ⟨hj.1, hj.2.1⟩) (fun j hj => hreg j hj.1 hj.2.1)
    fun j hj j' hj' hx => T.jets_ext hj.1 hj'.1 (hinj _ ?_ _ ?_ hj.2.1 hj'.2.1 hx)
  · rw [T.carrier_eq_image_jets]
    exact ⟨j, hj.1, rfl⟩
  · rw [T.carrier_eq_image_jets]
    exact ⟨j', hj'.1, rfl⟩

end TangleB

namespace Skein.Bigon

/-! ### The side shear -/

/-- The side shear with the cut-offs `lam` across the box, `mu` along the box and `psi` in the
depth, at the size `e`: only the first coordinate changes. -/
def sideShear (lam mu psi : ℝ → ℝ) (e : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + e * (lam p.1 * mu p.2.2 * psi p.2.1), p.2.1, p.2.2)

variable {lam mu psi : ℝ → ℝ}

/-- The side shears of the sizes `u ε` are a jointly smooth family. -/
theorem contDiff_sideShear (hl : ContDiff ℝ ∞ lam) (hm : ContDiff ℝ ∞ mu)
    (hp : ContDiff ℝ ∞ psi) (ε : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => sideShear lam mu psi (p.1 * ε) p.2 := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.1 := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hz : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact (hx.add ((contDiff_fst.mul contDiff_const).mul
    (((hl.comp hx).mul (hm.comp hz)).mul (hp.comp hy)))).prodMk (hy.prodMk hz)

/-- The differential of the side shear. -/
theorem fderiv_sideShear_apply (hl : ContDiff ℝ ∞ lam) (hm : ContDiff ℝ ∞ mu)
    (hp : ContDiff ℝ ∞ psi) (e : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sideShear lam mu psi e) p v =
      (v.1 + e * (deriv lam p.1 * v.1 * mu p.2.2 * psi p.2.1
        + lam p.1 * (deriv mu p.2.2 * v.2.2) * psi p.2.1
        + lam p.1 * mu p.2.2 * (deriv psi p.2.1 * v.2.1)), v.2.1, v.2.2) := by
  have hld : HasDerivAt lam (deriv lam p.1) p.1 :=
    (hl.differentiable (by simp)).differentiableAt.hasDerivAt
  have hmd : HasDerivAt mu (deriv mu p.2.2) p.2.2 :=
    (hm.differentiable (by simp)).differentiableAt.hasDerivAt
  have hpd : HasDerivAt psi (deriv psi p.2.1) p.2.1 :=
    (hp.differentiable (by simp)).differentiableAt.hasDerivAt
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_fst (p := p.2)).comp p hasFDerivAt_snd
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_snd (p := p.2)).comp p hasFDerivAt_snd
  have h1 := hx.add ((((hld.comp_hasFDerivAt p hx).mul (hmd.comp_hasFDerivAt p hz)).mul
    (hpd.comp_hasFDerivAt p hy)).const_mul e)
  have h := h1.prodMk (hy.prodMk hz)
  have e' : fderiv ℝ (sideShear lam mu psi e) p = _ := h.fderiv
  rw [e']
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply, add_apply,
    smul_apply, Pi.mul_apply, smul_eq_mul, Prod.mk.injEq, and_true]
  ring

/-- The first coordinate of the side shear is strictly increasing in the first coordinate, when
the size is small against the slope of the cut-off. -/
theorem strictMono_sideShear_fst (hl : ContDiff ℝ ∞ lam) {M : ℝ} (hM : ∀ x, |deriv lam x| ≤ M)
    {k : ℝ} (hk : |k| * M < 1) : StrictMono fun x => x + k * lam x := by
  refine strictMono_of_deriv_pos fun x => ?_
  have h : HasDerivAt (fun x => x + k * lam x) (1 + k * deriv lam x) x :=
    (hasDerivAt_id x).add ((hl.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul k)
  rw [h.deriv]
  have h1 : |k * deriv lam x| ≤ |k| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg k)
  linarith [neg_abs_le (k * deriv lam x)]

/-- The slope of the first coordinate of the side shear is positive. -/
theorem sideShear_slope_pos {M : ℝ} (hM : ∀ x, |deriv lam x| ≤ M) {k : ℝ}
    (hk : |k| * M < 1) (x : ℝ) : 0 < 1 + k * deriv lam x := by
  have h1 : |k * deriv lam x| ≤ |k| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg k)
  linarith [neg_abs_le (k * deriv lam x)]

/-- The size of the factor of the cut-off across in the side shear. -/
theorem abs_sideShear_size_le (hmu : ∀ z, |mu z| ≤ 1) (hpsi : ∀ y, |psi y| ≤ 2) {ε u : ℝ}
    (hε0 : 0 ≤ ε) (hu : u ∈ Icc (0 : ℝ) 1) (y z : ℝ) : |u * ε * mu z * psi y| ≤ 2 * ε := by
  have h1 : |u * ε| ≤ ε := by
    rw [abs_of_nonneg (mul_nonneg hu.1 hε0)]
    exact mul_le_of_le_one_left hε0 hu.2
  rw [abs_mul, abs_mul]
  have h2 := hmu z
  have h3 := hpsi y
  have h4 : |u * ε| * |mu z| ≤ ε * 1 :=
    mul_le_mul h1 h2 (abs_nonneg _) hε0
  calc |u * ε| * |mu z| * |psi y| ≤ ε * 1 * 2 :=
        mul_le_mul h4 h3 (abs_nonneg _) (by linarith)
    _ = 2 * ε := by ring

/-- **The side shear moves every framed tangle of the box.**  If the cut-off across vanishes
outside the walls of the box and is small against the distances to the walls, the cut-off along
the box vanishes at the levels of the faces, and the size is small, the rule of the side shear
moves every framed tangle of the box, to a framed tangle whose points with velocities are the
images of those of the given one. -/
theorem exists_isMoveOf_sideShear (hl : ContDiff ℝ ∞ lam) (hm : ContDiff ℝ ∞ mu)
    (hp : ContDiff ℝ ∞ psi) {M ε w h : ℝ} (hM : ∀ x, |deriv lam x| ≤ M)
    (hmu : ∀ z, |mu z| ≤ 1) (hpsi : ∀ y, |psi y| ≤ 2) (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hεM : 2 * ε * M < 1) (hbox : ∀ x ∈ Ioo 0 w, 0 ≤ lam x ∧ lam x ≤ x ∧ lam x ≤ w - x)
    (hmu0 : mu 0 = 0) (hmuh : mu h = 0) {a c : ℕ} (B : FramedTangleB a c) (hw : B.width = w)
    (hh : B.height = h) :
    ∃ B' : FramedTangleB a c, IsMoveOf (tangentRule (sideShear lam mu psi ε)) B B' ∧
      B'.toTangleB.jets = tangentRule (sideShear lam mu psi ε) '' B.toTangleB.jets := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y z : ℝ, |u * ε * mu z * psi y| * M < 1 := fun u hu y z =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sideShear_size_le hmu hpsi hε0 hu y z) hM0) hεM
  have key := exists_isMoveOf_tangentRule_jets (H := fun u => sideShear lam mu psi (u * ε))
    (contDiff_sideShear hl hm hp ε) (fun p => ?_) (fun u hu p p' hpp' => ?_)
    (fun u hu p v hv => ?_) (fun u hu p hpb => ?_) (fun u hu p hpf => ⟨?_, ?_⟩) B hw hh
  · simpa only [one_mul] using key
  · simp [sideShear]
  · -- the shear is injective
    have h2 : p.2.1 = p'.2.1 := (Prod.ext_iff.1 (Prod.ext_iff.1 hpp').2).1
    have h3 : p.2.2 = p'.2.2 := (Prod.ext_iff.1 (Prod.ext_iff.1 hpp').2).2
    have h1 : p.1 + u * ε * (lam p.1 * mu p.2.2 * psi p.2.1) =
        p'.1 + u * ε * (lam p'.1 * mu p'.2.2 * psi p'.2.1) := (Prod.ext_iff.1 hpp').1
    rw [← h2, ← h3] at h1
    have h4 : p.1 = p'.1 := by
      refine (strictMono_sideShear_fst hl hM (hk u hu p.2.1 p.2.2)).injective ?_
      show p.1 + u * ε * mu p.2.2 * psi p.2.1 * lam p.1 =
        p'.1 + u * ε * mu p.2.2 * psi p.2.1 * lam p'.1
      linear_combination h1
    exact Prod.ext h4 (Prod.ext h2 h3)
  · -- its differential is injective
    rw [fderiv_sideShear_apply hl hm hp] at hv
    have h2 : v.2.1 = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hv).2).1
    have h3 : v.2.2 = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hv).2).2
    have h1 : v.1 + u * ε * (deriv lam p.1 * v.1 * mu p.2.2 * psi p.2.1
        + lam p.1 * (deriv mu p.2.2 * v.2.2) * psi p.2.1
        + lam p.1 * mu p.2.2 * (deriv psi p.2.1 * v.2.1)) = 0 := (Prod.ext_iff.1 hv).1
    rw [h2, h3] at h1
    have hpos := sideShear_slope_pos hM (hk u hu p.2.1 p.2.2) p.1
    have h4 : v.1 * (1 + u * ε * mu p.2.2 * psi p.2.1 * deriv lam p.1) = 0 := by
      linear_combination h1
    exact Prod.ext ((mul_eq_zero.1 h4).resolve_right hpos.ne') (Prod.ext h2 h3)
  · -- the open box is kept
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpb
    obtain ⟨l0, l1, l2⟩ := hbox p.1 ⟨p1, p2⟩
    have hb := abs_le.1 (abs_sideShear_size_le hmu hpsi hε0 hu p.2.1 p.2.2)
    refine ⟨?_, ?_, p3, p4, p5, p6⟩
    · show 0 < p.1 + u * ε * (lam p.1 * mu p.2.2 * psi p.2.1)
      nlinarith [mul_nonneg l0 (sub_nonneg.2 hb.2),
        mul_nonneg l0 (show (0 : ℝ) ≤ u * ε * mu p.2.2 * psi p.2.1 + 2 * ε by linarith [hb.1])]
    · show p.1 + u * ε * (lam p.1 * mu p.2.2 * psi p.2.1) < w
      nlinarith [mul_nonneg l0 (sub_nonneg.2 hb.2),
        mul_nonneg l0 (show (0 : ℝ) ≤ u * ε * mu p.2.2 * psi p.2.1 + 2 * ε by linarith [hb.1])]
  · -- the planes of the faces are fixed
    have h1 : mu p.2.2 = 0 := by
      rcases hpf with h | h
      · rw [h, hmu0]
      · rw [h, hmuh]
    simp [sideShear, h1]
  · have h1 : mu p.2.2 = 0 := by
      rcases hpf with h | h
      · rw [h, hmu0]
      · rw [h, hmuh]
    rw [fderiv_sideShear_apply hl hm hp, h1]
    simp

/-! ### The cut-offs -/

/-- The switch is positive to the right of its left end. -/
theorem switch_pos {a b t : ℝ} (hab : a < b) (ht : a < t) :
    0 < MonotoneInterpolation.switch a b t :=
  Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

/-- The switch is smaller than `1` to the left of its right end. -/
theorem switch_lt_one {a b t : ℝ} (hab : a < b) (ht : t < b) :
    MonotoneInterpolation.switch a b t < 1 :=
  Real.smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by linarith)]; linarith)

/-- **The cut-off across the box.**  For `0 < A ≤ B < w` there is a smooth nonnegative function
with bounded derivative which vanishes, with its derivative, exactly on `[A, B]` inside
`(0, w)`, and is at most the distance to the ends of `[0, w]` there. -/
theorem exists_sideCutoff {A B w : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hB : B < w) :
    ∃ lam : ℝ → ℝ, ContDiff ℝ ∞ lam ∧ (∀ x ∈ Icc A B, lam x = 0 ∧ deriv lam x = 0) ∧
      (∀ x ∈ Ioo 0 w, x ∉ Icc A B → 0 < lam x) ∧
      (∀ x ∈ Ioo 0 w, 0 ≤ lam x ∧ lam x ≤ x ∧ lam x ≤ w - x) ∧ ∃ M, ∀ x, |deriv lam x| ≤ M := by
  have hw : 0 < w := by linarith
  have hA2 : A / 2 < A := by linarith
  have hB2 : B < (B + w) / 2 := by linarith
  have hB3 : (B + w) / 2 < w := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, β = fun x =>
      MonotoneInterpolation.switch 0 (A / 2) x * (1 - MonotoneInterpolation.switch (A / 2) A x) +
        MonotoneInterpolation.switch B ((B + w) / 2) x *
          (1 - MonotoneInterpolation.switch ((B + w) / 2) w x) := ⟨_, rfl⟩
  have hβc : ContDiff ℝ ∞ β := by
    rw [hβ]
    exact ((MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))).add
      ((MonotoneInterpolation.contDiff_switch _ _).mul
        (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _)))
  have s0 := fun a b t => MonotoneInterpolation.switch_nonneg a b t
  have s1 := fun a b t => MonotoneInterpolation.switch_le_one a b t
  -- the values of `β`
  have hβle : ∀ x, x ≤ B → β x = MonotoneInterpolation.switch 0 (A / 2) x *
      (1 - MonotoneInterpolation.switch (A / 2) A x) := fun x hx => by
    rw [hβ]
    simp only
    rw [MonotoneInterpolation.switch_of_le hB2 hx, zero_mul, add_zero]
  have hβge : ∀ x, A ≤ x → β x = MonotoneInterpolation.switch B ((B + w) / 2) x *
      (1 - MonotoneInterpolation.switch ((B + w) / 2) w x) := fun x hx => by
    rw [hβ]
    simp only
    rw [MonotoneInterpolation.switch_of_ge hA2 hx, sub_self, mul_zero, zero_add]
  have hβ0 : ∀ x, 0 ≤ β x := fun x => by
    rw [hβ]
    exact add_nonneg (mul_nonneg (s0 _ _ _) (sub_nonneg.2 (s1 _ _ _)))
      (mul_nonneg (s0 _ _ _) (sub_nonneg.2 (s1 _ _ _)))
  have hβ1 : ∀ x, β x ≤ 1 := fun x => by
    rcases le_total x B with h | h
    · rw [hβle x h]
      exact mul_le_one₀ (s1 _ _ _) (sub_nonneg.2 (s1 _ _ _)) (by linarith [s0 (A / 2) A x])
    · rw [hβge x (hAB.trans h)]
      exact mul_le_one₀ (s1 _ _ _) (sub_nonneg.2 (s1 _ _ _))
        (by linarith [s0 ((B + w) / 2) w x])
  have hβout : ∀ x, x ≤ 0 ∨ w ≤ x → β x = 0 := fun x hx => by
    rcases hx with hx | hx
    · rw [hβle x (by linarith), MonotoneInterpolation.switch_of_le (by linarith) hx, zero_mul]
    · rw [hβge x (by linarith), MonotoneInterpolation.switch_of_ge hB3 hx, sub_self, mul_zero]
  have hβin : ∀ x ∈ Icc A B, β x = 0 := fun x hx => by
    rw [hβle x hx.2, MonotoneInterpolation.switch_of_ge hA2 hx.1, sub_self, mul_zero]
  have hβpos : ∀ x ∈ Ioo 0 w, x ∉ Icc A B → 0 < β x := fun x hx hn => by
    rcases lt_or_ge x A with h | h
    · rw [hβle x (by linarith)]
      exact mul_pos (switch_pos (by linarith) hx.1) (sub_pos.2 (switch_lt_one hA2 h))
    · have hxB : B < x := by
        by_contra hcon
        exact hn ⟨h, not_lt.1 hcon⟩
      rw [hβge x h]
      exact mul_pos (switch_pos hB2 hxB) (sub_pos.2 (switch_lt_one hB3 hx.2))
  -- the cut-off
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ → ℝ, lam = fun x => x * (w - x) / w * β x := ⟨_, rfl⟩
  have hlv : ∀ x, lam x = x * (w - x) / w * β x := fun x => by rw [hlam]
  have hlc : ContDiff ℝ ∞ lam := by
    rw [hlam]
    exact ((contDiff_id.mul (contDiff_const.sub contDiff_id)).div_const w).mul hβc
  have hl0 : ∀ x, 0 ≤ lam x := fun x => by
    rw [hlv]
    by_cases hx : x ∈ Ioo 0 w
    · exact mul_nonneg (div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) hw.le) (hβ0 x)
    · rw [hβout x (by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact hx hcon), mul_zero]
  have hlz : ∀ x ∈ Icc A B, lam x = 0 := fun x hx => by rw [hlv, hβin x hx, mul_zero]
  have hsupp : HasCompactSupport lam :=
    HasCompactSupport.intro isCompact_Icc (K := Icc 0 w) fun x hx => by
      rw [hlv, hβout x (by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact hx ⟨hcon.1.le, hcon.2.le⟩), mul_zero]
  obtain ⟨M, hM⟩ := ((hlc.continuous_deriv (by simp)).bounded_above_of_compact_support
    hsupp.deriv)
  refine ⟨lam, hlc, fun x hx => ⟨hlz x hx, ?_⟩, fun x hx hn => ?_, fun x hx => ⟨hl0 x, ?_, ?_⟩,
    M, fun x => by simpa using hM x⟩
  · -- a zero of a nonnegative function is a critical point
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [hlz x hx]
    exact hl0 y
  · rw [hlv]
    exact mul_pos (div_pos (mul_pos hx.1 (by linarith [hx.2])) hw) (hβpos x hx hn)
  · rw [hlv]
    have h1 : x * (w - x) / w ≤ x := by
      rw [div_le_iff₀ hw]
      nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ x * (w - x) / w := div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) hw.le
    nlinarith [hβ0 x, hβ1 x, mul_nonneg h2 (sub_nonneg.2 (hβ1 x))]
  · rw [hlv]
    have h1 : x * (w - x) / w ≤ w - x := by
      rw [div_le_iff₀ hw]
      nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ x * (w - x) / w := div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) hw.le
    nlinarith [hβ0 x, hβ1 x, mul_nonneg h2 (sub_nonneg.2 (hβ1 x))]

/-- **The cut-off in the depth.**  A smooth bounded function which is the identity on
`[-1, 1]`. -/
theorem exists_depthCutoff :
    ∃ psi : ℝ → ℝ, ContDiff ℝ ∞ psi ∧ (∀ y, |psi y| ≤ 2) ∧ ∀ y, |y| ≤ 1 → psi y = y := by
  refine ⟨fun y => y * (1 - MonotoneInterpolation.switch 1 4 (y * y)),
    contDiff_id.mul (contDiff_const.sub ((MonotoneInterpolation.contDiff_switch 1 4).comp
      (contDiff_id.mul contDiff_id))), fun y => ?_, fun y hy => ?_⟩
  · show |y * (1 - MonotoneInterpolation.switch 1 4 (y * y))| ≤ 2
    have s0 := MonotoneInterpolation.switch_nonneg 1 4 (y * y)
    have s1 := MonotoneInterpolation.switch_le_one 1 4 (y * y)
    rcases le_total 4 (y * y) with h | h
    · rw [MonotoneInterpolation.switch_of_ge (by norm_num) h, sub_self, mul_zero, abs_zero]
      norm_num
    · have hy : |y| ≤ 2 := abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num))
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 s1)]
      nlinarith [abs_nonneg y]
  · show y * (1 - MonotoneInterpolation.switch 1 4 (y * y)) = y
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    rw [MonotoneInterpolation.switch_of_le (by norm_num) (by nlinarith), sub_zero, mul_one]

/-- **The cut-off along the box.**  For `0 < ζ < h` there is a smooth function with values in
`[-1, 1]` which vanishes at `0` and at `h` and is `1` at `ζ`. -/
theorem exists_levelCutoff {ζ h : ℝ} (hζ : 0 < ζ) (hζh : ζ < h) :
    ∃ mu : ℝ → ℝ, ContDiff ℝ ∞ mu ∧ (∀ z, |mu z| ≤ 1) ∧ mu 0 = 0 ∧ mu h = 0 ∧ mu ζ = 1 := by
  refine ⟨fun z => MonotoneInterpolation.switch 0 ζ z * (1 - MonotoneInterpolation.switch ζ h z),
    (MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _)), fun z => ?_, ?_, ?_, ?_⟩
  · have s0 := MonotoneInterpolation.switch_nonneg 0 ζ z
    have s1 := MonotoneInterpolation.switch_le_one 0 ζ z
    have t0 := MonotoneInterpolation.switch_nonneg ζ h z
    have t1 := MonotoneInterpolation.switch_le_one ζ h z
    show |MonotoneInterpolation.switch 0 ζ z * (1 - MonotoneInterpolation.switch ζ h z)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg s0 (sub_nonneg.2 t1))]
    exact mul_le_one₀ s1 (sub_nonneg.2 t1) (by linarith)
  · show MonotoneInterpolation.switch 0 ζ 0 * (1 - MonotoneInterpolation.switch ζ h 0) = 0
    rw [MonotoneInterpolation.switch_of_le hζ le_rfl, zero_mul]
  · show MonotoneInterpolation.switch 0 ζ h * (1 - MonotoneInterpolation.switch ζ h h) = 0
    rw [MonotoneInterpolation.switch_of_ge hζh le_rfl, sub_self, mul_zero]
  · show MonotoneInterpolation.switch 0 ζ ζ * (1 - MonotoneInterpolation.switch ζ h ζ) = 1
    rw [MonotoneInterpolation.switch_of_ge hζ le_rfl, MonotoneInterpolation.switch_of_le hζh le_rfl]
    norm_num

/-! ### The level -/

/-- **A regular level close to a picture.**  A level a little above the centre of
the picture becomes a regular level of a framed tangle whose column is regular, by one rule
which does not touch the column and moves every framed tangle of the box.  The sign word of the
level depends on the directions of the closed components of the moved tangle, which the rule
does not determine. -/
theorem exists_move_isLevelWord {a c : ℕ} {Bp : FramedTangleB a c} {f g : ℝ → ℝ} {Z₀ κ : ℝ}
    (hc : IsPictureChart Bp.width Bp.height f g Z₀ κ) (hr : IsRegularColumn f Z₀ κ Bp) :
    ∃ (J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (ζ₁ : ℝ),
      Z₀ + κ / 4 < ζ₁ ∧ ζ₁ < Z₀ + κ / 2 ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∈ pictureColumn f Z₀ κ (5 / 2) → J x = x) ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1 ∉ pictureColumn f Z₀ κ (5 / 2) →
        (J x).1 ∉ pictureColumn f Z₀ κ (5 / 2)) ∧
      (∀ (a' c' : ℕ) (B : FramedTangleB a' c'), B.width = Bp.width → B.height = Bp.height →
        ∃ B', IsMoveOf J B B') ∧
      ∀ Bp', IsMoveOf J Bp Bp' → ∃ l : List Bool, Bp'.toTangleB.IsLevelWord 0 Bp'.width ζ₁ l := by
  obtain ⟨hf, -, hfd, -, hκ, hbox⟩ := hc
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  -- the ends of the column across the box
  have hA : 0 < f (-5 / 2) := by
    have h := (hbox (-5 / 2, 0, 0) (by norm_num [abs_le]) (by norm_num)).1
    exact h
  have hB : f (5 / 2) < Bp.width := by
    have h := (hbox (5 / 2, 0, 0) (by norm_num [abs_le]) (by norm_num)).2.1
    exact h
  have hAB : f (-5 / 2) ≤ f (5 / 2) := (hfm (by norm_num)).le
  have hcol : ∀ x, x ∈ Icc (f (-5 / 2)) (f (5 / 2)) ↔ ∃ ξ : ℝ, |ξ| ≤ 5 / 2 ∧ x = f ξ := by
    intro x
    constructor
    · intro hx
      obtain ⟨ξ, hξ, e⟩ := intermediate_value_Icc (by norm_num : (-5 / 2 : ℝ) ≤ 5 / 2)
        hf.continuous.continuousOn hx
      exact ⟨ξ, abs_le.2 ⟨by linarith [hξ.1], hξ.2⟩, e.symm⟩
    · rintro ⟨ξ, hξ, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 hξ
      exact ⟨hfm.monotone (by linarith), hfm.monotone h2⟩
  -- the level
  obtain ⟨ζ₁, ⟨hζ1, hζ2⟩, hreg⟩ :=
    Bp.toTangleB.exists_regular_level (show Z₀ + κ / 4 < Z₀ + κ / 2 by linarith)
  have hζ0 : 0 < ζ₁ := by
    have h := (hbox (0, 0, 0) (by norm_num) (by norm_num)).2.2.2.2.1
    simp only [pictureChart, mul_zero, add_zero] at h
    linarith
  have hζh : ζ₁ < Bp.height := by
    have h := (hbox (0, 0, 1) (by norm_num) (by norm_num)).2.2.2.2.2
    simp only [pictureChart, mul_one] at h
    linarith
  have hζcol : ∃ ζ : ℝ, |ζ| ≤ 5 / 2 ∧ ζ₁ = Z₀ + κ * ζ := by
    refine ⟨(ζ₁ - Z₀) / κ, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hκ, div_le_iff₀ hκ, abs_of_pos (by linarith)]
    linarith
  -- the cut-offs
  obtain ⟨lam, hl, hlz, hlpos, hlbox, M, hM⟩ := exists_sideCutoff hA hAB hB
  obtain ⟨psi, hp, hpsi, hpsi1⟩ := exists_depthCutoff
  obtain ⟨mu, hm, hmu, hmu0, hmuh, hmuζ⟩ := exists_levelCutoff hζ0 hζh
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- the points of the level
  obtain ⟨L, hLdef⟩ : ∃ L : Set (ℝ × ℝ × ℝ), L = {p | p ∈ Bp.toTangleB.carrier ∧ p.2.2 = ζ₁} :=
    ⟨_, rfl⟩
  have hLfin : L.Finite := by
    have hfin : {j | j ∈ Bp.toTangleB.jets ∧ j.1.2.2 = ζ₁}.Finite := by
      refine Bp.toTangleB.finite_jets_height_eq_of_nondegenerate fun κ' t ht hz h0 => ?_
      exact absurd h0 (hreg _ (Bp.toTangleB.mem_jets_iff_comp.2 ⟨κ', t, ht, rfl⟩) hz)
    refine (hfin.image Prod.fst).subset ?_
    rw [hLdef]
    rintro p ⟨hp1, hp2⟩
    rw [Bp.toTangleB.carrier_eq_image_jets] at hp1
    obtain ⟨j, hj, rfl⟩ := hp1
    exact ⟨j, ⟨hj, hp2⟩, rfl⟩
  have hLbox : ∀ p ∈ L, p ∈ TangleB.openBox Bp.width Bp.height := by
    intro p hp'
    rw [hLdef] at hp'
    rcases Bp.toTangleB.mem_openBox_or_eq_endPoint hp'.1 with h | ⟨e, he⟩
    · exact h
    · have h := Bp.toTangleB.endPoint_mem_endLines e
      rw [← he] at h
      rcases h.2.2.2 with h0 | h0
      · rw [hp'.2] at h0
        exact absurd h0 hζ0.ne'
      · rw [hp'.2] at h0
        exact absurd h0 hζh.ne
  -- the sizes for which two points of the level get the same first coordinate
  have hbad : ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
      {e : ℝ | (sideShear lam mu psi e p).1 = (sideShear lam mu psi e q).1}.Subsingleton := by
    intro p hpL q hqL hpq e₁ he₁ e₂ he₂
    have hpz : p.2.2 = ζ₁ := by rw [hLdef] at hpL; exact hpL.2
    have hqz : q.2.2 = ζ₁ := by rw [hLdef] at hqL; exact hqL.2
    obtain ⟨p1, p2, p3, p4, -, -⟩ := hLbox p hpL
    obtain ⟨q1, q2, q3, q4, -, -⟩ := hLbox q hqL
    have h1 : p.1 + e₁ * (lam p.1 * mu p.2.2 * psi p.2.1) =
        q.1 + e₁ * (lam q.1 * mu q.2.2 * psi q.2.1) := he₁
    have h2 : p.1 + e₂ * (lam p.1 * mu p.2.2 * psi p.2.1) =
        q.1 + e₂ * (lam q.1 * mu q.2.2 * psi q.2.1) := he₂
    rw [hpz, hqz, hmuζ, hpsi1 _ (abs_le.2 ⟨p3.le, p4.le⟩), hpsi1 _ (abs_le.2 ⟨q3.le, q4.le⟩),
      mul_one, mul_one] at h1 h2
    by_contra hne
    have h3 : lam p.1 * p.2.1 = lam q.1 * q.2.1 := by
      have h4 : (e₁ - e₂) * (lam p.1 * p.2.1 - lam q.1 * q.2.1) = 0 := by
        linear_combination h1 - h2
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd (sub_eq_zero.1 h5) hne
      · exact sub_eq_zero.1 h5
    have h5 : p.1 = q.1 := by
      rw [h3] at h1
      linarith
    have h6 : p.2.1 ≠ q.2.1 := fun h =>
      hpq (Prod.ext h5 (Prod.ext h (hpz.trans hqz.symm)))
    have h7 : lam p.1 = 0 := by
      rw [← h5] at h3
      have h8 : lam p.1 * (p.2.1 - q.2.1) = 0 := by linear_combination h3
      exact (mul_eq_zero.1 h8).resolve_right (sub_ne_zero.2 h6)
    have h8 : p.1 ∈ Icc (f (-5 / 2)) (f (5 / 2)) := by
      by_contra hcon
      exact (hlpos p.1 ⟨p1, p2⟩ hcon).ne' h7
    obtain ⟨ξ, hξ, e⟩ := (hcol p.1).1 h8
    obtain ⟨ζ, hζ, e'⟩ := hζcol
    have hpc : p ∈ Bp.toTangleB.carrier := by rw [hLdef] at hpL; exact hpL.1
    have hqc : q ∈ Bp.toTangleB.carrier := by rw [hLdef] at hqL; exact hqL.1
    refine hr.2.1 p hpc q hqc ⟨ξ, ζ, hξ, hζ, e, hpz.trans e'⟩ ?_ (hqz.trans hpz.symm) hpq h5
    rw [hpz, abs_of_pos (by linarith)]
    linarith
  have hF : (⋃ pq ∈ (L ×ˢ L) ∩ {pq : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | pq.1 ≠ pq.2},
      {e : ℝ | (sideShear lam mu psi e pq.1).1 = (sideShear lam mu psi e pq.2).1}).Finite :=
    Set.Finite.biUnion ((hLfin.prod hLfin).subset inter_subset_left)
      fun pq hpq => (hbad pq.1 hpq.1.1 pq.2 hpq.1.2 hpq.2).finite
  -- the size
  have hε₀ : (0 : ℝ) < 1 / (4 * (M + 1)) := by positivity
  obtain ⟨ε, ⟨hε0, hε1⟩, hεF⟩ := (Ioo_infinite hε₀).exists_notMem_finite hF
  have hε1' : ε * (4 * (M + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hε1
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  have hεM : 2 * ε * M < 1 := by nlinarith
  have hsep : ∀ p ∈ L, ∀ q ∈ L,
      (sideShear lam mu psi ε p).1 = (sideShear lam mu psi ε q).1 → p = q := by
    intro p hpL q hqL h
    by_contra hpq
    exact hεF (mem_iUnion₂.2 ⟨(p, q), ⟨⟨hpL, hqL⟩, hpq⟩, h⟩)
  have hk : ∀ y z : ℝ, |ε * mu z * psi y| * M < 1 := fun y z => by
    have h := abs_sideShear_size_le hmu hpsi hε0.le (u := 1) ⟨zero_le_one, le_rfl⟩ y z
    rw [one_mul] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hM0) hεM
  have hmove := fun (a' c' : ℕ) (B : FramedTangleB a' c') (hw : B.width = Bp.width)
      (hh : B.height = Bp.height) =>
    exists_isMoveOf_sideShear hl hm hp hM hmu hpsi hε0.le hε4 hεM hlbox hmu0 hmuh B hw hh
  refine ⟨tangentRule (sideShear lam mu psi ε), ζ₁, hζ1, hζ2, fun x hx => ?_, fun x hx hx' => ?_,
    fun a' c' B hw hh => ?_, fun Bp' hBp' => ?_⟩
  · -- the identity on the column
    obtain ⟨ξ, ζ, hξ, -, e, -⟩ := hx
    obtain ⟨h0, hd0⟩ := hlz x.1.1 ((hcol _).2 ⟨ξ, hξ, e⟩)
    refine Prod.ext ?_ ?_
    · show sideShear lam mu psi ε x.1 = x.1
      simp [sideShear, h0]
    · show fderiv ℝ (sideShear lam mu psi ε) x.1 x.2 = x.2
      rw [fderiv_sideShear_apply hl hm hp, h0, hd0]
      simp
  · -- the complement of the column is kept
    obtain ⟨ξ, ζ, hξ, hζ, e, e'⟩ := hx'
    have h1 : x.1.1 + ε * mu x.1.2.2 * psi x.1.2.1 * lam x.1.1 ∈
        Icc (f (-5 / 2)) (f (5 / 2)) := by
      refine (hcol _).2 ⟨ξ, hξ, ?_⟩
      rw [← e]
      show x.1.1 + ε * mu x.1.2.2 * psi x.1.2.1 * lam x.1.1 =
        x.1.1 + ε * (lam x.1.1 * mu x.1.2.2 * psi x.1.2.1)
      ring
    have hmono := strictMono_sideShear_fst hl hM (hk x.1.2.1 x.1.2.2)
    have hfixA : (fun t => t + ε * mu x.1.2.2 * psi x.1.2.1 * lam t) (f (-5 / 2)) = f (-5 / 2) := by
      show f (-5 / 2) + ε * mu x.1.2.2 * psi x.1.2.1 * lam (f (-5 / 2)) = f (-5 / 2)
      rw [(hlz _ (left_mem_Icc.2 hAB)).1, mul_zero, add_zero]
    have hfixB : (fun t => t + ε * mu x.1.2.2 * psi x.1.2.1 * lam t) (f (5 / 2)) = f (5 / 2) := by
      show f (5 / 2) + ε * mu x.1.2.2 * psi x.1.2.1 * lam (f (5 / 2)) = f (5 / 2)
      rw [(hlz _ (right_mem_Icc.2 hAB)).1, mul_zero, add_zero]
    have h2 : x.1.1 ∈ Icc (f (-5 / 2)) (f (5 / 2)) := by
      constructor
      · have := h1.1
        rw [← hfixA] at this
        exact hmono.le_iff_le.1 this
      · have := h1.2
        rw [← hfixB] at this
        exact hmono.le_iff_le.1 this
    obtain ⟨ξ₀, hξ₀, e₀⟩ := (hcol _).1 h2
    exact hx ⟨ξ₀, ζ, hξ₀, hζ, e₀, e'⟩
  · obtain ⟨B', hB', -⟩ := hmove a' c' B hw hh
    exact ⟨B', hB'⟩
  · -- the level of the moved tangle
    obtain ⟨B'', hB'', hjets⟩ := hmove a c Bp rfl rfl
    have hfr : B''.framing = Bp'.framing := by rw [hB''.2, hBp'.2]
    have hcar : B''.toTangleB.carrier = Bp'.toTangleB.carrier := by
      rw [← B''.image_fst_pairs, ← Bp'.image_fst_pairs]
      exact congrArg (fun s => Prod.fst '' s) hfr
    have hw : B''.toTangleB.width = Bp'.toTangleB.width :=
      hB''.1.toTangleB.width_eq.symm.trans hBp'.1.toTangleB.width_eq
    have hh : B''.toTangleB.height = Bp'.toTangleB.height :=
      hB''.1.toTangleB.height_eq.symm.trans hBp'.1.toTangleB.height_eq
    -- the points of the moved tangle
    have hpts : ∀ p ∈ Bp'.toTangleB.carrier, ∃ p₀ ∈ Bp.toTangleB.carrier,
        p = sideShear lam mu psi ε p₀ := by
      intro p hp'
      rw [← hcar, B''.toTangleB.carrier_eq_image_jets, hjets] at hp'
      obtain ⟨_, ⟨j₀, hj₀, rfl⟩, rfl⟩ := hp'
      refine ⟨j₀.1, ?_, rfl⟩
      rw [Bp.toTangleB.carrier_eq_image_jets]
      exact ⟨j₀, hj₀, rfl⟩
    refine Bp'.toTangleB.exists_isLevelWord_of_regular (z := ζ₁) (fun j hj hjz => ?_)
      fun p hp' q hq' hpz hqz hpq => ?_
    · obtain ⟨l, hl0, v, hv, e⟩ := TangleB.exists_smul_mem_jets_of_carrier_eq hw hh hcar hj
      rw [hjets] at hv
      obtain ⟨j₀, hj₀, e₀⟩ := hv
      have e1 : sideShear lam mu psi ε j₀.1 = j.1 := (Prod.ext_iff.1 e₀).1
      have e2 : fderiv ℝ (sideShear lam mu psi ε) j₀.1 j₀.2 = v := (Prod.ext_iff.1 e₀).2
      have hz₀ : j₀.1.2.2 = ζ₁ := by
        rw [← hjz, ← e1]
        rfl
      have hv2 : v.2.2 = j₀.2.2.2 := by
        rw [← e2, fderiv_sideShear_apply hl hm hp]
      rw [e]
      show l * v.2.2 ≠ 0
      rw [hv2]
      exact mul_ne_zero hl0 (hreg j₀ hj₀ hz₀)
    · obtain ⟨p₀, hp₀, rfl⟩ := hpts p hp'
      obtain ⟨q₀, hq₀, rfl⟩ := hpts q hq'
      have hp₀L : p₀ ∈ L := by rw [hLdef]; exact ⟨hp₀, hpz⟩
      have hq₀L : q₀ ∈ L := by rw [hLdef]; exact ⟨hq₀, hqz⟩
      rw [hsep p₀ hp₀L q₀ hq₀L hpq]

end Skein.Bigon
