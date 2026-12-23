import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.BoundaryTube
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# The collar of a thickened surface about the puncture

The angle coordinates are a local diffeomorphism of space onto the torus times a line, so a
thickened surface is a local diffeomorphism into its manifold. Over the discs about the puncture
its domain is covered by the polar coordinates `tubePoint`, whose radius is `2 + re s`.

## Main definitions

* `Canon.CassonHeegaard.angleDisc`

## Main results

* `Canon.CassonHeegaard.IsThickSurface.isLocalDiffeomorphAt`
* `Canon.CassonHeegaard.IsThickSurface.preservesOrientationAt_of_tubePoint`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

/-- The angle coordinates, sorted into pairs. -/
def anglePairs :
    EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ (ℝ × ℝ) × ℝ where
  toFun v := ((v 0, v 1), v 2)
  invFun q := !₂[q.1.1, q.1.2, q.2]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv q := by simp
  contMDiff_toFun := by
    have h : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff
    exact ((h 0).prodMk (h 1)).prodMk (h 2)
  contMDiff_invFun := by
    have hc : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => !₂[q.1.1, q.1.2, q.2] := by
      refine (contDiff_piLp 2).2 fun i => ?_
      fin_cases i
      · exact contDiff_fst.comp contDiff_fst
      · exact contDiff_snd.comp contDiff_fst
      · exact contDiff_snd
    have h : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        fun q : (ℝ × ℝ) × ℝ => q :=
      ((contMDiff_fst.comp contMDiff_fst).prodMk_space
        (contMDiff_snd.comp contMDiff_fst)).prodMk_space contMDiff_snd
    exact hc.contMDiff.comp h

/-- The angle coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_thickCoord :
    IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ thickCoord := fun v => by
  have h := ((TQFT.isLocalDiffeomorph_circleExp (v 0)).prodMap
    (TQFT.isLocalDiffeomorph_circleExp (v 1))).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (v 2))
  exact (anglePairs.isLocalDiffeomorph v).comp (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    ((Circle × Circle) × ℝ) h

theorem surjective_thickCoord : Surjective thickCoord := by
  rintro ⟨⟨a, b⟩, h⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  exact ⟨!₂[s, t, h], rfl⟩

/-- The closed disc of radius `R` about the puncture, in angle coordinates. -/
def angleDisc (R : ℝ) : Set (Circle × Circle) :=
  (fun v : ℝ × ℝ => (Circle.exp v.1, Circle.exp v.2)) '' {v | v.1 ^ 2 + v.2 ^ 2 ≤ R ^ 2}

theorem angleDisc_one : angleDisc 1 = puncture := by simp [angleDisc, puncture]

theorem isClosed_angleDisc (R : ℝ) : IsClosed (angleDisc R) := by
  refine ((Metric.isCompact_of_isClosed_isBounded ?_ ?_).image (by fun_prop)).isClosed
  · exact isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := |R|)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨sq_le_sq.1 (by nlinarith [hv.out, sq_nonneg v.2]),
      sq_le_sq.1 (by nlinarith [hv.out, sq_nonneg v.1])⟩

theorem isOpen_thickDomain : IsOpen thickDomain :=
  ((angleDisc_one ▸ isClosed_angleDisc 1).isOpen_compl).preimage continuous_fst

/-- A point at radius at most `R < π` is in the disc of radius `R` only. -/
theorem tubePoint_mem_angleDisc {q : Circle × ℂ} {R : ℝ} (hq : -2 < q.2.re) (hq' : q.2.re < 1)
    (hR : 0 ≤ R) (hR' : R ≤ 3) : (tubePoint q.1 q.2).1 ∈ angleDisc R ↔ 2 + q.2.re ≤ R := by
  have h1 : (q.1 : ℂ).re ^ 2 + (q.1 : ℂ).im ^ 2 = 1 := by
    have := q.1.normSq_coe
    rw [Complex.normSq_apply] at this
    linarith
  constructor
  · rintro ⟨v, hv, e⟩
    simp only [tubePoint, Prod.mk.injEq] at e
    have hv₁ : |v.1| ≤ 3 := abs_le_of_sq_le_sq (by nlinarith [hv.out, sq_nonneg v.2]) (by norm_num)
    have hv₂ : |v.2| ≤ 3 := abs_le_of_sq_le_sq (by nlinarith [hv.out, sq_nonneg v.1]) (by norm_num)
    have hr : (2 + q.2.re) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hr₁ : |(2 + q.2.re) * (q.1 : ℂ).re| ≤ 3 := abs_le_of_sq_le_sq (by
      nlinarith [mul_nonneg (sq_nonneg (2 + q.2.re)) (sq_nonneg (q.1 : ℂ).im)]) (by norm_num)
    have hr₂ : |(2 + q.2.re) * (q.1 : ℂ).im| ≤ 3 := abs_le_of_sq_le_sq (by
      nlinarith [mul_nonneg (sq_nonneg (2 + q.2.re)) (sq_nonneg (q.1 : ℂ).re)]) (by norm_num)
    have e₁ := eq_of_circleExp_eq (hv₁.trans_lt Real.pi_gt_three)
      (hr₁.trans_lt Real.pi_gt_three) e.1
    have e₂ := eq_of_circleExp_eq (hv₂.trans_lt Real.pi_gt_three)
      ((abs_neg _).trans_lt (hr₂.trans_lt Real.pi_gt_three)) e.2
    have := hv.out
    rw [e₁, e₂] at this
    refine (pow_le_pow_iff_left₀ (by linarith) hR two_ne_zero).1 ?_
    calc (2 + q.2.re) ^ 2
        = ((2 + q.2.re) * (q.1 : ℂ).re) ^ 2 + (-((2 + q.2.re) * (q.1 : ℂ).im)) ^ 2 := by
          linear_combination -(2 + q.2.re) ^ 2 * h1
      _ ≤ R ^ 2 := this
  · exact fun h => ⟨((2 + q.2.re) * (q.1 : ℂ).re, -((2 + q.2.re) * (q.1 : ℂ).im)), by
      refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by linarith) h 2)
      linear_combination (2 + q.2.re) ^ 2 * h1, rfl⟩

/-- Every point of the domain over a small disc about the puncture is in the collar. -/
theorem exists_tubePoint_eq {p : (Circle × Circle) × ℝ} {R : ℝ} (hp : p ∈ thickDomain)
    (hR : 0 ≤ R) (hpR : p.1 ∈ angleDisc R) :
    ∃ q : Circle × ℂ, -1 < q.2.re ∧ q.2.re ≤ R - 2 ∧ tubePoint q.1 q.2 = p := by
  obtain ⟨v, hv, e⟩ := hpR
  have hnp : ¬ v.1 ^ 2 + v.2 ^ 2 ≤ 1 := fun h => hp ⟨v, h, e⟩
  set w : ℂ := ⟨v.1, -v.2⟩
  have hw2 : ‖w‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]; ring
  have hw1 : 1 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hz : w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk]
    show w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
  refine ⟨(⟨w / (‖w‖ : ℂ), hz⟩, ⟨‖w‖ - 2, p.2⟩), by simpa using by linarith,
    by simpa using by nlinarith [hv.out], ?_⟩
  refine Prod.ext (Eq.trans ?_ e) rfl
  have h0 : (‖w‖ : ℝ) ≠ 0 := by linarith
  have a₁ : (2 + (‖w‖ - 2)) * (w / (‖w‖ : ℂ)).re = v.1 := by
    rw [Complex.div_ofReal_re, show w.re = v.1 from rfl, add_sub_cancel]; field_simp
  have a₂ : -((2 + (‖w‖ - 2)) * (w / (‖w‖ : ℂ)).im) = v.2 := by
    rw [Complex.div_ofReal_im, show w.im = -v.2 from rfl, add_sub_cancel]; field_simp
  exact congrArg₂ (fun a b => (Circle.exp a, Circle.exp b)) a₁ a₂

/-- The boundary circle is the middle of the collar. -/
theorem surfaceBoundary_eq : surfaceBoundary = range fun z : Circle => tubePoint z 0 := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp (-t), ?_⟩
    simp only [tubePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨-t, ?_⟩
    simp [tubePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M}

namespace IsThickSurface

/-- A thickened surface is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h : IsThickSurface o K e) {p : (Circle × Circle) × ℝ}
    (hp : p ∈ thickDomain) :
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p := by
  obtain ⟨v, rfl⟩ := surjective_thickCoord p
  exact (isLocalDiffeomorph_thickCoord v).of_comp_right
    (h.isLocalDiffeomorphAt_comp_thickCoord hp).1

/-- A thickened surface is open. -/
theorem isOpen_image (h : IsThickSurface o K e) {U : Set ((Circle × Circle) × ℝ)} (hU : IsOpen U)
    (hUd : U ⊆ thickDomain) : IsOpen (e '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hpΦ, heq⟩ := h.isLocalDiffeomorphAt (hUd hp)
  have hn : Filter.map e (𝓝 p) = 𝓝 (e p) := by
    rw [Filter.map_congr (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hpΦ)), heq hpΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hpΦ
  exact hn ▸ image_mem_map (hU.mem_nhds hp)

/-- The polar coordinates are a local diffeomorphism at radii between one and three. -/
theorem isLocalDiffeomorphAt_tubePoint (h : IsThickSurface o K e) {q : Circle × ℂ}
    (hq : -1 < q.2.re ∧ q.2.re < 1) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : Circle × ℂ => tubePoint p.1 p.2) q := by
  obtain ⟨z, s⟩ := q
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine IsLocalDiffeomorphAt.of_comp (g := fun p : Circle × ℂ => tubePoint p.1 p.2)
    (z := (Circle.exp θ, s)) (h.isLocalDiffeomorphAt (tubePoint_mem hq)) ?_
    ((TubeGluing.isLocalDiffeomorph_solidTorusCoord !₂[θ, s.re, s.im]).of_comp_right
      (h.isLocalDiffeomorphAt_comp_tubePoint (v := !₂[θ, s.re, s.im]) hq).1)
  show ContinuousAt (fun p : Circle × ℂ => tubePoint p.1 p.2) _
  unfold tubePoint
  fun_prop

/-- A map of the domain positive in polar coordinates at a point is so in angle coordinates. -/
theorem preservesOrientationAt_of_tubePoint (h : IsThickSurface o K e) {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o' : ManifoldOrientation (𝓡 3) N} {f : (Circle × Circle) × ℝ → N}
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : -1 < u 1 ∧ u 1 < 1)
    (huv : thickCoord v = tubePoint (solidTorusCoord u).1 (solidTorusCoord u).2)
    (hf : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (thickCoord v))
    (hpos : PreservesOrientationAt (standardOrientation 3) o'
      ((fun p : Circle × ℂ => f (tubePoint p.1 p.2)) ∘ solidTorusCoord) u) :
    PreservesOrientationAt (standardOrientation 3) o' (f ∘ thickCoord) v := by
  have hc := isLocalDiffeomorph_thickCoord v
  have hv : thickCoord v ∈ thickDomain := huv ▸ tubePoint_mem (z := (solidTorusCoord u).1) hu
  obtain ⟨hev, hep⟩ := h.isLocalDiffeomorphAt_comp_thickCoord hv
  obtain ⟨heu, heo⟩ := h.isLocalDiffeomorphAt_comp_tubePoint hu
  set g : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ := fun w =>
    tubePoint (solidTorusCoord w).1 (solidTorusCoord w).2
  have hg : IsLocalDiffeomorphAt (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ g u :=
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord u).comp _ _
      (h.isLocalDiffeomorphAt_tubePoint hu)
  set L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w => hc.localInverse (g w)
  have hLu : L u = v := by
    show hc.localInverse (g u) = v
    rw [show g u = thickCoord v from huv.symm,
      hc.localInverse_left_inv hc.localInverse_mem_target]
  have hLg : ∀ᶠ w in 𝓝 u, thickCoord (L w) = g w := by
    have := hc.localInverse_eventuallyEq_right
    rw [huv] at this
    exact hg.contMDiffAt.continuousAt.eventually this
  have hLd : MDifferentiableAt (𝓡 3) (𝓡 3) L u := by
    have := hc.localInverse_contMDiffAt
    rw [huv] at this
    exact (this.comp u hg.contMDiffAt).mdifferentiableAt (by simp)
  have hLo : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) L u := by
    refine PreservesOrientationAt.of_comp_left (g := e ∘ thickCoord) (o'' := o) ?_ ?_ ?_ hLd
    · rw [hLu]; exact hep
    · exact heo.congr (hLg.mono fun w hw => congrArg e hw)
    · rw [hLu]; exact hev.mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) (f ∘ thickCoord) v :=
    hf.comp v (hc.mdifferentiableAt (by simp))
  rw [← hLu] at hfd ⊢
  exact PreservesOrientationAt.of_comp_right hLo
    (hpos.congr (hLg.mono fun w hw => congrArg f hw)) hfd hLd

end IsThickSurface

end Canon.CassonHeegaard

end
