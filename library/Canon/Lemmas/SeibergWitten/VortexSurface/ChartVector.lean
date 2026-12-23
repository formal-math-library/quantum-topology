/-
Derivatives and volumes in coordinates on the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscVortex

/-!
# Derivatives in coordinates on normal discs

The differential of coordinates of the product of the line with a framed three-manifold has
quaternions as values. For coordinates on the normal discs of a holomorphic curve it is bounded, and
so are its inverse and the volume.

## Main definition

* `SeibergWitten.VortexSurface.chartVector`: the differential of coordinates.

## Main results

* `SeibergWitten.VortexSurface.fderiv_comp_chart`: derivatives of functions in coordinates.
* `SeibergWitten.VortexSurface.exists_det_boxMatrix_bounds`: bounds for the volume.
* `SeibergWitten.VortexSurface.IsDiscChart.pathDeriv_chartVector`: the derivatives of coordinates on
  normal discs.
-/

open Complex Filter Manifold Set EmbeddedContact SeibergWitten.LargeField
open MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The components of the differential of coordinates `Φ` of the product, as a quaternion. -/
def chartVector (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (Φ : ℂ × ℂ → ℝ × Y) (x a : ℂ × ℂ) : ℍ[ℝ] :=
  ∑ i, boxForms he Φ x i a • unit i

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Φ : ℂ × ℂ → ℝ × Y}
  {x : ℂ × ℂ}

theorem inner_unit_chartVector (a : ℂ × ℂ) (i : Fin 4) :
    ⟪unit i, chartVector he Φ x a⟫ = boxForms he Φ x i a := by
  rw [chartVector, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, ← unitBasis_apply, unitBasis.inner_eq_one, mul_one]
  · intro j _ hj
    rw [real_inner_smul_right, ← unitBasis_apply, ← unitBasis_apply,
      unitBasis.inner_eq_zero hj.symm, mul_zero]
  · simp

theorem isLinearMap_chartVector : IsLinearMap ℝ (chartVector he Φ x) where
  map_add a b := by simp only [chartVector, map_add, add_smul, Finset.sum_add_distrib]
  map_smul c a := by simp only [chartVector, map_smul, smul_assoc, Finset.smul_sum]

theorem tangentVector_chartVector (a : ℂ × ℂ) :
    tangentVector e (Φ x) (chartVector he Φ x a) = boxDeriv Φ x a := by
  rw [tangentVector_eq_sum, boxDeriv_eq_sum he]
  simp only [inner_unit_chartVector]

/-- The derivatives of functions in coordinates. -/
theorem fderiv_comp_chart {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => F p.1 p.2) (Φ x))
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x) (a : ℂ × ℂ) :
    fderiv ℝ (fun x => F (Φ x).1 (Φ x).2) x a =
      pathDeriv e F (Φ x).1 (Φ x).2 (chartVector he Φ x a) := by
  rw [pathDeriv_eq_mfderiv_apply hF]
  refine Eq.trans ?_ (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W)
    (fun p : ℝ × Y => F p.1 p.2) (Φ x)) (tangentVector_chartVector he a)).symm
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x a = boxDeriv Φ x a := by
    rw [boxDeriv, ← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (mfderiv_prodMk hΦ.fst hΦ.snd) a
  rw [← h1, ← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (mfderiv_comp x hF hΦ) a

/-- The volume of coordinates is bounded in terms of their differential and its inverse. -/
theorem exists_det_boxMatrix_bounds (K : ℝ) : ∃ C, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Φ : ℂ × ℂ → ℝ × Y}
    {x : ℂ × ℂ} (L : ℍ[ℝ] → ℂ × ℂ), (∀ a, ‖chartVector he Φ x a‖ ≤ K * ‖a‖) →
      (∀ h, ‖L h‖ ≤ K * ‖h‖ ∧ chartVector he Φ x (L h) = h) →
        |(boxMatrix he Φ x).det| ≤ C ∧ 1 ≤ C * |(boxMatrix he Φ x).det| := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j, ‖boxBasis j‖ ≤ B :=
    ⟨∑ j, ‖boxBasis j‖, fun j => Finset.single_le_sum (f := fun j => ‖boxBasis j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)⟩
  set N := ‖(boxBasis.equivFunL : ℂ × ℂ →L[ℝ] Fin 4 → ℝ)‖ with hN
  refine ⟨24 * (|K| * B) ^ 4 + 24 * (N * |K|) ^ 4 + 1, by positivity, fun he Φ x L h1 h2 => ?_⟩
  have hdet {A : Matrix (Fin 4) (Fin 4) ℝ} {b : ℝ} (hA : ∀ i j, |A i j| ≤ b) :
      |A.det| ≤ 24 * b ^ 4 := by
    have h3 := Matrix.det_le (abv := AbsoluteValue.abs) hA
    simpa [Nat.factorial] using h3
  have h3 (i j : Fin 4) : |boxMatrix he Φ x i j| ≤ |K| * B := by
    have h4 := abs_real_inner_le_norm (unit i) (chartVector he Φ x (boxBasis j))
    rw [inner_unit_chartVector, norm_unit, one_mul] at h4
    refine h4.trans ((h1 _).trans ?_)
    exact mul_le_mul (le_abs_self K) (hB j) (norm_nonneg _) (abs_nonneg K)
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j k => boxBasis.equivFun (L (unit k)) j
  have h4 (j k : Fin 4) : |A j k| ≤ N * |K| := by
    refine (norm_le_pi_norm (boxBasis.equivFunL (L (unit k))) j).trans ?_
    refine ((boxBasis.equivFunL : ℂ × ℂ →L[ℝ] Fin 4 → ℝ).le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ((h2 (unit k)).1.trans ?_) (norm_nonneg _)
    rw [norm_unit, mul_one]
    exact le_abs_self K
  have h5 : boxMatrix he Φ x * A = 1 := by
    ext i k
    have h6 : boxForms he Φ x i (L (unit k)) = if i = k then 1 else 0 := by
      rw [← inner_unit_chartVector, (h2 _).2, inner_unit]
    rw [Matrix.mul_apply, Matrix.one_apply, ← h6]
    conv_rhs => rw [← boxBasis.sum_equivFun (L (unit k)), map_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans
      (map_smul (boxForms he Φ x i) (boxBasis.equivFun (L (unit k)) j) (boxBasis j)).symm
  have h6 := congrArg (fun M => |M.det|) h5
  simp only [Matrix.det_mul, Matrix.det_one, abs_mul, abs_one] at h6
  have h7 := hdet h3
  have h8 := hdet h4
  have h9 : 0 ≤ 24 * (|K| * B) ^ 4 := by positivity
  have h10 : 0 ≤ 24 * (N * |K|) ^ 4 := by positivity
  refine ⟨by linarith, ?_⟩
  rw [← h6, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

namespace IsDiscChart

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d r K : ℝ}
  {σ : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {c : ℍ[ℝ]}
  {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} (h : IsDiscChart he u v σ foot R r K c A V S Φ)
  (hx : x ∈ S ×ˢ Metric.ball 0 r)
include h hx

theorem mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x :=
  (h.contMDiffOn.contMDiffAt ((h.isOpen_base.prod Metric.isOpen_ball).mem_nhds
    hx)).mdifferentiableAt (by simp)

variable (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)
include hσ hn hv hd hrd

/-- The derivatives of the coordinates. -/
theorem pathDeriv_chartVector (a : ℂ × ℂ) :
    pathDeriv e A (foot (Φ x)).1 (foot (Φ x)).2 (R (Φ x).1 (Φ x).2 (chartVector he Φ x a)) = a.1 ∧
      pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 (chartVector he Φ x a) = a.2 := by
  have hp := h.bijOn.mapsTo hx
  have h1 := pathDeriv_comp_foot hσ hd h.contMDiff (p := Φ x) (hp.1.trans_le hrd)
  have h2 := contMDiff_sectionCoordinate (he := he) (c := c) hn hv hσ
  have h3 := fderiv_comp_chart he (x := x) (F := fun t y => A (foot (t, y)).1 (foot (t, y)).2)
    (h1.1.mdifferentiableAt (by simp)) (h.mdifferentiableAt hx) a
  have h4 := fderiv_comp_chart he (x := x) (F := sectionCoordinate he u v c σ)
    (h2.mdifferentiable (by simp) _) (h.mdifferentiableAt hx) a
  have h5 := (h.isOpen_base.prod Metric.isOpen_ball).mem_nhds hx
  have h6 : (fun x => A (foot (Φ x)).1 (foot (Φ x)).2) =ᶠ[𝓝 x] Prod.fst :=
    Filter.eventually_of_mem h5 h.base_eq
  have h7 : (fun x => sectionCoordinate he u v c σ (Φ x).1 (Φ x).2) =ᶠ[𝓝 x] Prod.snd :=
    Filter.eventually_of_mem h5 h.coordinate_eq
  rw [← h1.2, ← h3, ← h4, h7.fderiv_eq]
  refine ⟨(congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L a) h6.fderiv_eq).trans ?_, ?_⟩
  · rw [fderiv_fst]
    rfl
  · rw [fderiv_snd]
    rfl

/-- The vectors with given derivatives of the coordinates. -/
theorem chartVector_eq (b : ℍ[ℝ]) : chartVector he Φ x
    (pathDeriv e A (foot (Φ x)).1 (foot (Φ x)).2 (R (Φ x).1 (Φ x).2 b),
      pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 b) = b := by
  have hp := h.bijOn.mapsTo hx
  obtain ⟨h1, h2⟩ := h.pathDeriv_chartVector hx hσ hn hv hd hrd
    (pathDeriv e A (foot (Φ x)).1 (foot (Φ x)).2 (R (Φ x).1 (Φ x).2 b),
      pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 b)
  have h3 := h.norm_le (Φ x) hp.1 hp.2 (chartVector he Φ x
    (pathDeriv e A (foot (Φ x)).1 (foot (Φ x)).2 (R (Φ x).1 (Φ x).2 b),
      pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 b) - b)
  rw [map_sub, (isLinearMap_pathDeriv _ _ _).map_sub, (isLinearMap_pathDeriv _ _ _).map_sub, h1, h2,
    sub_self, sub_self, norm_zero, add_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h3
  exact h3

theorem norm_chartVector_le (a : ℂ × ℂ) : ‖chartVector he Φ x a‖ ≤ K * (‖a.1‖ + ‖a.2‖) := by
  have hp := h.bijOn.mapsTo hx
  have h1 := h.norm_le (Φ x) hp.1 hp.2 (chartVector he Φ x a)
  rwa [(h.pathDeriv_chartVector hx hσ hn hv hd hrd a).1,
    (h.pathDeriv_chartVector hx hσ hn hv hd hrd a).2] at h1

end IsDiscChart

end General

/-- Quotients by nearby spinors. -/
theorem norm_spinorQuotient_sub_le {n n' : Fin 3 → ℝ} {s s' : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1)
    (hn' : n' ⬝ᵥ n' = 1) (hs' : ‖s'‖ ≤ 1) (x x' : ℍ[ℝ]) :
    ‖spinorQuotient n s x - spinorQuotient n' s' x'‖ ≤
      (2 * ‖s - s'‖ + ‖imQ n - imQ n'‖) * ‖x‖ + 2 * ‖x - x'‖ := by
  have h1 : |⟪s, x⟫ - ⟪s', x'⟫| ≤ ‖s - s'‖ * ‖x‖ + ‖x - x'‖ := by
    have h2 : ⟪s, x⟫ - ⟪s', x'⟫ = ⟪s - s', x⟫ + ⟪s', x - x'⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hs')
  have h2 : |⟪s * imQ n, x⟫ - ⟪s' * imQ n', x'⟫| ≤
      (‖s - s'‖ + ‖imQ n - imQ n'‖) * ‖x‖ + ‖x - x'‖ := by
    have h3 : ⟪s * imQ n, x⟫ - ⟪s' * imQ n', x'⟫ =
        ⟪(s - s') * imQ n + s' * (imQ n - imQ n'), x⟫ + ⟪s' * imQ n', x - x'⟫ := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel, inner_sub_left, inner_sub_right]
      ring
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg x))) ?_)
    · rw [norm_mul, norm_imQ hn, mul_one]
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hs'
    · refine (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
      rwa [norm_mul, norm_imQ hn', mul_one]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im]
  have h3 : |-⟪s * imQ n, x⟫ - -⟪s' * imQ n', x'⟫| = |⟪s * imQ n, x⟫ - ⟪s' * imQ n', x'⟫| := by
    rw [← abs_neg]
    congr 1
    ring
  show |⟪s, x⟫ - ⟪s', x'⟫| + |-⟪s * imQ n, x⟫ - -⟪s' * imQ n', x'⟫| ≤ _
  rw [h3]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {d r K : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {c : ℍ[ℝ]}
  {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y} {x : ℂ × ℂ}
  (h : IsDiscChart he u v σ foot R r K c A V S Φ) (hx : x ∈ S ×ˢ Metric.ball 0 r)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hrd : r ≤ d) (hp : foot (Φ x) ∈ Ω)
include h hx hn hn1 hv hv1 hσ hd hrd hp

/-- The differential of the coordinates along a normal disc. -/
theorem IsDiscChart.norm_chartVector_sub_le {C D : ℝ} (hK : 0 ≤ K)
    (hC : HasDiscBounds he u v m σ R c C (Φ x) (foot (Φ x)))
    (hD : ∀ b, ‖pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 b -
      spinorQuotient (direction he u (Φ x).2) (cutSection he u v c (Φ x).1 (Φ x).2)
        (pathDeriv e σ (Φ x).1 (Φ x).2 b)‖ ≤ D * ‖σ (Φ x).1 (Φ x).2‖ * ‖b‖) (w : ℂ) :
    ‖chartVector he Φ x (0, w) -
      (w.re • normalVector e σ (foot (Φ x)).1 (foot (Φ x)).2
          (cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2) +
        w.im • (imQ (v (foot (Φ x)).1 (foot (Φ x)).2) *
          normalVector e σ (foot (Φ x)).1 (foot (Φ x)).2
            (cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2)))‖ ≤
      K * (2 * K * C + 10 * C + 2 * D) * ‖σ (Φ x).1 (Φ x).2‖ * ‖w‖ := by
  have hpV := h.bijOn.mapsTo hx
  have hpd : ‖σ (Φ x).1 (Φ x).2‖ < d := hpV.1.trans_le hrd
  have h0 := hd.eq_zero (Φ x) hpd
  have hff : foot (foot (Φ x)) = foot (Φ x) := hd.eq_self _ h0
  have ha1 : ‖cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2‖ = 1 :=
    h.norm_cutSection _ (by rw [h0, norm_zero]; exact (norm_nonneg _).trans_lt hpV.1)
      (by rw [hff]; exact hpV.2)
  have ha := imQ_mul_cutSection (c := c) hn1 hv1 (t := (foot (Φ x)).1) (y := (foot (Φ x)).2)
  have hνR := hd.apply_normalVector (foot (Φ x)).1 (foot (Φ x)).2
    (cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2) h0
  have hνR' := hd.apply_normalVector (foot (Φ x)).1 (foot (Φ x)).2
    (cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2 * imQ (direction he u (foot (Φ x)).2)) h0
  rw [hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp ha, map_neg, neg_eq_zero] at hνR'
  have hν1 := (hσ.norm_normalVector h0 hp ha).trans ha1
  have hDq := hσ.pathDeriv_eq_sub hn hn1 hv hv1 h0 hp ha ha1
  obtain ⟨X, hX⟩ : ∃ X, X = chartVector he Φ x (0, w) := ⟨_, rfl⟩
  have hX1 := h.pathDeriv_chartVector hx hσ.contMDiff hn hv hd hrd (0, w)
  rw [← hX] at hX1 ⊢
  have hC4 := hC.norm_cutSection_le
  rw [norm_sub_rev] at hC4
  generalize cutSection he u v c (foot (Φ x)).1 (foot (Φ x)).2 = a at *
  generalize normalVector e σ (foot (Φ x)).1 (foot (Φ x)).2 a = ν at *
  have hν2 : ⟪ν, imQ (v (foot (Φ x)).1 (foot (Φ x)).2) * ν⟫ = 0 := by
    have h1 := inner_imQ_mul (v (foot (Φ x)).1 (foot (Φ x)).2) ν ν
    rw [real_inner_comm] at h1
    linarith
  have hν3 : ‖imQ (v (foot (Φ x)).1 (foot (Φ x)).2) * ν‖ = 1 := by
    rw [norm_mul, norm_imQ (hv1 _ _), hν1, one_mul]
  have ha2 : ⟪a, a * imQ (direction he u (foot (Φ x)).2)⟫ = 0 := by
    have h1 := inner_mul_imQ (direction he u (foot (Φ x)).2) a a
    rw [real_inner_comm] at h1
    linarith
  have ha3 : ‖a * imQ (direction he u (foot (Φ x)).2)‖ = 1 := by
    rw [norm_mul, norm_imQ (hn1 _), ha1, one_mul]
  obtain ⟨N, hN⟩ : ∃ N, N = w.re • ν + w.im • (imQ (v (foot (Φ x)).1 (foot (Φ x)).2) * ν) :=
    ⟨_, rfl⟩
  have hN1 : ‖N‖ ≤ 2 * ‖w‖ := by
    rw [hN]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hν1, hν3]
    have h1 := abs_re_le_norm w
    have h2 := abs_im_le_norm w
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hN2 : pathDeriv e σ (foot (Φ x)).1 (foot (Φ x)).2 N =
      w.re • a - w.im • (a * imQ (direction he u (foot (Φ x)).2)) := by
    have h1 : ⟪ν, N⟫ = w.re := by
      rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, hν2,
        real_inner_self_eq_norm_sq, hν1]
      ring
    have h2 : ⟪imQ (v (foot (Φ x)).1 (foot (Φ x)).2) * ν, N⟫ = w.im := by
      rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, hν2,
        real_inner_self_eq_norm_sq, hν3]
      ring
    rw [hDq, h1, h2]
  have hN3 : spinorQuotient (direction he u (foot (Φ x)).2) a
      (pathDeriv e σ (foot (Φ x)).1 (foot (Φ x)).2 N) = w := by
    rw [hN2]
    refine Complex.ext ?_ ?_
    · show ⟪a, w.re • a - w.im • (a * imQ (direction he u (foot (Φ x)).2))⟫ = w.re
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, ha2,
        real_inner_self_eq_norm_sq, ha1]
      ring
    · show -⟪a * imQ (direction he u (foot (Φ x)).2),
        w.re • a - w.im • (a * imQ (direction he u (foot (Φ x)).2))⟫ = w.im
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, ha2,
        real_inner_self_eq_norm_sq, ha3]
      ring
  have hN4 : ‖pathDeriv e σ (foot (Φ x)).1 (foot (Φ x)).2 N‖ ≤ 2 * ‖w‖ := by
    rw [hN2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, ha1, ha3]
    have h1 := abs_re_le_norm w
    have h2 := abs_im_le_norm w
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  rw [← hN]
  have hs0 := norm_nonneg (σ (Φ x).1 (Φ x).2)
  have hw0 := norm_nonneg w
  have hC0 : 0 ≤ C * ‖σ (Φ x).1 (Φ x).2‖ := (norm_nonneg _).trans hC4
  have hD0 : 0 ≤ D * ‖σ (Φ x).1 (Φ x).2‖ := by
    have h1 := (norm_nonneg _).trans (hD 1)
    rwa [norm_one, mul_one] at h1
  have h1 := h.norm_le (Φ x) hpV.1 hpV.2 (X - N)
  rw [map_sub, (isLinearMap_pathDeriv _ _ _).map_sub, (isLinearMap_pathDeriv _ _ _).map_sub, hX1.1,
    hX1.2, zero_sub, norm_neg] at h1
  have h2 : ‖R (Φ x).1 (Φ x).2 N‖ ≤ C * ‖σ (Φ x).1 (Φ x).2‖ * (2 * ‖w‖) := by
    have h3 := hC.norm_retraction_le N
    have h4 : R (foot (Φ x)).1 (foot (Φ x)).2 N = 0 := by
      rw [hN, map_add, map_smul, map_smul, hνR, hνR', smul_zero, smul_zero, add_zero]
    rw [h4, sub_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hN1 hC0)
  have h3 := (h.norm_pathDeriv_le (Φ x) hpV.1 hpV.2 (R (Φ x).1 (Φ x).2 N)).trans
    (mul_le_mul_of_nonneg_left h2 hK)
  have h4 := norm_spinorQuotient_sub_le (hn1 (foot (Φ x)).2) (hn1 (Φ x).2)
    (s := a) (s' := cutSection he u v c (Φ x).1 (Φ x).2) (norm_cutUnit_le _)
    (pathDeriv e σ (foot (Φ x)).1 (foot (Φ x)).2 N) (pathDeriv e σ (Φ x).1 (Φ x).2 N)
  rw [hN3] at h4
  have h5 := hC.norm_deriv_le N
  rw [norm_sub_rev] at h5
  have h6 := hC.norm_direction_le
  rw [norm_sub_rev] at h6
  have h7 := hD N
  rw [norm_sub_rev] at h7
  have h8 := norm_sub_le_norm_sub_add_norm_sub w (spinorQuotient (direction he u (Φ x).2)
    (cutSection he u v c (Φ x).1 (Φ x).2) (pathDeriv e σ (Φ x).1 (Φ x).2 N))
    (pathDeriv e (sectionCoordinate he u v c σ) (Φ x).1 (Φ x).2 N)
  have h9 := mul_le_mul_of_nonneg_left hN1 hC0
  have h10 := mul_le_mul_of_nonneg_left hN1 hD0
  have h11 := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hC4 (zero_le_two (α := ℝ))) h6) hN4
    (norm_nonneg _) (by linarith)
  refine h1.trans ?_
  rw [mul_assoc K, mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  linarith

end SeibergWitten.VortexSurface
