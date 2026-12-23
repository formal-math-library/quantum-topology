/-
The exterior derivative of one-forms that change in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FormLaplacian
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# One-forms that change in time

A path of one-forms on a three-manifold is a one-form on the cylinder without a component in the
direction of the time. One half of its exterior derivative is given by the derivative in the
direction of the time and the exterior derivative on the three-manifold.

## Main definitions

* `SeibergWitten.MovingPath.pathCurl he w`: the anti-self-dual half of the exterior derivative.

## Main results

* `SeibergWitten.MovingPath.exists_derivSize_pathCurl_le`: its size.
* `SeibergWitten.MovingPath.exists_abs_pathCurl_pathCurl_sub_le`: the operator of second order.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The anti-self-dual part of the exterior derivative of a path of one-forms. -/
def pathCurl (w : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) (k : Fin 3) : ℝ :=
  deriv (fun s => w s y k) t - frameCurl he (fun i y => w t y i) k y

variable {he} {w x : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The components of a smooth path of one-forms. -/
theorem isSmoothFunctionFamily_apply (hw : IsSmoothFunctionFamily w) (k : Fin 3) :
    IsSmoothFunctionFamily fun t y => w t y k :=
  hw.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)

theorem pathCurl_eq (w : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) (k : Fin 3) : pathCurl he w t y k =
    pathDeriv e none (fun t y => w t y k) t y -
      pathDeriv e (some (k + 1)) (fun t y => w t y (k + 2)) t y +
      pathDeriv e (some (k + 2)) (fun t y => w t y (k + 1)) t y +
        ∑ l, structureFunction he (k + 1) (k + 2) l y * w t y l := by
  simp only [pathCurl, frameCurl, pathDeriv]
  ring

theorem isSmoothFunctionFamily_pathCurl (hw : IsSmoothFunctionFamily w) :
    IsSmoothFunctionFamily (pathCurl he w) := by
  refine contMDiff_pi_space.2 fun k => ?_
  have h (i : Option (Fin 3)) (j : Fin 3) := (isSmoothFunctionFamily_apply hw j).pathDeriv he i
  simp only [pathCurl_eq]
  exact (((h none k).sub (h (some (k + 1)) (k + 2))).add (h (some (k + 2)) (k + 1))).add
    (.sum fun l => (LargeField.isSmoothFunctionFamily_const
      (contMDiff_structureFunction he _ _ l)).smul (isSmoothFunctionFamily_apply hw l))

theorem pathCurl_congr (h : ∀ k, ∀ᶠ p in 𝓝 (t, y), w p.1 p.2 k = x p.1 p.2 k) (k : Fin 3) :
    pathCurl he w t y k = pathCurl he x t y k := by
  have h1 (i : Option (Fin 3)) (j : Fin 3) : pathDeriv e i (fun t y => w t y j) t y =
      pathDeriv e i (fun t y => x t y j) t y := pathDeriv_congr (h j) i
  simp only [pathCurl_eq, h1, (h _).self_of_nhds]

/-- The divergence of a smooth path of one-forms. -/
theorem isSmoothFunctionFamily_codifferential (hw : IsSmoothFunctionFamily w) :
    IsSmoothFunctionFamily fun t => FrameHodge.codifferential he fun i y => w t y i :=
  (IsSmoothFunctionFamily.sum fun i => ((isSmoothFunctionFamily_apply hw i).pathDeriv he
    (some i)).add ((LargeField.isSmoothFunctionFamily_const (contMDiff_frameDivergence he i)).smul
      (isSmoothFunctionFamily_apply hw i))).neg

/-- The divergence of a one-form at a point. -/
theorem codifferential_path_congr (h : ∀ k, ∀ᶠ p in 𝓝 (t, y), w p.1 p.2 k = x p.1 p.2 k) :
    FrameHodge.codifferential he (fun i y => w t y i) y =
      FrameHodge.codifferential he (fun i y => x t y i) y := by
  have h1 (i : Fin 3) : frameDeriv e i (fun y => w t y i) y = frameDeriv e i (fun y => x t y i) y :=
    pathDeriv_congr (f := fun t y => w t y i) (g := fun t y => x t y i) (h i) (some i)
  simp only [FrameHodge.codifferential, h1, (h _).self_of_nhds]

theorem pathCurl_add_mul (hw : IsSmoothFunctionFamily w) (hx : IsSmoothFunctionFamily x) (r : ℝ)
    (k : Fin 3) : pathCurl he (fun t y i => w t y i + r * x t y i) t y k =
      pathCurl he w t y k + r * pathCurl he x t y k := by
  have h (i : Option (Fin 3)) (j : Fin 3) : pathDeriv e i (fun t y => w t y j + r * x t y j) t y =
      pathDeriv e i (fun t y => w t y j) t y + r * pathDeriv e i (fun t y => x t y j) t y := by
    have hx' := isSmoothFunctionFamily_apply hx j
    have hx2 : IsSmoothFunctionFamily fun t y => r * x t y j := hx'.const_smul r
    rw [pathDeriv_add (isSmoothFunctionFamily_apply hw j) hx2, pathDeriv_const_mul r hx']
  simp only [pathCurl_eq, h, mul_add, Finset.sum_add_distrib, mul_left_comm _ r, ← Finset.mul_sum]
  ring

/-- The size of a sum. -/
theorem derivSize_sum_le {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (m : ℕ) (s : Finset ι)
    {f : ι → ℝ → Y → V} (hf : ∀ i, IsSmoothFunctionFamily (f i)) (t : ℝ) (y : Y) :
    derivSize e m (fun t y => ∑ i ∈ s, f i t y) t y ≤ ∑ i ∈ s, derivSize e m (f i) t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction m with
    | zero => exact norm_zero.le
    | succ m ih => simp [derivSize, pathDeriv_const, ih.antisymm (derivSize_nonneg _ _ _ _)]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (derivSize_add_le he m (hf i) (.sum hf) t y).trans (add_le_add le_rfl ih)

theorem derivSize_neg (m : ℕ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsSmoothFunctionFamily f) (t : ℝ) (y : Y) :
    derivSize e m (fun t y => -f t y) t y ≤ derivSize e m f t y := by
  refine (derivSize_clm_le he (-.id ℝ V) m hf t y).trans ?_
  rw [norm_neg]
  exact mul_le_of_le_one_left (derivSize_nonneg _ _ _ _) ContinuousLinearMap.norm_id_le

variable (he) in
/-- **The size** of the exterior derivative and of the divergence. -/
theorem exists_derivSize_pathCurl_le [CompactSpace Y] (m : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ w : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily w → ∀ t y,
      (∀ k, derivSize e m (fun t y => pathCurl he w t y k) t y ≤ C * derivSize e (m + 1) w t y) ∧
      derivSize e m (fun t => FrameHodge.codifferential he fun i y => w t y i) t y ≤
        C * derivSize e (m + 1) w t y := by
  let P := ∑ j : Fin 3, ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j‖
  have hP : 0 ≤ P := Finset.sum_nonneg fun j _ => norm_nonneg _
  have h0 (w : ℝ → Y → Fin 3 → ℝ) (hw : IsSmoothFunctionFamily w) (m : ℕ) (j : Fin 3) (t : ℝ)
      (y : Y) : derivSize e m (fun t y => w t y j) t y ≤ P * derivSize e m w t y :=
    (derivSize_clm_le he (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) m hw
      t y).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j : Fin 3 =>
        ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j‖)
          (fun j _ => norm_nonneg _) (Finset.mem_univ j)) (derivSize_nonneg _ _ _ _))
  have h1 (w : ℝ → Y → Fin 3 → ℝ) (hw : IsSmoothFunctionFamily w) (i : Option (Fin 3)) (j : Fin 3)
      (t : ℝ) (y : Y) : derivSize e m (pathDeriv e i fun t y => w t y j) t y ≤
        P * derivSize e (m + 1) w t y :=
    (derivSize_pathDeriv_le m _ i t y).trans (h0 w hw _ j t y)
  have h2 (c : Y → ℝ) (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) : ∃ C, 0 ≤ C ∧
      ∀ w : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily w → ∀ j t y,
        derivSize e m (fun t y => c y * w t y j) t y ≤ C * derivSize e (m + 1) w t y := by
    obtain ⟨K, hK, h⟩ := exists_derivSize_const_le he hc m
    have hB : 0 ≤ (2 ^ (m + 1) - 1) * ‖ContinuousLinearMap.mul ℝ ℝ‖ :=
      mul_nonneg (sub_nonneg.2 (one_le_pow₀ one_le_two)) (ContinuousLinearMap.opNorm_nonneg _)
    refine ⟨(2 ^ (m + 1) - 1) * ‖ContinuousLinearMap.mul ℝ ℝ‖ * (K * P), by positivity,
      fun w hw j t y => (derivSize_bilin_le he (ContinuousLinearMap.mul ℝ ℝ) m
        (LargeField.isSmoothFunctionFamily_const hc) (isSmoothFunctionFamily_apply hw j)
          t y).trans ?_⟩
    rw [mul_assoc _ (K * P), mul_assoc K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h t y) ((h0 w hw m j t y).trans
      (mul_le_mul_of_nonneg_left (derivSize_mono m.le_succ w t y) hP)) (derivSize_nonneg _ _ _ _)
        hK) hB
  choose K hK hs using fun p : Fin 3 × Fin 3 × Fin 3 =>
    h2 _ (contMDiff_structureFunction he p.1 p.2.1 p.2.2)
  choose L hL hd using fun i => h2 _ (contMDiff_frameDivergence he i)
  have hK' := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hK p
  have hL' := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hL p
  refine ⟨3 * P + 3 * ∑ p, K p + 3 * ∑ i, L i, by positivity, fun w hw t y => ?_⟩
  have f (i : Option (Fin 3)) (j : Fin 3) := (isSmoothFunctionFamily_apply hw j).pathDeriv he i
  have g (c : Y → ℝ) (hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c) (j : Fin 3) :
      IsSmoothFunctionFamily fun t y => c y * w t y j :=
    (LargeField.isSmoothFunctionFamily_const hc).smul (isSmoothFunctionFamily_apply hw j)
  have hX := derivSize_nonneg (e := e) (m + 1) w t y
  set X := derivSize e (m + 1) w t y
  refine ⟨fun k => ?_, ?_⟩
  · have f2 : IsSmoothFunctionFamily fun t y =>
        -pathDeriv e (some (k + 1)) (fun t y => w t y (k + 2)) t y := (f _ _).neg
    have gs (l : Fin 3) := g _ (contMDiff_structureFunction he (k + 1) (k + 2) l) l
    have b1 := derivSize_add_le he m (((f none k).add f2).add (f (some (k + 2)) (k + 1)))
      (.sum (s := Finset.univ) gs) t y
    have b2 := derivSize_add_le he m ((f none k).add f2) (f (some (k + 2)) (k + 1)) t y
    have b3 := derivSize_add_le he m (f none k) f2 t y
    have b4 := derivSize_neg m he (f (some (k + 1)) (k + 2)) t y
    have b5 := (derivSize_sum_le he m Finset.univ gs t y).trans
      (Finset.sum_le_card_nsmul _ _ ((∑ p, K p) * X) fun l _ =>
        (hs (k + 1, k + 2, l) w hw l t y).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun p _ => hK p) (Finset.mem_univ _)) hX))
    simp only [pathCurl_eq, sub_eq_add_neg]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b5
    push_cast at b5
    have := mul_nonneg hL' hX
    linarith [h1 w hw none k t y, h1 w hw (some (k + 1)) (k + 2) t y,
      h1 w hw (some (k + 2)) (k + 1) t y]
  · have gs (i : Fin 3) := (f (some i) i).add (g _ (contMDiff_frameDivergence he i) i)
    have b1 := derivSize_neg m he (.sum (s := Finset.univ) gs) t y
    have b2 := (derivSize_sum_le he m Finset.univ gs t y).trans
      (Finset.sum_le_card_nsmul _ _ ((P + ∑ i, L i) * X) fun i _ => ?_)
    · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b2
      push_cast at b2
      have := mul_nonneg hK' hX
      refine (b1.trans b2).trans ?_
      linarith
    · refine (derivSize_add_le he m (f (some i) i) (g _ (contMDiff_frameDivergence he i) i)
        t y).trans ?_
      rw [add_mul]
      exact add_le_add (h1 w hw _ i t y) ((hd i w hw i t y).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun i _ => hL i) (Finset.mem_univ i)) hX))

variable (he) in
/-- **The operator of second order** on moving one-forms. -/
theorem exists_abs_pathCurl_pathCurl_sub_le [CompactSpace Y] : ∃ C, 0 ≤ C ∧
    ∀ w : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily w → ∀ t y k,
      |pathCurl he (pathCurl he w) t y k -
        frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y| ≤
          C * derivSize e 2 w t y := by
  obtain ⟨C, hC, h⟩ := exists_derivSize_pathCurl_le he 1
  choose K hK hc using fun p : Fin 3 × Fin 3 × Fin 3 => exists_norm_le_of_continuous
    fun _ : Unit => (contMDiff_structureFunction he p.1 p.2.1 p.2.2).continuous
  have hK' := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hK p
  refine ⟨(4 + 3 * ∑ p, K p) * C, by positivity, fun w hw t y k => ?_⟩
  obtain ⟨h1, h2⟩ := h w hw t y
  have hX := derivSize_nonneg (e := e) 2 w t y
  set X := derivSize e 2 w t y
  have h3 (i : Option (Fin 3)) (j : Fin 3) :
      |pathDeriv e i (fun t y => pathCurl he w t y j) t y| ≤ C * X :=
    (derivSize_pathDeriv_le 0 _ i t y).trans (h1 j)
  have h4 : |frameDeriv e k (FrameHodge.codifferential he fun i y => w t y i) y| ≤ C * X :=
    (derivSize_pathDeriv_le 0 _ (some k) t y).trans h2
  have h5 : |∑ l, structureFunction he (k + 1) (k + 2) l y * pathCurl he w t y l| ≤
      3 * ((∑ p, K p) * (C * X)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ ((∑ p, K p) * (C * X)) fun l _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul ((hc (k + 1, k + 2, l) () y).trans (Finset.single_le_sum (fun p _ => hK p)
      (Finset.mem_univ _))) ((norm_le_derivSize 1 _ t y).trans (h1 l)) (abs_nonneg _) hK'
  rw [pathCurl_eq]
  have h6 := abs_le.1 (h3 none k)
  have h7 := abs_le.1 (h3 (some (k + 1)) (k + 2))
  have h8 := abs_le.1 (h3 (some (k + 2)) (k + 1))
  have h9 := abs_le.1 h4
  have h10 := abs_le.1 h5
  exact abs_le.2 ⟨by linarith, by linarith⟩

end SeibergWitten.MovingPath
