/-
Coordinates for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartSection
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisSection
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPhases

/-!
# Coordinates for a moving field

Near a point where the direction of a field is a unit vector there are coordinates of the product of
the line with a three-manifold in which left multiplication by the direction is nearly standard. The
constants only depend on bounds for the field.

## Main result

* `SeibergWitten.MovingPath.exists_isFieldChart`: the coordinates.
-/

open Complex EmbeddedContact Filter Manifold Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

/-- The derivatives of a function after a linear change of coordinates. -/
theorem norm_iteratedFDeriv_comp_add_equiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (c : E) (g : E ≃L[ℝ] E)
    (k : ℕ) (x : E) : ‖iteratedFDeriv ℝ k (fun x => f (c + g x)) x‖ ≤
      ‖(g : E →L[ℝ] E)‖ ^ k * ‖iteratedFDeriv ℝ k f (c + g x)‖ := by
  have h := g.iteratedFDerivWithin_comp_right (fun x => f (c + x)) (x := x) uniqueDiffOn_univ
    (mem_univ _) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left] at h
  refine (congrArg norm h).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _
    _).trans_eq ?_)
  simp [mul_comm]

namespace SeibergWitten.MovingPath

/-- Raising is injective. -/
private theorem eq_of_raise_eq {Y : Type*} (a : ℝ) {p q : ℝ × Y} (h : raise a p = raise a q) :
    p = q := by
  simpa [EmbeddedContact.raise, Prod.ext_iff] using h

/-- A raised smooth map is smooth. -/
private theorem contMDiffOn_raise_comp {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {f : ℂ × ℂ → ℝ × Y} {s : Set (ℂ × ℂ)}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f s) (a : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x => raise a (f x)) s :=
  ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun s : ℝ => s + a).contMDiff.comp_contMDiffOn
    (contMDiff_fst.comp_contMDiffOn hf)).prodMk (contMDiff_snd.comp_contMDiffOn hf)

/-- The derivatives of a family of linear maps after a contraction of the coordinates. -/
private theorem norm_iteratedFDeriv_le_of_eventuallyEq {A B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    {c x : ℂ × ℂ} {g : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)} {k : ℕ} {R : ℝ}
    (hg : ‖(g : ℂ × ℂ →L[ℝ] ℂ × ℂ)‖ ≤ 1)
    (hA : A =ᶠ[𝓝 x] fun x => (B (c + g x)).comp (g : ℂ × ℂ →L[ℝ] ℂ × ℂ))
    (hB : ContDiffAt ℝ ∞ (fun x => B (c + g x)) x)
    (h : ‖iteratedFDeriv ℝ k B (c + g x)‖ ≤ R) : ‖iteratedFDeriv ℝ k A x‖ ≤ R := by
  let F := (ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) ℍ[ℝ]).flip (g : ℂ × ℂ →L[ℝ] ℂ × ℂ)
  have h6 : ‖F‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T =>
    (T.opNorm_comp_le _).trans (by nlinarith [norm_nonneg T])
  have h7 : A =ᶠ[𝓝 x] F ∘ fun x => B (c + g x) := hA
  rw [(h7.iteratedFDeriv ℝ k).self_of_nhds, F.iteratedFDeriv_comp_left hB (mod_cast le_top)]
  calc _ ≤ 1 * (1 ^ k * R) := (F.norm_compContinuousMultilinearMap_le _).trans (by
          gcongr
          refine (norm_iteratedFDeriv_comp_add_equiv_le B c g k x).trans ?_
          gcongr)
    _ = R := by rw [one_pow, one_mul, one_mul]

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Left multiplication by the vectors of the fibre in coordinates with the differential `B`. -/
private def turn (B : ℂ × ℂ →L[ℝ] ℍ[ℝ]) : (Fin 3 → ℝ) →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] (ℂ × ℂ) B.inverse).comp
    (((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] ℍ[ℝ]).flip B).comp
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp imQCLM))

private theorem turn_apply (B : ℂ × ℂ →L[ℝ] ℍ[ℝ]) (w : Fin 3 → ℝ) (x : ℂ × ℂ) :
    turn B w x = B.inverse (imQ w * B x) := rfl

private theorem contDiffOn_turn {V : Set (ℂ × ℂ)} {B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hB : ContDiffOn ℝ ∞ B V) (h : ∀ x ∈ V, (B x).IsInvertible) :
    ContDiffOn ℝ ∞ (fun x => turn (B x)) V := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (B x).inverse) V := fun x hx =>
    (h x hx).contDiffAt_map_inverse.comp_contDiffWithinAt x (hB x hx)
  exact ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] (ℂ × ℂ)).contDiff.comp_contDiffOn h1).clm_comp
    (((ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℍ[ℝ] ℍ[ℝ]).flip.contDiff.comp_contDiffOn hB).clm_comp
      contDiffOn_const)

/-- Coordinates for moving fields near the points of a system of coordinates. -/
private theorem eventually_exists_isFieldChart
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {w : Y → Fin 3 → ℝ}
    {Ψ : ℂ × ℂ → ℝ × Y} {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΨ : IsBox (VortexSurface.leftMul he w) (ball 0 2) Ψ J₀) (D : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ K : ℝ in atTop, ∀ a, ∀ c ∈ closedBall (0 : ℂ × ℂ) 1, ∀ (l : ℝ → Y → ℝ)
      (v : ℝ → Y → Fin 3 → ℝ), (∀ q, IsWithin e ρ (raise a (Ψ c)) q → IsFieldAt e D l v q.1 q.2) →
        ∃ Φ J, Φ 0 = raise a (Ψ c) ∧ IsFieldChart he v K (ball 0 2) Φ J ∧
          ∀ x ∈ ball 0 2, IsWithin e ρ (raise a (Ψ c)) (Φ x) := by
  set B := boxQuaternion he Ψ
  have hB : ContDiffOn ℝ ∞ B (ball 0 2) := contDiffOn_boxQuaternion isOpen_ball hΨ
  have hBi (x) (hx : x ∈ ball (0 : ℂ × ℂ) 2) : (B x).IsInvertible :=
    isInvertible_boxQuaternion he (hΨ.injective_boxDeriv x hx)
  set M := closedBall (0 : ℂ × ℂ) (3 / 2)
  have hM : IsCompact M := isCompact_closedBall _ _
  have hM2 : M ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hT := contDiffOn_turn hB hBi
  obtain ⟨C₁, -, h1⟩ := exists_norm_le_boxQuaternion (he := he) hΨ isOpen_ball hM hM2
  obtain ⟨C₂, -, h2⟩ := exists_norm_sub_le_of_isCompact hM hM2 isOpen_ball hT
  obtain ⟨C₃, h3⟩ := hM.exists_bound_of_continuousOn (hT.continuousOn.mono hM2)
  have h4 (k : ℕ) : ∃ C, ∀ x ∈ M, ‖iteratedFDeriv ℝ k B x‖ ≤ C :=
    hM.exists_bound_of_continuousOn (((hB.continuousOn_iteratedFDerivWithin (m := k)
      (mod_cast le_top) isOpen_ball.uniqueDiffOn).congr fun x hx =>
        (iteratedFDerivWithin_of_isOpen k isOpen_ball hx).symm).mono hM2)
  choose C₄ h4 using h4
  obtain ⟨R, hR, hD, e1, e2, e3, e4⟩ := ((eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_ge_atTop D).and <| (eventually_ge_atTop C₁).and <| (eventually_ge_atTop C₂).and <|
      (eventually_ge_atTop C₃).and <| (eventually_all_finset (Finset.range 3)).2 fun k _ =>
        eventually_ge_atTop (C₄ k)).exists
  have hR0 : 0 < R := one_pos.trans_le hR
  replace h1 (x) (hx : x ∈ M) (y) : ‖y‖ ≤ R * ‖B x y‖ :=
    (h1 x hx y).trans (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
  replace h2 (x) (hx : x ∈ M) (y) (hy : y ∈ M) : ‖turn (B y) - turn (B x)‖ ≤ R * ‖y - x‖ :=
    (h2 x hx y hy).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
  replace h3 (x) (hx : x ∈ M) : ‖turn (B x)‖ ≤ R := (h3 x hx).trans e3
  replace h4 (k) (hk : k ≤ 2) (x) (hx : x ∈ M) : ‖iteratedFDeriv ℝ k B x‖ ≤ R :=
    (h4 k x hx).trans (e4 k (Finset.mem_range.2 (by omega)))
  have hB1 (x) (hx : x ∈ M) (y) : ‖B x y‖ ≤ R * ‖y‖ :=
    (B x).le_of_opNorm_le (by simpa using h4 0 zero_le_two x hx) y
  -- the scale
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, 128 * R ^ 6 * ε ≤ 1 ∧ 4 * R ^ 2 * ε ≤ ρ := by
    refine ⟨min (1 / (128 * R ^ 6)) (ρ / (4 * R ^ 2)), by positivity, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_left _ _
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
  filter_upwards [eventually_ge_atTop (R ^ 2 / ε)] with K hK a c hc l v hv
  set p := raise a (Ψ c)
  have hcM : c ∈ M := closedBall_subset_closedBall (by norm_num) hc
  have hvp := hv p fun f _ _ => by simpa using hρ.le
  obtain ⟨Q, hQ⟩ := exists_complexFrame hvp.eventually_dotProduct_self.self_of_nhds
  have hQ1 (x : ℂ × ℂ) : ‖x‖ ≤ ‖Q x‖ ∧ ‖Q x‖ ≤ 2 * ‖x‖ := by
    have h5 := (hQ x).2
    constructor
    · refine max_le (le_of_sq_le_sq ?_ (norm_nonneg _)) (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
        linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    · refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [norm_fst_le x, norm_snd_le x, norm_nonneg x.1, norm_nonneg x.2]
  obtain ⟨g, hg⟩ : ∃ g : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, ∀ x, B c (g x) = ε • Q x := by
    obtain ⟨b, hb⟩ := hBi c (hM2 hcM)
    let T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := ((b.symm : ℍ[ℝ] →L[ℝ] ℂ × ℂ).comp (ε • Q)).toLinearMap
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx => by
      have h5 : ε • Q x = 0 := b.symm.map_eq_zero_iff.1 hx
      have h6 := (hQ1 x).1
      rw [(smul_eq_zero.1 h5).resolve_left hε.ne', norm_zero] at h6
      exact norm_le_zero_iff.1 h6
    refine ⟨(LinearEquiv.ofInjectiveEndo T hT).toContinuousLinearEquiv, fun x => ?_⟩
    rw [← hb]
    exact b.apply_symm_apply _
  have g1 (x) : ‖g x‖ ≤ 2 * R * ε * ‖x‖ := by
    refine (h1 c hcM (g x)).trans ?_
    rw [hg, norm_smul, Real.norm_of_nonneg hε.le]
    calc R * (ε * ‖Q x‖) ≤ R * (ε * (2 * ‖x‖)) := by gcongr; exact (hQ1 x).2
      _ = _ := by ring
  have g2 (x) : ‖g.symm x‖ ≤ R / ε * ‖x‖ := by
    have h5 := hB1 c hcM (g (g.symm x))
    rw [hg, norm_smul, g.apply_symm_apply, Real.norm_of_nonneg hε.le] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith [(hQ1 (g.symm x)).1]
  have hRε : R * ε ≤ 1 / 128 := by
    have h5 : R ≤ R ^ 6 := le_self_pow₀ hR (by norm_num)
    nlinarith
  have hθ {x} (hx : x ∈ ball (0 : ℂ × ℂ) 2) : c + g x ∈ M := by
    rw [mem_ball_zero_iff] at hx
    rw [mem_closedBall_zero_iff] at hc ⊢
    refine (norm_add_le _ _).trans ?_
    nlinarith [g1 x, norm_nonneg x]
  let Φ (x : ℂ × ℂ) : ℝ × Y := raise a (Ψ (c + g x))
  let J (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (g.symm : ℂ × ℂ →L[ℝ] ℂ × ℂ) ∘L
    turn (B (c + g x)) (v (Φ x).1 (Φ x).2) ∘L (g : ℂ × ℂ →L[ℝ] ℂ × ℂ)
  have hΦ0 : Φ 0 = p := by simp [Φ, p]
  have hθd : ContDiff ℝ ∞ fun x => c + g x := contDiff_const.add g.contDiff
  have hΨa : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x => raise a (Ψ x))
      (ball 0 2) :=
    contMDiffOn_raise_comp hΨ.contMDiffOn a
  have hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ (ball 0 2) :=
    hΨa.comp hθd.contMDiff.contMDiffOn fun x hx => hM2 (hθ hx)
  have hb {x} (hx : x ∈ ball (0 : ℂ × ℂ) 2) :
      boxQuaternion he Φ x = B (c + g x) ∘L (g : ℂ × ℂ →L[ℝ] ℂ × ℂ) := by
    have h5 : HasFDerivAt (fun x => c + g x) (g : ℂ × ℂ →L[ℝ] ℂ × ℂ) x := g.hasFDerivAt.const_add c
    rw [show boxQuaternion he Φ = boxQuaternion he fun x => Ψ (c + g x) from boxQuaternion_raise a,
      boxQuaternion_comp (g := fun x => c + g x) ((hΨ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
        (hM2 (hθ hx)))).of_le (by simp)) h5.differentiableAt, h5.fderiv]
  have hb1 {x} (hx : x ∈ ball (0 : ℂ × ℂ) 2) (y) :
      ‖boxQuaternion he Φ x y‖ ≤ 2 * R ^ 2 * ε * ‖y‖ := by
    rw [hb hx]
    refine (hB1 _ (hθ hx) (g y)).trans ?_
    nlinarith [g1 y]
  have hw {x} (hx : x ∈ ball (0 : ℂ × ℂ) 2) : IsWithin e ρ p (Φ x) := by
    have h5 := isWithin_of_chart (he := he) isOpen_ball hΦ (convex_ball 0 2) subset_rfl
      (fun y hy => hb1 hy) (mem_ball_self two_pos) hx
    rw [hΦ0, sub_zero] at h5
    refine h5.mono (le_trans ?_ hε2)
    rw [mem_ball_zero_iff] at hx
    nlinarith [show 0 < R ^ 2 * ε by positivity]
  have hv1 {x} (hx : x ∈ ball (0 : ℂ × ℂ) 2) := hv _ (hw hx)
  have hJ0 (y) : J 0 y = I • y := by
    refine g.symm_apply_eq.2 ?_
    show turn (B (c + g 0)) (v (Φ 0).1 (Φ 0).2) (g y) = g (I • y)
    rw [hΦ0, map_zero, add_zero, turn_apply, hg, mul_smul_comm, ← (hQ y).1, ← hg]
    exact (hBi c (hM2 hcM)).inverse_apply_self _
  have hvΦ : ContDiffOn ℝ ∞ (fun x => v (Φ x).1 (Φ x).2) (ball 0 2) :=
    contDiffOn_family hvp.smooth_direction hΦ
  have hvR {x} (hx : x ∈ ball (0 : ℂ × ℂ) 2) : derivSize e 3 v (Φ x).1 (Φ x).2 ≤ R :=
    (hv1 hx).derivSize_direction_le.trans hD
  have hvd {x y} (hx : x ∈ ball (0 : ℂ × ℂ) 2) (hy : y ∈ ball (0 : ℂ × ℂ) 2) :
      ‖v (Φ x).1 (Φ x).2 - v (Φ y).1 (Φ y).2‖ ≤ R * (2 * R ^ 2 * ε) * ‖x - y‖ := by
    refine (convex_ball 0 2).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x => v (Φ x).1 (Φ x).2) (fun z hz =>
        (hvΦ.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) (fun z hz =>
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_) hy hx
    refine (norm_fderiv_comp_le_derivSize (he := he) hvp.smooth_direction
      ((hΦ.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) w).trans ?_
    rw [mul_assoc]
    exact mul_le_mul ((derivSize_mono (by norm_num) _ _ _).trans (hvR hz)) (hb1 hz w)
      (norm_nonneg _) hR0.le
  have hJ {x y} (hx : x ∈ ball (0 : ℂ × ℂ) 2) (hy : y ∈ ball (0 : ℂ × ℂ) 2) :
      ‖J x - J y‖ ≤ 1 / 16 * ‖x - y‖ := by
    have h5 : ‖turn (B (c + g x)) (v (Φ x).1 (Φ x).2) - turn (B (c + g y)) (v (Φ y).1 (Φ y).2)‖ ≤
        4 * R ^ 4 * ε * ‖x - y‖ := by
      rw [← sub_add_sub_cancel _ (turn (B (c + g y)) (v (Φ x).1 (Φ x).2)), ← sub_apply, ← map_sub]
      refine (norm_add_le_of_le ((turn (B (c + g x)) - turn (B (c + g y))).le_of_opNorm_le_of_le
        (h2 _ (hθ hy) _ (hθ hx)) ((norm_le_derivSize 3 v _ _).trans (hvR hx)))
          ((turn (B (c + g y))).le_of_opNorm_le_of_le (h3 _ (hθ hy)) (hvd hx hy))).trans ?_
      rw [add_sub_add_left_eq_sub, ← map_sub]
      have h6 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      calc _ ≤ R * (2 * R * ε * ‖x - y‖) * R + R * (R * (2 * R ^ 2 * ε) * ‖x - y‖) := by
            gcongr
            exact g1 _
        _ = (2 * R ^ 3 + 2 * R ^ 4) * ε * ‖x - y‖ := by ring
        _ ≤ _ := by gcongr; linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    refine (congrArg norm (map_sub g.symm _ _).symm).trans_le ((g2 _).trans ?_)
    calc _ ≤ R / ε * (4 * R ^ 4 * ε * ‖x - y‖ * (2 * R * ε * ‖z‖)) := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le_of_le _ h5 (g1 z)
      _ = 8 * R ^ 6 * ε * (‖x - y‖ * ‖z‖) := by field_simp; ring
      _ ≤ 1 / 16 * (‖x - y‖ * ‖z‖) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨Φ, J, hΦ0, ⟨hΦ, fun x hx y hy h => g.injective (add_left_cancel (hΨ.injOn (hM2 (hθ hx))
    (hM2 (hθ hy)) (eq_of_raise_eq a h))),
      contDiffOn_const.clm_comp (((hT.comp hθd.contDiffOn fun x hx => hM2 (hθ hx)).clm_apply
        hvΦ).clm_comp contDiffOn_const), ⟨fun x hx y => ?_, fun x hx y => ?_, fun x y hx hy => ?_⟩,
    fun x hx y => ?_, fun x hx y => ?_, fun x hx k hk => ?_⟩, fun x => hw⟩
  · show g.symm (turn _ _ (g (g.symm (turn _ _ (g y))))) = -y
    rw [g.apply_symm_apply, turn_apply, turn_apply, (hBi _ (hM2 (hθ hx))).self_apply_inverse,
      imQ_mul_imQ_mul (hv1 hx).eventually_dotProduct_self.self_of_nhds, map_neg,
      (hBi _ (hM2 (hθ hx))).inverse_apply_self, map_neg, g.symm_apply_apply]
  · rw [← hJ0, ← sub_apply]
    refine ((J x - J 0).le_of_opNorm_le (hJ hx (mem_ball_self two_pos)) y).trans ?_
    rw [mem_ball_zero_iff] at hx
    rw [sub_zero]
    nlinarith [norm_nonneg y]
  · refine (hJ hx hy).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hK) (norm_nonneg _))
    rw [le_div_iff₀ hε]
    nlinarith
  · rw [hb hx]
    show B _ (g (g.symm (turn _ _ (g y)))) = _ * B _ (g y)
    rw [g.apply_symm_apply, turn_apply, (hBi _ (hM2 (hθ hx))).self_apply_inverse]
  · rw [hb hx]
    calc ‖y‖ = ‖g.symm (g y)‖ := by rw [g.symm_apply_apply]
      _ ≤ R / ε * (R * ‖B (c + g x) (g y)‖) := (g2 _).trans (by gcongr; exact h1 _ (hθ hx) _)
      _ = R ^ 2 / ε * ‖B (c + g x) (g y)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  · have h5 : ‖(g : ℂ × ℂ →L[ℝ] ℂ × ℂ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun y => (g1 y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y))
    have h7 : boxQuaternion he Φ =ᶠ[𝓝 x]
        fun x => (B (c + g x)).comp (g : ℂ × ℂ →L[ℝ] ℂ × ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hb hy
    have h8 : ContDiffAt ℝ ∞ (fun x => B (c + g x)) x :=
      (hB.comp hθd.contDiffOn fun x hx => hM2 (hθ hx)).contDiffAt (isOpen_ball.mem_nhds hx)
    refine (norm_iteratedFDeriv_le_of_eventuallyEq (B := B) (c := c) (g := g) h5 h7 h8
      (h4 k hk _ (hθ hx))).trans (le_trans ?_ hK)
    rw [le_div_iff₀ hε]
    nlinarith

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [CompactSpace Y] [T2Space Y]

/-- **Coordinates for a moving field** near a point. The constant only depends on bounds for the
field. -/
theorem exists_isFieldChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (D : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ K, ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (p : ℝ × Y),
      (∀ q, IsWithin e ρ p q → IsFieldAt e D l v q.1 q.2) → ∃ Φ J, Φ 0 = p ∧
        IsFieldChart he v K (ball 0 2) Φ J ∧ ∀ x ∈ ball 0 2, IsWithin e ρ p (Φ x) := by
  borelize Y
  have h0 (y : Y) : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hd := direction_frame_eq he 0
  obtain ⟨m, Φ, J, _, _, hbox, hcov⟩ := exists_boxes (he := he) (u := e 0)
    (v := fun _ => Pi.single 0 1) (hd ▸ contMDiff_const) (fun y => hd ▸ h0 y) contMDiff_const h0
  obtain ⟨K, hK⟩ := (eventually_all.2 fun j =>
    eventually_exists_isFieldChart he (hbox j).1 D hρ).exists
  refine ⟨K, fun l v p hv => ?_⟩
  obtain ⟨j, x, hx, hxp⟩ := hcov p.2
  have hp : raise (p.1 - (Φ j x).1) (Φ j x) = p := Prod.ext (by simp [raise]) hxp
  exact hp ▸ hK j _ x (ball_subset_closedBall hx) l v (hp.symm ▸ hv)

end SeibergWitten.MovingPath
