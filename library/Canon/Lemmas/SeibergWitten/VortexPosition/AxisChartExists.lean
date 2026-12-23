/-
Coordinates along convergent holomorphic discs exist.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisMap

/-!
# Coordinates along convergent holomorphic discs

Holomorphic discs in the product of the line with a three-manifold that converge to an immersed one
have coordinates along them that converge. Near its centre the limit is a plane in suitable
coordinates, and the other discs are holomorphic maps near this plane.

## Main results

* `SeibergWitten.VortexPosition.boxQuaternion_comp`: the differential of composed coordinates.
* `SeibergWitten.VortexPosition.exists_isAxisChart`: coordinates along discs near a plane.
* `SeibergWitten.VortexPosition.exists_tendstoAxisChart`: coordinates along convergent discs.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter FloerAnalysis Manifold Metric Set
open Function (invFunOn invFunOn_eq invFunOn_mem)
open HolomorphicCurve (IsHolomorphicOn)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

/-- The differential of composed coordinates. -/
theorem boxQuaternion_comp {Φ : ℂ × ℂ → ℝ × Y} {g : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 Φ (g p)) (hg : DifferentiableAt ℝ g p) :
    boxQuaternion he (fun q => Φ (g q)) p = boxQuaternion he Φ (g p) ∘L fderiv ℝ g p := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 := DFunLike.congr_fun (boxDeriv_comp hΦ hg) x
  have h2 (i : Option (Fin 3)) : boxComponent he (fun q => Φ (g q)) p i x =
      boxComponent he Φ (g p) i (fderiv ℝ g p x) := by
    cases i with
    | none => exact congrArg Prod.fst h1
    | some k => exact congrArg (fun w => (he.toBasisAt (mem_univ (Φ (g p)).2)).equivFun w.2 k) h1
  simp [boxQuaternion, h2]

/-- The differential of coordinates is bounded below on compact sets. -/
theorem exists_norm_le_boxQuaternion {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {W M : Set (ℂ × ℂ)} (hΦ : IsBox X W Φ J) (hW : IsOpen W)
    (hM : IsCompact M) (hMW : M ⊆ W) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ M, ∀ x, ‖x‖ ≤ C * ‖boxQuaternion he Φ p x‖ := by
  have h1 (p : ℂ × ℂ) (hp : p ∈ W) := isInvertible_boxQuaternion he (hΦ.injective_boxDeriv p hp)
  have h2 : ContinuousOn (fun p => (boxQuaternion he Φ p).inverse) W := fun p hp =>
    (h1 p hp).contDiffAt_map_inverse (n := 0) |>.continuousAt.comp_continuousWithinAt
      (continuousOn_boxQuaternion hW hΦ.contMDiffOn p hp)
  obtain ⟨C, hC⟩ := hM.exists_bound_of_continuousOn (f := fun p => (boxQuaternion he Φ p).inverse)
    (h2.mono hMW)
  refine ⟨max C 0, le_max_right _ _, fun p hp x => ?_⟩
  have h3 := (boxQuaternion he Φ p).inverse.le_of_opNorm_le ((hC p hp).trans (le_max_left C 0))
    (boxQuaternion he Φ p x)
  rwa [(h1 p (hMW hp)).inverse_apply_self] at h3

/-- An almost complex structure in coordinates. -/
private theorem apply_apply_of_isBox {X : Y → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : IsInvariantStructure X) {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {W : Set (ℂ × ℂ)} (hΦ : IsBox X W Φ J) (p : ℂ × ℂ) (hp : p ∈ W) (x : ℂ × ℂ) :
    J p (J p x) = -x :=
  hΦ.injective_boxDeriv p hp (by
    rw [hΦ.boxDeriv_apply p hp, hΦ.boxDeriv_apply p hp, hX.apply_apply, map_neg])

/-- **Coordinates along holomorphic maps** near a plane. -/
theorem exists_isAxisChart (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΦ : IsBox (leftMul he v) (ball 0 3) Φ J) (hJ0 : ∀ x, J 0 x = I • x) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∃ ε > 0,
      (∀ f ∈ nearAxis J ε, InjOn (axisMap J f) (ball 0 ρ) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) ρ,
        axisMap J f p ∈ ball 0 1 ∧ ‖axisMap J f p - f 0‖ ≤ 2 * ‖p‖) ∧
      ∀ l > 0, 2 * l ≤ ρ → ∃ K, ∀ f ∈ nearAxis J ε, ∀ Z : Set (ℝ × Y),
        (∀ p ∈ ball (0 : ℂ × ℂ) 2, Φ (axisMap J f (l • p)) ∈ Z ↔ p.2 = 0) →
          IsAxisChart he v K Z (fun p => Φ (axisMap J f (l • p))) fun p =>
            axisStructure J f (l • p) := by
  have hJ2 := apply_apply_of_isBox (Flat.isInvariantStructure_leftMul_of_dotProduct hv hv1) hΦ
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨ρ₀, hρ₀, ε, hε, h1, h2, h3⟩ := exists_axisStructure_bounds isOpen_ball hΦ.contDiffOn hJ2
    (mem_ball_self (by norm_num)) hJ0 h13 one_pos
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) ρ₀) := isOpen_ball.uniqueDiffOn
  obtain ⟨C, hC0, hC⟩ := h2.exists_lipschitz hu (convex_ball _ _)
  set ρ := min ρ₀ (1 / (8 * (C + 1)))
  have hρ0 : 0 < ρ := lt_min hρ₀.1 (by positivity)
  have hρ : ball (0 : ℂ × ℂ) ρ ⊆ ball 0 ρ₀ := ball_subset_ball (min_le_left _ _)
  have hd (f : ℂ → ℂ × ℂ) (hf : f ∈ nearAxis J ε) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) ρ₀) :
      DifferentiableAt ℝ (axisMap J f) p :=
    ((h1.1 ⟨f, hf⟩).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have h4 (f : ℂ → ℂ × ℂ) (hf : f ∈ nearAxis J ε) (p q : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) ρ₀)
      (hq : q ∈ ball (0 : ℂ × ℂ) ρ₀) :
      ‖axisMap J f q - axisMap J f p - (q - p)‖ ≤ 1 / 2 * ‖q - p‖ :=
    (convex_ball (0 : ℂ × ℂ) ρ₀).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (hd f hf)
      (fun p hp => ((h3 f hf).2 p hp).2.1) hp hq
  have hinj (f : ℂ → ℂ × ℂ) (hf : f ∈ nearAxis J ε) : InjOn (axisMap J f) (ball 0 ρ) :=
    fun p hp q hq hpq => by
      have h5 := h4 f hf p q (hρ hp) (hρ hq)
      rw [hpq, sub_self, zero_sub, norm_neg] at h5
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm
  refine ⟨ρ, ⟨hρ0, (min_le_left _ _).trans hρ₀.2⟩, ε, hε, fun f hf => ⟨hinj f hf,
    fun p hp => ⟨((h3 f hf).2 p (hρ hp)).1, ?_⟩⟩, fun l hl hlρ => ?_⟩
  · have h5 := h4 f hf 0 p (mem_ball_self hρ₀.1) (hρ hp)
    have h6 : axisMap J f 0 = f 0 := axisMap_apply_zero 0
    have h7 := norm_sub_norm_le (axisMap J f p - f 0) p
    rw [h6, sub_zero] at h5
    linarith [norm_nonneg p]
  -- the coordinates on the ball of radius two
  have hm (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : l • p ∈ ball (0 : ℂ × ℂ) ρ := by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith
  have hu2 : UniqueDiffOn ℝ (ball (0 : ℂ × ℂ) 2) := isOpen_ball.uniqueDiffOn
  have hl1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : nearAxis J ε → ℂ × ℂ → X}
      (hF : HasUniformDerivBounds ⊤ F (ball 0 ρ₀)) :
      HasUniformDerivBounds ⊤ (fun f p => F f (l • p)) (ball 0 2) := by
    refine (hF.comp_affine hu hu2 (fun _ => l • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (fun _ => 0)
      (fun _ => le_rfl) fun f p hp => ?_).congr fun f p _ => by simp
    simpa using hρ (hm p hp)
  have hg := hl1 h1
  have hS := hl1 h2
  have hm1 (f : nearAxis J ε) : MapsTo (fun p => axisMap J f.1 (l • p)) (ball 0 2) (ball 0 1) :=
    fun p hp => ((h3 f.1 f.2).2 _ (hρ (hm p hp))).1
  have hΨ (f : nearAxis J ε) (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      boxQuaternion he (fun p => Φ (axisMap J f.1 (l • p))) p =
        boxQuaternion he Φ (axisMap J f.1 (l • p)) ∘L fderiv ℝ (fun p => axisMap J f.1 (l • p)) p :=
    boxQuaternion_comp (g := fun p => axisMap J f.1 (l • p)) ((hΦ.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (h13 (ball_subset_closedBall (hm1 f hp))))).of_le (by simp))
        (((hg.1 f).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
  have hB : HasUniformDerivBounds ⊤ (fun (f : nearAxis J ε) =>
      boxQuaternion he fun p => Φ (axisMap J f.1 (l • p))) (ball 0 2) := by
    have h5 : ContDiffOn ℝ ∞ (boxQuaternion he Φ) (ball 0 3) := ContDiffOn.sum fun i _ =>
      (contDiffOn_boxComponent he isOpen_ball hΦ.contMDiffOn i).smulRight contDiffOn_const
    have h6 : HasUniformDerivBounds ⊤ (fun _ : nearAxis J ε => boxQuaternion he Φ) (ball 0 1) :=
      .of_contDiffOn_isCompact h5 isOpen_ball.uniqueDiffOn (isCompact_closedBall 0 1) h13
        ball_subset_closedBall isOpen_ball.uniqueDiffOn
    refine ((h6.comp hg isOpen_ball.uniqueDiffOn hu2 hm1).bilinear (hg.fderivWithin hu2 le_top)
      (ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) ℍ[ℝ]) hu2).congr fun f p hp => ?_
    rw [hΨ f p hp, ← fderivWithin_of_isOpen isOpen_ball hp]
    rfl
  obtain ⟨C₁, -, h5⟩ := hB.exists_forall_le 2 le_top
  obtain ⟨C₂, -, h6⟩ := hS.exists_forall_le 2 le_top
  obtain ⟨C₃, hC₃, h7⟩ := hS.exists_lipschitz hu2 (convex_ball _ _)
  obtain ⟨C₄, hC₄, h8⟩ := exists_norm_le_boxQuaternion (he := he) hΦ isOpen_ball
    (isCompact_closedBall 0 1) h13
  refine ⟨max (max C₁ C₂) (max C₃ (2 * C₄ / l)), fun f hf Z hZ => ?_⟩
  have hD (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      fderiv ℝ (fun p => axisMap J f (l • p)) p = l • fderiv ℝ (axisMap J f) (l • p) := by
    refine ((hd f hf _ (hρ (hm p hp))).hasFDerivAt.comp p
      ((hasFDerivAt_id p).const_smul l)).fderiv.trans ?_
    ext <;> simp
  have hi (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := isInvertible_of_norm_sub_id_le
    ((h3 f hf).2 _ (hρ (hm p hp))).2.1
  have hi' (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      Function.Injective (fderiv ℝ (axisMap J f) (l • p)) := (hi p hp).1.bijective.injective
  have h9 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := ((h3 f hf).2 _ (hρ (hm p hp))).2.2
  refine .of_isBox (hΦ.comp isOpen_ball isOpen_ball (hg.1 ⟨f, hf⟩) (fun p hp q hq hpq => ?_)
    (fun p hp => h13 (ball_subset_closedBall (hm1 ⟨f, hf⟩ hp))) (fun p hp => ?_) (hS.1 ⟨f, hf⟩)
      fun p hp u => ?_) ⟨hS.1 ⟨f, hf⟩, ⟨fun p hp x => ?_, fun p hp x => ?_, fun p q hp hq => ?_⟩,
        fun ζ hζ x => ?_, fun p hp => ?_⟩ hZ (fun p hp x => ?_) fun p hp k hk => ?_
  · exact smul_right_injective _ hl.ne' (hinj f hf (hm p hp) (hm q hq) hpq)
  · rw [hD p hp]
    exact (smul_right_injective _ hl.ne').comp (hi' p hp)
  · rw [hD p hp, smul_apply, smul_apply, h9 p hp, map_smul]
  · refine hi' p hp ?_
    rw [h9 p hp, h9 p hp, hJ2 _ (h13 (ball_subset_closedBall (hm1 ⟨f, hf⟩ hp))), map_neg]
  · set q := l • p
    have h10 := mem_ball_zero_iff.1 (hm p hp)
    have h11 : ‖q.1‖ < ρ₀ := (norm_fst_le q).trans_lt (h10.trans_le (min_le_left _ _))
    have h12 := hC ⟨f, hf⟩ q (hρ (hm p hp)) (q.1, 0) (by simpa using h11)
    have h14 : ‖q - (q.1, 0)‖ ≤ 1 / (8 * (C + 1)) := by
      have h14 : ‖q - (q.1, 0)‖ = ‖q.2‖ := by simp [Prod.norm_def]
      exact h14.trans_le ((norm_snd_le q).trans (h10.le.trans (min_le_right _ _)))
    have h15 : C * (1 / (8 * (C + 1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [← (h3 f hf).1 q.1 (mem_ball_zero_iff.2 h11) x, ← sub_apply, div_eq_inv_mul, inv_eq_one_div]
    exact ContinuousLinearMap.le_of_opNorm_le _
      (h12.trans ((mul_le_mul_of_nonneg_left h14 hC0).trans h15)) x
  · exact (h7 ⟨f, hf⟩ p hp q hq).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · have h10 : l • ((ζ, 0) : ℂ × ℂ) = (l • ζ, 0) := by simp
    have h11 := hρ (hm (ζ, 0) (by simpa using hζ))
    rw [h10] at h11 ⊢
    exact (h3 f hf).1 _ (mem_ball_zero_iff.2
      ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 h11))) x
  · have h10 := h6 2 le_rfl ⟨f, hf⟩ p hp
    rw [iteratedFDerivWithin_of_isOpen 2 isOpen_ball hp] at h10
    exact h10.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have h10 := h8 _ (ball_subset_closedBall (hm1 ⟨f, hf⟩ hp))
      (l • fderiv ℝ (axisMap J f) (l • p) x)
    have h11 := (hi p hp).2 x
    rw [hΨ ⟨f, hf⟩ p hp, hD p hp, ContinuousLinearMap.comp_apply, smul_apply]
    rw [norm_smul, Real.norm_of_nonneg hl.le] at h10
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith
  · have h10 := h5 k hk ⟨f, hf⟩ p hp
    rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hp] at h10
    exact h10.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- A holomorphic disc in coordinates. -/
private theorem isHolomorphicOn_invFunOn {X : Y → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : IsInvariantStructure X) {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {W : Set (ℂ × ℂ)} (hΦ : IsBox X W Φ J) (hW : IsOpen W) {φ : ℂ → ℝ × Y}
    (hφ : IsHolomorphicMap X (ball 0 1) φ) {r : ℝ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, (r * z : ℂ) ∈ ball (0 : ℂ) 1 ∧ φ (r * z) ∈ Φ '' W) :
    IsHolomorphicOn J (fun z => invFunOn Φ W (φ (r * z))) (ball 0 1) := by
  have h1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :=
    hΦ.contDiffAt_invFunOn hW isOpen_ball hφ (h z hz).1 (h z hz).2
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · exact ((h1 z hz).1.comp z (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · obtain ⟨h2, -, h3⟩ := h1 z hz
    have h4 := (h2.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul (r : ℂ))
    have h5 (x : ℂ) : fderiv ℝ (fun z => invFunOn Φ W (φ (r * z))) z x =
        r • fderiv ℝ (fun z => invFunOn Φ W (φ z)) (r * z) x := by
      rw [← map_smul]
      exact DFunLike.congr_fun h4.fderiv x
    rw [h5, h5, h3, map_smul, apply_apply_of_isBox hX hΦ _ (invFunOn_mem (h z hz).2), smul_neg,
      add_neg_cancel]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points of a disc in the coordinates along it. -/
private theorem apply_axisMap_mem_iff {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {f : ℂ → ℂ × ℂ} {φ : ℂ → ℝ × Y} {Z : Set (ℝ × Y)} {r ρ : ℝ} (hr : 0 < r) (hρ : ρ ≤ 1)
    (hi : InjOn (fun p => Φ (axisMap J f p)) (ball 0 ρ))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, Φ (f z) = φ (r * z)) {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) ρ)
    (hZ : Φ (axisMap J f p) ∈ Z ↔ ∃ z ∈ ball (0 : ℂ) (r * ρ), φ z = Φ (axisMap J f p)) :
    Φ (axisMap J f p) ∈ Z ↔ p.2 = 0 := by
  have h1 (z : ℂ) : (r * z : ℂ) ∈ ball (0 : ℂ) (r * ρ) ↔ z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.le,
      mul_lt_mul_iff_right₀ hr]
  have h2 (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) : φ (r * z) = Φ (axisMap J f (z, 0)) := by
    rw [axisMap_apply_zero, hf z (ball_subset_ball hρ hz)]
  refine hZ.trans ⟨fun ⟨z, hz, h3⟩ => ?_, fun h3 => ?_⟩
  · obtain ⟨w, rfl⟩ : ∃ w : ℂ, r * w = z :=
      ⟨(r : ℂ)⁻¹ * z, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr.ne') z⟩
    have hw := (h1 w).1 hz
    rw [h2 w hw] at h3
    have hw' : (w, 0) ∈ ball (0 : ℂ × ℂ) ρ := by
      simpa [(norm_nonneg w).trans_lt (mem_ball_zero_iff.1 hw)] using hw
    exact (congrArg Prod.snd (hi hw' hp h3)).symm
  · have h4 : p.1 ∈ ball (0 : ℂ) ρ :=
      mem_ball_zero_iff.2 ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp))
    exact ⟨r * p.1, (h1 _).2 h4, (h2 _ h4).trans (by rw [← h3])⟩

/-- **Coordinates along holomorphic discs** that converge. -/
theorem exists_tendstoAxisChart (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {φ : ℕ → ℂ → ℝ × Y} {φ' : ℂ → ℝ × Y}
    (hφ : ∀ᶠ n in atTop, IsHolomorphicMap (leftMul he v) (ball 0 1) (φ n))
    (hφ' : IsHolomorphicMap (leftMul he v) (ball 0 1) φ')
    (h0 : curveDeriv (planeMap ∅ φ') (0 : ℂ) 1 ≠ 0)
    (h : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun p : ℕ × ℂ => φ p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (φ' z)))
    {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)}
    (hZ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ p : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 (φ' 0),
      p.2 ∈ Z p.1 ↔ ∃ z ∈ ball (0 : ℂ) s, φ p.1 z = p.2)
    (hZ' : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ᶠ p in 𝓝 (φ' 0), p ∈ Z' ↔ ∃ z ∈ ball (0 : ℂ) s, φ' z = p) :
    ∃ Ψ Ψ', Ψ' 0 = φ' 0 ∧ TendstoAxisChart he v Z Z' Ψ Ψ' := by
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1
  obtain ⟨r, Φ, J, hr0, hr1, hΦ, -, hΦφ, hJ0, -⟩ := hX.exists_isBox hφ'.1
    (fun h1 => h0 (by rw [h1]; rfl)) (hφ'.2 0 (mem_ball_self one_pos)) univ_mem
  obtain ⟨ρ, hρ, ε, hε, h1, h2⟩ := exists_isAxisChart hv hv1 hΦ hJ0
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  have hr (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : (r * z : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith
  -- the discs in the coordinates
  let F (φ : ℂ → ℝ × Y) (z : ℂ) : ℂ × ℂ := invFunOn Φ (ball 0 3) (φ (r * z))
  have hF {φ : ℂ → ℝ × Y} (hφ : IsHolomorphicMap (leftMul he v) (ball 0 1) φ)
      (h3 : ∀ z ∈ ball (0 : ℂ) 1, φ (r * z) ∈ Φ '' ball 0 3 ∧ ‖F φ z - (z, 0)‖ ≤ ε) :
      F φ ∈ nearAxis J ε :=
    ⟨isHolomorphicOn_invFunOn hX hΦ isOpen_ball hφ fun z hz =>
      ⟨hr z (ball_subset_closedBall hz), (h3 z hz).1⟩, fun z hz => (h3 z hz).2⟩
  have hF' (z : ℂ) (hz : ‖z‖ < 3) : F φ' z = (z, 0) := by
    have h3 : invFunOn Φ (ball 0 3) (Φ (z, 0)) = (z, 0) :=
      hΦ.injOn.leftInvOn_invFunOn (by simpa using hz)
    rwa [hΦφ z hz] at h3
  have hFn (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      (∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, φ p.1 (r * p.2) ∈ Φ '' ball 0 3) ∧
        Tendsto (fun p : ℕ × ℂ => F (φ p.1) p.2) (atTop ×ˢ 𝓝 z) (𝓝 (z, 0)) := by
    have hz3 : ‖z‖ < 3 := (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
    have h3 : Tendsto (fun p : ℕ × ℂ => φ p.1 (r * p.2)) (atTop ×ˢ 𝓝 z) (𝓝 (φ' (r * z))) :=
      (h _ (hr z hz)).comp (tendsto_id.prodMap ((continuous_const_mul (r : ℂ)).tendsto z))
    have h4 : φ' (r * z) ∈ Φ '' ball 0 3 := ⟨(z, 0), by simpa using hz3, hΦφ z hz3⟩
    refine ⟨h3.eventually_mem
      ((hΦ.isOpen_image isOpen_ball isOpen_ball subset_rfl).mem_nhds h4), ?_⟩
    rw [← hF' z hz3]
    exact (hΦ.contMDiffAt_invFunOn isOpen_ball h4).continuousAt.tendsto.comp h3
  have hn : ∀ᶠ n in atTop, F (φ n) ∈ nearAxis J ε ∧
      ∀ z ∈ ball (0 : ℂ) 1, Φ (F (φ n) z) = φ n (r * z) := by
    have h3 := (isCompact_closedBall (0 : ℂ) 1).mem_prod_nhdsSet_of_forall (l := atTop)
      (s := {p : ℕ × ℂ | φ p.1 (r * p.2) ∈ Φ '' ball 0 3 ∧ ‖F (φ p.1) p.2 - (p.2, 0)‖ ≤ ε})
      fun z hz => (hFn z hz).1.and ?_
    · obtain ⟨T, hT, U, hU, h4⟩ := mem_prod_iff.1 h3
      filter_upwards [hT, hφ] with n hn hφn
      have h5 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :=
        h4 (mk_mem_prod hn (subset_of_mem_nhdsSet hU (ball_subset_closedBall hz)))
      exact ⟨hF hφn h5, fun z hz => invFunOn_eq (h5 z hz).1⟩
    · have h4 := (hFn z hz).2.sub ((((continuous_id.prodMk continuous_const).tendsto z).comp
        tendsto_snd : Tendsto (fun p : ℕ × ℂ => ((p.2, 0) : ℂ × ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 (z, 0))))
      exact h4.norm.eventually_le_const (by simpa using hε)
  have hf' : F φ' ∈ nearAxis J ε ∧ ∀ z ∈ ball (0 : ℂ) 1, Φ (F φ' z) = φ' (r * z) := by
    have h3 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖z‖ < 3 :=
      (mem_ball_zero_iff.1 hz).trans (by norm_num)
    refine ⟨hF hφ' fun z hz => ⟨⟨(z, 0), by simpa using h3 z hz, hΦφ z (h3 z hz)⟩, ?_⟩,
      fun z hz => ?_⟩
    · rw [hF' z (h3 z hz), sub_self, norm_zero]
      exact hε.le
    · rw [hF' z (h3 z hz), hΦφ z (h3 z hz)]
  -- the scale of the coordinates
  have hs : r * ρ ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hr0 hρ.1, by nlinarith [hρ.1, hρ.2]⟩
  obtain ⟨δ, hδ, h3, h4⟩ : ∃ δ > 0, (∀ᶠ n in atTop, ∀ q ∈ ball (0 : ℂ × ℂ) δ,
      Φ q ∈ Z n ↔ ∃ z ∈ ball (0 : ℂ) (r * ρ), φ n z = Φ q) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) δ,
      Φ q ∈ Z' ↔ ∃ z ∈ ball (0 : ℂ) (r * ρ), φ' z = Φ q := by
    have h3 : Tendsto Φ (𝓝 0) (𝓝 (φ' 0)) := by
      have h3 : Φ 0 = φ' 0 := (hΦφ 0 (by simp)).trans (by simp)
      exact h3 ▸ (hΦ.contMDiffOn.contMDiffAt (ball_mem_nhds 0 (by norm_num))).continuousAt
    obtain ⟨T, hT, U, hU, h4⟩ := mem_prod_iff.1 ((tendsto_id.prodMap h3).eventually (hZ _ hs))
    obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (h3.eventually (hZ' _ hs)))
    exact ⟨δ, hδ, mem_of_superset hT fun n hn q hq => h4 (mk_mem_prod hn (h5 hq).1),
      fun q hq => (h5 hq).2⟩
  obtain ⟨l, hl, hlρ, hlδ⟩ : ∃ l > 0, 2 * l ≤ ρ ∧ 5 * l ≤ δ :=
    ⟨min (ρ / 2) (δ / 5), lt_min (half_pos hρ.1) (by positivity),
      by linarith [min_le_left (ρ / 2) (δ / 5)], by linarith [min_le_right (ρ / 2) (δ / 5)]⟩
  have hlp (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : ‖l • p‖ < 2 * l := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith [mem_ball_zero_iff.1 hp]
  have hmem (φ : ℂ → ℝ × Y) (Z : Set (ℝ × Y))
      (hf : F φ ∈ nearAxis J ε ∧ ∀ z ∈ ball (0 : ℂ) 1, Φ (F φ z) = φ (r * z)) (hf0 : ‖F φ 0‖ ≤ l)
      (hZ : ∀ q ∈ ball (0 : ℂ × ℂ) δ, Φ q ∈ Z ↔ ∃ z ∈ ball (0 : ℂ) (r * ρ), φ z = Φ q)
      (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      Φ (axisMap J (F φ) (l • p)) ∈ Z ↔ p.2 = 0 := by
    have hp' : l • p ∈ ball (0 : ℂ × ℂ) ρ := mem_ball_zero_iff.2 ((hlp p hp).trans_le hlρ)
    obtain ⟨h5, h6⟩ := h1 _ hf.1
    have h7 := norm_sub_norm_le (axisMap J (F φ) (l • p)) (F φ 0)
    exact (apply_axisMap_mem_iff hr0 hρ.2 (hΦ.injOn.comp h5 fun q hq =>
      h13 (ball_subset_closedBall (h6 q hq).1)) hf.2 hp' (hZ _ (mem_ball_zero_iff.2
        (by linarith [(h6 _ hp').2, hlp p hp])))).trans (smul_eq_zero_iff_right hl.ne')
  have hpt (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      Tendsto (fun n => F (φ n) z) atTop (𝓝 (z, 0)) :=
    (hFn z hz).2.comp (tendsto_id.prodMk tendsto_const_nhds)
  obtain ⟨K, hK⟩ := h2 l hl hlρ
  refine ⟨fun n p => Φ (axisMap J (F (φ n)) (l • p)), fun p => Φ (axisMap J (F φ') (l • p)), ?_, K,
    fun n p => axisStructure J (F (φ n)) (l • p), fun p => axisStructure J (F φ') (l • p),
    hK _ hf'.1 _ (hmem φ' Z' hf' ?_ h4), ?_, fun p hp => ?_⟩
  · have h5 : axisMap J (F φ') (l • 0) = F φ' 0 := by
      rw [smul_zero]
      exact axisMap_apply_zero 0
    beta_reduce
    rw [h5, hf'.2 0 (mem_ball_self one_pos), mul_zero]
  · rw [hF' 0 (by simp)]
    simpa using hl.le
  · have h5 := (hpt 0 (mem_closedBall_self zero_le_one)).norm.eventually_le_const (u := l)
      (by simpa)
    filter_upwards [hn, h3, h5] with n hn h3 h5 using hK _ hn.1 _ (hmem (φ n) (Z n) hn h5 h3)
  · set q := l • p
    have hq := (hlp p hp).trans_le hlρ
    have hq1 : ‖q.1‖ ≤ 1 := (norm_fst_le q).trans (hq.le.trans hρ.2)
    have h5 := hpt q.1 (mem_closedBall_zero_iff.2 hq1)
    have h6 : ((q.1, 0) : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 3 := h13 (by simpa using hq1)
    have h7 := ((ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((0, 1) : ℂ × ℂ)).continuous.tendsto _).comp
      ((hΦ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds h6)).continuousAt.tendsto.comp h5)
    have h8 := h5.add ((tendsto_const_nhds (x := q.2.re • ((0, 1) : ℂ × ℂ))).add
      (h7.const_smul q.2.im))
    rw [← hF' q.1 (hq1.trans_lt (by norm_num))] at h8
    exact (hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (h13 (ball_subset_closedBall
      ((h1 _ hf'.1).2 q (mem_ball_zero_iff.2 hq)).1)))).continuousAt.tendsto.comp h8

end SeibergWitten.VortexPosition
