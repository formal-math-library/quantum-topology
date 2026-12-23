/-
The linearised Seiberg-Witten equations on the product after a turn of the one-forms.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CrossTerm

/-!
# Turned one-forms

Multiplication of the one-forms by unit quaternions from the right carries the complex structures of
two unit fields into each other. It commutes with the linearised Seiberg-Witten equations up to a
term of order zero, if the spinor of the equations is turned as well.

## Main definitions

* `SeibergWitten.VortexSurface.formMul`: this multiplication.
* `SeibergWitten.VortexSurface.turnPath v w`: unit quaternions from `1` to one that turns `v` to
  `w`.

## Main results

* `SeibergWitten.VortexSurface.turnPair_formMul`: the complex structures.
* `SeibergWitten.VortexSurface.pathHessian_formMul`: the equations.
* `SeibergWitten.VortexSurface.IsSteady.turnPath`: a moving unit field is turned to a static one.
-/

open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Multiplication of the one-form from the right. -/
def formMul (q : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    (rightMul q).prodMap (.id ℝ ℍ[ℝ]) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).toContinuousLinearMap

@[simp]
theorem formMul_apply (q : ℍ[ℝ]) (V : SpinorPair) :
    formMul q V = WithLp.toLp 2 (V.fst * q, V.snd) := rfl

/-- Turns carry the complex structures into each other. -/
theorem turnPair_formMul {a b : Fin 3 → ℝ} {q : ℍ[ℝ]} (h : q * imQ a = imQ b * q) (n : Fin 3 → ℝ)
    (V : SpinorPair) : turnPair a n (formMul q V) = formMul q (turnPair b n V) := by
  simp [turnPair, mul_assoc, h]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **The linearised equations for turned one-forms.** -/
theorem pathHessian_formMul {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {g : ℝ → Y → ℍ[ℝ]}
    {s t : ℝ} {y : Y}
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (hg1 : ‖g t y‖ = 1) :
    pathHessian he u s A φ (fun t y => formMul (g t y) (V t y)) t y =
      formMul (g t y) (pathHessian he u s A (fun t y => g t y * φ t y) V t y) +
        WithLp.toLp 2 (formDefect he s g t y (V t y).fst, 0) := by
  have hV2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).snd)
      (t, y) := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  have hV1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => (V p.1 p.2).fst)
      (t, y) := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).differentiableAt.comp_mdifferentiableAt hV
  have hJ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y =>
      formMul (g p.1 p.2) (V p.1 p.2)) (t, y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.differentiableAt.comp_mdifferentiableAt
      ((hV1.mul hg).prodMk_space hV2)
  refine pair_ext ?_ ?_
  · have h1 := fst_pathHessian_mul (he := he) (u := u) (A := A) (φ := φ) (s := s)
      (w := fun t y => (V t y).snd) hV hg hV2
    simp only [formMul_apply]
    rw [h1, pathHessian_fst hV, pathHessian_fst hV]
    have h2 : star (g t y * φ t y * imQ (direction he u y)) * g t y =
        star (φ t y * imQ (direction he u y)) := by
      rw [mul_assoc (g t y), star_mul (g t y), mul_assoc, Quaternion.star_mul_self,
        Quaternion.normSq_eq_norm_mul_self, hg1, mul_one, Quaternion.coe_one, mul_one]
    change _ = (_ + (V t y).snd * _) * g t y + formDefect he s g t y (V t y).fst
    rw [add_mul _ _ (g t y), mul_assoc (V t y).snd _ (g t y), h2]
    noncomm_ring
  · rw [pathHessian_snd hJ]
    simp only [formMul_apply, WithLp.add_snd, WithLp.toLp_snd, WithLp.toLp_fst]
    rw [pathHessian_snd hV, add_zero, mul_assoc, mul_assoc (g t y)]

/-- Smooth functions of two variables are Lipschitz in the first one, uniformly on compact sets. -/
private theorem exists_norm_sub_le {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℝ × F → G} {O : Set (ℝ × F)} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O) {K : Set F} (hK : IsCompact K) (hKO : Icc 0 1 ×ˢ K ⊆ O) :
    ∃ C, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ q ∈ K,
      ‖Φ (r, q) - Φ (r', q)‖ ≤ C * |r - r'| := by
  have hΦ' : ContinuousOn (fderiv ℝ Φ) O := hΦ.continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (hΦ'.mono hKO)
  refine ⟨C * ‖((1, 0) : ℝ × F)‖, fun r hr r' hr' q hq => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => Φ (r, q)) (f' := fun r => fderiv ℝ Φ (r, q) (1, 0)) (fun x hx => ?_)
    (fun x hx => (fderiv ℝ Φ (x, q)).le_of_opNorm_le (hC (x, q) ⟨hx, hq⟩) _) hr' hr
  have h1 := ((hΦ.contDiffAt (hO.mem_nhds (hKO (mk_mem_prod hx hq)))).differentiableAt
    (by simp)).hasFDerivAt
  exact (h1.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x q))).hasDerivWithinAt

/-- **Unit quaternions** from `1` to one that turns `v` to `w`. -/
def turnPath (v w : Fin 3 → ℝ) (r : ℝ) : ℍ[ℝ] :=
  ‖1 - r • (imQ w * imQ v)‖⁻¹ • (1 - r • (imQ w * imQ v))

theorem turnPath_zero (v w : Fin 3 → ℝ) : turnPath v w 0 = 1 := by simp [turnPath]

section TurnPath

variable {v w : Fin 3 → ℝ}

/-- Nothing is turned if the directions are the same. -/
theorem turnPath_self (v : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) : turnPath v v r = 1 := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h1 : (1 : ℍ[ℝ]) - r • (imQ v * imQ v) = (1 + r * v ⬝ᵥ v) • 1 := by
    have h2 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
    have h3 (x : ℝ) : (x : ℍ[ℝ]) = x • 1 := by rw [← Quaternion.coe_mul_eq_smul, mul_one]
    rw [imQ_mul_imQ_eq, cross_self, h2, add_zero, h3, neg_smul, smul_neg, sub_neg_eq_add, add_smul,
      one_smul, mul_smul]
  rw [turnPath, h1, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity), smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

theorem turnPath_mul_imQ (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) :
    turnPath v w 1 * imQ v = imQ w * turnPath v w 1 := by
  have h1 : (1 - (1 : ℝ) • (imQ w * imQ v)) * imQ v =
      imQ w * (1 - (1 : ℝ) • (imQ w * imQ v)) := by
    rw [one_smul, sub_mul, mul_sub, ← mul_assoc, imQ_mul_self_of_dotProduct_self hw, mul_assoc,
      imQ_mul_self_of_dotProduct_self hv]
    noncomm_ring
  rw [turnPath, smul_mul_assoc, h1, mul_smul_comm]

/-- The path stays away from zero if the directions are not opposite. -/
private theorem one_sub_smul_ne_zero (h : 0 < 1 + w ⬝ᵥ v) {r : ℝ} (hr : r ∈ Icc 0 1) :
    1 - r • (imQ w * imQ v) ≠ 0 := fun h0 => by
  have h1 : 1 + r * w ⬝ᵥ v = 0 := by
    have h2 : (1 - r • (imQ w * imQ v)).re = 1 + r * w ⬝ᵥ v := by
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, dotProduct, Fin.sum_univ_three]
      ring
    rw [← h2, h0, Quaternion.re_zero]
  have h2 : r = 1 := le_antisymm hr.2 (by linarith [mul_nonneg hr.1 h.le])
  rw [h2, one_mul] at h1
  exact h.ne' h1

theorem norm_turnPath (h : 0 < 1 + w ⬝ᵥ v) {r : ℝ} (hr : r ∈ Icc 0 1) : ‖turnPath v w r‖ = 1 :=
  norm_smul_inv_norm (𝕜 := ℝ) (one_sub_smul_ne_zero h hr)

end TurnPath

/-- **A moving field is turned to a static one**, if the two are never nearly opposite. -/
theorem IsSteady.turnPath [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : ℝ → Y → Fin 3 → ℝ}
    (hv : IsSteady e v) {w : Y → Fin 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
    (hc : 0 < c) (h : ∀ t y, c ≤ 1 + w y ⬝ᵥ v t y) {g : ℝ → ℝ → Y → ℍ[ℝ]}
    (hg : ∀ r t y, g r t y = VortexSurface.turnPath (v t y) (w y) r) :
    (∀ r ∈ Icc (0 : ℝ) 1, IsSteady e (g r)) ∧
      ∃ C, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ t y, ‖g r t y - g r' t y‖ ≤ C * |r - r'| ∧
        ∀ k, ‖VortexSurface.pathDeriv e (g r) t y (unit k) -
          VortexSurface.pathDeriv e (g r') t y (unit k)‖ ≤ C * |r - r'| := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ → Y → ℍ[ℝ], ∀ t y, q t y = imQ (w y) * imQ (v t y) := ⟨_, fun _ _ => rfl⟩
  have hqs : IsSteady e q := by
    have h1 := (IsSteady.const he (imQCLM.contMDiff.comp hw)).mul he (hv.clm he imQCLM)
    exact (funext₂ hq : q = _) ▸ h1
  let z : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun p => 1 - p.1 • p.2
  let Φ : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun p => ‖z p‖⁻¹ • z p
  obtain rfl : g = fun r t y => Φ (r, q t y) := by
    funext r t y
    rw [hg, VortexSurface.turnPath, ← hq]
  have hz : ContDiff ℝ ∞ z := by fun_prop
  have hO : IsOpen {p | z p ≠ 0} := isOpen_ne_fun hz.continuous continuous_const
  have hΦ : ContDiffOn ℝ ∞ Φ {p | z p ≠ 0} := fun p hp =>
    (((hz.contDiffAt.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul hz.contDiffAt).contDiffWithinAt
  obtain ⟨C₀, hC₀⟩ := hqs.exists_norm_le []
  obtain ⟨K, hKe⟩ : ∃ K : Set ℍ[ℝ], K = Metric.closedBall 0 C₀ ∩ {x | x.re ≤ 1 - c} := ⟨_, rfl⟩
  have hK : IsCompact K := hKe ▸ (isCompact_closedBall _ _).inter_right
    (isClosed_le Quaternion.continuous_re continuous_const)
  have hqK (t : ℝ) (y : Y) : q t y ∈ K := by
    rw [hKe]
    refine ⟨mem_closedBall_zero_iff.2 (hC₀ t y), ?_⟩
    have h1 : (q t y).re = -(w y ⬝ᵥ v t y) := by
      rw [hq, imQ_mul_imQ_eq]
      simp [imQ_re]
    exact h1.trans_le (by linarith [h t y])
  have hKO : Icc 0 1 ×ˢ K ⊆ {p | z p ≠ 0} := by
    rintro ⟨r, x⟩ ⟨hr, hx⟩ h0
    have h1 : 1 - r * x.re = 0 := by simpa [z] using congrArg (fun x : ℍ[ℝ] => x.re) h0
    have h2 : x.re ≤ 1 - c := (hKe ▸ hx).2
    have h3 : r * x.re ≤ r * (1 - c) := mul_le_mul_of_nonneg_left h2 hr.1
    obtain rfl : r = 0 := le_antisymm (nonpos_of_mul_nonpos_left (by linarith [hr.2]) hc) hr.1
    norm_num at h1
  obtain ⟨C₁, h1⟩ := exists_norm_sub_le hO hΦ hK hKO
  obtain ⟨C₂, h2⟩ := exists_norm_sub_le hO (hΦ.fderiv_of_isOpen hO (m := ∞) (by simp)) hK hKO
  obtain ⟨C₃, h3⟩ : ∃ C, ∀ t y k, ‖VortexSurface.pathDeriv e q t y (unit k)‖ ≤ C := by
    choose C hC using fun k => (hqs.pathDeriv he k).exists_norm_le []
    obtain ⟨C', hC'⟩ := Finite.exists_le C
    exact ⟨C', fun t y k => (hC k t y).trans (hC' k)⟩
  refine ⟨fun r hr => ?_, max C₁ (C₂ * C₃), fun r h r' h' t y => ⟨?_, fun k => ?_⟩⟩
  · have h4 : IsSteady e fun t y => (r, q t y) := by
      have h5 := (hqs.clm he (.inr ℝ ℝ ℍ[ℝ])).add he (IsSteady.const he (contMDiff_const
        (c := ((r, 0) : ℝ × ℍ[ℝ]))))
      simpa using h5
    exact h4.comp he hO hΦ (isCompact_Icc.prod hK) hKO fun t y => ⟨hr, hqK t y⟩
  · exact (h1 r h r' h' _ (hqK t y)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have h4 (r : ℝ) (h : r ∈ Icc (0 : ℝ) 1) :
        VortexSurface.pathDeriv e (fun t y => Φ (r, q t y)) t y (unit k) =
          fderiv ℝ Φ (r, q t y) (0, VortexSurface.pathDeriv e q t y (unit k)) := by
      have h5 : HasFDerivAt (fun x => Φ (r, x)) (fderiv ℝ Φ (r, q t y) ∘L .inr ℝ ℝ ℍ[ℝ]) (q t y) :=
        ((hΦ.contDiffAt (hO.mem_nhds (hKO (mk_mem_prod h (hqK t y))))).differentiableAt
          (by simp)).hasFDerivAt.comp (q t y) (hasFDerivAt_prodMk_right r (q t y))
      have h6 := pathDeriv_comp (e := e) (f := q) (g := fun x => Φ (r, x)) (t := t) (y := y)
        (hqs.contMDiff.mdifferentiableAt (by simp)) h5.differentiableAt (unit k)
      rw [h6, h5.fderiv]
      rfl
    rw [h4 r h, h4 r' h', ← sub_apply]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (h2 r h r' h' _ (hqK t y)) _).trans ?_
    have h5 : ‖((0 : ℝ), VortexSurface.pathDeriv e q t y (unit k))‖ ≤ C₃ := by
      simpa [Prod.norm_def] using h3 t y k
    have h6 : 0 ≤ C₂ * |r - r'| := (norm_nonneg _).trans (h2 r h r' h' _ (hqK t y))
    calc _ ≤ C₂ * |r - r'| * C₃ := mul_le_mul_of_nonneg_left h5 h6
      _ = C₂ * C₃ * |r - r'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end SeibergWitten.VortexSurface
