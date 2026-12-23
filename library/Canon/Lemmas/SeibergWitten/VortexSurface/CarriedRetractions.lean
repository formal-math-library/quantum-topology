/-
The retraction to a holomorphic curve in the frames to which an isometry carries it.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedSubsets
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedSections
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# Retractions in other frames

An isometry carries the retraction of a tube to a holomorphic curve from one frame of a
three-manifold to another one. The differential of the retraction is carried, too, and its
derivatives stay bounded. Near the curve the section and the retraction are coordinates also in the
other frame, since the turn of the frames changes the derivatives of the section only by a multiple
of the section.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_isCurveSetting`: **the curve and its
  retraction** in narrow tubes.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
  {T : FrameTurn Y} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

private theorem turnSpinor_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (q p : ℍ[ℝ]) :
    turnSpinor A q p = rotQ A p * q := rfl

/-- The part of a spinor in the line bundle, in the other frame. -/
theorem alphaPart_turn (hT : T.Carries he u he' u') (v : Fin 3 → ℝ) (y : Y) (p : ℍ[ℝ]) :
    alphaPart (T.matrix y *ᵥ v) (direction he' u' y) (T.turn y p) =
      T.turn y (alphaPart v (direction he u (T.map y)) p) := by
  rw [alphaPart, alphaPart, map_smul, map_sub, hT.turn_mul_direction, hT.turn_mul, rotQ_imQ]

/-- The differential of the isometry of the product with the line. -/
theorem mfderiv_point (hT : T.Carries he u he' u') (p : ℝ × Y) (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) T.point p (tangentVector e' p h) =
      tangentVector e (T.point p) (turnSpinor (T.matrix p.2)ᵀ 1 h) := by
  have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p).prodMk
    (((T.map.contMDiff.mdifferentiable (by simp)) p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd p))
  refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e' p h)) h1.mfderiv).trans (Prod.ext ?_ ?_)
  · change h.re = (rotQ (T.matrix p.2)ᵀ h * 1).re
    rw [mul_one, rotQ_re]
  · change mfderiv (𝓡 3) (𝓡 3) T.map p.2 (h.imI • e' 0 p.2 + h.imJ • e' 1 p.2 + h.imK • e' 2 p.2) =
      (rotQ (T.matrix p.2)ᵀ h * 1).imI • e 0 (T.map p.2) +
        (rotQ (T.matrix p.2)ᵀ h * 1).imJ • e 1 (T.map p.2) +
          (rotQ (T.matrix p.2)ᵀ h * 1).imK • e 2 (T.map p.2)
    rw [map_add, map_add, map_smul, map_smul, map_smul, hT.mfderiv_frame, hT.mfderiv_frame,
      hT.mfderiv_frame, mul_one]
    simp only [rotQ, imVec, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module

/-- The differential of the inverse of the isometry of the product with the line. -/
private theorem mfderiv_point_symm (hT : T.Carries he u he' u') (p : ℝ × Y) (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × Y => (q.1, T.map.symm q.2))
      (T.point p) (tangentVector e (T.point p) h) =
        tangentVector e' p (turnSpinor (T.matrix p.2) 1 h) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × Y => (q.1, T.map.symm q.2) :=
    contMDiff_fst.prodMk (T.map.symm.contMDiff.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ T.point :=
    contMDiff_fst.prodMk (T.map.contMDiff.comp contMDiff_snd)
  have h3 := mfderiv_comp p (h1.mdifferentiable (by simp) (T.point p))
    (h2.mdifferentiable (by simp) p)
  have h4 : (fun q : ℝ × Y => (q.1, T.map.symm q.2)) ∘ T.point = id :=
    funext fun q => Prod.ext rfl (T.map.symm_apply_apply q.2)
  rw [h4, mfderiv_id] at h3
  have h5 := congrArg (fun L => L (tangentVector e' p (turnSpinor (T.matrix p.2) 1 h))) h3
  refine .trans ?_ h5.symm
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) _ (T.point p)) ?_
  refine .trans (congrArg (tangentVector e (T.point p)) ?_) (hT.mfderiv_point p _).symm
  rw [turnSpinor_apply, turnSpinor_apply, mul_one, mul_one, rotQ_rotQ,
    mul_eq_one_comm.1 (hT.mul_transpose p.2), rotQ_one]

/-- **The retraction** in the other frame. -/
theorem isRetraction [CompactSpace Y] (hT : T.Carries he u he' u')
    (hσ : HasBoundedDerivs e σ) (hd : IsRetraction e σ d foot R)
    (hR : ∃ C, ∀ t y, ‖T.spinor σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t (T.map y)
      (turnSpinor (T.matrix y)ᵀ 1 h)‖ + ‖pathDeriv e' (T.spinor σ) t y h‖)) :
    IsRetraction e' (T.spinor σ) d
      (fun p => ((foot (T.point p)).1, T.map.symm (foot (T.point p)).2))
      fun t y => turnSpinor (T.matrix (T.map.symm (foot (t, T.map y)).2)) 1 ∘L R t (T.map y) ∘L
        turnSpinor (T.matrix y)ᵀ 1 := by
  have hσn (t : ℝ) (y : Y) : ‖T.spinor σ t y‖ = ‖σ t (T.map y)‖ := hT.norm_turn y _
  have hσc := hσ.contMDiff.continuous
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × Y => (q.1, T.map.symm q.2) :=
    contMDiff_fst.prodMk (T.map.symm.contMDiff.comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ T.point :=
    contMDiff_fst.prodMk (T.map.contMDiff.comp contMDiff_snd)
  have hU : IsOpen {p : ℝ × Y | ‖σ p.1 p.2‖ < d} := isOpen_lt hσc.norm continuous_const
  have hU' : T.point ⁻¹' {p : ℝ × Y | ‖σ p.1 p.2‖ < d} = {p | ‖T.spinor σ p.1 p.2‖ < d} :=
    Set.ext fun p => by
      change ‖σ p.1 (T.map p.2)‖ < d ↔ ‖T.spinor σ p.1 p.2‖ < d
      rw [hσn]
  have h3 (p : ℝ × Y) : T.point ((foot (T.point p)).1, T.map.symm (foot (T.point p)).2) =
      foot (T.point p) := Prod.ext rfl (T.map.apply_symm_apply _)
  refine ⟨hd.pos, ?_, fun p hp => ?_, fun p hp => ?_, fun p hp h => ?_, fun t y w h0 => ?_,
    fun l => ?_, ?_⟩
  · rw [← hU']
    exact h1.comp_contMDiffOn (hd.contMDiffOn.comp h2.contMDiffOn subset_rfl)
  · rw [hσn] at hp
    have h4 := hd.eq_zero (T.point p) hp
    refine norm_eq_zero.1 ((hσn _ _).trans ?_)
    rw [T.map.apply_symm_apply, h4, norm_zero]
  · have h4 : σ (T.point p).1 (T.point p).2 = 0 :=
      norm_eq_zero.1 ((hσn p.1 p.2).symm.trans (by rw [hp, norm_zero]))
    rw [hd.eq_self _ h4]
    exact Prod.ext rfl (T.map.symm_apply_apply p.2)
  · rw [hσn] at hp
    have h4 := (hd.contMDiffOn.contMDiffAt (hU.mem_nhds (x := T.point p) hp)).mdifferentiableAt
      (by simp)
    have h5 := (h1.mdifferentiable (by simp) (foot (T.point p))).hasMFDerivAt.comp p
      (h4.hasMFDerivAt.comp p (h2.mdifferentiable (by simp) p).hasMFDerivAt)
    refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
      L (tangentVector e' p h)) h5.mfderiv).trans ?_
    have h6 := hT.mfderiv_point_symm ((foot (T.point p)).1, T.map.symm (foot (T.point p)).2)
      (R p.1 (T.map p.2) (turnSpinor (T.matrix p.2)ᵀ 1 h))
    rw [h3] at h6
    refine .trans ?_ h6
    refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) _ (foot (T.point p))) ?_
    refine .trans ?_ (hd.mfderiv_apply (T.point p) hp _)
    exact congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) foot (T.point p))
      (hT.mfderiv_point p h)
  · have h4 : σ t (T.map y) = 0 := norm_eq_zero.1 ((hσn t y).symm.trans (by rw [h0, norm_zero]))
    obtain ⟨D, -, hD⟩ := hT.exists_norm_normalVector_sub_le
    have h5 : T.turn y (rotQ (T.matrix y)ᵀ (w * star (T.unit y))) = w := by
      change rotQ (T.matrix y) (rotQ (T.matrix y)ᵀ (w * star (T.unit y))) * T.unit y = w
      rw [rotQ_rotQ, hT.mul_transpose, rotQ_one, mul_assoc, Quaternion.star_mul_self,
        Quaternion.normSq_eq_norm_mul_self, hT.norm_unit]
      simp
    have h6 := hD hσ.contMDiff t y (rotQ (T.matrix y)ᵀ (w * star (T.unit y)))
    rw [h5, h4, norm_zero, mul_zero, zero_mul] at h6
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h6)]
    change turnSpinor _ 1 (R t (T.map y) (rotQ (T.matrix y)ᵀ (rotQ (T.matrix y) _) * 1)) = 0
    rw [rotQ_rotQ, mul_eq_one_comm.1 (hT.mul_transpose y), rotQ_one, mul_one,
      hd.apply_normalVector t _ _ h4, map_zero]
  · have h4 : HasBoundedDerivsOn e {p : ℝ × Y | ‖σ p.1 p.2‖ < d} R :=
      ⟨fun p hp => hd.contMDiffAt he hσc hp, fun l => (hd.exists_le l).imp fun C hC p => hC p.1 p.2⟩
    have h5 := contMDiff_turnSpinor hT.contMDiff_matrix (contMDiff_const (c := (1 : ℍ[ℝ])))
    have h6 := contMDiff_turnSpinor (A := fun y => (T.matrix y)ᵀ)
      (fun i k => hT.contMDiff_matrix k i) (contMDiff_const (c := (1 : ℍ[ℝ])))
    have h7 : ContDiff ℝ ∞ fun p : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) × (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) => p.1 ∘L p.2 :=
      contDiff_fst.clm_comp contDiff_snd
    have h8 := HasBoundedDerivsOn.comp he he isOpen_univ hU hd.contMDiffOn (mapsTo_univ _ _) h4
      hd.mfderiv_apply ((hasBoundedDerivs_const he
        (h5.comp T.map.symm.contMDiff)).hasBoundedDerivsOn univ) h4 h7
    have h9 := (hasBoundedDerivs_const he' h6).hasBoundedDerivsOn
      (T.point ⁻¹' {p : ℝ × Y | ‖σ p.1 p.2‖ < d})
    obtain ⟨C, hC⟩ := (HasBoundedDerivsOn.comp he he' hU (hU.preimage h2.continuous) h2.contMDiffOn
      (mapsTo_preimage _ _) h9 (fun p _ h => hT.mfderiv_point p h) h8 h9 h7).exists_norm_le l
    refine ⟨C, fun t y hy => hC (t, y) ?_⟩
    rw [hU']
    exact hy
  · obtain ⟨C, hC⟩ := hR
    refine ⟨C, fun t y hy h => ?_⟩
    change ‖h‖ ≤ C * (‖rotQ _ (R t (T.map y) (turnSpinor (T.matrix y)ᵀ 1 h)) * 1‖ + _)
    rw [mul_one, norm_rotQ (hT.mul_transpose _)]
    exact hC t y hy h

/-- **The differential is injective** in the other frame, too, near the zeros of the section. -/
theorem exists_norm_le [CompactSpace Y] (hT : T.Carries he u he' u')
    (hu' : ∀ y, direction he' u' y ⬝ᵥ direction he' u' y = 1) (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hR : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
      ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)) :
    ∃ C, ∃ d₀ > 0, ∀ t y, ‖T.spinor σ t y‖ < d → ‖T.spinor σ t y‖ < d₀ → ∀ h : ℍ[ℝ],
      ‖h‖ ≤ C * (‖R t (T.map y) (turnSpinor (T.matrix y)ᵀ 1 h)‖ +
        ‖alphaPart (T.matrix y *ᵥ v t (T.map y)) (direction he' u' y)
          (pathDeriv e' (T.spinor σ) t y h)‖) := by
  obtain ⟨C, hC⟩ := hR
  obtain ⟨D, hD0, hD⟩ := exists_norm_pathDeriv_le_of_forall
    (hasBoundedDerivs_const he' hT.contMDiff_turn).exists_norm_le
  refine ⟨2 * |C|, (2 * (|C| * D + 1))⁻¹, by positivity, fun t y hd hd₀ h => ?_⟩
  have hσn : ‖T.spinor σ t y‖ = ‖σ t (T.map y)‖ := hT.norm_turn y _
  rw [hσn] at hd hd₀
  set k := turnSpinor (T.matrix y)ᵀ 1 h
  have hk : k = rotQ (T.matrix y)ᵀ h := mul_one _
  have hkn : ‖k‖ = ‖h‖ := by
    rw [hk, norm_rotQ]
    exact (congrArg _ (Matrix.transpose_transpose _)).trans (mul_eq_one_comm.1 (hT.mul_transpose y))
  have h1 := hT.pathDeriv_spinor (hσ.mdifferentiableAt (x := (t, T.map y)) (by simp)) h
  rw [← hk] at h1
  have h2 := hT.alphaPart_turn (v t (T.map y)) y (pathDeriv e σ t (T.map y) k)
  rw [eq_sub_of_add_eq h1.symm, ← alphaMap_apply, map_sub, alphaMap_apply, alphaMap_apply] at h2
  have h3 := congrArg norm h2
  rw [hT.norm_turn] at h3
  have hv' : (T.matrix y *ᵥ v t (T.map y)) ⬝ᵥ (T.matrix y *ᵥ v t (T.map y)) = 1 := by
    rw [dotProduct_mulVec_mulVec (mul_eq_one_comm.1 (hT.mul_transpose y)), hv]
  have h4 := (norm_alphaPart_le hv' (hu' y) (VortexSurface.pathDeriv e' (fun _ => T.turn) t y h
    (σ t (T.map y)))).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hD t y h) (norm_nonneg _)))
  have h5 := (hC t (T.map y) hd k).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity))
  rw [← h3, hkn] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left (add_le_add_right ((norm_sub_le _ _).trans
    (add_le_add_right h4 _)) _) (abs_nonneg C))
  have h7 : |C| * D * ‖σ t (T.map y)‖ ≤ 1 / 2 := by
    have h8 : 0 ≤ |C| * D := by positivity
    refine (mul_le_mul_of_nonneg_left hd₀.le h8).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h7 (norm_nonneg h)]

variable {X : WideCurve Y g}

/-- **The curve and its retraction** in the other frame, in narrow tubes. -/
theorem exists_isCurveSetting [CompactSpace Y] (hT : T.Carries he u he' u')
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))) (hu0' : ∀ x, u' x ≠ 0)
    (hX : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hp : T.IsParallel he u e' X.v X.Ω X.σ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀,
      let X' := T.curve { X with d := d }
      IsCurveSetting he' u' X'.v X'.Ω X'.σ X'.P X'.B X'.d X'.foot X'.R := by
  have hn' (y : Y) : direction he' u' y ⬝ᵥ direction he' u' y = 1 :=
    dotProduct_direction_self he' u' (hu0' y)
  obtain ⟨C, d₁, hd₁, hC⟩ := hT.exists_norm_le hn' hX.dotProduct_self hX.isNormalSection.contMDiff
    hX.exists_norm_le
  have hσ : HasBoundedDerivs e X.σ := ⟨hX.isNormalSection.contMDiff, fun l =>
    (hX.isNormalSection.exists_norm_le l).imp fun _ h t y => (h t y).1⟩
  have hv' : HasBoundedDerivs e' fun t y => T.matrix y *ᵥ X.v t (T.map y) :=
    ((hasBoundedDerivs_const he' (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun k =>
      hT.contMDiff_matrix i k)).prodMk he' (hT.hasBoundedDerivs_comp
        ⟨hX.contMDiff, hX.exists_norm_pathDerivs_le⟩)).comp he'
      (Φ := fun p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) => fun i => ∑ k, p.1 i k * p.2 k)
      (by fun_prop)
  have hv1 (t : ℝ) (y : Y) : (T.matrix y *ᵥ X.v t (T.map y)) ⬝ᵥ (T.matrix y *ᵥ X.v t (T.map y)) =
      1 := by
    rw [dotProduct_mulVec_mulVec (mul_eq_one_comm.1 (hT.mul_transpose y)), hX.dotProduct_self]
  refine ⟨min X.d d₁, lt_min hX.isRetraction.pos hd₁, fun d hd => ?_⟩
  have h1 : ∃ C, ∀ t y, ‖T.spinor X.σ t y‖ < d → ∀ h : ℍ[ℝ],
      ‖h‖ ≤ C * (‖X.R t (T.map y) (turnSpinor (T.matrix y)ᵀ 1 h)‖ +
        ‖alphaPart (T.matrix y *ᵥ X.v t (T.map y)) (direction he' u' y)
          (pathDeriv e' (T.spinor X.σ) t y h)‖) :=
    ⟨C, fun t y h => hC t y (h.trans_le (hd.2.trans (min_le_left _ _)))
      (h.trans_le (hd.2.trans (min_le_right _ _)))⟩
  refine ⟨hu', hu0', hv'.contMDiff, hv1, hv'.exists_norm_le,
    hT.isNormalSection hp hX.isNormalSection, hT.isRetraction hσ
      (hX.isRetraction.mono hd.1 (hd.2.trans (min_le_left _ _))) ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h1
    refine ⟨|C|, fun t y hy h => (hC t y hy h).trans ?_⟩
    refine mul_le_mul (le_abs_self C) (add_le_add_right (norm_alphaPart_le (hv1 t y) (hn' y) _) _)
      (by positivity) (abs_nonneg C)
  · obtain ⟨C, hC⟩ := h1
    refine ⟨C, fun t y hy h => ?_⟩
    change ‖h‖ ≤ C * (‖rotQ _ (X.R t (T.map y) (turnSpinor (T.matrix y)ᵀ 1 h)) * 1‖ + _)
    rw [mul_one, norm_rotQ (hT.mul_transpose _)]
    exact hC t y hy h

end SeibergWitten.VortexSurface.FrameTurn.Carries
