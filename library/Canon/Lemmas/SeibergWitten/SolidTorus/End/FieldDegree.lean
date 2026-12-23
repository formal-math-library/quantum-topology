/-
The degrees of the fields of the monopoles of the solid torus.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Cap
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Integrality
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Classification

/-!
# The degree of the field of each degree

Against a map to the circle which winds `a ℓ` times along the core the field of degree `k` of the
solid torus has the degree `(2 k + 1) a ℓ / 2`.  The direction of the core field never points
down and is horizontal on the end, so it has the pairing of the cap of the end: that of the upper
hemisphere.  It is nowhere antipodal to the vertical, so its area form has a primitive, equal on
the end to the differential of the angle; there the one-form of the conjugation to the field of
degree `k` is `2 k` times this, and by Stokes' formula the pairings grow by `2 k` times the first.

## Main definitions

* `SeibergWitten.SolidTorus.endShift`: the shift of the coordinates of the collar of the cap.

## Main results

* `SeibergWitten.SolidTorus.endFrameMatrix_two_zero_nonneg`: the core field never points down.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.integral_pieceField`: the pairing of the core field.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.degree_endDegreeDirection`: the degrees.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix Real
open Set Filter Function Quaternion Manifold Matrix MeasureTheory CircleLattice Real
  SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.SolidTorus

/-- **The core field never points down** in the end frame. -/
theorem endFrameMatrix_two_zero_nonneg (y : Fin 3 → ℝ) : 0 ≤ endFrameMatrix y 2 0 := by
  rw [endFrameMatrix]
  split_ifs with h
  · simp
  · have hsq := sq_div_sqrt_coreDistSq (y := y) (by linarith [not_le.1 h])
    have hθ : 0 ≤ axisAngle (coreDistSq y) ∧ axisAngle (coreDistSq y) ≤ π / 2 :=
      ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
        mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩
    simp [doubleTurn, Matrix.mul_apply, Fin.sum_univ_three]
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · nlinarith [sq_nonneg (y 1 / √(coreDistSq y))]
    · exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ.2⟩
    · exact sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos])

/-- The shift which makes the angle of the turn on the end linear, past the exhaustion. -/
def endShift : Fin 3 → ℝ :=
  ![0, -(π / 2), 2]

/-- The angle after the shift. -/
theorem endAngle_add_endShift (s : ℝ) (y : Fin 3 → ℝ) :
    endAngle s (y + endShift) = endAngle s y + π / 2 := by
  simp [endAngle, endShift]
  ring

/-- The periods of the end in a basis. -/
theorem mem_endLattice_iff_basis {s ℓ : ℝ} {l : Fin 3 → ℝ} :
    l ∈ endLattice s ℓ ↔ ∃ k : Fin 2 → ℤ,
      l = (k 0 : ℝ) • ![ℓ, -(s * ℓ), 0] + (k 1 : ℝ) • ![0, 2 * π, 0] := by
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨![m, n], by funext i; fin_cases i <;> simp [← mul_assoc, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k 0, k 1, by funext i; fin_cases i <;> simp [← mul_assoc, mul_comm, add_comm]⟩

namespace IsSolidTorusCover

variable {q : ℝ → ℝ} {s ℓ a : ℝ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Φ : (Fin 3 → ℝ) → M}

omit [IsManifold I ∞ M] in
/-- **The end in its coordinates is a collar** of every width, from any base point. -/
theorem isTorusCollar_endMap (hΦ : IsSolidTorusCover I ℓ Φ) (s : ℝ) (c : Fin 3 → ℝ) (w : ℝ) :
    IsTorusCollar I (fun y => Φ (endMap s (y + c))) (endLattice s ℓ) w := by
  have hsm : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => endMap s (y + c) :=
    contDiff_endMap.comp (contDiff_id.add contDiff_const)
  refine ⟨(hΦ.contMDiff.comp hsm.contMDiff).contMDiffOn, fun y _ => ?_, ?_, fun y _ z _ => ?_,
    ⟨![![ℓ, -(s * ℓ), 0], ![0, 2 * π, 0]], by simp [hΦ.period_pos.ne', pi_ne_zero], fun l => mem_endLattice_iff_basis⟩⟩
  · have hd : ∀ v : Fin 3 → ℝ, fderiv ℝ (fun y => endMap s (y + c)) y v =
        fderiv ℝ (endMap s) (y + c) v := fun v => by rw [fderiv_comp_add_right]
    have hinj : Injective (fderiv ℝ (fun y => endMap s (y + c)) y) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hd, fderiv_endMap] at hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      have h2 := congrFun hv 2
      simp [(exp_pos _).ne'] at h0 h1 h2
      set t := endAngle s (y + c)
      funext i
      fin_cases i
      · exact h0
      · show v 1 = 0
        have : v 1 + s * v 0 = 0 := by
          linear_combination sin t * h1 - cos t * h2 - (v 1 + s * v 0) * sin_sq_add_cos_sq t
        simpa [h0] using this
      · show v 2 = 0
        linear_combination cos t * h1 + sin t * h2 - v 2 * sin_sq_add_cos_sq t
    rw [show (fun y => Φ (endMap s (y + c))) = Φ ∘ fun y => endMap s (y + c) from rfl,
      mfderiv_comp y (hΦ.mdifferentiableAt _) (hsm.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    exact (hΦ.bijective_mfderiv _).comp
      ⟨hinj, LinearMap.surjective_of_injective
        (f := (fderiv ℝ (fun y => endMap s (y + c)) y).toLinearMap) hinj⟩
  · rintro _ ⟨m, n, rfl⟩
    simp
  · rw [hΦ.eq_iff, exists_endMap_add_iff, add_sub_add_right_eq_sub]

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] (hΦ : IsSolidTorusCover I ℓ Φ) (hqs : ContDiff ℝ ∞ q)
  (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹)
  (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ (pieceFrame I Φ q s) univ)
  {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθΦ : ∀ y, θ (Φ y) = turn (a * y 0))

include hΦ in
omit [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Beyond a positive value of the exhaustion are the points of the end beyond its height. -/
theorem exists_endMap_eq_of_lt {x : M} {t : ℝ} (ht : 0 ≤ t) (hx : t < pieceExhaustion Φ x) :
    ∃ u : Fin 3 → ℝ, t + log 2 < u 2 ∧ 2 < exp (2 * u 2) ∧ Φ (endMap s u) = x := by
  obtain ⟨u, hu, rfl⟩ := hΦ.exists_endMap_eq_of_pos (s := s) (ht.trans_lt hx)
  rw [hΦ.pieceExhaustion_endMap hu.le] at hx
  refine ⟨u, by linarith, ?_, rfl⟩
  calc (2 : ℝ) < exp (log 2) * exp (log 2) := by norm_num [exp_log]
    _ ≤ exp (2 * u 2) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)

include hΦ hqs hq hA hθ hθΦ in
/-- **The pairing of the core field**: that of the upper hemisphere. -/
theorem integral_pieceField :
    ∫ x, ∑ k, angularForm I θ x (fun _ => pieceFrame I Φ q s k x) * areaComponent
      (pieceFrame I Φ q s) (direction he (pieceField I Φ q s)) (k + 1) (k + 2) x
        ∂frameVolume (pieceFrame I Φ q s) = 2 * π * (a * ℓ) := by
  set Ψ : Unit → (Fin 3 → ℝ) → M := fun _ y => Φ (endMap s (y + endShift)) with hΨ
  set φ : Unit → (Fin 3 → ℝ) →L[ℝ] ℝ := fun _ =>
    -(ContinuousLinearMap.proj 1 + s • ContinuousLinearMap.proj 0)
  have hφ : ∀ y, φ () y = endAngle s y := fun y => by simp [φ, endAngle]
  have hc : ∀ i w, IsTorusCollar I (Ψ i) (endLattice s ℓ) w := fun _ w =>
    hΦ.isTorusCollar_endMap s endShift w
  have hdisj : Pairwise fun i j => Disjoint (range (Ψ i)) (range (Ψ j)) := fun i j h =>
    absurd (Subsingleton.elim i j) h
  have h2 : ∀ y : Fin 3 → ℝ, (y + endShift) 2 = y 2 + 2 := fun y => by simp [endShift]
  have hlog : log 2 < 1 := by linarith [log_two_lt_d9]
  have hu : ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → 2 < exp (2 * (y + endShift) 2) := fun y hy => by
    linarith [add_one_le_exp (2 * (y + endShift) 2), h2 y]
  have hclosed : ∀ i, IsClosed (Ψ i '' {y | 0 ≤ y 2}) := fun i => by
    have h : Ψ i '' {y | 0 ≤ y 2} = {x | 2 - log 2 ≤ pieceExhaustion Φ x} := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨y, hy, rfl⟩
        have hy' : 0 ≤ y 2 := hy
        show _ ≤ pieceExhaustion Φ (Φ (endMap s (y + endShift)))
        rw [hΦ.pieceExhaustion_endMap (by linarith [h2 y])]
        linarith [h2 y]
      · have hx' : 2 - log 2 ≤ pieceExhaustion Φ x := hx
        obtain ⟨u, hu2, rfl⟩ :=
          hΦ.exists_endMap_eq_of_pos (s := s) (x := x) (by linarith)
        rw [hΦ.pieceExhaustion_endMap hu2.le] at hx'
        exact ⟨u - endShift, show 0 ≤ (u - endShift) 2 by simp [endShift]; linarith,
          by simp [Ψ]⟩
    rw [h]
    exact isClosed_le continuous_const hΦ.contMDiff_pieceExhaustion.continuous
  have hφL : ∀ i, ∀ l ∈ endLattice s ℓ, ∃ n : ℤ, φ i l = n * (2 * π) := by
    rintro i _ ⟨m, n, rfl⟩
    exact ⟨-n, by simp [φ]; ring⟩
  obtain ⟨n, hn, hn1, hncap, hnout⟩ := exists_capField (L := fun _ => endLattice s ℓ) hc hdisj
    hclosed hφL
  have hframe : ∀ i, ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → ∀ j,
      (pieceFrame I Φ q s j (Ψ i y) : EuclideanSpace ℝ (Fin 3)) =
        ∑ k, SeibergWitten.Cylinder.axisRotation (φ i y) j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Ψ i)
          y (Pi.single k 1) : EuclideanSpace ℝ (Fin 3)) := fun i y hy j => by
    have hsm : ContDiff ℝ ∞ fun z : Fin 3 → ℝ => endMap s (z + endShift) :=
      contDiff_endMap.comp (contDiff_id.add contDiff_const)
    have hN : normalTurn s (y + endShift) = SeibergWitten.Cylinder.axisRotation (φ i y) := by
      rw [Cylinder.axisRotation_eq, normalTurn, endAngle_add_endShift, sin_add_pi_div_two,
        cos_add_pi_div_two, show φ i y = endAngle s y from hφ y]
      simp
    rw [show Ψ i = Φ ∘ fun z => endMap s (z + endShift) from rfl,
      mfderiv_comp y (hΦ.mdifferentiableAt _) (hsm.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, fderiv_comp_add_right, ← hN]
    refine (hΦ.coverField_apply (periodic_endFrame j) _).trans ?_
    rw [show (endFrame q s j (endMap s (y + endShift)) : Fin 3 → ℝ) = _ from
      endFrame_endMap (hu y hy).le (hA _ (hu y hy).le) j]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  have hI := integral_sum_mul_areaComponent_cap (L := fun _ => endLattice s ℓ) he hc hdisj
    hclosed (fun i => by simp [φ]) hφL hframe
    (b := fun _ => ![![ℓ, -(s * ℓ), 0], ![0, 2 * π, 0]])
    (fun _ => by simpa using mul_pos hΦ.period_pos two_pi_pos)
    (fun _ _ => mem_endLattice_iff_basis)
    hθ (F := fun _ y => a * y 0) (fun _ => contDiff_const.mul (contDiff_apply ℝ ℝ 0))
    (fun _ y => by simp [Ψ, hθΦ, endMap, endShift])
    (m := fun _ => ![a * ℓ, 0]) (fun _ c y => by fin_cases c <;> simp [mul_add]) hn hncap hnout
  have hN0 := contMDiff_direction he _ (hΦ.pieceField_isSmooth (s := s) hqs hq).1
    (hΦ.pieceField_isSmooth hqs hq).2
  have hηs := fun l => contMDiff_angularForm_frame he hθ l
  have hθ1 : ∀ x, ‖θ x‖ = 1 := fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    rw [hθΦ, norm_turn]
  rw [integral_sum_mul_areaComponent_eq_of_ne_antipodal he hηs
    (fun k x => frameCurl_angularForm_eq_zero he hθ hθ1 k x) hN0 hn
    (fun x => dotProduct_direction_self he _ ((hΦ.pieceField_isSmooth hqs hq).2 x)) hn1
    (fun x => ?_) (hΦ.isCompact_pieceExhaustion_le (3 - log 2)) (fun x hx => ?_) fun x hx => ?_,
    hI]
  · simp [φ]
  · refine ne_of_gt ?_
    by_cases h : ∃ y, -(1 / 2) < y 2 ∧ Ψ () y = x
    · obtain ⟨y, hy, rfl⟩ := h
      rw [hncap (), hΦ.direction_pieceField hqs hq,
        direction_endFrame_endMap hqs hq (hu y hy).le, endAngle_add_endShift,
        sin_add_pi_div_two, cos_add_pi_div_two, ← hφ]
      have hr : 0 ≤ capRadius (y 2) := sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity) (smoothTransition.nonneg _))
        ((mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)).trans
          (by linarith [pi_pos]))
      simp [capVector, dotProduct, Fin.sum_univ_three]
      have hsq := congrArg (capRadius (y 2) * ·) (cos_sq_add_sin_sq (φ () y))
      linarith
    · obtain ⟨z, rfl⟩ := hΦ.surjective x
      rw [hnout _ fun i ⟨y, hy, hyx⟩ => h ⟨y, lt_of_lt_of_le (by norm_num) hy, hyx⟩,
        hΦ.direction_pieceField hqs hq, dotProduct_single, mul_one,
        direction_endFrame_eq hqs hq]
      linarith [endFrameMatrix_two_zero_nonneg z]
  all_goals
    obtain ⟨u, hu2, hu4, rfl⟩ := hΦ.exists_endMap_eq_of_lt (s := s)
      (show (0 : ℝ) ≤ 3 - log 2 by linarith) (not_le.1 hx)
  · rw [hΦ.direction_pieceField hqs hq, direction_endFrame_endMap hqs hq hu4.le]
    rfl
  · rw [show Φ (endMap s u) = Ψ () (u - endShift) by simp [Ψ], hncap ()]
    exact capVector_two_of_le _ (by simp [endShift]; linarith)

include hΦ hqs hq hA hθ hθΦ in
/-- **The degree of the field of degree `k`.** -/
theorem degree_endDegreeDirection (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (k : ℕ)
    {w : (x : M) → TangentSpace I x}
    (hw : ContMDiff I I.tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle I M)) (hw0 : ∀ x, w x ≠ 0)
    (hdir : ∀ y, direction he' w (Φ y) = endDegreeDirection hqs hq s k y) :
    IsTuraevClass.degree o he' θ w = (2 * k + 1) * (a * ℓ) / 2 := by
  have hend : ∀ x ∉ {x | pieceExhaustion Φ x ≤ 0}, ∃ u : Fin 3 → ℝ,
      2 < exp (2 * u 2) ∧ Φ (endMap s u) = x := fun x hx => by
    obtain ⟨u, -, hu, hux⟩ := hΦ.exists_endMap_eq_of_lt (s := s) le_rfl (not_le.1 hx)
    exact ⟨u, hu, hux⟩
  have hK := hΦ.isCompact_pieceExhaustion_le 0
  have hwd := contMDiff_direction he' w hw hw0
  have hw2 : ∀ x ∉ {x | pieceExhaustion Φ x ≤ 0}, direction he' w x 2 = 0 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hend x hx
    rw [hdir, endDegreeDirection_endMap hqs hq hu.le]
    rfl
  obtain ⟨w', -, -, hw'⟩ := exists_field_direction hwd
    (fun x => dotProduct_direction_self he' w (hw0 x)) he
  obtain ⟨hu0, hu0'⟩ := hΦ.pieceField_isSmooth (s := s) hqs hq
  set N : M → Fin 3 → ℝ := direction he (pieceField I Φ q s)
  have hN := contMDiff_direction he _ hu0 hu0'
  have hN1 : ∀ x, N x ⬝ᵥ N x = 1 := fun x => dotProduct_direction_self he _ (hu0' x)
  have hne : ∀ x, 1 + N x ⬝ᵥ (Pi.single 2 1 : Fin 3 → ℝ) ≠ 0 := fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    simp only [N, dotProduct_single, mul_one, hΦ.direction_pieceField hqs hq,
      direction_endFrame_eq hqs hq]
    linarith [endFrameMatrix_two_zero_nonneg y]
  have hgp : Periodic (endConjugator k) (Pi.single 0 ℓ) := fun y => endConjugator_add k y ℓ
  set g : M → ℍ[ℝ] := coverMap Φ (endConjugator k)
  have hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g :=
    hΦ.contMDiff_coverMap hgp (contDiff_endConjugator k)
  have hg1 : ∀ x, normSq (g x) = 1 := fun x => normSq_endConjugator k _
  have hconj : ∀ x, imQ (direction he w' x) = star (g x) * imQ (N x) * g x := fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    simp only [g, N, hw', hdir, endDegreeDirection, imQ_conjVec, hΦ.coverMap_apply hgp,
      hΦ.direction_pieceField hqs hq]
  set P : M → Fin 3 → ℝ := fun x l =>
    areaPrimitive (pieceFrame I Φ q s) N (fun _ => Pi.single 2 1) l x
  have hP : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ P := contMDiff_pi_space.2 fun l x =>
    contMDiffAt_areaPrimitive he hN contMDiff_const (hne x) l
  set T : M → Fin 3 → ℝ := conjugationForm he (pieceField I Φ q s) g
  have hT : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ T := contMDiff_conjugationForm hN hg
  have hc0 : ∀ i x, frameDeriv (pieceFrame I Φ q s) i (fun _ : M => (Pi.single 2 1 : Fin 3 → ℝ)) x =
      (0 : Fin 3 → ℝ) := fun i x => by
    simp [frameDeriv]
    rfl
  have hzero : ∀ x ∉ {x | pieceExhaustion Φ x ≤ 0}, ∀ l,
      (T x + (-(2 * k) : ℝ) • P x) l = 0 := fun x hx l => by
    obtain ⟨u, hu, rfl⟩ := hend x hx
    have hdθ := (contDiff_endAngle (s := s) (n := 1)).differentiable one_ne_zero u
    have hND : HasFDerivAt (fun z => direction (isLocalFrameOn_endFrame (s := s) hqs hq)
        (torusFrame q s 0) (endMap s z))
        ((fderiv ℝ (endAngle s) u).smulRight ![cos (endAngle s u), sin (endAngle s u), 0]) u := by
      have hn : HasDerivAt (fun t => (![sin t, -cos t, 0] : Fin 3 → ℝ))
          ![cos (endAngle s u), sin (endAngle s u), 0] (endAngle s u) :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i
          · exact hasDerivAt_sin _
          · simpa using (hasDerivAt_cos (endAngle s u)).fun_neg
          · exact hasDerivAt_const _ 0
      refine ((hn.hasFDerivAt.comp u hdθ.hasFDerivAt).congr_fderiv ?_).congr_of_eventuallyEq ?_
      · ext z
        simp
      · filter_upwards [((continuous_apply 2).const_mul (2 : ℝ)).rexp.continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds hu)] with z hz
        exact direction_endFrame_endMap hqs hq (le_of_lt hz)
    have hN' : frameDeriv (pieceFrame I Φ q s) l N (Φ (endMap s u)) =
        ∑ m, normalTurn s u l m • fderiv ℝ (endAngle s) u (Pi.single m 1) •
          (![cos (endAngle s u), sin (endAngle s u), 0] : Fin 3 → ℝ) := by
      refine (hΦ.frameDeriv_comp periodic_endFrame (hN.mdifferentiableAt (by simp)) l).symm.trans ?_
      rw [show N ∘ Φ = direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) from
          funext (hΦ.direction_pieceField hqs hq), frameDeriv_endFrame_endMap hA hu.le
          ((contMDiff_iff_contDiff.1 (contMDiff_direction_endFrame hqs hq)).differentiable
            (by simp) _),
        show (direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) ∘ endMap s) =
          fun z => direction (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
            (endMap s z) from rfl, hND.fderiv]
      rfl
    simp only [T, P, g, hΦ.conjugationForm_coverMap hqs hq (contDiff_endConjugator k) hgp,
      conjugationForm_endConjugator_endMap hqs hq hA hu, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, areaPrimitive, hN', hc0, add_zero]
    simp only [N, hΦ.direction_pieceField hqs hq, direction_endFrame_endMap hqs hq hu.le,
      fderiv_const_mul hdθ]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination -(2 * (k : ℝ) * (normalTurn s u l 0 * fderiv ℝ (endAngle s) u (Pi.single 0 1)
      + normalTurn s u l 1 * fderiv ℝ (endAngle s) u (Pi.single 1 1)
      + normalTurn s u l 2 * fderiv ℝ (endAngle s) u (Pi.single 2 1))) *
        sin_sq_add_cos_sq (endAngle s u)
  have hθ1 : ∀ x, ‖θ x‖ = 1 := fun x => by
    obtain ⟨y, rfl⟩ := hΦ.surjective x
    rw [hθΦ, norm_turn]
  have hηs := fun l => contMDiff_angularForm_frame he hθ l
  have hst := integral_sum_mul_frameCurl_eq_zero he (μ := fun l x => (T x + (-(2 * k) : ℝ) • P x) l)
    hηs (fun l => contMDiff_pi_space.1 (hT.add
      ((((-(2 * k) : ℝ)) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hP)) l)
    (fun j x => frameCurl_angularForm_eq_zero he hθ hθ1 j x) hK hzero
  have hcurlP : ∀ x j, frameCurl he (fun i y => P y i) j x =
      areaComponent (pieceFrame I Φ q s) N (j + 1) (j + 2) x :=
    fun x j => by
    have h := areaComponent_sub_of_contMDiff he hN (contMDiff_const (c := Pi.single 2 1))
      (Eventually.of_forall hN1) (Eventually.of_forall fun _ => by simp) (hne x) (j + 1) (j + 2)
    rw [show areaComponent (pieceFrame I Φ q s) (fun _ : M => (Pi.single 2 1 : Fin 3 → ℝ))
      (j + 1) (j + 2) x = 0 by
      simp [areaComponent, hc0], sub_zero] at h
    exact h.symm
  have hcurlT : ∀ x j, frameCurl he (fun i y => T y i) j x =
      areaComponent (pieceFrame I Φ q s) (direction he' w) (j + 1) (j + 2) x -
        areaComponent (pieceFrame I Φ q s) N (j + 1) (j + 2) x := fun x j => by
    have hc := curvature_conjugationForm hN hN1 hg hg1 hconj x 0 0 j
    have hd : ∀ i l, frameDeriv (pieceFrame I Φ q s) i T x l =
        frameDeriv (pieceFrame I Φ q s) i (fun y => T y l) x := fun i l =>
      (frameDeriv_clm_apply (pieceFrame I Φ q s) i
        (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) l)
        (hT.mdifferentiableAt (by simp))).symm
    simp only [curvature, Pi.zero_apply, Pi.add_apply, zero_add, mul_zero,
      Finset.sum_const_zero, sub_zero, hw'] at hc
    unfold frameCurl areaComponent
    simp only [← hd]
    linarith
  have hwint := integrable_sum_mul_areaComponent he hηs hwd hK hw2
  have hN2 : ∀ x ∉ {x | pieceExhaustion Φ x ≤ 0}, N x 2 = 0 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hend x hx
    simp only [N, hΦ.direction_pieceField hqs hq, direction_endFrame_endMap hqs hq hu.le]
    rfl
  have hNint := integrable_sum_mul_areaComponent he hηs hN hK hN2
  have hpt : ∀ x, ∑ j, angularForm I θ x (fun _ => (pieceFrame I Φ q s) j x) *
      frameCurl he (fun l x => (T x + (-(2 * k) : ℝ) • P x) l) j x =
      (∑ j, angularForm I θ x (fun _ => (pieceFrame I Φ q s) j x) *
        areaComponent (pieceFrame I Φ q s) (direction he' w) (j + 1) (j + 2) x) -
      (2 * k + 1) * ∑ j, angularForm I θ x (fun _ => (pieceFrame I Φ q s) j x) *
        areaComponent (pieceFrame I Φ q s) N (j + 1) (j + 2) x := fun x => by
    simp only [frameCurl_add_smul hT hP, hcurlP, hcurlT, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hpt] at hst
  rw [integral_sub hwint (hNint.const_mul _), integral_const_mul, sub_eq_zero] at hst
  rw [degree_eq_integral_of_horizontal o he ho he' hθ hw hw0 hK hw2, hst,
    hΦ.integral_pieceField hqs hq hA he hθ hθΦ]
  field_simp
  ring

end IsSolidTorusCover

end SeibergWitten.SolidTorus

end
