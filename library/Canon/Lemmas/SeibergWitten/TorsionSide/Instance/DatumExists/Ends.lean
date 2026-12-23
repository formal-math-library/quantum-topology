/-
Data on pieces with ends.
-/
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndReference
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.EndFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.EndCoord

/-!
# Data on pieces with ends

On a piece with a positive frame every real class with coordinates of the ends adapted to it is
that of data of any strength with these coordinates, up to regularity: the frame and the field
are adapted to the coordinates, the exhaustion is the height of the ends cut off behind them, the
perturbation is the two-form of the ends, and the reference is the constant configuration.  In
particular this holds when the class is non-zero on each end torus.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_preData_of_endCoord`: data in given coordinates.
* `SeibergWitten.TorsionSide.TorusManifold.exists_preData_of_numEnds_ne_zero`: the data.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Quaternion Function Manifold MeasureTheory Module AlgebraicTopology
  SingularHomology

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

omit [FiniteDimensional ℝ E] in
/-- A linear form on a tangent space in the frame, from its values on the turned fields. -/
theorem IsRotatedFlatRegion.apply_frame (h : IsRotatedFlatRegion he u U) {x : M} (hx : x ∈ U)
    (D : TangentSpace I x →L[ℝ] ℝ) {c : Fin 3 → ℝ} (hD : ∀ k, D (flatField he u k x) = c k)
    (i : Fin 3) : D (e i x) = ∑ k, axisTurn (direction he u x) k i * c k := by
  set A := axisTurn (direction he u x)
  have hA := (axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)).1
  have hv : c = A *ᵥ fun l => D (e l x) := funext fun k => by
    rw [← hD k]
    show D (∑ l, A k l • e l x) = _
    simp [Matrix.mulVec, dotProduct, map_sum, map_smul]
  have h1 : Aᵀ *ᵥ c = fun l => D (e l x) := by
    rw [hv, Matrix.mulVec_mulVec, mul_eq_one_comm.1 hA, Matrix.one_mulVec]
  rw [← congrFun h1 i]
  rfl

/-- The form of an end where the profile has a value. -/
theorem endForm_eq_frameTwoForm {τ : M → ℝ} {g : ℝ → ℝ} {r : ℝ} {x : M} (hx : x ∈ U)
    (hg : g (τ x) = r) :
    endForm he u U τ g x = frameTwoForm he (fun y i => r * direction he u y i) x := by
  have hc : endComponent he u U τ g x = fun i => r * direction he u x i := funext fun i => by
    rw [endComponent, indicator_of_mem hx, hg, mul_comm]
  simp only [endForm, frameTwoForm, hc]
  rfl

end SeibergWitten.Cylinder

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable (P : TorusManifold)

/-- **An exhaustion**, the height of the ends above `-1/2`. -/
theorem exists_exhaustion : ∃ τ : P.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ ∧
    (∀ i (p : Torus × ℝ), -(1 / 2) ≤ p.2 → τ (P.torusEnd i p) = p.2) ∧
    ∀ x, 0 < τ x ↔ ∃ i p, 0 < p.2 ∧ P.torusEnd i p = x := by
  let f : ℝ → ℝ := fun t => t * Real.smoothTransition (2 * (t + 1))
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const)))
  have h0 : ∀ q : Torus × ℝ, q.2 ≤ -1 → f q.2 = 0 := fun q hq => by
    simp [f, Real.smoothTransition.zero_of_nonpos (show 2 * (q.2 + 1) ≤ 0 by linarith)]
  let τ : P.carrier → ℝ := fun x =>
    ∑ i, Function.extend (P.torusEnd i) (fun q => f q.2) 0 x
  have hτ : ∀ i p, τ (P.torusEnd i p) = f p.2 := fun i p => by
    refine (Finset.sum_eq_single i (fun j _ hj => ?_)
      fun hi => absurd (Finset.mem_univ i) hi).trans
        ((P.isOpenEmbedding_torusEnd i).injective.extend_apply _ _ _)
    exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
      disjoint_left.1 (P.disjoint_torusEnd hj) ⟨q, hq⟩ ⟨p, rfl⟩
  have hid : ∀ t : ℝ, -(1 / 2) ≤ t → f t = t := fun t ht => by
    simp [f, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * (t + 1) by linarith)]
  refine ⟨τ, ContMDiff.sum fun i _ => P.contMDiff_extend i (hf.comp_contMDiff contMDiff_snd) h0,
    fun i p hp => (hτ i p).trans (hid _ hp), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_cases h : ∃ i p, P.torusEnd i p = x
    · obtain ⟨i, p, rfl⟩ := h
      refine ⟨i, p, ?_, rfl⟩
      by_contra hp
      rw [hτ] at hx
      exact absurd hx (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hp)
        (Real.smoothTransition.nonneg _)))
    · refine absurd hx (not_lt.2 (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)))
      exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => h ⟨i, q, hq⟩
  · rintro ⟨i, p, hp, rfl⟩
    rw [hτ, hid _ (by linarith)]
    exact hp

variable {P} {e' : Fin 3 → P.Field}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ} {u : P.Field}
  {U : Set P.carrier} {i : Fin P.numEnds} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {y : Fin 3 → ℝ}

/-- Where the turned fields are the coordinate fields the height moves along the last only. -/
theorem frameDeriv_height_eq_zero (hflat : IsRotatedFlatRegion he' u U)
    (hyU : P.endMap i A y ∈ U)
    (hD : ∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i A) y (Pi.single k 1) =
      flatField he' u k (P.endMap i A y))
    {τ : P.carrier → ℝ} (hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ)
    (hev : τ ∘ P.endMap i A =ᶠ[𝓝 y] fun w => w 2) {l : Fin 3} (hl : l ≠ 2) :
    frameDeriv e' l τ (P.endMap i A y) = 0 := by
  have hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i A) y :=
    (((P.isLocalDiffeomorph_torusEnd i).contMDiff.comp contMDiff_torusCover).comp
      A.contDiff.contMDiff).mdifferentiableAt (by simp)
  have hc := (mfderiv_comp y (hτ.mdifferentiableAt (by simp)) hΦ).symm.trans
    (hev.mfderiv_eq.trans (mfderiv_eq_fderiv.trans (hasFDerivAt_apply 2 y).fderiv))
  have h1 := hflat.apply_frame hyU
    (mfderiv (𝓡 3) 𝓘(ℝ) τ (P.endMap i A y)) (c := Pi.single 2 1) (fun k => by
      rw [← hD k]
      refine (DFunLike.congr_fun hc (Pi.single k 1 : Fin 3 → ℝ)).trans ?_
      show (Pi.single k (1 : ℝ) : Fin 3 → ℝ) 2 = _
      fin_cases k <;> simp) l
  refine h1.trans ?_
  fin_cases l <;> simp [Fin.sum_univ_three, axisTurn] at hl ⊢

/-- A combination of one-forms which is the differential of the first coordinate is the
direction. -/
theorem sum_angularForm_eq_direction (hflat : IsRotatedFlatRegion he' u U)
    (hyU : P.endMap i A y ∈ U) {n : ℕ} {x : Fin n → ℝ} {F : Fin n → P.carrier → ℂ}
    (hF : ∀ k, ∑ j, x j * angularForm (𝓡 3) (F j) (P.endMap i A y)
      ![flatField he' u k (P.endMap i A y)] = (Pi.single 0 1 : Fin 3 → ℝ) k) (l : Fin 3) :
    ∑ j, x j * angularForm (𝓡 3) (F j) (P.endMap i A y) (fun _ => e' l (P.endMap i A y)) =
      direction he' u (P.endMap i A y) l := by
  let L : TangentSpace (𝓡 3) (P.endMap i A y) →L[ℝ] ℝ := ∑ j, x j •
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
      (angularForm (𝓡 3) (F j) (P.endMap i A y))
  have hL : ∀ v, L v = ∑ j, x j * angularForm (𝓡 3) (F j) (P.endMap i A y) (fun _ => v) :=
    fun v => (sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => rfl)
  refine (hL _).symm.trans ((hflat.apply_frame hyU L (c := Pi.single 0 1) (fun k => ?_) l).trans ?_)
  · refine (hL _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans (hF k))
    refine congrArg (x j * ·) ?_
    congr 1
    funext m
    fin_cases m
    rfl
  · have h2 := hflat.direction_two _ hyU
    fin_cases l <;> simp [Fin.sum_univ_three, axisTurn, h2]

/-- The part of the ends above a height is closed among those above a lower one. -/
theorem isClosed_height {τ : P.carrier → ℝ}
    (hτe : ∀ i (p : Torus × ℝ), -(1 / 2) ≤ p.2 → τ (P.torusEnd i p) = p.2) :
    IsClosed ({x | ∃ i p, -(1 / 8) < p.2 ∧ P.torusEnd i p = x} ∩ τ ⁻¹' Ici (-(1 / 16))) := by
  have h : {x | ∃ i p, -(1 / 8) < p.2 ∧ P.torusEnd i p = x} ∩ τ ⁻¹' Ici (-(1 / 16)) =
      ⋃ i, P.torusEnd i '' {p | -(1 / 16) ≤ p.2} := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨i, p, hp, rfl⟩, hz⟩
      rw [mem_preimage, hτe i p (by linarith)] at hz
      exact ⟨i, p, hz, rfl⟩
    · rintro ⟨i, p, hp, rfl⟩
      have hp' : -(1 / 16) ≤ p.2 := hp
      exact ⟨⟨i, p, by linarith, rfl⟩, by rw [mem_preimage, hτe i p (by linarith)]; exact hp'⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun i => P.isClosed_image_torusEnd_of_le i
    (isClosed_Ici.preimage continuous_snd) fun _ hp => hp

variable (P)

/-- **Data on a piece with ends in given coordinates**, all but regularity. -/
theorem exists_preData_of_endCoord (hP : P.numEnds ≠ 0)
    {e : Fin 3 → P.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {n : ℕ} {b : Basis (Fin n) ℤ P.H} {x : Fin n → ℝ}
    {C : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hC : ∀ i, P.IsPeriodCoord he b x i (C i)) {r : ℝ} (hr : 0 < r) :
    ∃ d : P.PreData b, d.periods = x ∧ d.strength = r ∧ d.endCoord = C := by
  obtain ⟨F, a, a', hF, hw, hval, hmon, hcomb⟩ := P.exists_circleMaps b x
  obtain ⟨e', he', u, hdet, hu, hflat, hD⟩ :=
    P.exists_endFrame he (fun i => (hC i).apply_two) fun i => (hC i).det_pos
  obtain ⟨τ, hτ, hτe, hτpos⟩ := P.exists_exhaustion
  have hC2 : ∀ i y, C i y 2 = y 2 := fun i => (hC i).apply_two
  set U := {x | ∃ i p, -(1 / 8) < p.2 ∧ P.torusEnd i p = x} with hU
  have hmem : ∀ z ∈ U, ∃ i y, -(1 / 8) < y 2 ∧ P.endMap i (C i) y = z := by
    rintro _ ⟨i, p, hp, rfl⟩
    obtain ⟨w, rfl⟩ := surjective_torusCover p
    refine ⟨i, (C i).symm w, ?_, by simp [endMap, endCollar]⟩
    rw [← hC2 i ((C i).symm w), ContinuousLinearEquiv.apply_symm_apply]
    exact hp
  have hsub : {z | 0 < τ z} ⊆ U := fun z hz => by
    obtain ⟨i, p, hp, rfl⟩ := (hτpos z).1 hz
    exact ⟨i, p, by linarith, rfl⟩
  have hτy : ∀ i (y : Fin 3 → ℝ), -(1 / 2) ≤ y 2 → τ (P.endMap i (C i) y) = y 2 :=
    fun i y hy => (hτe i _ (by show _ ≤ C i y 2; rwa [hC2])).trans (hC2 i y)
  have hyU : ∀ i (y : Fin 3 → ℝ), -(1 / 8) < y 2 → P.endMap i (C i) y ∈ U := fun i y hy =>
    ⟨i, torusCover (C i y), by show _ < C i y 2; rwa [hC2], rfl⟩
  have hτ2 : ∀ z ∈ U, ∀ l, l ≠ 2 → frameDeriv e' l τ z = 0 := fun z hz l hl => by
    obtain ⟨i, y, hy, rfl⟩ := hmem z hz
    refine frameDeriv_height_eq_zero hflat (hyU i y hy) (hD i y hy) hτ ?_ hl
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with w hw
    exact hτy i w (by linarith [show -(1 / 8) < w 2 from hw])
  have hang : ∀ i (y : Fin 3 → ℝ), 0 < y 2 → ∀ j k,
      angularForm (𝓡 3) (F j) (P.endMap i (C i) y)
        (fun _ => flatField he' u k (P.endMap i (C i) y)) =
      angularForm (𝓡 3) (F j) (P.torusEnd i (torusCover (C i y)))
        ![mfderiv endModel (𝓡 3) (P.torusEnd i) (torusCover (C i y))
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (C i y) (C i (Pi.single k 1)))] :=
    fun i y hy j k => by
      rw [← hD i y (by linarith) k, P.mfderiv_endMap_apply]
      congr 1
      funext l
      fin_cases l
      rfl
  set g : ℝ → ℝ := fun t => r * Real.smoothTransition (16 * t + 1)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hg0 : ∀ t < -(1 / 16), g t = 0 := fun t ht => by
    show r * _ = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hK := isClosed_height (P := P) hτe
  refine ⟨{
    frame := e'
    isFrame := he'
    orientation_eq := fun z =>
      (orientation_eq_of_det_frameMatrix_pos _ he he' (hdet z)).trans (ho z)
    exhaustion := τ
    contMDiff_exhaustion := hτ
    exhaustion_pos_iff := hτpos
    exhaustion_torusEnd := fun i p hp => hτe i p (by linarith)
    endField := u
    isEndField := hu
    isRotatedFlatRegion := ?_
    endCoord := C
    endCoord_two := hC2
    mfderiv_endMap := fun i y hy k => hD i y (by linarith) k
    dense_periods := fun i => (hC i).dense
    circleMap := F
    contMDiff_circleMap := hF
    isWindingHom_circleMap := hw
    periods := x
    angularForm_eq := fun z hz l => ?_
    exists_angularForm_eq := fun i j => ?_
    strength := r
    strength_pos := hr
    form := fun _ => endForm he' u U τ g
    form_conjugate := fun _ _ _ => rfl
    form_eq := fun _ _ => rfl
    isSmoothForm_form := fun _ => hflat.isSmoothForm_endForm hτ.contMDiffOn hg hK hg0
    integral_form := fun _ _ hw hws =>
      hflat.integral_endForm hτ.contMDiffOn hg hK hg0 hτ2 hw hws
    chamber := fun h => absurd h hP
    finite_form := fun _ => (finite_singleton (endForm he' u U τ g)).subset
      (by rintro _ ⟨v, -, rfl⟩; rfl)
    reference := fun _ => (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)
    contMDiff_reference := contMDiff_const
    reference_spinor := fun _ _ => rfl
    reference_equation := fun z hz => ?_ }, rfl, rfl, rfl⟩
  · exact ⟨isOpen_lt continuous_const hτ.continuous, hflat.contMDiffOn_direction.mono hsub,
      fun z hz => hflat.direction_two z (hsub hz),
      fun z hz => hflat.sum_direction_sq z (hsub hz),
      fun z hz => hflat.frameDeriv_direction z (hsub hz),
      fun z hz => hflat.mlieBracket_flatField z (hsub hz)⟩
  · have hzU := hsub hz
    obtain ⟨i, p, hp, rfl⟩ := (hτpos z).1 hz
    obtain ⟨w, rfl⟩ := surjective_torusCover p
    obtain ⟨y, rfl⟩ : ∃ y, C i y = w := ⟨(C i).symm w, (C i).apply_symm_apply w⟩
    have hy : 0 < y 2 := by
      rw [← hC2 i y]
      exact hp
    refine sum_angularForm_eq_direction hflat (hyU i y (by linarith)) (fun k => ?_) l
    refine (Finset.sum_congr rfl fun j _ => ?_).trans ((hcomb i (torusCover (C i y))
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) endModel torusCover (C i y) (C i (Pi.single k 1))) hp).trans ?_)
    · rw [← P.mfderiv_endMap_apply i (C i) y, ← hD i y (by linarith) k]
      rfl
    · rw [(angularForm_torusCover _ _).1, (angularForm_torusCover _ _).2,
        (hC i).angle_eq (hval i) (Pi.single k 1)]
      fin_cases k <;> simp
  · obtain ⟨m, k, hmk⟩ := hmon i j
    refine ⟨fun l => m * C i (Pi.single l 1) 0 + k * C i (Pi.single l 1) 1, by simp [(hC i).single_two],
      fun y hy l => ?_⟩
    rw [hang i y hy j l, hmk _ _ (show 0 < C i y 2 by rwa [hC2]),
      (angularForm_torusCover _ _).1, (angularForm_torusCover _ _).2]
  · refine hflat.seibergWittenAt_reference hu.contMDiff hu.ne_zero hr.le (hsub hz) ?_
    obtain ⟨i, p, hp, rfl⟩ := (hτpos z).1 hz
    have hg1 : g (τ (P.torusEnd i p)) = r := by
      show r * _ = r
      rw [hτe i p (by linarith), Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    exact endForm_eq_frameTwoForm (hsub hz) hg1

/-- **Data on a piece with ends**, all but regularity. -/
theorem exists_preData_of_numEnds_ne_zero (hP : P.numEnds ≠ 0)
    {e : Fin 3 → P.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {n : ℕ} (b : Basis (Fin n) ℤ P.H) (x : Fin n → ℝ)
    (hx : ∀ i : Fin P.numEnds, ∃ c : integralH1 Torus,
      b.constr ℤ x (P.classMap (integralH1.map (P.torus i) c)) ≠ 0) :
    ∃ d : P.PreData b, d.periods = x := by
  choose C hC using fun i => P.exists_isPeriodCoord he b x i (hx i)
  obtain ⟨d, hd, -, -⟩ := P.exists_preData_of_endCoord hP he ho hC one_pos
  exact ⟨d, hd⟩

end SeibergWitten.TorsionSide.TorusManifold
