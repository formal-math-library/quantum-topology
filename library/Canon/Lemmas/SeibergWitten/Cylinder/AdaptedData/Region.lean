/-
The collar of an adapted frame is a region flat up to rotation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Frame
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat

/-!
# Collars of adapted frames

Let a frame be adapted to a collar by the angle `φ` and let `u` be the first coordinate field of
the collar there.  Then the direction of `u` is the angle `φ`, the turned fields are the
coordinate fields, and the collar is flat up to rotation with the height of the collar as its
coordinate across.

## Main definitions

* `SeibergWitten.Cylinder.collarHeight`: the coordinate across.

## Main results

* `SeibergWitten.Cylinder.IsAdaptedFrame.isRotatedFlatRegion`: the region.
* `SeibergWitten.Cylinder.IsAdaptedFrame.frameDeriv_collarHeight`: the coordinate across.
* `SeibergWitten.Cylinder.IsTorusCollar.isClosed_height_core`: its closed middle part.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
  {ℓ w : ℝ} {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- The turn to the direction of an angle undoes the rotation by it. -/
theorem axisTurn_mul_axisRotation (t : ℝ) :
    axisTurn ![Real.cos t, Real.sin t, 0] * axisRotation t = 1 := by
  have hcs := Real.sin_sq_add_cos_sq t
  rw [axisRotation_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisTurn, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linarith

omit [FiniteDimensional ℝ E] in
/-- Turning the rotated vectors gives the vectors. -/
theorem sum_axisTurn_smul_sum (t : ℝ) (v : Fin 3 → E) (i : Fin 3) :
    ∑ j, axisTurn ![Real.cos t, Real.sin t, 0] i j • ∑ k, axisRotation t j k • v k = v i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, axisTurn_mul_axisRotation]
  simp [Matrix.one_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A thinner collar is a collar. -/
theorem IsTorusCollar.mono (hΦ : IsTorusCollar I Φ L ℓ) (hw : w ≤ ℓ) :
    IsTorusCollar I Φ L w :=
  have h : slab w ⊆ slab ℓ := fun _ hy => lt_of_lt_of_le hy hw
  ⟨hΦ.contMDiffOn.mono h, fun y hy => hΦ.bijective_mfderiv y (h hy), hΦ.horizontal,
    fun y hy z hz => hΦ.eq_iff y (h hy) z (h hz), hΦ.exists_basis⟩

/-- The coordinate across a collar, zero off it. -/
def collarHeight (Φ : (Fin 3 → ℝ) → M) (w : ℝ) : M → ℝ :=
  collarExtend Φ w (fun _ => 0) fun y => y 2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem IsTorusCollar.collarHeight_apply (hΦ : IsTorusCollar I Φ L w) {y : Fin 3 → ℝ}
    (hy : y ∈ slab w) : collarHeight Φ w (Φ y) = y 2 :=
  hΦ.collarExtend_apply (fun z _ l hl => by simp [hΦ.horizontal l hl]) hy

/-- The coordinate across is smooth on the collar. -/
theorem IsTorusCollar.contMDiffOn_collarHeight (hΦ : IsTorusCollar I Φ L w) :
    ContMDiffOn I 𝓘(ℝ) ∞ (collarHeight Φ w) (Φ '' slab w) := by
  rintro _ ⟨y, hy, rfl⟩
  exact (hΦ.contMDiffAt_collarExtend (fun z _ l hl => by simp [hΦ.horizontal l hl])
    (fun z _ => (contDiff_apply ℝ ℝ 2).contDiffAt) hy).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The middle of the collar is closed in the manifold. -/
theorem IsTorusCollar.isClosed_height_core [T2Space M] (hΦ : IsTorusCollar I Φ L w) {c : ℝ}
    (hc : c < w) : IsClosed (Φ '' slab w ∩ collarHeight Φ w ⁻¹' Icc (-c) c) := by
  have h : Φ '' slab w ∩ collarHeight Φ w ⁻¹' Icc (-c) c = Φ '' {y | |y 2| ≤ c} := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      rw [mem_preimage, hΦ.collarHeight_apply hy] at hx
      exact ⟨y, abs_le.2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ slab w := (show |y 2| ≤ c from hy).trans_lt hc
      exact ⟨mem_image_of_mem Φ hy',
        by rw [mem_preimage, hΦ.collarHeight_apply hy']; exact abs_le.1 hy⟩
  rw [h]
  exact hΦ.isClosed_core hc

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivatives of a function along an adapted frame, in coordinates of the collar. -/
theorem IsAdaptedFrame.frameDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : IsAdaptedFrame I Φ L w e φ) (hΦ : IsTorusCollar I Φ L w) {f : M → V} {y : Fin 3 → ℝ}
    (hy : y ∈ slab w) (hf : MDifferentiableAt I 𝓘(ℝ, V) f (Φ y)) (i : Fin 3) :
    frameDeriv e i f (Φ y) =
      ∑ k, axisRotation (φ y) i k • fderiv ℝ (f ∘ Φ) y (Pi.single k 1) := by
  have hc : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, V) (f ∘ Φ) y =
      (mfderiv I 𝓘(ℝ, V) f (Φ y)).comp (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y) :=
    mfderiv_comp y hf ((hΦ.contMDiffAt hy).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  unfold frameDeriv
  have hcomb : ∀ (D : E →L[ℝ] V) (c : Fin 3 → ℝ) (v : Fin 3 → E),
      D (∑ k, c k • v k) = ∑ k, c k • D (v k) := fun D c v => by simp
  refine (congrArg (mfderiv I 𝓘(ℝ, V) f (Φ y) : E →L[ℝ] V) (h.apply_eq y hy i)).trans ?_
  refine (hcomb _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [hc]
  rfl

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- The direction of the first coordinate field. -/
theorem IsAdaptedFrame.direction_apply (h : IsAdaptedFrame I Φ L w e φ) {y : Fin 3 → ℝ}
    (hy : y ∈ slab w)
    (hu : (u (Φ y) : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single 0 1)) :
    direction he u (Φ y) = ![Real.cos (φ y), Real.sin (φ y), 0] := by
  set n : Fin 3 → ℝ := ![Real.cos (φ y), Real.sin (φ y), 0]
  set D : Fin 3 → E := fun k => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1)
  have hsum : (u (Φ y) : E) = ∑ j, n j • (e j (Φ y) : E) := by
    have h1 : ∀ j, (e j (Φ y) : E) = ∑ k, axisRotation (φ y) j k • D k := h.apply_eq y hy
    have ht : ∀ j, n j = axisTurn n 0 j := fun j => by fin_cases j <;> simp [n, axisTurn]
    exact (show (u (Φ y) : E) = D 0 from hu).trans ((sum_axisTurn_smul_sum (φ y) D 0).symm.trans
      (Finset.sum_congr rfl fun j _ => congrArg₂ (fun (c : ℝ) (v : E) => c • v) (ht j).symm
        (h1 j).symm))
  have hc : ∀ j, he.coeff j (Φ y) (u (Φ y)) = n j := fun j => by
    refine (congrArg (he.coeff j (Φ y)) hsum).trans ?_
    exact he.coeff_sum_smul (mem_univ _) n j
  have h1 : ∑ j, n j ^ 2 = 1 := by
    simp [n, Fin.sum_univ_three]
  funext j
  simp only [direction, hc, h1, Real.sqrt_one, inv_one, Pi.smul_apply, one_smul]

/-- **The collar of an adapted frame is flat up to rotation**, for a field which is the first
coordinate field there. -/
theorem IsAdaptedFrame.isRotatedFlatRegion [BoundarylessManifold I M]
    (h : IsAdaptedFrame I Φ L w e φ) (hΦ : IsTorusCollar I Φ L w)
    (hu : ∀ y ∈ slab w, (u (Φ y) : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single 0 1)) :
    IsRotatedFlatRegion he u (Φ '' slab w) := by
  have hdir : ∀ y ∈ slab w, direction he u (Φ y) = ![Real.cos (φ y), Real.sin (φ y), 0] :=
    fun y hy => h.direction_apply hy (hu y hy)
  have hper : ∀ y ∈ slab w, ∀ l ∈ L,
      (![Real.cos (φ (y + l)), Real.sin (φ (y + l)), 0] : Fin 3 → ℝ) =
        ![Real.cos (φ y), Real.sin (φ y), 0] := fun y _ l hl => by
    obtain ⟨n, hn⟩ := h.angle_period l hl
    rw [map_add, hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hsm : ContDiff ℝ ∞ fun y => (![Real.cos (φ y), Real.sin (φ y), 0] : Fin 3 → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hd : ∀ y ∈ slab w, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) (Φ y) := fun y hy => by
    refine (hΦ.contMDiffAt_collarExtend (d := fun _ => (0 : Fin 3 → ℝ)) hper
      (fun z _ => hsm.contDiffAt) hy).congr_of_eventuallyEq ?_
    filter_upwards [hΦ.isOpen_image.mem_nhds (mem_image_of_mem Φ hy)] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hdir z hz, hΦ.collarExtend_apply hper hz]
  have hflat : ∀ y ∈ slab w, ∀ i, (flatField he u i (Φ y) : E) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single i 1) := fun y hy i => by
    set D : Fin 3 → E := fun k => mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1)
    have h1 : ∀ j, (e j (Φ y) : E) = ∑ k, axisRotation (φ y) j k • D k := h.apply_eq y hy
    have h2 : (flatField he u i (Φ y) : E) =
        ∑ j, axisTurn ![Real.cos (φ y), Real.sin (φ y), 0] i j • (e j (Φ y) : E) := by
      simp only [flatField, hdir y hy]
    refine h2.trans ?_
    exact (Finset.sum_congr rfl fun j _ => congrArg (fun v : E => axisTurn _ i j • v) (h1 j)).trans
      (sum_axisTurn_smul_sum (φ y) D i)
  refine ⟨hΦ.isOpen_image, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hd y hy).contMDiffWithinAt
  · rintro _ ⟨y, hy, rfl⟩
    simp [hdir y hy]
  · rintro _ ⟨y, hy, rfl⟩
    simp [hdir y hy, Fin.sum_univ_three]
  · rintro _ ⟨y, hy, rfl⟩
    rw [h.frameDeriv_apply hΦ hy ((hd y hy).mdifferentiableAt (by simp))]
    have hev : direction he u ∘ Φ =ᶠ[𝓝 y] fun z => ![Real.cos (φ z), Real.sin (φ z), 0] := by
      filter_upwards [(isOpen_slab w).mem_nhds hy] with z hz using hdir z hz
    have h0 : fderiv ℝ (fun z => (![Real.cos (φ z), Real.sin (φ z), 0] : Fin 3 → ℝ)) y
        (Pi.single 2 1) = 0 := by
      funext i
      have hi : fderiv ℝ (fun z => (![Real.cos (φ z), Real.sin (φ z), 0] : Fin 3 → ℝ) i) y
          (Pi.single 2 1) = 0 := by
        fin_cases i <;> simp [fderiv_cos, fderiv_sin, φ.differentiableAt, h.angle_across]
      rw [fderiv_apply ((hsm.differentiable (by simp)) y)] at hi
      exact hi
    simp [hev.fderiv_eq, Fin.sum_univ_three, axisRotation_eq, h0]
  · rintro _ ⟨y, hy, rfl⟩ i j
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hgen : ∀ T : (Fin 3 → ℝ) →L[ℝ] E, Function.Bijective T → T.IsInvertible := fun T hT =>
      ⟨(LinearEquiv.ofBijective (T : (Fin 3 → ℝ) →ₗ[ℝ] E) hT).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun _ => rfl⟩
    have hinv : ∀ z ∈ slab w, (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ z).IsInvertible := fun z hz =>
      hgen _ (hΦ.bijective_mfderiv z hz)
    have hpull : ∀ m, VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) I Φ (flatField he u m) =ᶠ[𝓝 y]
        stdFrame m := fun m => by
      filter_upwards [(isOpen_slab w).mem_nhds hy] with z hz
      rw [VectorField.mpullback_apply]
      refine (congrArg _ (hflat z hz m)).trans ?_
      exact ((hinv z hz).inverse_apply_self _).trans (by
        simp [stdFrame, diagFrame_apply]
        rfl)
    have hdf : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun x => (⟨x, flatField he u m x⟩ : TangentBundle I M)) (Φ y) := fun m => by
      have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
          (fun x => (⟨x, flatField he u m x⟩ : TangentBundle I M)) (Φ '' slab w) :=
        ContMDiffOn.sum_section fun k _ => by
          refine ContMDiffOn.smul_section ?_ ((he.contMDiffOn k).mono (subset_univ _))
          rintro _ ⟨z, hz, rfl⟩
          have hc : ∀ q, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => direction he u x q) (Φ z) :=
            contMDiffAt_pi_space.1 (hd z hz)
          refine ContMDiffAt.contMDiffWithinAt ?_
          fin_cases m <;> fin_cases k <;> simp [axisTurn] <;>
            first | exact contMDiffAt_const | exact hc _ | exact (hc _).neg
      exact (hs.contMDiffAt (hΦ.isOpen_image.mem_nhds (mem_image_of_mem Φ hy))).mdifferentiableAt
        (by simp)
    have : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have hb := VectorField.mpullback_mlieBracket (hdf i) (hdf j) (hΦ.contMDiffAt hy)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [(hpull i).mlieBracket_vectorField_eq (hpull j), VectorField.mpullback_apply,
      mlieBracket_stdFrame] at hb
    have h2 := congrArg (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y) hb
    rw [map_zero, (hinv y hy).self_apply_inverse] at h2
    exact h2

/-- **The coordinate across** is moved at unit speed by the last field alone. -/
theorem IsAdaptedFrame.frameDeriv_collarHeight (h : IsAdaptedFrame I Φ L w e φ)
    (hΦ : IsTorusCollar I Φ L w) {x : M} (hx : x ∈ Φ '' slab w) (i : Fin 3) :
    frameDeriv e i (collarHeight Φ w) x = (Pi.single 2 1 : Fin 3 → ℝ) i := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [h.frameDeriv_apply hΦ hy
    ((hΦ.contMDiffOn_collarHeight.contMDiffAt (hΦ.isOpen_image.mem_nhds
      (mem_image_of_mem Φ hy))).mdifferentiableAt (by simp))]
  have hev : collarHeight Φ w ∘ Φ =ᶠ[𝓝 y] fun z => z 2 := by
    filter_upwards [(isOpen_slab w).mem_nhds hy] with z hz using hΦ.collarHeight_apply hz
  have hp : ∀ v : Fin 3 → ℝ, fderiv ℝ (fun z : Fin 3 → ℝ => z 2) y v = v 2 := fun v => by
    rw [(hasFDerivAt_apply 2 y).fderiv]
    rfl
  simp only [hev.fderiv_eq, hp, smul_eq_mul, axisRotation_eq, Fin.sum_univ_three]
  fin_cases i <;> simp

end SeibergWitten.Cylinder
