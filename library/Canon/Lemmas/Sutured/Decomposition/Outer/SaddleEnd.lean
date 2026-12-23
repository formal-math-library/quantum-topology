/-
The index at a crossing of a trajectory close to its saddle of index one.
-/
import Canon.Lemmas.SingularHomology.MapZeroSign
import Canon.Lemmas.Sutured.Decomposition.Outer.Coordinates
import Canon.Lemmas.Sutured.Decomposition.Outer.SaddleChart

/-!
# The end at a saddle

Let a trajectory leave a saddle of index one along a ray of the unstable plane and let a field
agree with `w` outside a small neighbourhood of the trajectory.  Where the trajectory crosses a
level of the height close to the saddle, the points at which the field is opposite to `w` have
index `-1`: slid beyond the saddle, the level carries one of them, where the field is `w`.

## Main results

* `Sutured.Outer.exists_nhd_oppositeIndex_saddle`.
-/

open Module Set Filter Bundle Metric AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace Sutured.Outer

/-- The model space of a three-manifold. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The covector of the unit vector `θ` of the unstable plane. -/
def axisCovector (θ : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  θ 1 • ContinuousLinearMap.proj 1 + θ 2 • ContinuousLinearMap.proj 2

/-- The value of the covector of `θ`. -/
theorem axisCovector_apply (θ v : Fin 3 → ℝ) : axisCovector θ v = θ 1 * v 1 + θ 2 * v 2 :=
  rfl

/-- The covector of `θ` has the same value on a vector and on its image under the saddle. -/
theorem axisCovector_saddle (θ v : Fin 3 → ℝ) :
    axisCovector θ (saddle v) = axisCovector θ v := by
  simp [axisCovector_apply, saddle]

/-- The saddle as a linear map. -/
def saddleMap : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal ![(-1 : ℝ), 1, 1]))

/-- The value of the saddle as a linear map. -/
theorem saddleMap_apply (v : Fin 3 → ℝ) : saddleMap v = saddle v := by
  funext i
  show (Matrix.diagonal ![(-1 : ℝ), 1, 1]).mulVec v i = _
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [saddle]

/-- The saddle of index one has determinant `-1`. -/
theorem det_saddleMap : saddleMap.det = -1 := by
  show LinearMap.det (Matrix.toLin' (Matrix.diagonal ![(-1 : ℝ), 1, 1])) = -1
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {a : M}
  {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {R σ : ℝ} {B : Set M}

/-- The coordinates of a saddle box. -/
def saddleCoordinates (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) (a : M) (σ : ℝ)
    (q : M) : TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ :=
  σ • (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q :
    TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ)

omit [T2Space M] [CompactSpace M] in
/-- In a saddle box the field reads as the saddle up to the sign. -/
theorem readField_saddle (hB : IsSaddleBox o w a e R σ B) {q : M} (hq : q ∈ e.source) :
    readField (saddleCoordinates e a σ) w q = σ • saddle (centredChart e a q) :=
  congrArg (σ • ·) (hB.field_eq q hq)

omit [CompactSpace M] in
/-- **The end of the slide.**  On an open set where the coordinates are `-δ θ` at one point and
`u = w`, the index of the opposite points on the level `ρ = -δ` is `-1`. -/
theorem oppositeIndex_saddle_past (hB : IsSaddleBox o w a e R σ B) {θ : Fin 3 → ℝ} (hθ0 : θ 0 = 0)
    (hθ : θ 1 ^ 2 + θ 2 ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ) {W : Set M} (hW : IsOpen W) (hWB : W ⊆ B)
    {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hu : ∀ q ∈ W, u q = w q) {q₀ : M} (hq₀ : q₀ ∈ W)
    (hx₀ : centredChart e a q₀ = (-δ) • θ) :
    oppositeIndex finrank_euclideanSpace_fin o W
      (fun q => axisCovector θ (centredChart e a q) + δ) (fun _ => σ • θ)
      (readField (saddleCoordinates e a σ) u) (fun _ => σ • axisCovector θ) = -1 := by
  set x := centredChart e a
  have hσ2 : σ * σ = 1 := by rcases hB.sign with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hB.sign with h | h <;> rw [h] <;> norm_num
  have hθθ : axisCovector θ θ = 1 := by rw [axisCovector_apply]; linarith [hθ]
  have hBsrc : B ⊆ e.source := by rw [hB.eq]; exact inter_subset_left
  -- the map in coordinates
  let A : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v => σ • (δ • θ + saddleMap v)
  let g : M → Fin 3 → ℝ := A ∘ x
  have hxc : ContinuousOn x W :=
    hB.contMDiffOn.continuousOn.mono (hWB.trans hBsrc)
  have hAc : Continuous A := (continuous_const.add saddleMap.continuous).const_smul σ
  have hsc : ∀ v : Fin 3 → ℝ, (σ • axisCovector θ) (σ • v) = axisCovector θ v := fun v => by
    show σ • axisCovector θ (σ • v) = _
    rw [map_smul, smul_smul, hσ2, one_smul]
  have hread : ∀ q ∈ W, readField (saddleCoordinates e a σ) u q = σ • saddle (x q) :=
    fun q hq => by
      rw [← readField_saddle hB (hBsrc (hWB hq)), readField, hu q hq, readField]
  have hval : ∀ q ∈ W, (σ • axisCovector θ) (readField (saddleCoordinates e a σ) u q) =
      axisCovector θ (x q) := fun q hq => by rw [hread q hq, hsc, axisCovector_saddle]
  have hdom : oppositeDomain W (readField (saddleCoordinates e a σ) u)
      (fun _ => σ • axisCovector θ) = W ∩ (fun q => axisCovector θ (x q)) ⁻¹' Iio 0 := by
    ext q
    simp only [oppositeDomain, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iio]
    exact and_congr_right fun hq => by rw [hval q hq]
  set W₁ : Set M := W ∩ (fun q => axisCovector θ (x q)) ⁻¹' Iio 0
  have hW₁ : IsOpen W₁ :=
    ((axisCovector θ).continuous.comp_continuousOn hxc).isOpen_inter_preimage hW isOpen_Iio
  have hmap : EqOn (oppositeMap (fun q => axisCovector θ (x q) + δ) (fun _ => σ • θ)
      (readField (saddleCoordinates e a σ) u) fun _ => σ • axisCovector θ) g W₁ := fun q hq => by
    show (axisCovector θ (x q) + δ) • σ • θ + (readField (saddleCoordinates e a σ) u q -
      ((σ • axisCovector θ) (readField (saddleCoordinates e a σ) u q) /
        (σ • axisCovector θ) (σ • θ)) • σ • θ) = σ • (δ • θ + saddleMap (x q))
    rw [hval q hq.1, hsc, hθθ, div_one, hread q hq.1, saddleMap_apply]
    module
  have hzero : W₁ ∩ g ⁻¹' {0} = {q₀} := by
    ext q
    constructor
    · rintro ⟨hq, h0⟩
      have h1 : δ • θ + saddleMap (x q) = 0 := (smul_eq_zero.1 h0).resolve_left hσ0
      have hx : x q = (-δ) • θ := funext fun i => by
        have := congrFun h1 i
        rw [saddleMap_apply] at this
        fin_cases i <;> simp [saddle, hθ0] at this ⊢ <;> linarith
      exact hB.injOn (hBsrc (hWB hq.1)) (hBsrc (hWB hq₀)) (hx.trans hx₀.symm)
    · rintro rfl
      refine ⟨⟨hq₀, ?_⟩, ?_⟩
      · show axisCovector θ (x q) < 0
        rw [show x q = (-δ) • θ from hx₀, map_smul, hθθ, smul_eq_mul]
        linarith
      · show σ • (δ • θ + saddleMap (x q)) = 0
        rw [show x q = (-δ) • θ from hx₀, saddleMap_apply,
          show δ • θ + saddle ((-δ) • θ) = 0 from funext fun i => by
            fin_cases i <;> simp [saddle, hθ0], smul_zero]
  rw [oppositeIndex, hdom]
  have hgc : ContinuousOn g W₁ := (hAc.comp_continuousOn hxc).mono inter_subset_left
  rw [zeroIndexOn_congr _ o hmap]
  -- the derivative at the zero
  have hq₀B := hWB hq₀
  obtain ⟨P, hP, hPv⟩ := hB.isPositiveCoordinates.2.2 q₀ hq₀B
  let D : E3 →L[ℝ] Fin 3 → ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) x q₀
  have hx' : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) x q₀ D :=
    ((hB.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hBsrc hq₀B))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hA : HasFDerivAt A (σ • saddleMap) (x q₀) :=
    (saddleMap.hasFDerivAt.const_add (δ • θ)).const_smul σ
  have hg' := hA.hasMFDerivAt.comp q₀ hx'
  have hint := hB.isInteriorPoint q₀ (subset_closure hq₀B)
  have hL : HasFDerivAt (g ∘ (extChartAt (𝓡∂ 3) q₀).symm) ((σ • saddleMap).comp D)
      (extChartAt (𝓡∂ 3) q₀ q₀) := by
    have h1 := hg'.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hint)
    exact h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [writtenInExtChartAt, g]; rfl)
  have hcomp : ((σ • saddleMap).comp D).comp (P : (Fin 3 → ℝ) →L[ℝ] E3) = saddleMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : σ • D (P v) = v := hPv v
    show σ • saddleMap (D (P v)) = saddleMap v
    rw [← map_smul, h1]
  rw [zeroIndexOn_eq_sign _ o hW₁ hgc hint hzero hL P hP (by rw [hcomp, det_saddleMap]; norm_num),
    hcomp, det_saddleMap, sign_neg (by norm_num)]
  rfl

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- Points of the box with small coordinates lie below a height above that of the saddle. -/
theorem exists_low_ball {f : M → ℝ} (hf : Continuous f) {b : ℝ}
    (hB : IsCompact (closure B) ∧ closure B ⊆ e.source ∧ IsOpen B ∧ a ∈ B)
    (hinj : InjOn (centredChart e a) e.source) (hxc : ContinuousOn (centredChart e a) e.source)
    (hfa : f a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ B, ‖centredChart e a q‖ < ε → f q < b := by
  obtain ⟨hBc, hBs, hBo, haB⟩ := hB
  set x := centredChart e a with hxdef
  have hxa : x a = 0 := by simp [hxdef, centredChart]
  set K₀ : Set M := closure B \ (B ∩ {q | f q < b})
  have hK₀ : IsCompact K₀ :=
    hBc.diff (hBo.inter (isOpen_lt hf continuous_const))
  have h0 : (0 : Fin 3 → ℝ) ∉ x '' K₀ := by
    rintro ⟨q, hq, hq0⟩
    have hqa : q = a :=
      hinj (hBs hq.1) (hBs (subset_closure haB)) (hq0.trans hxa.symm)
    exact hq.2 (hqa ▸ ⟨haB, hfa⟩)
  obtain ⟨ε, hε, hεK⟩ := Metric.isOpen_iff.1
    (hK₀.image_of_continuousOn (hxc.mono (sdiff_subset.trans hBs))
      ).isClosed.isOpen_compl 0 h0
  refine ⟨ε, hε, fun q hq hn => by_contra fun h => ?_⟩
  exact hεK (mem_ball_zero_iff.2 hn) ⟨q, ⟨subset_closure hq, fun h' => h h'.2⟩, rfl⟩

/-- **Turning to the axis.**  In a small neighbourhood of the crossing the level of `f` and the
field become the level and the vector of the axis `θ`. -/
theorem exists_nhd_oppositeIndex_axis (hB : IsSaddleBox o w a e R σ B) {θ : Fin 3 → ℝ}
    (hθ0 : θ 0 = 0) (hθ : θ 1 ^ 2 + θ 2 ^ 2 = 1) {C : Set M} (hC : IsClosed C) {c : ℝ → M}
    {r : ℝ → ℝ} {T T' : ℝ} (hT : T < T')
    (hray : ∀ τ ≤ T', c τ ∈ B ∧ centredChart e a (c τ) = r τ • θ) (hr : ∀ τ ≤ T', 0 < r τ)
    (hrmono : StrictMonoOn r (Iic T')) {f : M → ℝ} (hf : Continuous f)
    (hfmono : StrictMonoOn (f ∘ c) (Iic T'))
    (hbelow : ∀ q ∈ C ∩ B, f q ≤ f (c T') → q = a ∨ ∃ τ ≤ T', c τ = q)
    {df : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ}
    (hdf : ContinuousOn (fun p : TangentBundle (𝓡∂ 3) M => df p.1 p.2) (TotalSpace.proj ⁻¹' B))
    (hdfw : ∀ q ∈ B, q ≠ a → 0 < df q (w q))
    (hwc : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) {U : Set M}
    (hU : U ∈ 𝓝 (c T)) :
    ∃ W : Set M, IsOpen W ∧ c T ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧ closure W ⊆ B \ {a} ∧
      ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧
        ∀ u, IsModificationOn B G₀ (readField (saddleCoordinates e a σ) w) u →
          oppositeIndex finrank_euclideanSpace_fin o W (fun q => f q - f (c T))
            (readField (saddleCoordinates e a σ) w) u
            (readCovector (saddleCoordinates e a σ) df) =
          oppositeIndex finrank_euclideanSpace_fin o W
            (fun q => axisCovector θ (centredChart e a q) - r T) (fun _ => σ • θ) u
            (fun _ => σ • axisCovector θ) := by
  set x := centredChart e a with hxdef
  set L := saddleCoordinates e a σ with hLdef
  have hL : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o B L :=
    hB.isPositiveCoordinates
  have hσ2 : σ * σ = 1 := by rcases hB.sign with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hB.sign with h | h <;> rw [h] <;> norm_num
  have hθθ : axisCovector θ θ = 1 := by rw [axisCovector_apply]; linarith [hθ]
  have hθn : ‖θ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hθ]
    match i with
    | 0 => rw [hθ0]; nlinarith [sq_nonneg (θ 1), sq_nonneg (θ 2)]
    | 1 => exact le_add_of_nonneg_right (sq_nonneg _)
    | 2 => exact le_add_of_nonneg_left (sq_nonneg _)
  have hsc : ∀ v : Fin 3 → ℝ, (σ • axisCovector θ) (σ • v) = axisCovector θ v := fun v => by
    show σ • axisCovector θ (σ • v) = _
    rw [map_smul, smul_smul, hσ2, one_smul]
  have hsrc : B ⊆ e.source := by rw [hB.eq]; exact inter_subset_left
  have hxa : x a = 0 := by simp [hxdef, centredChart]
  have hxc : ContinuousOn x e.source := hB.contMDiffOn.continuousOn
  set ρ : M → ℝ := fun q => axisCovector θ (x q) with hρdef
  have hρc : ContinuousOn ρ e.source := (axisCovector θ).continuous.comp_continuousOn hxc
  have hρr : ∀ τ ≤ T', ρ (c τ) = r τ := fun τ hτ => by
    simp [hρdef, (hray τ hτ).2, hθθ]
  have hρa : ρ a = 0 := by simp [hρdef, hxa]
  have hTle : T ≤ T' := hT.le
  have hrT : 0 < r T := hr T hTle
  -- the points of `C` below the height of `c T'`
  have hlow : ∀ q ∈ C ∩ B, f q ≤ f (c T') → ρ q = r T → q = c T := fun q hq hfq hρq => by
    rcases hbelow q hq hfq with rfl | ⟨τ, hτ, rfl⟩
    · rw [hρa] at hρq
      exact absurd hρq hrT.ne
    · rw [hρr τ hτ] at hρq
      rw [hrmono.injOn hτ hTle hρq]
  -- the read field
  set wh := readField L w with hwh
  have hwc' : ContinuousOn wh B := continuousOn_readField hL hwc.continuousOn
  have hwx : ∀ q ∈ B, wh q = σ • saddle (x q) := fun q hq => readField_saddle hB (hsrc hq)
  have hwρ : ∀ q ∈ B, (σ • axisCovector θ) (wh q) = ρ q := fun q hq => by
    rw [hwx q hq, hsc, axisCovector_saddle]
  set ℓf := readCovector L df with hℓf
  have hℓfc : ContinuousOn ℓf B := continuousOn_readCovector hL hdf
  have hℓfw : ∀ q ∈ B, q ≠ a → 0 < ℓf q (wh q) := fun q hq hqa => by
    rw [hℓf, hwh, readField, readCovector_apply hL hq]
    exact hdfw q hq hqa
  set V₁ : Set M := B ∩ ρ ⁻¹' Ioi 0 with hV₁def
  have hV₁ : IsOpen V₁ := (hρc.mono hsrc).isOpen_inter_preimage hB.isOpen isOpen_Ioi
  have hV₁a : ∀ q ∈ V₁, q ≠ a := fun q hq h => by
    have h1 : 0 < ρ q := hq.2
    rw [h, hρa] at h1
    exact lt_irrefl _ h1
  have hcTV₁ : c T ∈ V₁ := ⟨(hray T hTle).1, by show 0 < ρ (c T); rwa [hρr T hTle]⟩
  obtain ⟨N, hN, hNsub, hNc⟩ := local_compact_nhds (inter_mem (inter_mem (hV₁.mem_nhds hcTV₁) hU)
    ((isOpen_lt hf continuous_const).mem_nhds (hfmono hTle self_mem_Iic hT :
      f (c T) < f (c T'))))
  set W : Set M := interior N with hWdef
  have hcTW : c T ∈ W := mem_interior_iff_mem_nhds.2 hN
  have hclW : closure W ⊆ N := closure_minimal interior_subset hNc.isClosed
  have hclWV : closure W ⊆ V₁ := fun q hq => (hNsub (hclW hq)).1.1
  have hWc : IsCompact (closure W) := hNc.of_isClosed_subset isClosed_closure hclW
  have hWi : ∀ q ∈ closure W, (𝓡∂ 3).IsInteriorPoint q := fun q hq =>
    hB.isInteriorPoint q (subset_closure (hclWV hq).1)
  have hm : ∀ {Y : Type} [TopologicalSpace Y] {F : M → Y}, ContinuousOn F B →
      ContinuousOn (fun p : ℝ × M => F p.2) (univ ×ˢ V₁) := fun hF =>
    hF.comp continuousOn_snd fun p hp => hp.2.1
  obtain ⟨G₁, hG₁, hCG₁, hu₁⟩ := exists_nhd_oppositeIndex_eq (I := 𝓡∂ 3) (C := C) (V := V₁)
    (W := W) (w := wh) finrank_euclideanSpace_fin o hC
    (Ψ := fun p => (1 - p.1) * (f p.2 - f (c T)) + p.1 * (ρ p.2 - r T))
    (N := fun p => wh p.2) (L := fun p => (1 - p.1) • ℓf p.2 + p.1 • (σ • axisCovector θ))
    (((continuousOn_const.sub continuousOn_fst).mul
        (hm ((hf.continuousOn.sub continuousOn_const)))).add
      (continuousOn_fst.mul (hm ((hρc.mono hsrc).sub continuousOn_const))))
    (hm hwc')
    (((continuousOn_const.sub continuousOn_fst).smul (hm hℓfc)).add
      (continuousOn_fst.smul continuousOn_const))
    (fun s hs q hq => by
      have hq1 := hclWV (subset_closure hq)
      have h1 := hℓfw q hq1.1 (hV₁a q hq1)
      have h2 : 0 < (σ • axisCovector θ) (wh q) := (hwρ q hq1.1).symm ▸ hq1.2
      have h3 : 0 < ((1 - s) • ℓf q + s • (σ • axisCovector θ)) (wh q) := by
        show 0 < (1 - s) * ℓf q (wh q) + s * (σ • axisCovector θ) (wh q)
        rcases hs.1.eq_or_lt with rfl | hs0
        · simpa using h1
        · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) h1.le, mul_pos hs0 h2]
      exact ⟨h3, h3⟩)
    isOpen_interior hWc hclWV hWi fun s hs q hqC hq h0 => by
      have hfq : f q ≤ f (c T') := le_of_lt (show f q < f (c T') from (hNsub (hclW hq)).2)
      rcases hbelow q ⟨hqC, (hclWV hq).1⟩ hfq with rfl | ⟨τ, hτ, rfl⟩
      · exact absurd rfl (hV₁a _ (hclWV hq))
      · suffices τ = T by rw [this]; exact hcTW
        have h0' : (1 - s) * (f (c τ) - f (c T)) + s * (ρ (c τ) - r T) = 0 := h0
        rw [hρr τ hτ] at h0'
        rcases lt_trichotomy τ T with h | h | h
        · exfalso
          have a1 : f (c τ) < f (c T) := hfmono hτ hTle h
          have a2 := hrmono hτ hTle h
          rcases hs.1.eq_or_lt with rfl | hs0
          · linarith
          · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 a1.le)]
        · exact h
        · exfalso
          have a1 : f (c T) < f (c τ) := hfmono hTle hτ h
          have a2 := hrmono hTle hτ h
          rcases hs.1.eq_or_lt with rfl | hs0
          · linarith
          · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 a1.le)]
  obtain ⟨G₂, hG₂, hCG₂, hu₂⟩ := exists_nhd_oppositeIndex_eq (I := 𝓡∂ 3) (C := C) (V := V₁)
    (W := W) (w := wh) finrank_euclideanSpace_fin o hC
    (Ψ := fun p => ρ p.2 - r T) (N := fun p => (1 - p.1) • wh p.2 + p.1 • σ • θ)
    (L := fun _ => σ • axisCovector θ)
    (hm ((hρc.mono hsrc).sub continuousOn_const))
    (((continuousOn_const.sub continuousOn_fst).smul (hm hwc')).add
      (continuousOn_fst.smul continuousOn_const))
    continuousOn_const
    (fun s hs q hq => by
      have hq1 := hclWV (subset_closure hq)
      have h2 : 0 < (σ • axisCovector θ) (wh q) := (hwρ q hq1.1).symm ▸ hq1.2
      refine ⟨?_, h2⟩
      show 0 < (σ • axisCovector θ) ((1 - s) • wh q + s • σ • θ)
      rw [map_add, map_smul, map_smul, hsc, hθθ, smul_eq_mul, smul_eq_mul]
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using h2
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) h2.le])
    isOpen_interior hWc hclWV hWi fun s hs q hqC hq h0 => by
      rw [hlow q ⟨hqC, (hclWV hq).1⟩
        (le_of_lt (show f q < f (c T') from (hNsub (hclW hq)).2)) (sub_eq_zero.1 h0)]
      exact hcTW
  refine ⟨W, isOpen_interior, hcTW, fun q hq => (hNsub (interior_subset hq)).1.2, hWc,
    fun q hq => ⟨(hclWV hq).1, hV₁a q (hclWV hq)⟩, G₁ ∩ G₂, hG₁.inter hG₂,
    subset_inter hCG₁ hCG₂, fun uh hu => ?_⟩
  have e1 := hu₁ uh (hu.mono inter_subset_left inter_subset_left)
  have e2 := hu₂ uh (hu.mono inter_subset_left inter_subset_right)
  simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_self, zero_add]
    at e1 e2
  exact e1.trans e2

/-- **The slide beyond the saddle.**  On a small open set about the crossing the index for the
axis `θ` is `-1`. -/
theorem exists_nhd_oppositeIndex_slide (hB : IsSaddleBox o w a e R σ B) {θ : Fin 3 → ℝ}
    (hθ0 : θ 0 = 0) (hθ : θ 1 ^ 2 + θ 2 ^ 2 = 1) {C : Set M} (hC : IsClosed C) {c : ℝ → M}
    {r : ℝ → ℝ} {T T' : ℝ} (hT : T < T')
    (hray : ∀ τ ≤ T', c τ ∈ B ∧ centredChart e a (c τ) = r τ • θ) (hr : ∀ τ ≤ T', 0 < r τ)
    (hrmono : StrictMonoOn r (Iic T')) {f : M → ℝ} (hf : Continuous f)
    (hfmono : StrictMonoOn (f ∘ c) (Iic T'))
    (hbelow : ∀ q ∈ C ∩ B, f q ≤ f (c T') → q = a ∨ ∃ τ ≤ T', c τ = q)
    (hfa : f a < f (c T'))
    (hwc : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :
    ∃ Wa : Set M, IsOpen Wa ∧ c T ∈ Wa ∧ ∀ W, IsOpen W → c T ∈ W → W ⊆ Wa →
      ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
        oppositeIndex finrank_euclideanSpace_fin o W
          (fun q => axisCovector θ (centredChart e a q) - r T) (fun _ => σ • θ)
          (readField (saddleCoordinates e a σ) u) (fun _ => σ • axisCovector θ) = -1 := by
  set x := centredChart e a with hxdef
  set L := saddleCoordinates e a σ with hLdef
  have hL : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o B L :=
    hB.isPositiveCoordinates
  have hσ2 : σ * σ = 1 := by rcases hB.sign with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hB.sign with h | h <;> rw [h] <;> norm_num
  have hθθ : axisCovector θ θ = 1 := by rw [axisCovector_apply]; linarith [hθ]
  have hθn : ‖θ‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hθ]
    match i with
    | 0 => rw [hθ0]; nlinarith [sq_nonneg (θ 1), sq_nonneg (θ 2)]
    | 1 => exact le_add_of_nonneg_right (sq_nonneg _)
    | 2 => exact le_add_of_nonneg_left (sq_nonneg _)
  have hsc : ∀ v : Fin 3 → ℝ, (σ • axisCovector θ) (σ • v) = axisCovector θ v := fun v => by
    show σ • axisCovector θ (σ • v) = _
    rw [map_smul, smul_smul, hσ2, one_smul]
  have hsrc : B ⊆ e.source := by rw [hB.eq]; exact inter_subset_left
  have hxa : x a = 0 := by simp [hxdef, centredChart]
  have hxc : ContinuousOn x e.source := hB.contMDiffOn.continuousOn
  set ρ : M → ℝ := fun q => axisCovector θ (x q) with hρdef
  have hρc : ContinuousOn ρ e.source := (axisCovector θ).continuous.comp_continuousOn hxc
  have hρr : ∀ τ ≤ T', ρ (c τ) = r τ := fun τ hτ => by
    simp [hρdef, (hray τ hτ).2, hθθ]
  have hρa : ρ a = 0 := by simp [hρdef, hxa]
  have hTle : T ≤ T' := hT.le
  have hrT : 0 < r T := hr T hTle
  -- the points of `C` below the height of `c T'`
  have hlow : ∀ q ∈ C ∩ B, f q ≤ f (c T') → ρ q = r T → q = c T := fun q hq hfq hρq => by
    rcases hbelow q hq hfq with rfl | ⟨τ, hτ, rfl⟩
    · rw [hρa] at hρq
      exact absurd hρq hrT.ne
    · rw [hρr τ hτ] at hρq
      rw [hrmono.injOn hτ hTle hρq]
  -- the read field
  set wh := readField L w with hwh
  have hwc' : ContinuousOn wh B := continuousOn_readField hL hwc.continuousOn
  have hwx : ∀ q ∈ B, wh q = σ • saddle (x q) := fun q hq => readField_saddle hB (hsrc hq)
  have hwρ : ∀ q ∈ B, (σ • axisCovector θ) (wh q) = ρ q := fun q hq => by
    rw [hwx q hq, hsc, axisCovector_saddle]
  obtain ⟨ε, hε, hεlow⟩ := exists_low_ball hf
    ⟨hB.isCompact_closure, hB.closure_subset, hB.isOpen, hB.mem⟩ hB.injOn hxc hfa
  set δ : ℝ := min ε R / 2 with hδdef
  have hδ : 0 < δ := by
    have := hB.pos
    positivity
  have hδε : δ < ε := by linarith [min_le_left ε R]
  have hδR : δ < R := by linarith [min_le_right ε R, hB.pos]
  have hBR : ∀ q ∈ B, ‖x q‖ < R := fun q hq => by
    rw [hB.eq] at hq
    exact mem_ball_zero_iff.1 hq.2
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖t • θ‖ ≤ t := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht hθn
  have hcTR : ‖r T • θ‖ < R := (hray T hTle).2 ▸ hBR _ (hray T hTle).1
  set R' : ℝ := (max ‖r T • θ‖ δ + R) / 2 with hR'def
  have hR'R : R' < R := by linarith [max_lt hcTR hδR]
  have hTR' : ‖r T • θ‖ < R' := by linarith [le_max_left ‖r T • θ‖ δ, max_lt hcTR hδR]
  have hδR' : δ < R' := by linarith [le_max_right ‖r T • θ‖ δ, max_lt hcTR hδR]
  -- the domain of the slide
  set Wa : Set M := B ∩ {q | ‖x q‖ < R'} ∩ {q | f q < f (c T')} with hWadef
  have hWa : IsOpen Wa :=
    ((hxc.mono hsrc).norm.isOpen_inter_preimage hB.isOpen isOpen_Iio).inter
      (isOpen_lt hf continuous_const)
  have hclWa : closure Wa ⊆ B ∩ {q | f q ≤ f (c T')} := fun q hq => by
    have hqB : q ∈ closure B := closure_mono (inter_subset_left.trans inter_subset_left) hq
    have hqs := hB.closure_subset hqB
    refine ⟨?_, closure_minimal (fun z hz => le_of_lt (show f z < f (c T') from hz.2))
      (isClosed_le hf continuous_const) hq⟩
    have h1 : ‖x q‖ ∈ closure ((fun z => ‖x z‖) '' Wa) :=
      (((hxc q hqs).norm).mono (inter_subset_left.trans (inter_subset_left.trans hsrc))
        ).mem_closure_image hq
    have h2 : ‖x q‖ ≤ R' := closure_minimal (s := (fun z => ‖x z‖) '' Wa) (t := Iic R')
      (image_subset_iff.2 fun z hz => le_of_lt (show ‖x z‖ < R' from hz.1.2)) isClosed_Iic h1
    rw [hB.eq]
    exact ⟨hqs, mem_ball_zero_iff.2 (h2.trans_lt hR'R)⟩
  have hWaB : Wa ⊆ B := inter_subset_left.trans inter_subset_left
  have hWac : IsCompact (closure Wa) :=
    hB.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hWaB)
  have hWai : ∀ q ∈ closure Wa, (𝓡∂ 3).IsInteriorPoint q := fun q hq =>
    hB.isInteriorPoint q (closure_mono hWaB hq)
  have hcTWa : c T ∈ Wa := ⟨⟨(hray T hTle).1, by show ‖x (c T)‖ < R'; rwa [(hray T hTle).2]⟩,
    hfmono hTle self_mem_Iic hT⟩
  refine ⟨Wa, hWa, hcTWa, fun W hW hcTW hWWa => ?_⟩
  -- the slide
  have hseg : IsCompact ((fun t : ℝ => (-t) • θ) '' Icc 0 δ) :=
    isCompact_Icc.image (by fun_prop)
  set Sg : Set M := closure B ∩ x ⁻¹' ((fun t : ℝ => (-t) • θ) '' Icc 0 δ) with hSgdef
  have hSgc : IsCompact Sg := hB.isCompact_closure.of_isClosed_subset
    ((hxc.mono hB.closure_subset).preimage_isClosed_of_isClosed isClosed_closure hseg.isClosed)
    inter_subset_left
  have hSgWa : Sg ⊆ Wa := by
    rintro q ⟨hqB, t, ht, htq⟩
    have hn : ‖x q‖ ≤ δ := by
      rw [← htq]
      show ‖(-t) • θ‖ ≤ δ
      rw [neg_smul, norm_neg]
      exact (hnorm t ht.1).trans ht.2
    have hqB' : q ∈ B := by
      rw [hB.eq]
      exact ⟨hB.closure_subset hqB, mem_ball_zero_iff.2 (hn.trans_lt hδR)⟩
    exact ⟨⟨hqB', hn.trans_lt hδR'⟩, hεlow q hqB' (hn.trans_lt hδε)⟩
  let lev : ℝ → ℝ := fun t => (1 - t) * r T + t * -δ
  set Λ : Set M := Prod.snd '' (Icc (0 : ℝ) 1 ×ˢ closure Wa ∩
    (fun p : ℝ × M => ρ p.2 - lev p.1) ⁻¹' {0}) with hΛdef
  have hρcl : ContinuousOn ρ (closure Wa) := hρc.mono fun q hq => hsrc (hclWa hq).1
  have hΛ : IsCompact Λ := by
    refine ((isCompact_Icc.prod hWac).of_isClosed_subset ?_ inter_subset_left).image continuous_snd
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_
      (isClosed_Icc.prod isClosed_closure) isClosed_singleton
    exact (hρcl.comp continuousOn_snd fun p hp => hp.2).sub (by fun_prop)
  have hCΛ : C ∩ Λ ⊆ Wa := by
    rintro q ⟨hqC, ⟨s, q'⟩, ⟨⟨hs, hq'⟩, h0⟩, rfl⟩
    rcases hbelow _ ⟨hqC, (hclWa hq').1⟩ (hclWa hq').2 with he | ⟨τ, hτ, hτq⟩
    · rw [he]
      exact ⟨⟨hB.mem, by simp only [mem_ofPred_eq, hxa, norm_zero]; linarith⟩, hfa⟩
    · simp only at hτq ⊢
      subst hτq
      have h0' : ρ (c τ) = lev s := sub_eq_zero.1 h0
      rw [hρr τ hτ] at h0'
      have hle : r τ ≤ r T := by
        rw [h0']
        show (1 - s) * r T + s * -δ ≤ r T
        nlinarith [mul_nonneg hs.1 (add_pos hrT hδ).le]
      have hτT : τ ≤ T := not_lt.1 fun h => (hrmono hTle hτ h).not_ge hle
      refine ⟨⟨(hray τ hτ).1, ?_⟩, hfmono hτ self_mem_Iic (hτT.trans_lt hT)⟩
      show ‖x (c τ)‖ < R'
      rw [(hray τ hτ).2]
      refine lt_of_le_of_lt ?_ hTR'
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hr τ hτ).le, Real.norm_of_nonneg hrT.le]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  obtain ⟨K, hK, hCK, hKW⟩ := exists_compact_between ((hΛ.inter_left hC).union hSgc) hWa
    (union_subset hCΛ hSgWa)
  set P : Set M := closure Wa ∩ ρ ⁻¹' Iic (-δ / 2) with hPdef
  have hP : IsClosed P := hρcl.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hCP : C ⊆ Pᶜ := fun q hq h => by
    have h2 : ρ q ≤ -δ / 2 := h.2
    rcases hbelow q ⟨hq, (hclWa h.1).1⟩ (hclWa h.1).2 with rfl | ⟨τ, hτ, rfl⟩
    · linarith
    · linarith [hρr τ hτ, hr τ hτ]
  set Q : Set M := (closure Wa ∩ ρ ⁻¹' {r T}) \ W with hQdef
  have hQ : IsClosed Q :=
    (hρcl.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton).sdiff hW
  have hCQ : C ⊆ Qᶜ := fun q hq h => h.2 (by
    rw [hlow q ⟨hq, (hclWa h.1.1).1⟩ (hclWa h.1.1).2 h.1.2]; exact hcTW)
  refine ⟨(Λ \ interior K)ᶜ ∩ Pᶜ ∩ Qᶜ,
    ((hΛ.diff isOpen_interior).isClosed.isOpen_compl.inter hP.isOpen_compl).inter hQ.isOpen_compl,
    fun q hq => ⟨⟨fun h => h.2 (hCK (Or.inl ⟨hq, h.1⟩)), hCP hq⟩, hCQ hq⟩, fun u hu => ?_⟩
  have hmodB := hu.isModificationOn hL
  set uh := readField L u with huh
  -- the opposite points of the slide
  have hkey : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Wa, ρ q - lev s = 0 →
      ∀ t : ℝ, t < 0 → uh q = t • σ • θ → q ∈ K := by
    intro s hs q hq h0 t ht he
    by_contra hqK
    have hqΛ : q ∈ Λ := ⟨(s, q), ⟨⟨hs, subset_closure hq⟩, h0⟩, rfl⟩
    have hqG : q ∉ (Λ \ interior K)ᶜ ∩ Pᶜ ∩ Qᶜ :=
      fun h => h.1.1 ⟨hqΛ, fun h' => hqK (interior_subset h')⟩
    rw [hmodB.2.2 q (hWaB hq) hqG, ← hwh, hwx q (hWaB hq), smul_comm] at he
    have hs1 : saddle (x q) = t • θ := smul_right_injective _ hσ0 he
    have hx : x q = t • θ := funext fun i => by
      have := congrFun hs1 i
      fin_cases i <;> simp [saddle, hθ0] at this ⊢ <;> linarith
    have hlev : t = lev s := by
      have h1 : ρ q = lev s := sub_eq_zero.1 h0
      simpa [hρdef, hx, hθθ] using h1
    refine hqK (interior_subset (hCK (Or.inr ⟨subset_closure (hWaB hq), -t, ⟨by linarith, ?_⟩,
      by simp [hx]⟩)))
    rw [hlev]
    show -((1 - s) * r T + s * -δ) ≤ δ
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (add_pos hrT hδ).le]
  have huc : ContinuousOn uh Wa := hmodB.1.mono hWaB
  have hu0 : ∀ q ∈ Wa, uh q ≠ 0 := fun q hq => hmodB.2.1 q (hWaB hq)
  have hlevc : Continuous lev := by fun_prop
  have hdata : ∀ s : ℝ, IsOppositeData Wa (fun q => ρ q - lev s) (fun _ => σ • θ) uh
      (fun _ => σ • axisCovector θ) := fun s =>
    ⟨hWa, (hρc.mono (hWaB.trans hsrc)).sub continuousOn_const, continuousOn_const, huc,
      continuousOn_const, fun q _ => by rw [hsc, hθθ]; exact one_pos⟩
  have hcomp : ∀ s ∈ Icc (0 : ℝ) 1, HasCompactOpposite (𝓡∂ 3) Wa (fun q => ρ q - lev s)
      (fun _ => σ • θ) uh fun _ => σ • axisCovector θ := fun s hs =>
    ⟨hdata s, (hdata s).isCompact_oppositeSet hK hKW (fun q hq _ => hu0 q (hKW hq))
      fun q hq => hkey s hs q hq.1 hq.2.1 _ hq.2.2.choose_spec.1 hq.2.2.choose_spec.2,
      fun q hq => hWai q (subset_closure hq.1)⟩
  have hlev0 : lev 0 = r T := by simp [lev]
  have hlev1 : lev 1 = -δ := by simp [lev]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- enlarge to the domain of the slide
  have e3 : oppositeIndex finrank_euclideanSpace_fin o W (fun q => ρ q - r T) (fun _ => σ • θ)
      uh (fun _ => σ • axisCovector θ) = oppositeIndex finrank_euclideanSpace_fin o Wa
        (fun q => ρ q - r T) (fun _ => σ • θ) uh fun _ => σ • axisCovector θ := by
    refine oppositeIndex_eq_of_subset _ o (hlev0 ▸ hcomp 0 h0I) hW hWWa
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
    rintro q ⟨hq, h0, t, ht, he⟩
    by_contra hqW
    have hqQ : q ∈ Q := ⟨⟨subset_closure hq, sub_eq_zero.1 h0⟩, hqW⟩
    rw [hmodB.2.2 q (hWaB hq) fun h => h.2 hqQ, ← hwh] at he
    have h1 := congrArg (σ • axisCovector θ) he
    rw [hwρ q (hWaB hq), map_smul, hsc, hθθ, sub_eq_zero.1 h0, smul_eq_mul, mul_one] at h1
    linarith
  have e4 := oppositeIndex_eq_of_homotopy_subset finrank_euclideanSpace_fin o hWa
    (Ψ := fun p => ρ p.2 - lev p.1) (N := fun _ => σ • θ) (U := fun p => uh p.2)
    (L := fun _ => σ • axisCovector θ)
    (((hρc.mono (hWaB.trans hsrc)).comp continuousOn_snd fun p hp => hp.2).sub
      (hlevc.comp continuous_fst).continuousOn)
    continuousOn_const (huc.comp continuousOn_snd fun p hp => hp.2) continuousOn_const
    (fun s _ q _ => by rw [hsc, hθθ]; exact one_pos) hK hKW
    (fun q hq => hWai q (subset_closure (hKW hq))) (fun s _ q hq _ => hu0 q (hKW hq)) hkey
  simp only [hlev0, hlev1, sub_neg_eq_add] at e4
  rw [e3, e4]
  -- the one opposite point beyond the saddle
  set W₂ : Set M := Wa ∩ ρ ⁻¹' Iio (-δ / 2) with hW₂def
  have hW₂ : IsOpen W₂ := (hρc.mono (hWaB.trans hsrc)).isOpen_inter_preimage hWa isOpen_Iio
  have hc1 := hcomp 1 h1I
  simp only [hlev1, sub_neg_eq_add] at hc1
  rw [← oppositeIndex_eq_of_subset (ψ' := fun q => ρ q + δ) (ν' := fun _ => σ • θ) (u' := uh)
    (ℓ' := fun _ => σ • axisCovector θ) _ o hc1 hW₂ inter_subset_left (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun q hq => ⟨hq.1, by have : ρ q + δ = 0 := hq.2.1; show ρ q < -δ / 2; linarith⟩)]
  have hnδ : ‖(-δ) • θ‖ ≤ δ := by rw [neg_smul, norm_neg]; exact hnorm δ hδ.le
  obtain ⟨q₀, hq₀, hq₀x⟩ := hB.exists_eq ((-δ) • θ) (hnδ.trans_lt hδR)
  have hq₀ρ : ρ q₀ = -δ := by
    show axisCovector θ (x q₀) = -δ
    rw [hxdef, hq₀x, map_smul, hθθ, smul_eq_mul, mul_one]
  refine oppositeIndex_saddle_past hB hθ0 hθ hδ hW₂ (inter_subset_left.trans hWaB)
    (fun q hq => hu.2.2 q fun h => h.1.2 ⟨subset_closure hq.1, (show ρ q < -δ / 2 from hq.2).le⟩)
    ⟨hSgWa ⟨subset_closure hq₀, δ, ⟨hδ.le, le_rfl⟩, hq₀x.symm⟩, ?_⟩ hq₀x
  show ρ q₀ < -δ / 2
  rw [hq₀ρ]
  linarith

/-- **The index near the saddle.**  A trajectory `c` of the closed set `C` runs for `τ ≤ T'`
along the ray of `θ` into the saddle and `C` has no other points in the box below
`f (c T')`.  Near `c T`,
for `T < T'`, a modification of `w` in a small neighbourhood of `C` has index `-1` on the level
of `f` through `c T`, against `w`, in the coordinates of the box. -/
theorem exists_nhd_oppositeIndex_saddle (hB : IsSaddleBox o w a e R σ B) {θ : Fin 3 → ℝ}
    (hθ0 : θ 0 = 0) (hθ : θ 1 ^ 2 + θ 2 ^ 2 = 1) {C : Set M} (hC : IsClosed C) {c : ℝ → M}
    {r : ℝ → ℝ} {T T' : ℝ} (hT : T < T') 
    (hray : ∀ τ ≤ T', c τ ∈ B ∧ centredChart e a (c τ) = r τ • θ) (hr : ∀ τ ≤ T', 0 < r τ)
    (hrmono : StrictMonoOn r (Iic T')) {f : M → ℝ} (hf : Continuous f)
    (hfmono : StrictMonoOn (f ∘ c) (Iic T')) (hfa : f a < f (c T'))
    (hbelow : ∀ q ∈ C ∩ B, f q ≤ f (c T') → q = a ∨ ∃ τ ≤ T', c τ = q)
    {df : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] ℝ}
    (hdf : ContinuousOn (fun p : TangentBundle (𝓡∂ 3) M => df p.1 p.2) (TotalSpace.proj ⁻¹' B))
    (hdfw : ∀ q ∈ B, q ≠ a → 0 < df q (w q))
    (hwc : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) {U : Set M}
    (hU : U ∈ 𝓝 (c T)) :
    ∃ W : Set M, IsOpen W ∧ c T ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧ closure W ⊆ B \ {a} ∧
      ∃ G₀ : Set M, IsOpen G₀ ∧ C ⊆ G₀ ∧ ∀ u, IsFieldModification G₀ w u →
        oppositeIndex finrank_euclideanSpace_fin o W (fun q => f q - f (c T))
          (readField (saddleCoordinates e a σ) w) (readField (saddleCoordinates e a σ) u)
          (readCovector (saddleCoordinates e a σ) df) = -1 := by
  obtain ⟨Wa, hWa, hcTWa, hslide⟩ := exists_nhd_oppositeIndex_slide hB hθ0 hθ hC hT hray hr hrmono
    hf hfmono hbelow hfa hwc
  obtain ⟨W, hW, hcTW, hWU, hWc, hWB, G₁, hG₁, hCG₁, h₁⟩ := exists_nhd_oppositeIndex_axis hB hθ0 hθ
    hC hT hray hr hrmono hf hfmono hbelow hdf hdfw hwc (inter_mem hU (hWa.mem_nhds hcTWa))
  obtain ⟨G₂, hG₂, hCG₂, h₂⟩ := hslide W hW hcTW fun q hq => (hWU hq).2
  refine ⟨W, hW, hcTW, fun q hq => (hWU hq).1, hWc, hWB, G₁ ∩ G₂, hG₁.inter hG₂,
    subset_inter hCG₁ hCG₂, fun u hu => ?_⟩
  exact (h₁ _ ((hu.mono inter_subset_left).isModificationOn hB.isPositiveCoordinates)).trans
    (h₂ u (hu.mono inter_subset_right))

end Sutured.Outer
