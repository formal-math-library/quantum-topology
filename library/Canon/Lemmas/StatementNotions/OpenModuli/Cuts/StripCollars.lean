/-
The two ends of a wide strip as collars.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip
import Canon.Lemmas.StatementNotions.OpenModuli.Strips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips

/-!
# The collars of a wide strip

The half-annulus `3 / 8 < |z| < 24` is cut by the half-circle of radius `3` into two half-annuli,
which are the images of the half-annulus `1 < |z| < 8` under holomorphic maps of the half-plane that
carry the end `|z| → 1` to this half-circle.

## Main definitions

* `StatementNotions.OpenModuli.punctured`: the half-plane without the origin.
* `StatementNotions.OpenModuli.seamMap`: the two holomorphic maps.

## Main results

* `StatementNotions.OpenModuli.isCollar_seamMap`: they give collars.
-/

open Set Filter Function Topology Manifold TopologicalSpace HalfPlanePolar
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- The half-plane without the origin. -/
def punctured : Opens (EuclideanHalfSpace 2) where
  carrier := {z | z.1 ≠ 0}
  is_open' := isOpen_ne.preimage continuous_subtype_val

/-- Half-annuli are simply connected. -/
theorem isSimplyConnected_punctured {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsSimplyConnected {p : punctured | a < ‖p.1.1‖ ∧ ‖p.1.1‖ < b} := by
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ioo a b
  have hpos : ∀ p : D, 0 < p.1.2 := fun p => ha.trans p.2.2.1
  have hnorm : ∀ p : D, ‖point p.1‖ = p.1.2 := fun p => norm_point p.2.1 (hpos p)
  let f : D → punctured := fun p => ⟨⟨point p.1, point_nonneg p.2.1 (hpos p).le⟩,
    norm_pos_iff.1 ((hpos p).trans_eq (hnorm p).symm)⟩
  have hp : Continuous fun x : punctured => polar x.1.1 :=
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := polar)
      (contDiffAt_polar x.1.2 x.2).continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hf : IsEmbedding f := by
    refine .of_comp (g := fun x => polar x.1.1) ?_ hp ?_
    · exact ((contDiff_point.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    · convert! IsEmbedding.subtypeVal using 1
      exact funext fun p => polar_point p.2.1 (hpos p)
  have hD : IsSimplyConnected (univ : Set D) := by
    have : ContractibleSpace D := ((convex_Icc 0 1).prod (convex_Ioo a b)).contractibleSpace
      ⟨(0, (a + b) / 2), ⟨le_rfl, zero_le_one⟩, by constructor <;> linarith⟩
    exact (Homeomorph.Set.univ D).toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
  convert! hf.isSimplyConnected_image.2 hD using 1
  ext x
  simp only [image_univ, mem_range]
  constructor
  · exact fun hx => ⟨⟨polar x.1.1, polar_fst_mem x.1.2, hx⟩, Subtype.ext (Subtype.ext
      (point_polar _))⟩
  · rintro ⟨p, rfl⟩
    show a < ‖point p.1‖ ∧ ‖point p.1‖ < b
    rw [hnorm]
    exact p.2.2

/-- Multiplication by `i` in complex numbers. -/
theorem toComplex_planeI (v : Plane) : toComplex (planeI v) = Complex.I * toComplex v := by
  apply Complex.ext <;> simp [toComplex_apply, planeI]

/-- The maps `3 z` and `-3 / z` of the half-plane. -/
def seamMap (s : Bool) (z : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  if s then dilation (t := 3 / 8) (by norm_num) (halfTurn z) else dilation (t := 3) (by norm_num) z

/-- The norm of the images. -/
theorem norm_seamMap (s : Bool) (z : EuclideanHalfSpace 2) :
    ‖(seamMap s z).1‖ = if s then 3 / ‖z.1‖ else 3 * ‖z.1‖ := by
  cases s
  · simp [seamMap, coe_dilation, norm_smul]
  · simp only [seamMap, if_true, coe_dilation, norm_smul, norm_halfTurn, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num)]
    ring

/-- The two maps are diffeomorphisms away from `0`. -/
theorem isLocalDiffeomorphAt_seamMap (s : Bool) {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (seamMap s) z := by
  cases s
  · exact (dilation (t := 3) (by norm_num)).isLocalDiffeomorph z
  · exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_halfTurn hz)
      ((dilation (t := 3 / 8) (by norm_num)).isLocalDiffeomorph _)

/-- The two maps are injective away from `0`. -/
theorem seamMap_injOn (s : Bool) {z z' : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) (hz' : z'.1 ≠ 0)
    (h : seamMap s z = seamMap s z') : z = z' := by
  cases s
  · exact (dilation (t := 3) (by norm_num)).injective h
  · rw [← halfTurn_halfTurn hz, ← halfTurn_halfTurn hz',
      (dilation (t := 3 / 8) (by norm_num)).injective h]

/-- The two maps are holomorphic. -/
theorem mfderiv_seamMap (s : Bool) {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) (v : Plane) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (seamMap s) z (planeI v) : Plane) =
      planeI (mfderiv (𝓡∂ 2) (𝓡∂ 2) (seamMap s) z v : Plane) := by
  have h0 := (map_ne_zero_iff _ toComplex.injective).2 hz
  obtain ⟨F, F', hF, hs⟩ : ∃ (F : ℂ → ℂ) (F' : ℂ), HasDerivAt F F' (toComplex z.1) ∧
      ∀ y, toComplex (seamMap s y).1 = F (toComplex y.1) := by
    cases s
    · exact ⟨_, _, (hasDerivAt_id _).const_mul ((3 : ℝ) : ℂ), fun y => by
        simp [seamMap, coe_dilation]⟩
    · exact ⟨_, _, (hasDerivAt_inv h0).const_mul (-3), fun y => by
        simp only [seamMap, if_true, coe_dilation, map_smul, toComplex_halfTurn, Complex.real_smul]
        push_cast
        ring⟩
  rw [(hasMFDerivAt_of_hasDerivAt hF (.of_forall hs)).mfderiv]
  show toComplex.symm (F' * toComplex (planeI v)) = planeI (toComplex.symm (F' * toComplex v))
  apply toComplex.injective
  rw [toComplex_planeI, toComplex_planeI, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, mul_left_comm]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ExtendedSimplex 0 → ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  {w : EuclideanHalfSpace 2 → S}

/-- The half-annulus is mapped to one half of the wider one. -/
theorem norm_seamMap_mem (s : Bool) (z : halfAnnulus) :
    3 / 8 < ‖(seamMap s z.1).1‖ ∧ ‖(seamMap s z.1).1‖ < 24 := by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  have h2 : ‖z.1.1‖ < 8 := z.2.2
  rw [norm_seamMap]
  cases s
  · constructor <;> simp <;> linarith
  · simp only [if_true]
    constructor
    · rw [div_lt_div_iff_of_pos_left] <;> linarith
    · rw [div_lt_iff₀] <;> linarith

/-- The images of the half-annulus avoid the origin. -/
theorem seamMap_ne_zero (s : Bool) (z : halfAnnulus) : (seamMap s z.1).1 ≠ 0 :=
  norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 3 / 8).trans (norm_seamMap_mem s z).1)

/-- The half-circle of radius `3` separates the two images of the half-annulus. -/
theorem norm_seamMap_lt_or_gt (s : Bool) (z : halfAnnulus) :
    s = true ∧ ‖(seamMap s z.1).1‖ < 3 ∨ s = false ∧ 3 < ‖(seamMap s z.1).1‖ := by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  rw [norm_seamMap]
  cases s
  · exact .inr ⟨rfl, by simp only [Bool.false_eq_true, if_false]; linarith⟩
  · exact .inl ⟨rfl, by rw [if_pos rfl, div_lt_iff₀] <;> linarith⟩

/-- **The two ends of a wide holomorphic strip are collars.** -/
theorem isCollar_seamMap (hw : ∀ z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ w z)
    (hwi : ∀ z z', z.1 ≠ 0 → z'.1 ≠ 0 → w z = w z' → z = z')
    (hJ : ∀ b z, 3 / 8 < ‖z.1‖ → ‖z.1‖ < 24 → ∀ v : Plane,
      mfderiv (𝓡∂ 2) (𝓡∂ 2) w z (planeI v) = J b (w z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) w z v)) (s : Bool) :
    IsCollar J (fun _ (z : halfAnnulus) => w (seamMap s z.1)) univ := by
  have h0 : ∀ z : halfAnnulus, z.1.1 ≠ 0 := fun z => norm_pos_iff.1 (one_pos.trans z.2.1)
  have h0' := seamMap_ne_zero s
  have h1 : ∀ z : halfAnnulus, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞
      (fun z : halfAnnulus => seamMap s z.1) z := fun z =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val halfAnnulus z)
      (isLocalDiffeomorphAt_seamMap s (h0 z))
  refine ⟨.const 0 (fun z => IsLocalDiffeomorphAt.comp _ _ (h1 z) (hw _ (h0' z))) fun z z' h =>
    Subtype.ext (seamMap_injOn s (h0 z) (h0 z') (hwi _ _ (h0' z) (h0' z') h)), fun b z v => ?_,
    fun _ _ _ _ => rfl⟩
  have h2 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : halfAnnulus → EuclideanHalfSpace 2) z
      (ContinuousLinearMap.id ℝ Plane) := by
    rw [← mfderiv_opens_subtype_val]
    exact ((contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := ((hw _ (h0' z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (((isLocalDiffeomorphAt_seamMap s (h0 z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h2)
  have h4 := h3.mfderiv
  refine (DFunLike.congr_fun h4 (planeI v)).trans (Eq.trans ?_
    (congrArg (J b (w (seamMap s z.1))) (DFunLike.congr_fun h4 v)).symm)
  exact (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) w (seamMap s z.1)) (mfderiv_seamMap s (h0 z) v)).trans
    (hJ b _ (norm_seamMap_mem s z).1 (norm_seamMap_mem s z).2 _)

end StatementNotions.OpenModuli
