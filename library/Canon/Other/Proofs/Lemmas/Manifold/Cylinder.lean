import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.UnitInterval

/-!
# Collared cylinders

Elementary geometry of the cylinder `Y × [0, 1]` as a manifold on the model `I × 𝓡∂ 1`, with its
two collars `Y × [0, ∞) → Y × [0, 1]`, onto `Y × [0, 1/2)` and `Y × (1/2, 1]`, and the stretching
diffeomorphism of the real line which absorbs an interval of length one at the left end of a
half line.

The half line is the model space `EuclideanHalfSpace 1`, with coordinate `halfLineCoord`.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

/-! ### Local diffeomorphisms of products -/

section LocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂]
  [NormedSpace 𝕜 E₂] [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [NormedAddCommGroup E₄]
  [NormedSpace 𝕜 E₄]
  {H₁ H₂ H₃ H₄ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  [TopologicalSpace H₄]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {I₂ : ModelWithCorners 𝕜 E₂ H₂}
  {I₃ : ModelWithCorners 𝕜 E₃ H₃} {I₄ : ModelWithCorners 𝕜 E₄ H₄}
  {M₁ M₂ M₃ M₄ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [TopologicalSpace M₄] [ChartedSpace H₄ M₄] {n : WithTop ℕ∞}

theorem IsLocalDiffeomorph.prodMap {f : M₁ → M₂} {g : M₃ → M₄}
    (hf : IsLocalDiffeomorph I₁ I₂ n f) (hg : IsLocalDiffeomorph I₃ I₄ n g) :
    IsLocalDiffeomorph (I₁.prod I₃) (I₂.prod I₄) n (Prod.map f g) := by
  rintro ⟨x, y⟩
  exact (hf x).prodMap (hg y)

theorem IsLocalDiffeomorph.comp {g : M₂ → M₃} {f : M₁ → M₂}
    (hg : IsLocalDiffeomorph I₂ I₃ n g) (hf : IsLocalDiffeomorph I₁ I₂ n f) :
    IsLocalDiffeomorph I₁ I₃ n (g ∘ f) :=
  fun x => IsLocalDiffeomorphAt.comp I₃ M₃ (hf x) (hg (f x))

/-- An injective local diffeomorphism is an open embedding. -/
theorem IsLocalDiffeomorph.isOpenEmbedding {f : M₁ → M₂}
    (hf : IsLocalDiffeomorph I₁ I₂ n f) (hinj : Injective f) :
    Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.isLocalHomeomorph.continuous hinj hf.isOpenMap

end LocalDiffeomorph

namespace Canon.Manifold

/-! ### The half line as a manifold with boundary -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

theorem isBoundaryPoint_halfLine_iff {z : EuclideanHalfSpace 1} :
    (𝓡∂ 1).IsBoundaryPoint z ↔ halfLineCoord z = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [halfLineCoord, eq_comm, extChartAt, chartAt_self_eq, mfld_simps]

/-- The boundary of `M × [0, ∞)`, for `M` without boundary, is `M × {0}`. -/
theorem boundary_prod_halfLine [BoundarylessManifold I M] :
    (I.prod (𝓡∂ 1)).boundary (M × EuclideanHalfSpace 1) = {p | halfLineCoord p.2 = 0} := by
  rw [I.boundary_of_boundaryless_left]
  ext p
  exact (and_iff_right (mem_univ _)).trans isBoundaryPoint_halfLine_iff

/-! ### Increasing diffeomorphisms of the line onto open intervals -/

section Line

variable {p : ℝ → ℝ}

/-- A differentiable function with positive derivative, as a partial homeomorphism of the line
onto its range. -/
def linePartialHomeomorph (p : ℝ → ℝ) (hp : Differentiable ℝ p) (hd : ∀ s, 0 < deriv p s) :
    OpenPartialHomeomorph ℝ ℝ :=
  (Topology.IsOpenEmbedding.toOpenPartialHomeomorph p
    (have hm := strictMono_of_deriv_pos hd
    have hc : OrdConnected (range p) := (isPreconnected_range hp.continuous).ordConnected
    ⟨hm.isEmbedding_of_ordConnected hc, by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨s, rfl⟩
      exact Filter.mem_of_superset (Icc_mem_nhds (hm (sub_one_lt s)) (hm (lt_add_one s)))
        (hc.out (mem_range_self _) (mem_range_self _))⟩))

variable {hp : Differentiable ℝ p} {hd : ∀ s, 0 < deriv p s}

@[simp]
theorem linePartialHomeomorph_apply : ⇑(linePartialHomeomorph p hp hd) = p := rfl

@[simp]
theorem linePartialHomeomorph_target : (linePartialHomeomorph p hp hd).target = range p := by
  simp [linePartialHomeomorph]

theorem linePartialHomeomorph_symm_apply_self (s : ℝ) :
    (linePartialHomeomorph p hp hd).symm (p s) = s :=
  (linePartialHomeomorph p hp hd).left_inv (mem_univ s)

theorem contDiffOn_linePartialHomeomorph_symm {m : WithTop ℕ∞} (hm : ContDiff ℝ m p) :
    ContDiffOn ℝ m (linePartialHomeomorph p hp hd).symm (range p) := fun t ht => by
  refine ((linePartialHomeomorph p hp hd).contDiffAt_symm_deriv (hd _).ne' ?_
    (hp _).hasDerivAt hm.contDiffAt).contDiffWithinAt
  rwa [linePartialHomeomorph_target]

end Line

/-! ### The profile of a collar -/

/-- The profile of the collars of a cylinder: an increasing smooth bijection of the line onto
`(-∞, 1/2)` which is the identity on `(-∞, 1/16]`. -/
def collarProfile (s : ℝ) : ℝ :=
  s + smoothTransition (16 * s - 1) * (1 / 2 - exp (-s) / 4 - s)

theorem collarProfile_of_le {s : ℝ} (hs : s ≤ 1 / 16) : collarProfile s = s := by
  rw [collarProfile, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem collarProfile_zero : collarProfile 0 = 0 := collarProfile_of_le (by norm_num)

theorem collarProfile_of_ge {s : ℝ} (hs : 1 / 8 ≤ s) :
    collarProfile s = 1 / 2 - exp (-s) / 4 := by
  rw [collarProfile, smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

theorem contDiff_collarProfile : ContDiff ℝ ∞ collarProfile := by
  unfold collarProfile
  exact contDiff_id.add ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

theorem differentiable_collarProfile : Differentiable ℝ collarProfile :=
  contDiff_collarProfile.differentiable (by norm_num)

theorem deriv_collarProfile_pos (s : ℝ) : 0 < deriv collarProfile s := by
  have hT : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have h₁ : HasDerivAt (fun u => smoothTransition (16 * u - 1))
      (deriv smoothTransition (16 * s - 1) * 16) s :=
    (hT _).hasDerivAt.comp s (by simpa using ((hasDerivAt_id s).const_mul 16).sub_const 1)
  have h₂ : HasDerivAt (fun u => 1 / 2 - exp (-u) / 4 - u) (exp (-s) / 4 - 1) s := by
    refine ((((hasDerivAt_id s).neg.exp.div_const 4).const_sub (1 / 2)).sub
      (hasDerivAt_id s)).congr_deriv ?_
    simp [neg_div]
  rw [show deriv collarProfile s = 1 + (deriv smoothTransition (16 * s - 1) * 16 *
      (1 / 2 - exp (-s) / 4 - s) + smoothTransition (16 * s - 1) * (exp (-s) / 4 - 1)) from
    ((hasDerivAt_id s).add (h₁.mul h₂)).deriv]
  have hτ₀ := smoothTransition.nonneg (16 * s - 1)
  have hτ₁ := smoothTransition.le_one (16 * s - 1)
  have he := exp_pos (-s)
  have hmain : 0 < 1 + smoothTransition (16 * s - 1) * (exp (-s) / 4 - 1) := by
    rcases hτ₁.lt_or_eq with h | h
    · nlinarith [mul_nonneg hτ₀ he.le]
    · rw [h]; linarith
  have hkey : 0 ≤ deriv smoothTransition (16 * s - 1) * (1 / 2 - exp (-s) / 4 - s) := by
    rcases le_or_gt s (1 / 8) with hs | hs
    · rcases le_or_gt 0 s with hs' | hs'
      · refine mul_nonneg smoothTransition.monotone.deriv_nonneg ?_
        have : exp (-s) ≤ 1 := exp_le_one_iff.2 (by linarith)
        linarith
      · have hloc : smoothTransition =ᶠ[𝓝 (16 * s - 1)] fun _ => 0 :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : 16 * s - 1 < 0))
            fun u hu => smoothTransition.zero_of_nonpos (le_of_lt hu)
        simp [hloc.deriv_eq]
    · have hloc : smoothTransition =ᶠ[𝓝 (16 * s - 1)] fun _ => 1 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : 1 < 16 * s - 1))
          fun u hu => smoothTransition.one_of_one_le (le_of_lt hu)
      simp [hloc.deriv_eq]
  nlinarith

theorem strictMono_collarProfile : StrictMono collarProfile :=
  strictMono_of_deriv_pos deriv_collarProfile_pos

theorem collarProfile_lt_half (s : ℝ) : collarProfile s < 1 / 2 :=
  calc collarProfile s
      < collarProfile (max s 0 + 1) :=
        strictMono_collarProfile (by linarith [le_max_left s 0])
    _ < 1 / 2 := by
        rw [collarProfile_of_ge (by linarith [le_max_right s 0])]
        linarith [exp_pos (-(max s 0 + 1))]

theorem range_collarProfile : range collarProfile = Iio (1 / 2) := by
  refine Subset.antisymm (range_subset_iff.2 collarProfile_lt_half) fun t ht => ?_
  rcases le_or_gt t (1 / 16) with h | h
  · exact ⟨t, collarProfile_of_le h⟩
  · obtain ⟨b, hb, hbt⟩ : ∃ b, 1 / 16 ≤ b ∧ t ≤ collarProfile b := by
      refine ⟨max (1 / 8) (-log (4 * (1 / 2 - t))), le_max_of_le_left (by norm_num), ?_⟩
      rw [collarProfile_of_ge (le_max_left _ _)]
      have hpos : 0 < 4 * (1 / 2 - t) := by linarith [mem_Iio.1 ht]
      have := exp_le_exp.2 (neg_le_neg (le_max_right (1 / 8) (-log (4 * (1 / 2 - t)))))
      rw [neg_neg, exp_log hpos] at this
      linarith
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc hb contDiff_collarProfile.continuous.continuousOn
      (show t ∈ Icc _ _ from ⟨(collarProfile_of_le le_rfl).trans_le h.le, hbt⟩)
    exact ⟨s, hs⟩

theorem collarProfile_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ collarProfile s :=
  collarProfile_zero.ge.trans (strictMono_collarProfile.monotone hs)

/-- The inverse of `collarProfile`, on `(-∞, 1/2)`. -/
def collarProfileInv (t : ℝ) : ℝ :=
  (linePartialHomeomorph collarProfile differentiable_collarProfile deriv_collarProfile_pos).symm t

@[simp]
theorem collarProfileInv_profile (s : ℝ) : collarProfileInv (collarProfile s) = s :=
  linePartialHomeomorph_symm_apply_self s

theorem collarProfile_profileInv {t : ℝ} (ht : t < 1 / 2) :
    collarProfile (collarProfileInv t) = t := by
  obtain ⟨s, rfl⟩ : t ∈ range collarProfile := range_collarProfile ▸ ht
  rw [collarProfileInv_profile]

theorem collarProfileInv_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / 2) :
    0 ≤ collarProfileInv t := by
  rw [← strictMono_collarProfile.le_iff_le, collarProfile_profileInv ht', collarProfile_zero]
  exact ht

theorem contDiffOn_collarProfileInv : ContDiffOn ℝ ∞ collarProfileInv (Iio (1 / 2)) :=
  range_collarProfile ▸ contDiffOn_linePartialHomeomorph_symm contDiff_collarProfile

/-! ### Stretching -/

/-- The stretching map: an increasing diffeomorphism of the line which is `s + 1` for `s ≤ 1`
and the identity for `5 ≤ s`, so that it carries `[-1, ∞)` onto `[0, ∞)`. -/
def stretch (s : ℝ) : ℝ :=
  s + 1 + smoothTransition (s - 1) * (1 - s / 2) + smoothTransition (s - 4) * (s / 2 - 2)

theorem stretch_of_le {s : ℝ} (hs : s ≤ 1) : stretch s = s + 1 := by
  simp [stretch, smoothTransition.zero_of_nonpos (show s - 1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show s - 4 ≤ 0 by linarith)]

theorem stretch_of_ge {s : ℝ} (hs : 5 ≤ s) : stretch s = s := by
  rw [stretch, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem contDiff_stretch : ContDiff ℝ ∞ stretch := by
  unfold stretch
  exact ((contDiff_id.add contDiff_const).add
    ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))).add
    ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

theorem deriv_stretch_pos (s : ℝ) : 0 < deriv stretch s := by
  have hT : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have h (a : ℝ) : HasDerivAt (fun u => smoothTransition (u - a))
      (deriv smoothTransition (s - a)) s := by
    exact ((hT (s - a)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const a)).congr_deriv (mul_one _)
  rw [show deriv stretch s = 1 +
      (deriv smoothTransition (s - 1) * (1 - s / 2) + smoothTransition (s - 1) * -(1 / 2)) +
      (deriv smoothTransition (s - 4) * (s / 2 - 2) + smoothTransition (s - 4) * (1 / 2)) from
    ((((hasDerivAt_id s).add_const 1).add
      ((h 1).mul (((hasDerivAt_id s).div_const 2).const_sub 1))).add
      ((h 4).mul (((hasDerivAt_id s).div_const 2).sub_const 2))).deriv]
  have h₁ : 0 ≤ deriv smoothTransition (s - 1) * (1 - s / 2) := by
    rcases le_or_gt s 2 with hs | hs
    · exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)
    · have hloc : smoothTransition =ᶠ[𝓝 (s - 1)] fun _ => 1 :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : 1 < s - 1))
          fun u hu => smoothTransition.one_of_one_le (le_of_lt hu)
      simp [hloc.deriv_eq]
  have h₄ : 0 ≤ deriv smoothTransition (s - 4) * (s / 2 - 2) := by
    rcases lt_or_ge s 4 with hs | hs
    · have hloc : smoothTransition =ᶠ[𝓝 (s - 4)] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : s - 4 < 0))
          fun u hu => smoothTransition.zero_of_nonpos (le_of_lt hu)
      simp [hloc.deriv_eq]
    · exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by linarith)
  linarith [smoothTransition.le_one (s - 1), smoothTransition.nonneg (s - 4)]

theorem strictMono_stretch : StrictMono stretch := strictMono_of_deriv_pos deriv_stretch_pos

theorem range_stretch : range stretch = univ := by
  refine eq_univ_of_forall fun t => ?_
  have hlo : stretch (min t 0 - 1) ≤ t := by
    rw [stretch_of_le (by linarith [min_le_right t 0])]
    linarith [min_le_left t 0]
  have hhi : t ≤ stretch (max t 5) := by
    rw [stretch_of_ge (le_max_right _ _)]
    exact le_max_left _ _
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc
    (show min t 0 - 1 ≤ max t 5 by linarith [min_le_right t 0, le_max_right t 5])
    contDiff_stretch.continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨s, hs⟩

/-- `stretch` as a diffeomorphism of the line. -/
def stretchDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  let e := linePartialHomeomorph stretch (contDiff_stretch.differentiable (by norm_num))
    deriv_stretch_pos
  { toFun := stretch
    invFun := e.symm
    left_inv := linePartialHomeomorph_symm_apply_self
    right_inv := fun t =>
      e.right_inv (by rw [linePartialHomeomorph_target, range_stretch]; trivial)
    contMDiff_toFun := contDiff_stretch.contMDiff
    contMDiff_invFun := contMDiff_iff_contDiff.2 <| contDiffOn_univ.1 <|
      range_stretch ▸ contDiffOn_linePartialHomeomorph_symm
        (hp := contDiff_stretch.differentiable (by norm_num)) (hd := deriv_stretch_pos)
        contDiff_stretch }

@[simp]
theorem coe_stretchDiffeomorph : ⇑stretchDiffeomorph = stretch := rfl

theorem stretchDiffeomorph_symm_of_le {t : ℝ} (ht : t ≤ 2) :
    stretchDiffeomorph.symm t = t - 1 := by
  apply stretchDiffeomorph.injective
  change stretchDiffeomorph (stretchDiffeomorph.symm t) = stretchDiffeomorph _
  rw [stretchDiffeomorph.apply_symm_apply, coe_stretchDiffeomorph, stretch_of_le (by linarith)]
  ring

theorem stretchDiffeomorph_symm_of_ge {t : ℝ} (ht : 5 ≤ t) :
    stretchDiffeomorph.symm t = t := by
  apply stretchDiffeomorph.injective
  change stretchDiffeomorph (stretchDiffeomorph.symm t) = stretchDiffeomorph _
  rw [stretchDiffeomorph.apply_symm_apply, coe_stretchDiffeomorph, stretch_of_ge ht]

/-! ### The unit interval and its collars -/

/-- The reflection `t ↦ 1 - t` of the unit interval. -/
def intervalFlip : Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
  have hsmooth : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm :=
    contMDiff_iff_comp_subtypeVal_Icc.2 ⟨unitInterval.continuous_symm,
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc⟩
  { toFun := unitInterval.symm
    invFun := unitInterval.symm
    left_inv := unitInterval.symm_symm
    right_inv := unitInterval.symm_symm
    contMDiff_toFun := hsmooth
    contMDiff_invFun := hsmooth }

@[simp]
theorem coe_intervalFlip_apply (t : Icc (0 : ℝ) 1) : (intervalFlip t : ℝ) = 1 - t := rfl

@[simp]
theorem intervalFlip_intervalFlip (t : Icc (0 : ℝ) 1) : intervalFlip (intervalFlip t) = t :=
  unitInterval.symm_symm t

/-- The collar of the left end of the unit interval. -/
def intervalCollar (z : EuclideanHalfSpace 1) : Icc (0 : ℝ) 1 :=
  ⟨collarProfile (halfLineCoord z), collarProfile_nonneg (halfLineCoord_nonneg z),
    (collarProfile_lt_half _).le.trans (by norm_num)⟩

@[simp]
theorem coe_intervalCollar (z : EuclideanHalfSpace 1) :
    (intervalCollar z : ℝ) = collarProfile (halfLineCoord z) := rfl

theorem contMDiff_intervalCollar : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ intervalCollar := by
  have h : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (collarProfile ∘ halfLineCoord) :=
    contDiff_collarProfile.contMDiff.comp contMDiff_halfLineCoord
  exact contMDiff_iff_comp_subtypeVal_Icc.2 ⟨h.continuous.subtype_mk _, h⟩

theorem intervalCollar_injective : Injective intervalCollar := fun _ _ h =>
  halfLineCoord_injective (strictMono_collarProfile.injective (Subtype.ext_iff.1 h))

/-- The collar of the left end, as a partial diffeomorphism onto `[0, 1/2)`. -/
def intervalCollarPartialDiffeomorph :
    PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) ∞ where
  toFun := intervalCollar
  invFun t := halfLineMk (collarProfileInv t)
  source := univ
  target := {t | (t : ℝ) < 1 / 2}
  map_source' z _ := collarProfile_lt_half _
  map_target' _ _ := mem_univ _
  left_inv' z _ := by simp
  right_inv' t ht := Subtype.ext <| by
    rw [coe_intervalCollar, halfLineCoord_mk, max_eq_left (collarProfileInv_nonneg t.2.1 ht),
      collarProfile_profileInv ht]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_subtype_val continuous_const
  contMDiffOn_toFun := contMDiff_intervalCollar.contMDiffOn
  contMDiffOn_invFun := by
    have h : ContMDiffOn (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : Icc (0 : ℝ) 1 => collarProfileInv t)
        {t | (t : ℝ) < 1 / 2} :=
      contDiffOn_collarProfileInv.contMDiffOn.comp
        contMDiff_subtypeVal_Icc.contMDiffOn fun t ht => ht
    exact contMDiffOn_halfLineMk.comp h fun t ht => collarProfileInv_nonneg t.2.1 ht

theorem isLocalDiffeomorph_intervalCollar :
    IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ intervalCollar :=
  fun z => ⟨intervalCollarPartialDiffeomorph, mem_univ z, fun _ _ => rfl⟩

theorem range_intervalCollar : range intervalCollar = {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1 / 2} := by
  ext t
  refine ⟨?_, fun ht => ⟨_, intervalCollarPartialDiffeomorph.right_inv ht⟩⟩
  rintro ⟨z, rfl⟩
  exact collarProfile_lt_half _

/-! ### The cylinder -/

variable (M) in
/-- The collar `M × [0, ∞) → M × [0, 1]` of the bottom `M × {0}` of the cylinder. -/
def cylinderCollarBot : M × EuclideanHalfSpace 1 → M × Icc (0 : ℝ) 1 :=
  Prod.map id intervalCollar

variable (M) in
/-- The collar `M × [0, ∞) → M × [0, 1]` of the top `M × {1}` of the cylinder. -/
def cylinderCollarTop : M × EuclideanHalfSpace 1 → M × Icc (0 : ℝ) 1 :=
  Prod.map id (intervalFlip ∘ intervalCollar)

omit [TopologicalSpace M] in
theorem cylinderCollarBot_apply (p : M × EuclideanHalfSpace 1) :
    cylinderCollarBot M p = (p.1, intervalCollar p.2) := rfl

omit [TopologicalSpace M] in
theorem cylinderCollarTop_apply (p : M × EuclideanHalfSpace 1) :
    cylinderCollarTop M p = (p.1, intervalFlip (intervalCollar p.2)) := rfl

omit [TopologicalSpace M] in
theorem cylinderCollarBot_zero (x : M) :
    cylinderCollarBot M (x, 0) = (x, ⟨0, by norm_num⟩) := by
  ext <;> simp [cylinderCollarBot_apply, collarProfile_zero]

omit [TopologicalSpace M] in
theorem cylinderCollarTop_zero (x : M) :
    cylinderCollarTop M (x, 0) = (x, ⟨1, by norm_num⟩) := by
  ext <;> simp [cylinderCollarTop_apply, collarProfile_zero]

omit [TopologicalSpace M] in
theorem cylinderCollarTop_injective : Injective (cylinderCollarTop M) :=
  injective_id.prodMap (intervalFlip.injective.comp intervalCollar_injective)

theorem isLocalDiffeomorph_cylinderCollarBot :
    IsLocalDiffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (cylinderCollarBot M) :=
  (Diffeomorph.refl I M ∞).isLocalDiffeomorph.prodMap isLocalDiffeomorph_intervalCollar

theorem isLocalDiffeomorph_cylinderCollarTop :
    IsLocalDiffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (cylinderCollarTop M) :=
  (Diffeomorph.refl I M ∞).isLocalDiffeomorph.prodMap
    (intervalFlip.isLocalDiffeomorph.comp isLocalDiffeomorph_intervalCollar)

theorem isOpenEmbedding_cylinderCollarBot :
    Topology.IsOpenEmbedding (cylinderCollarBot M) :=
  Topology.IsOpenEmbedding.id.prodMap
    (isLocalDiffeomorph_intervalCollar.isOpenEmbedding intervalCollar_injective)

theorem isOpenEmbedding_cylinderCollarTop :
    Topology.IsOpenEmbedding (cylinderCollarTop M) :=
  Topology.IsOpenEmbedding.id.prodMap
    ((intervalFlip.isLocalDiffeomorph.comp isLocalDiffeomorph_intervalCollar).isOpenEmbedding
      (intervalFlip.injective.comp intervalCollar_injective))

omit [TopologicalSpace M] in
theorem range_cylinderCollarBot :
    range (cylinderCollarBot M) = {p | (p.2 : ℝ) < 1 / 2} := by
  rw [cylinderCollarBot, range_prodMap, range_id, range_intervalCollar]
  ext p
  simp

omit [TopologicalSpace M] in
theorem range_cylinderCollarTop :
    range (cylinderCollarTop M) = {p | 1 / 2 < (p.2 : ℝ)} := by
  rw [cylinderCollarTop, range_prodMap, range_id, range_comp, range_intervalCollar]
  ext ⟨x, t⟩
  refine ⟨?_, fun h => ⟨trivial, intervalFlip t, ?_, intervalFlip_intervalFlip t⟩⟩
  · rintro ⟨-, u, hu, rfl⟩
    simp only [mem_ofPred_eq, coe_intervalFlip_apply] at hu ⊢
    linarith
  · simp only [mem_ofPred_eq, coe_intervalFlip_apply] at h ⊢
    linarith

omit [TopologicalSpace M] in
theorem disjoint_range_cylinderCollar :
    Disjoint (range (cylinderCollarBot M)) (range (cylinderCollarTop M)) := by
  rw [range_cylinderCollarBot, range_cylinderCollarTop, disjoint_left]
  intro p h h'
  simp only [mem_ofPred_eq] at h h'
  linarith

/-- The boundary of `M × [0, 1]`, for `M` without boundary, is covered by the zero sections of
the two collars. -/
theorem boundary_cylinder [BoundarylessManifold I M] :
    (I.prod (𝓡∂ 1)).boundary (M × Icc (0 : ℝ) 1) =
      range (fun x : M => cylinderCollarBot M (x, 0)) ∪
        range (fun x : M => cylinderCollarTop M (x, 0)) := by
  rw [I.boundary_of_boundaryless_left, boundary_Icc]
  ext ⟨x, t⟩
  simp only [cylinderCollarBot_zero, cylinderCollarTop_zero]
  constructor
  · rintro ⟨-, rfl | rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  · rintro (⟨y, h⟩ | ⟨y, h⟩) <;> cases h <;> exact ⟨trivial, by simp [Subtype.ext_iff]⟩

end Canon.Manifold
