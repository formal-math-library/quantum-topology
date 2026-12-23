import Canon.Other.Proofs.Lemmas.Knot.SliceSurface.Slab
import Canon.Other.Proofs.Lemmas.Manifold.GenericHeight
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# A Morse height on a surface in a half-space

A compact surface in `ℝ³ × ℝ` which is neat in the half-space `t ≤ 1` is carried by a
diffeomorphism of space-time that fixes the wall `t = 1` to one whose height has finitely many
critical points, all non-degenerate, at different heights below the wall.
-/

noncomputable section

open Set Filter Module Function MeasureTheory
open scoped Topology RealInnerProductSpace ContDiff

namespace Canon.SurfaceHeight

private abbrev X := EuclideanSpace ℝ (Fin 3) × ℝ

private abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- The coordinate plane of the first two coordinates of a chart. -/
def planePoint : ℝ × ℝ →L[ℝ] R4 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The coordinates of a point of the coordinate plane. -/
lemma planePoint_apply (y : ℝ × ℝ) :
    planePoint y 0 = y.1 ∧ planePoint y 1 = y.2 ∧ planePoint y 2 = 0 ∧ planePoint y 3 = 0 := by
  simp [planePoint]

/-- The coordinate plane is embedded. -/
lemma planePoint_injective : Injective planePoint := fun a b h => by
  have h0 := congrArg (fun z : R4 => z 0) h
  have h1 := congrArg (fun z : R4 => z 1) h
  simp only [planePoint_apply] at h0 h1
  exact Prod.ext h0 h1

/-- The position of a point in the first two coordinates of a chart. -/
def planeCoord : R4 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))

/-- The two coordinates of a point of the plane. -/
lemma planeCoord_planePoint (y : ℝ × ℝ) : planeCoord (planePoint y) = y := by
  simp [planeCoord, planePoint_apply]

/-- A point with vanishing last two coordinates is in the plane. -/
lemma planePoint_planeCoord {z : R4} (h₂ : z 2 = 0) (h₃ : z 3 = 0) :
    planePoint (planeCoord z) = z := by
  ext j
  fin_cases j <;> simp [planeCoord, planePoint_apply, h₂, h₃]

/-- A chart of a surface that is neat in the half-space `t ≤ 1`. -/
structure IsChart (S : Set X) (φ : OpenPartialHomeomorph X R4) : Prop where
  /-- The chart is smooth. -/
  smooth : ContDiffOn ℝ ∞ φ φ.source
  /-- The inverse of the chart is smooth. -/
  smooth_symm : ContDiffOn ℝ ∞ φ.symm φ.target
  /-- The half-space is where the first coordinate is not negative. -/
  halfSpace : ∀ x ∈ φ.source, x.2 ≤ 1 ↔ 0 ≤ φ x 0
  /-- The surface is a half-plane. -/
  surface : ∀ x ∈ φ.source, x ∈ S ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0

/-- The surface read in a chart. -/
def param (φ : OpenPartialHomeomorph X R4) (y : ℝ × ℝ) : X := φ.symm (planePoint y)

/-- The height read in a chart. -/
def chartHeight (φ : OpenPartialHomeomorph X R4) (y : ℝ × ℝ) : ℝ := (param φ y).2

/-- The parameters of a chart. -/
def paramDomain (φ : OpenPartialHomeomorph X R4) : Set (ℝ × ℝ) := planePoint ⁻¹' φ.target

variable {S : Set X} {φ : OpenPartialHomeomorph X R4}

/-- The parameters form an open set. -/
lemma isOpen_paramDomain : IsOpen (paramDomain φ) :=
  φ.open_target.preimage planePoint.continuous

namespace IsChart

/-- The parametrisation is smooth. -/
lemma contDiffOn_param (hφ : IsChart S φ) : ContDiffOn ℝ ∞ (param φ) (paramDomain φ) :=
  hφ.smooth_symm.comp planePoint.contDiff.contDiffOn fun _ h => h

/-- A point of the surface is the value of the parametrisation at its coordinates. -/
lemma param_planeCoord (hφ : IsChart S φ) {p : X} (hp : p ∈ φ.source) (hS : p ∈ S) :
    planeCoord (φ p) ∈ paramDomain φ ∧ param φ (planeCoord (φ p)) = p := by
  obtain ⟨-, h₂, h₃⟩ := (hφ.surface p hp).1 hS
  simp only [paramDomain, mem_preimage, param, planePoint_planeCoord h₂ h₃, φ.left_inv hp]
  exact ⟨φ.map_source hp, trivial⟩

/-- The derivative of the inverse of a chart is injective. -/
lemma injective_fderiv_symm (hφ : IsChart S φ) {z : R4} (hz : z ∈ φ.target) :
    Injective (fderiv ℝ φ.symm z) := by
  have h₁ : DifferentiableAt ℝ φ.symm z :=
    (hφ.smooth_symm.contDiffAt (φ.open_target.mem_nhds hz)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ φ (φ.symm z) :=
    (hφ.smooth.contDiffAt (φ.open_source.mem_nhds (φ.map_target hz))).differentiableAt (by simp)
  have h : HasFDerivAt id ((fderiv ℝ φ (φ.symm z)).comp (fderiv ℝ φ.symm z)) z :=
    (h₂.hasFDerivAt.comp z h₁.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (φ.open_target.mem_nhds hz) fun w hw => (φ.right_inv hw).symm)
  exact LeftInverse.injective fun u => DFunLike.congr_fun (h.unique (hasFDerivAt_id z)) u

/-- The parametrisation is an immersion. -/
lemma injective_fderiv_param (hφ : IsChart S φ) {y : ℝ × ℝ} (hy : y ∈ paramDomain φ) :
    Injective (fderiv ℝ (param φ) y) := by
  have h₁ : DifferentiableAt ℝ φ.symm (planePoint y) :=
    (hφ.smooth_symm.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)
  have h : HasFDerivAt (param φ) ((fderiv ℝ φ.symm (planePoint y)).comp planePoint) y :=
    h₁.hasFDerivAt.comp y planePoint.hasFDerivAt
  rw [h.fderiv]
  exact (hφ.injective_fderiv_symm hy).comp planePoint_injective

/-- A point of the chart on the wall is exactly one whose first coordinate vanishes. -/
lemma wall_iff (hφ : IsChart S φ) {p : X} (hp : p ∈ φ.source) : p.2 = 1 ↔ φ p 0 = 0 := by
  constructor
  · intro h
    refine le_antisymm ?_ ((hφ.halfSpace p hp).1 h.le)
    by_contra! h0
    have hnear : ∀ᶠ x in 𝓝 p, x.2 ≤ 1 := by
      filter_upwards [φ.open_source.mem_nhds hp,
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.comp
          (φ.continuousAt hp)).eventually (lt_mem_nhds h0)] with x hx hx'
      exact (hφ.halfSpace x hx).2 (le_of_lt hx')
    have hc : Tendsto (fun s : ℝ => (p.1, p.2 + s)) (𝓝 0) (𝓝 p) := by
      have : Continuous fun s : ℝ => (p.1, p.2 + s) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually hnear)
    have := h' (y := ε / 2) (by simp [abs_of_pos hε]; linarith)
    simp only [h] at this
    linarith
  · intro h
    refine le_antisymm ((hφ.halfSpace p hp).2 h.ge) ?_
    by_contra! hlt
    have hnear : ∀ᶠ z in 𝓝 (φ p), 0 ≤ z 0 := by
      have hcont : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
        simpa [φ.left_inv hp] using (φ.continuousAt_symm (φ.map_source hp)).tendsto
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hp),
        hcont.eventually ((continuous_snd.tendsto p).eventually (gt_mem_nhds hlt))] with z hz hz'
      simpa [φ.right_inv hz] using (hφ.halfSpace _ (φ.map_target hz)).1 (le_of_lt hz')
    have hc : Tendsto (fun s : ℝ => φ p - s • EuclideanSpace.single 0 1) (𝓝 0) (𝓝 (φ p)) := by
      have : Continuous fun s : ℝ => φ p - s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
        fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually hnear)
    have := h' (y := ε / 2) (by simp [abs_of_pos hε]; linarith)
    simp [h] at this
    linarith

/-- The height has no critical point on the wall. -/
lemma chartHeight_regular (hφ : IsChart S φ) {y : ℝ × ℝ} (hy : y ∈ paramDomain φ)
    (hy₀ : y.1 = 0) : fderiv ℝ (chartHeight φ) y ≠ 0 := by
  intro h
  set z := planePoint y
  have hz₀ : z 0 = 0 := by simp [z, planePoint_apply, hy₀]
  have hd : DifferentiableAt ℝ φ.symm z :=
    (hφ.smooth_symm.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)
  set L : R4 →L[ℝ] X := fderiv ℝ φ.symm z
  set g : R4 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ _ ℝ).comp L
  have hg : HasFDerivAt (fun w => (φ.symm w).2) g z := hasFDerivAt_snd.comp z hd.hasFDerivAt
  have hplane : ∀ v, g (planePoint v) = 0 := fun v => by
    have := ((HasFDerivAt.comp (g := fun w => (φ.symm w).2) y hg planePoint.hasFDerivAt).fderiv)
    rw [show ((fun w => (φ.symm w).2) ∘ planePoint) = chartHeight φ from rfl, h] at this
    exact (DFunLike.congr_fun this v).symm
  have hwall : ∀ v : R4, v 0 = 0 → g v = 0 := fun v hv => by
    have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h₁ : HasDerivAt (fun s : ℝ => (φ.symm (z + s • v)).2) (g v) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq 0 hg hline (by simp)
    have hev : ∀ᶠ s : ℝ in 𝓝 0, (φ.symm (z + s • v)).2 = 1 := by
      have ht : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
        simpa using hline.continuousAt.tendsto
      filter_upwards [ht.eventually (φ.open_target.mem_nhds hy)] with s hs
      rw [hφ.wall_iff (φ.map_target hs), φ.right_inv hs]
      simp [hz₀, hv]
    exact h₁.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
  have hall : ∀ v, g v = 0 := fun v => by
    have hsum : v = planePoint (v 0, 0) + (v - planePoint (v 0, 0)) := by abel
    rw [hsum, map_add, hplane, hwall _ (by simp [planePoint_apply]), add_zero]
  have hsurj : Surjective L := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp) |>.1 (hφ.injective_fderiv_symm hy)
  obtain ⟨v, hv⟩ := hsurj (0, 1)
  simpa [g, hv] using hall v

end IsChart

/-! ### The perturbations -/

/-- The immersion of the open half-space by which the height is perturbed. -/
def coneMap (p : X) : R4 := (1 - p.2) • !₂[p.1 0, p.1 1, p.1 2, 1]

/-- The perturbing immersion is smooth. -/
lemma contDiff_coneMap : ContDiff ℝ ∞ coneMap := by
  refine ContDiff.smul (contDiff_const.sub contDiff_snd) (contDiff_euclidean.2 fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The perturbing immersion is injective on the open half-space. -/
lemma coneMap_injOn : InjOn coneMap {p : X | p.2 < 1} := fun p hp q hq h => by
  have h3 := congrArg (fun z : R4 => z 3) h
  simp [coneMap] at h3
  have hj : ∀ j : Fin 3, p.1 j = q.1 j := fun j => by
    have hj' := congrArg (fun z : R4 => z j.castSucc) h
    have hne : 1 - p.2 ≠ 0 := (sub_pos.2 hp).ne'
    fin_cases j <;> simp [coneMap, h3] at hj' <;>
      exact (hj'.resolve_right (by simpa [h3] using hne))
  exact Prod.ext (PiLp.ext hj) h3

/-- The perturbing immersion is an immersion on the open half-space. -/
lemma injective_fderiv_coneMap {p : X} (hp : p.2 < 1) : Injective (fderiv ℝ coneMap p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : HasFDerivAt coneMap (fderiv ℝ coneMap p) p :=
    (contDiff_coneMap.differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h₁ : HasDerivAt (fun s : ℝ => coneMap (p + s • v)) 0 0 :=
    hv ▸ HasFDerivAt.comp_hasDerivAt_of_eq 0 hd hline (by simp)
  have hj : ∀ j : Fin 4, HasDerivAt (fun s : ℝ => coneMap (p + s • v) j) 0 0 := fun j => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0 h₁
  have hb : HasDerivAt (fun s : ℝ => 1 - (p.2 + s * v.2)) (-v.2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2).const_sub 1
  have h2 : v.2 = 0 := by
    have := (hj 3).unique (by simpa [coneMap] using hb)
    linarith
  have h1 : ∀ j : Fin 3, v.1 j = 0 := fun j => by
    have ha : HasDerivAt (fun s : ℝ => p.1 j + s * v.1 j) (v.1 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.1 j)).const_add (p.1 j)
    have h' : HasDerivAt (fun s : ℝ => coneMap (p + s • v) j.castSucc)
        (-v.2 * p.1 j + (1 - p.2) * v.1 j) 0 := by
      fin_cases j <;> simpa [coneMap] using hb.fun_mul ha
    have := (hj j.castSucc).unique h'
    simp [h2, (sub_pos.2 hp).ne'] at this
    exact this
  exact Prod.ext (PiLp.ext h1) h2

/-- The shift of the height: `t ↦ t + (1 - t) g x`. -/
def shiftMap (g : EuclideanSpace ℝ (Fin 3) → ℝ) (p : X) : X :=
  (p.1, p.2 + (1 - p.2) * g p.1)

/-- The inverse of `shiftMap g` when `g < 1`. -/
def shiftInv (g : EuclideanSpace ℝ (Fin 3) → ℝ) (p : X) : X :=
  (p.1, (p.2 - g p.1) / (1 - g p.1))

/-- The shift by a function smaller than one, as a homeomorphism. -/
def shiftHomeo {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g) (hg₁ : ∀ x, g x < 1) :
    X ≃ₜ X where
  toFun := shiftMap g
  invFun := shiftInv g
  left_inv p := by
    have := (sub_pos.2 (hg₁ p.1)).ne'
    simp only [shiftInv, shiftMap]
    exact Prod.ext rfl (by field_simp; ring)
  right_inv p := by
    have := (sub_pos.2 (hg₁ p.1)).ne'
    simp only [shiftInv, shiftMap]
    exact Prod.ext rfl (by field_simp; ring)
  continuous_toFun := by unfold shiftMap; fun_prop
  continuous_invFun := by
    unfold shiftInv
    exact continuous_fst.prodMk ((continuous_snd.sub (hg.comp continuous_fst)).div
      (continuous_const.sub (hg.comp continuous_fst)) fun p => (sub_pos.2 (hg₁ p.1)).ne')

/-- Read through a parametrisation, the shifted height is the perturbed height. -/
lemma chartHeight_eventuallyEq {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : Continuous g)
    (hg₁ : ∀ x, g x < 1) {b : R4} {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hgb : ∀ x ∈ V, g x = ⟪b, !₂[x 0, x 1, x 2, 1]⟫) {y : ℝ × ℝ} (hy : y ∈ paramDomain φ)
    (hyV : (param φ y).1 ∈ V) :
    chartHeight ((shiftHomeo hg hg₁).symm.toOpenPartialHomeomorph.trans φ) =ᶠ[𝓝 y]
      GenericHeight.height (chartHeight φ) (coneMap ∘ param φ) b := by
  have hc : ContinuousAt (fun y => (param φ y).1) y :=
    continuous_fst.continuousAt.comp
      ((φ.continuousAt_symm hy).comp planePoint.continuous.continuousAt)
  filter_upwards [hc.eventually (hV.mem_nhds hyV)] with z hz
  change ((shiftMap g) (param φ z)).2 = _
  simp only [shiftMap, GenericHeight.height, chartHeight, Function.comp_apply, coneMap,
    real_inner_smul_right, hgb _ hz]

local instance : MeasurableSpace R4 := borel _
local instance : BorelSpace R4 := ⟨rfl⟩

/-- Arbitrarily near zero there is a vector whose perturbations have, in countably many charts,
only non-degenerate critical points, at different heights when their points differ. -/
lemma exists_generic {ι : Type*} [Countable ι] (φ : ι → OpenPartialHomeomorph X R4)
    (hφ : ∀ i, IsChart S (φ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : R4, ‖b‖ < ε ∧
      (∀ i, ∀ y ∈ paramDomain (φ i), (param (φ i) y).2 < 1 →
        let h := GenericHeight.height (chartHeight (φ i)) (coneMap ∘ param (φ i)) b
        fderiv ℝ h y = 0 → Injective (fderiv ℝ (fderiv ℝ h) y)) ∧
      ∀ i j, ∀ y ∈ paramDomain (φ i), ∀ y' ∈ paramDomain (φ j),
        (param (φ i) y).2 < 1 → (param (φ j) y').2 < 1 → param (φ i) y ≠ param (φ j) y' →
        let h := GenericHeight.height (chartHeight (φ i)) (coneMap ∘ param (φ i)) b
        let h' := GenericHeight.height (chartHeight (φ j)) (coneMap ∘ param (φ j)) b
        fderiv ℝ h y = 0 → fderiv ℝ h' y' = 0 → h y ≠ h' y' := by
  let μ : Measure R4 := (stdOrthonormalBasis ℝ R4).toBasis.addHaar
  let O : ι → Set (ℝ × ℝ) := fun i => paramDomain (φ i) ∩ (fun y => (param (φ i) y).2) ⁻¹' Iio 1
  let U : ι → ℝ × ℝ → ℝ := fun i => chartHeight (φ i)
  let W : ι → ℝ × ℝ → R4 := fun i => coneMap ∘ param (φ i)
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (contDiff_snd.comp_contDiffOn (hφ i).contDiffOn_param).continuousOn.isOpen_inter_preimage
      isOpen_paramDomain isOpen_Iio
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hU : ∀ i, ContDiffOn ℝ 2 (U i) (O i) := fun i =>
    ((contDiff_snd.comp_contDiffOn (hφ i).contDiffOn_param).of_le h2).mono inter_subset_left
  have hW : ∀ i, ContDiffOn ℝ 2 (W i) (O i) := fun i =>
    ((contDiff_coneMap.comp_contDiffOn (hφ i).contDiffOn_param).of_le h2).mono inter_subset_left
  have hinj : ∀ i, ∀ y ∈ O i, Injective (fderiv ℝ (W i) y) := fun i y hy => by
    simp only [W]
    rw [fderiv_comp y (contDiff_coneMap.differentiable (by simp) _)
      (((hφ i).contDiffOn_param.differentiableOn (by simp)).differentiableAt
        (isOpen_paramDomain.mem_nhds hy.1))]
    exact (injective_fderiv_coneMap hy.2).comp ((hφ i).injective_fderiv_param hy.1)
  have hd : ∀ i, ∀ y ∈ O i, ∀ b,
      fderiv ℝ (GenericHeight.height (U i) (W i) b) y = GenericHeight.diff (U i) (W i) b y ∧
      fderiv ℝ (fderiv ℝ (GenericHeight.height (U i) (W i) b)) y =
        fderiv ℝ (GenericHeight.diff (U i) (W i) b) y := fun i y hy b => by
    have h : ∀ z ∈ O i, fderiv ℝ (GenericHeight.height (U i) (W i) b) z =
        GenericHeight.diff (U i) (W i) b z := fun z hz =>
      (GenericHeight.hasFDerivAt_height
        (((hU i).differentiableOn two_ne_zero).differentiableAt ((hO i).mem_nhds hz))
        (((hW i).differentiableOn two_ne_zero).differentiableAt ((hO i).mem_nhds hz)) b).fderiv
    exact ⟨h y hy, Filter.EventuallyEq.fderiv_eq (eventually_of_mem ((hO i).mem_nhds hy) h)⟩
  let B₁ : ι → Set R4 := fun i => {b | ∃ y ∈ O i, GenericHeight.diff (U i) (W i) b y = 0 ∧
    ¬ Injective (fderiv ℝ (GenericHeight.diff (U i) (W i) b) y)}
  let B₂ : ι → ι → Set R4 := fun i j => {b | ∃ y ∈ O i, ∃ y' ∈ O j, W i y ≠ W j y' ∧
    GenericHeight.diff (U i) (W i) b y = 0 ∧
    Injective (fderiv ℝ (GenericHeight.diff (U i) (W i) b) y) ∧
    GenericHeight.diff (U j) (W j) b y' = 0 ∧
    Injective (fderiv ℝ (GenericHeight.diff (U j) (W j) b) y') ∧
    GenericHeight.height (U i) (W i) b y = GenericHeight.height (U j) (W j) b y'}
  have hnull : μ ((⋃ i, B₁ i) ∪ ⋃ i, ⋃ j, B₂ i j) = 0 := measure_union_null
    (measure_iUnion_null fun i => GenericHeight.null_degenerate μ (hO i) (hU i) (hW i) (hinj i))
    (measure_iUnion_null fun i => measure_iUnion_null fun j =>
      GenericHeight.null_equal_values μ (hO i) (hU i) (hW i) (hinj i) (hO j) (hU j) (hW j) (hinj j))
  obtain ⟨b, hb, hgood⟩ := Skein.exists_mem_notMem_of_null μ Metric.isOpen_ball
    (Metric.nonempty_ball.2 hε) hnull
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hgood
  have hnd : ∀ i, ∀ y ∈ O i, GenericHeight.diff (U i) (W i) b y = 0 →
      Injective (fderiv ℝ (GenericHeight.diff (U i) (W i) b) y) := fun i y hy h => by
    by_contra hn
    exact hgood.1 i ⟨y, hy, h, hn⟩
  refine ⟨b, mem_ball_zero_iff.1 hb, fun i y hy hlt => ?_, fun i j y hy y' hy' hlt hlt' hne => ?_⟩
  · intro h hz
    rw [show fderiv ℝ (fderiv ℝ h) y = _ from (hd i y ⟨hy, hlt⟩ b).2]
    exact hnd i y ⟨hy, hlt⟩ ((hd i y ⟨hy, hlt⟩ b).1.symm.trans hz)
  · intro h h' hz hz' heq
    have e := (hd i y ⟨hy, hlt⟩ b).1.symm.trans hz
    have e' := (hd j y' ⟨hy', hlt'⟩ b).1.symm.trans hz'
    exact hgood.2 i j ⟨y, ⟨hy, hlt⟩, y', ⟨hy', hlt'⟩,
      fun hW' => hne (coneMap_injOn hlt hlt' hW'), e, hnd i y ⟨hy, hlt⟩ e, e',
      hnd j y' ⟨hy', hlt'⟩ e', heq⟩

/-- A chart carried along by a diffeomorphism that preserves the half-space. -/
lemma IsChart.push (hφ : IsChart S φ) (Φ : X ≃ₜ X) (h₁ : ContDiff ℝ ∞ Φ)
    (h₂ : ContDiff ℝ ∞ Φ.symm) (h₃ : ∀ p, (Φ p).2 ≤ 1 ↔ p.2 ≤ 1) :
    IsChart (Φ '' S) (Φ.symm.toOpenPartialHomeomorph.trans φ) where
  smooth := hφ.smooth.comp h₂.contDiffOn fun x hx => hx.2
  smooth_symm := h₁.comp_contDiffOn (hφ.smooth_symm.mono inter_subset_left)
  halfSpace x hx := by
    have h := h₃ (Φ.symm x)
    rw [Φ.apply_symm_apply] at h
    exact h.trans (hφ.halfSpace _ hx.2)
  surface x hx := by
    rw [← Φ.preimage_symm]
    exact hφ.surface _ hx.2

/-- The first coordinate is positive below the wall. -/
lemma IsChart.planeCoord_fst_pos (hφ : IsChart S φ) {p : X} (hp : p ∈ φ.source) (hlt : p.2 < 1) :
    0 < (planeCoord (φ p)).1 :=
  lt_of_le_of_ne ((hφ.halfSpace p hp).1 hlt.le)
    fun h => hlt.ne ((hφ.wall_iff hp).2 h.symm)

/-- Whether a point below the wall is critical does not depend on the chart. -/
lemma IsChart.fderiv_chartHeight_eq_zero {ψ : OpenPartialHomeomorph X R4} (hφ : IsChart S φ)
    (hψ : IsChart S ψ) {p : X} (hS : p ∈ S) (hp : p ∈ φ.source) (hp' : p ∈ ψ.source)
    (hlt : p.2 < 1) (h : fderiv ℝ (chartHeight ψ) (planeCoord (ψ p)) = 0) :
    fderiv ℝ (chartHeight φ) (planeCoord (φ p)) = 0 := by
  obtain ⟨hy, hpy⟩ := hφ.param_planeCoord hp hS
  set y := planeCoord (φ p)
  obtain ⟨hy', -⟩ := hψ.param_planeCoord hp' hS
  let T : ℝ × ℝ → ℝ × ℝ := fun z => planeCoord (ψ (param φ z))
  have hparam : DifferentiableAt ℝ (param φ) y :=
    (hφ.contDiffOn_param.differentiableOn (by simp)).differentiableAt
      (isOpen_paramDomain.mem_nhds hy)
  have hψd : DifferentiableAt ℝ ψ (param φ y) := by
    rw [hpy]
    exact (hψ.smooth.differentiableOn (by simp)).differentiableAt (ψ.open_source.mem_nhds hp')
  have hT : DifferentiableAt ℝ T y :=
    planeCoord.differentiableAt.comp y (hψd.comp y hparam)
  have heq : chartHeight φ =ᶠ[𝓝 y] fun z => chartHeight ψ (T z) := by
    have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 y, 0 ≤ z.1 :=
      ((continuous_fst.tendsto y).eventually (lt_mem_nhds (hφ.planeCoord_fst_pos hp hlt))).mono
        fun z hz => le_of_lt hz
    have hsrc : ∀ᶠ z in 𝓝 y, param φ z ∈ ψ.source := by
      apply hparam.continuousAt.eventually
      rw [hpy]
      exact ψ.open_source.mem_nhds hp'
    filter_upwards [hpos, hsrc, isOpen_paramDomain.mem_nhds hy] with z hz hzs hzd
    have hmem : param φ z ∈ S := (hφ.surface _ (φ.map_target hzd)).2 (by
      simp [φ.right_inv hzd, planePoint_apply, hz])
    simp only [T, chartHeight, (hψ.param_planeCoord hzs hmem).2]
  rw [heq.fderiv_eq]
  have hψT : DifferentiableAt ℝ (chartHeight ψ) (T y) := by
    simp only [T, hpy]
    exact ((contDiff_snd.comp_contDiffOn hψ.contDiffOn_param).differentiableOn
      (by simp)).differentiableAt (isOpen_paramDomain.mem_nhds hy')
  rw [show (fun z => chartHeight ψ (T z)) = chartHeight ψ ∘ T from rfl, fderiv_comp y hψT hT]
  simp only [T, hpy, h, ContinuousLinearMap.zero_comp]

/-- Finitely many critical points, all non-degenerate and at different heights below the wall: a
chart at each point shows which kind of point it is. -/
def HasMorseHeight (S : Set X) : Prop :=
  ∃ C : Set X, C.Finite ∧ C ⊆ S ∧ InjOn Prod.snd C ∧ (∀ p ∈ C, p.2 < 1) ∧
    ∀ p ∈ S, ∃ φ, IsChart S φ ∧ p ∈ φ.source ∧
      (p ∈ C ↔ fderiv ℝ (chartHeight φ) (planeCoord (φ p)) = 0) ∧
      (p ∈ C → Injective (fderiv ℝ (fderiv ℝ (chartHeight φ)) (planeCoord (φ p))))

/-- Countably many charts cover the part of the surface below the wall, and whether a point is
critical, with the height shifted, is read in any of them; such a surface has Morse height once
these readings are non-degenerate and separate the heights. -/
theorem hasMorseHeight_of_charts {ι : Type*} (φ : ι → OpenPartialHomeomorph X R4)
    (hS : IsCompact S) (hle : ∀ p ∈ S, p.2 ≤ 1) (hφ : ∀ i, IsChart S (φ i))
    (hcov : ∀ p ∈ S, ∃ i, p ∈ (φ i).source)
    (hnd : ∀ i, ∀ p ∈ S, p ∈ (φ i).source → p.2 < 1 →
      fderiv ℝ (chartHeight (φ i)) (planeCoord ((φ i) p)) = 0 →
      Injective (fderiv ℝ (fderiv ℝ (chartHeight (φ i))) (planeCoord ((φ i) p))))
    (hne : ∀ i j, ∀ p ∈ S, ∀ q ∈ S, p ∈ (φ i).source → q ∈ (φ j).source → p.2 < 1 → q.2 < 1 →
      p ≠ q → fderiv ℝ (chartHeight (φ i)) (planeCoord ((φ i) p)) = 0 →
      fderiv ℝ (chartHeight (φ j)) (planeCoord ((φ j) q)) = 0 → p.2 ≠ q.2) :
    HasMorseHeight S := by
  let C : Set X := {p | p ∈ S ∧ p.2 < 1 ∧ ∀ i, p ∈ (φ i).source →
    fderiv ℝ (chartHeight (φ i)) (planeCoord ((φ i) p)) = 0}
  have hwall : ∀ i, ∀ p ∈ S, p ∈ (φ i).source → p.2 = 1 →
      fderiv ℝ (chartHeight (φ i)) (planeCoord ((φ i) p)) ≠ 0 := fun i p hp hi h1 =>
    (hφ i).chartHeight_regular ((hφ i).param_planeCoord hi hp).1 (((hφ i).wall_iff hi).1 h1)
  have hmemC : ∀ i, ∀ p ∈ S, p ∈ (φ i).source →
      (p ∈ C ↔ fderiv ℝ (chartHeight (φ i)) (planeCoord ((φ i) p)) = 0) := by
    refine fun i p hp hi => ⟨fun h => h.2.2 i hi, fun h => ?_⟩
    have hlt : p.2 < 1 := lt_of_le_of_ne (hle p hp) fun h1 => hwall i p hp hi h1 h
    exact ⟨hp, hlt, fun j hj => (hφ j).fderiv_chartHeight_eq_zero (hφ i) hp hj hi hlt h⟩
  have hiso : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, q ∈ C → q = p := by
    intro p hp
    obtain ⟨i, hi⟩ := hcov p hp
    obtain ⟨hy, -⟩ := (hφ i).param_planeCoord hi hp
    set y := planeCoord ((φ i) p)
    have h2 : ContDiffAt ℝ 2 (chartHeight (φ i)) y :=
      ((contDiff_snd.comp_contDiffOn (hφ i).contDiffOn_param).contDiffAt
        (isOpen_paramDomain.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (chartHeight (φ i))) y := h2.fderiv_right le_rfl
    have hnear : ∀ᶠ z in 𝓝 y, fderiv ℝ (chartHeight (φ i)) z = 0 → z = y := by
      by_cases h0 : fderiv ℝ (chartHeight (φ i)) y = 0
      · have hlt : p.2 < 1 := lt_of_le_of_ne (hle p hp) fun e => hwall i p hp hi e h0
        obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
          (fderiv ℝ (fderiv ℝ (chartHeight (φ i))) y).toLinearMap
          (LinearMap.ker_eq_bot.2 (hnd i p hp hi hlt h0))
        have := eventually_nhdsWithin_iff.1
          ((h1.differentiableAt one_ne_zero).hasFDerivAt.eventually_ne
            ⟨K, hK⟩ (c := 0))
        filter_upwards [this] with z hz hz0
        by_contra hzy
        exact hz hzy hz0
      · filter_upwards [h1.continuousAt.eventually_ne h0] with z hz hz0
        exact absurd hz0 hz
    have hc : ContinuousAt (fun q => planeCoord ((φ i) q)) p :=
      planeCoord.continuous.continuousAt.comp ((φ i).continuousAt hi)
    filter_upwards [(φ i).open_source.mem_nhds hi, hc.eventually hnear] with q hq hq' hqC
    have := hq' (hqC.2.2 i hq)
    rw [← ((hφ i).param_planeCoord hq hqC.1).2, this, ((hφ i).param_planeCoord hi hp).2]
  have hfin : C.Finite := by
    obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover (fun p => {q | q ∈ C → q = p}) hiso
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq.1)
    rwa [show q = p from hqp hq]
  refine ⟨C, hfin, fun p hp => hp.1, fun p hp q hq heq => ?_, fun p hp => hp.2.1, fun p hp => ?_⟩
  · obtain ⟨i, hi⟩ := hcov p hp.1
    obtain ⟨j, hj⟩ := hcov q hq.1
    by_contra hpq
    exact hne i j p hp.1 q hq.1 hi hj hp.2.1 hq.2.1 hpq (hp.2.2 i hi) (hq.2.2 j hj) heq
  · obtain ⟨i, hi⟩ := hcov p hp
    exact ⟨φ i, hφ i, hi, hmemC i p hp hi, fun h => hnd i p hp hi h.2.1 (h.2.2 i hi)⟩

/-- A surface neat in the half-space is carried to one with Morse height by a diffeomorphism which
fixes the wall pointwise and is the identity in the space coordinates. -/
theorem exists_hasMorseHeight (hS : IsCompact S) (hle : ∀ p ∈ S, p.2 ≤ 1)
    (hpos : ∀ p ∈ S, 0 < p.2) (hchart : ∀ p ∈ S, ∃ φ, IsChart S φ ∧ p ∈ φ.source) :
    ∃ Φ : X ≃ₜ X, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧ (∀ p, (Φ p).1 = p.1) ∧
      (∀ p, p.2 = 1 → Φ p = p) ∧ (∀ p, (Φ p).2 ≤ 1 ↔ p.2 ≤ 1) ∧
      (∀ p ∈ S, 0 < (Φ p).2) ∧ HasMorseHeight (Φ '' S) := by
  choose φ hφ hmem using fun p : S => hchart p p.2
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨t, ht⟩ :=
      isCompact_univ.elim_finite_subcover (fun p : S => ((↑) : S → X) ⁻¹' (φ p).source)
    (fun p => (φ p).open_source.preimage continuous_subtype_val)
    fun p _ => mem_iUnion.2 ⟨p, hmem p⟩
  have hcov : ∀ p ∈ S, ∃ i : t, p ∈ (φ i).source := fun p hp => by
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht (mem_univ ⟨p, hp⟩))
    exact ⟨⟨i, hi⟩, hpi⟩
  obtain ⟨R₀, hR₀⟩ := (hS.image continuous_fst).isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 3))
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨|R₀| + 1, |R₀| + 2, by positivity, by linarith⟩
  let q : EuclideanSpace ℝ (Fin 3) → R4 := fun x => ρ x • !₂[x 0, x 1, x 2, 1]
  have hq : ContDiff ℝ ∞ q := by
    refine ρ.contDiff.smul (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp <;> fun_prop
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖q x‖ ≤ M :=
    hq.continuous.bounded_above_of_compact_support (ρ.hasCompactSupport.smul_right)
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ, 0 < δ ∧ ∀ p ∈ S, δ ≤ p.2 := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨p.2, hpos p hp, fun x hx => hmin hx⟩
  set κ := min δ 1 / 3
  have hκ : 0 < κ := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨b, hb, hnd, hne⟩ :=
    exists_generic (fun i : t => φ i) (fun i => hφ i) (ε := κ / (M + 1)) (by positivity)
  set g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ⟪b, q x⟫
  have hg : ContDiff ℝ ∞ g := contDiff_const.inner ℝ hq
  have hgκ : ∀ x, |g x| ≤ κ := fun x => by
    refine (abs_real_inner_le_norm b (q x)).trans
      ((mul_le_mul hb.le (hM x) (norm_nonneg _) (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hκ1 : κ ≤ 1 / 3 := by
    simp only [κ]
    linarith [min_le_right δ 1]
  have hκδ : κ ≤ δ / 3 := by
    simp only [κ]
    linarith [min_le_left δ 1]
  have hg₁ : ∀ x, g x < 1 := fun x => by linarith [le_abs_self (g x), hgκ x]
  set Φ := shiftHomeo hg.continuous hg₁
  have hΦ₂ : ∀ p, (Φ p).2 ≤ 1 ↔ p.2 ≤ 1 := fun p => by
    change p.2 + (1 - p.2) * g p.1 ≤ 1 ↔ _
    have h := hg₁ p.1
    constructor <;> intro h' <;> nlinarith
  have hΦlt : ∀ p : X, (Φ p).2 < 1 ↔ p.2 < 1 := fun p => by
    change p.2 + (1 - p.2) * g p.1 < 1 ↔ _
    have h := hg₁ p.1
    constructor <;> intro h' <;> nlinarith
  have hsmooth : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prodMk (contDiff_snd.add ((contDiff_const.sub contDiff_snd).mul
      (hg.comp contDiff_fst)))
  have hsmooth' : ContDiff ℝ ∞ Φ.symm :=
    contDiff_fst.prodMk ((contDiff_snd.sub (hg.comp contDiff_fst)).div
      (contDiff_const.sub (hg.comp contDiff_fst)) fun p => (sub_pos.2 (hg₁ p.1)).ne')
  have hball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (|R₀| + 1),
      g x = ⟪b, !₂[x 0, x 1, x 2, 1]⟫ := fun x hx => by
    simp only [g, q, ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_smul]
  have hSball : ∀ p ∈ S, p.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (|R₀| + 1) :=
    fun p hp => mem_ball_zero_iff.2 (by
      have := mem_closedBall_zero_iff.1 (hR₀ (mem_image_of_mem Prod.fst hp))
      linarith [le_abs_self R₀])
  have hfix : ∀ p : X, p.2 = 1 → Φ p = p := fun p hp => by
    change (p.1, p.2 + (1 - p.2) * g p.1) = p
    simp [hp, Prod.ext_iff]
  refine ⟨Φ, hsmooth, hsmooth', fun p => rfl, hfix, hΦ₂, fun p hp => ?_, ?_⟩
  · change 0 < p.2 + (1 - p.2) * g p.1
    have h1 := abs_le.1 (hgκ p.1)
    have h2 := hle p hp
    have h3 := hδS p hp
    nlinarith [mul_le_mul_of_nonneg_left h1.1 (sub_nonneg.2 h2)]
  refine hasMorseHeight_of_charts (fun i : t => Φ.symm.toOpenPartialHomeomorph.trans (φ i))
    (hS.image Φ.continuous) (fun p hp => ?_) (fun i => (hφ i).push Φ hsmooth hsmooth' hΦ₂)
    (fun p hp => ?_) (fun i p hp hi hlt => ?_) (fun i j p hp p' hp' hi hj hlt hlt' hpq => ?_)
  · obtain ⟨x, hx, rfl⟩ := hp
    exact (hΦ₂ x).2 (hle x hx)
  · obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨i, trivial, by simpa using hi⟩
  · obtain ⟨x, hx, rfl⟩ := hp
    have hxi : x ∈ (φ i).source := by simpa using hi.2
    obtain ⟨hy, hxy⟩ := (hφ i).param_planeCoord hxi hx
    have he : planeCoord ((Φ.symm.toOpenPartialHomeomorph.trans (φ i)) (Φ x)) =
        planeCoord ((φ i) x) := by simp
    rw [he]
    have hev := chartHeight_eventuallyEq hg.continuous hg₁ Metric.isOpen_ball hball hy
      (by rw [hxy]; exact hSball x hx)
    rw [hev.fderiv_eq, hev.fderiv.fderiv_eq]
    exact hnd i _ hy (by rw [hxy]; exact (hΦlt x).1 hlt)
  · obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨x', hx', rfl⟩ := hp'
    have hxi : x ∈ (φ i).source := by simpa using hi.2
    have hxj : x' ∈ (φ j).source := by simpa using hj.2
    obtain ⟨hy, hxy⟩ := (hφ i).param_planeCoord hxi hx
    obtain ⟨hy', hxy'⟩ := (hφ j).param_planeCoord hxj hx'
    have he : planeCoord ((Φ.symm.toOpenPartialHomeomorph.trans (φ i)) (Φ x)) =
        planeCoord ((φ i) x) := by simp
    have he' : planeCoord ((Φ.symm.toOpenPartialHomeomorph.trans (φ j)) (Φ x')) =
        planeCoord ((φ j) x') := by simp
    rw [he, he']
    have hev := chartHeight_eventuallyEq hg.continuous hg₁ Metric.isOpen_ball hball hy
      (by rw [hxy]; exact hSball x hx)
    have hev' := chartHeight_eventuallyEq hg.continuous hg₁ Metric.isOpen_ball hball hy'
      (by rw [hxy']; exact hSball x' hx')
    rw [hev.fderiv_eq, hev'.fderiv_eq]
    intro h0 h0'
    have hkey := hne i j _ hy _ hy' (by rw [hxy]; exact (hΦlt x).1 hlt)
      (by rw [hxy']; exact (hΦlt x').1 hlt') (by rw [hxy, hxy']; exact fun h => hpq (h ▸ rfl))
      h0 h0'
    have hval : ∀ {k : t} {z : X}, z ∈ S → z ∈ (φ k).source →
        GenericHeight.height (chartHeight (φ k)) (coneMap ∘ param (φ k)) b
          (planeCoord ((φ k) z)) = (Φ z).2 := by
      intro k z hz hzk
      change _ = z.2 + (1 - z.2) * g z.1
      simp only [GenericHeight.height, chartHeight, Function.comp_apply,
        ((hφ k).param_planeCoord hzk hz).2, coneMap, real_inner_smul_right,
        hball _ (hSball z hz)]
    rwa [hval hx hxi, hval hx' hxj] at hkey

end Canon.SurfaceHeight

namespace Canon

open SurfaceHeight

/-- A slice surface becomes a compact surface in `ℝ³ × (0, 1]`, neat at time one where it is the
knot, homeomorphic to the surface and with Morse height. -/
theorem Knot.exists_morse_slab_surface (K : Knot) {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : IsNeatSurfaceInBall S)
    (hK : S ∩ Metric.sphere 0 1 = Subtype.val '' K.1.sphereImage) :
    ∃ T : Set SpaceTime, IsCompact T ∧ (∀ p ∈ T, 0 < p.2 ∧ p.2 ≤ 1) ∧
      {x | (x, (1 : ℝ)) ∈ T} = K.1.image ∧ Nonempty (T ≃ₜ S) ∧ HasMorseHeight T := by
  obtain ⟨T, hT, hrange, htop, ⟨e⟩, hchart⟩ := K.exists_slab_surface hS hK
  have hchart' : ∀ p ∈ T, ∃ φ, IsChart T φ ∧ p ∈ φ.source := fun p hp => by
    obtain ⟨φ, hpφ, h₁, h₂, hslab, hmem⟩ := hchart p hp
    refine ⟨φ.restrOpen {x | 0 < x.2} (isOpen_lt continuous_const continuous_snd), ⟨?_, ?_, ?_, ?_⟩,
      hpφ, (hrange p hp).1⟩
    · exact h₁.mono fun x hx => hx.1
    · exact h₂.mono fun z hz => hz.1
    · exact fun x hx => ⟨fun h => (hslab x hx.1).1 ⟨le_of_lt hx.2, h⟩,
        fun h => ((hslab x hx.1).2 h).2⟩
    · exact fun x hx => hmem x hx.1
  obtain ⟨Φ, -, -, -, hfix, hwall, hpos, hmorse⟩ := exists_hasMorseHeight hT
    (fun p hp => (hrange p hp).2) (fun p hp => (hrange p hp).1) hchart'
  refine ⟨Φ '' T, hT.image Φ.continuous, ?_, ?_, ⟨(Φ.image T).symm.trans e⟩, hmorse⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hpos p hp, (hwall p).2 (hrange p hp).2⟩
  · rw [← htop]
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      have : p = (x, 1) := Φ.injective (hpx.trans (hfix (x, 1) rfl).symm)
      change (x, (1 : ℝ)) ∈ T
      rwa [← this]
    · exact fun h => ⟨(x, 1), h, hfix _ rfl⟩

end Canon
