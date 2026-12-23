/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/Instances/Sphere.lean
  Copyright (c) 2021 Heather Macbeth. Authors: Heather Macbeth
-/
import Canon.Models.UnitUnknotSurgery

open Set Topology unitInterval ComplexConjugate
open scoped Manifold ContDiff
open Module

noncomputable section

namespace UnitUnknotSurgery

section Sphere

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]

/-- A map into `ℝ⁴` with values on the unit sphere, smooth on a set `s`, is smooth on `s` as a map
into `S³` (the local form of Mathlib's `ContMDiff.codRestrict_sphere`, with the same proof).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem contMDiffOn_codRestrict_sphere {f : M → ThreeSphere.E4} {s : Set M}
    (hf : ContMDiffOn IM 𝓘(ℝ, ThreeSphere.E4) ∞ f s)
    (hf' : ∀ x, f x ∈ Metric.sphere (0 : ThreeSphere.E4) 1) :
    ContMDiffOn IM (𝓡 3) ∞ (Set.codRestrict _ _ hf' : M → ThreeSphere.S3) s := by
  rw [contMDiffOn_iff_target]
  refine ⟨fun x hx => Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
    (hf.continuousOn x hx), ?_⟩
  intro v
  let U : _ ≃ₗᵢ[ℝ] _ :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton
        3 (ne_zero_of_mem_unit_sphere (-v))).repr
  have h : ContDiffOn ℝ ω _ Set.univ := U.contDiff.contDiffOn
  have H₁ := (h.comp_inter contDiffOn_stereoToFun).contMDiffOn
  convert! (H₁.of_le le_top).comp' hf using 1
  ext x
  have hfxv : f x = -↑v ↔ inner ℝ (f x) (-↑v : ThreeSphere.E4) = 1 := by
    have hfx : ‖f x‖ = 1 := by simpa using hf' x
    rw [inner_eq_one_iff_of_norm_eq_one hfx]
    exact norm_eq_of_mem_sphere (-v)
  simp [chartAt, ChartedSpace.chartAt, Subtype.ext_iff, hfxv, real_inner_comm]

end Sphere

/-- The first complex coordinate is additive.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c₁_add (v w : ThreeSphere.E4) : c₁ (v + w) = c₁ v + c₁ w := by
  apply Complex.ext <;> simp [c₁]

/-- The second complex coordinate is additive.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem c₂_add (v w : ThreeSphere.E4) : c₂ (v + w) = c₂ v + c₂ w := by
  apply Complex.ext <;> simp [c₂]

/-- `(a, b) ↦ (a, b) ∈ ℝ⁴` is additive.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem pack_add (a b a' b' : ℂ) : pack (a + a') (b + b') = pack a b + pack a' b' := by
  apply ext_c <;> simp [c₁_add, c₂_add]

/-- `(a, b) ↦ (a, b) ∈ ℝ⁴` is real-homogeneous.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem pack_smul (t : ℝ) (a b : ℂ) : pack (t * a) (t * b) = t • pack a b := by
  apply ext_c <;> simp

/-- The first complex coordinate as a continuous real-linear map.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def c₁L : ThreeSphere.E4 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := c₁, map_add' := c₁_add, map_smul' := fun t v => by simp [Complex.real_smul] }

/-- The second complex coordinate as a continuous real-linear map.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def c₂L : ThreeSphere.E4 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := c₂, map_add' := c₂_add, map_smul' := fun t v => by simp [Complex.real_smul] }

/-- `(a, b) ↦ (a, b) ∈ ℝ⁴` as a continuous real-linear map.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def packL : ℂ × ℂ →L[ℝ] ThreeSphere.E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => pack p.1 p.2
      map_add' := fun p q => pack_add _ _ _ _
      map_smul' := fun t p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, RingHom.id_apply]
        exact pack_smul t p.1 p.2 }

/-- The twist written with the linear maps `c₁L`, `c₂L`, `packL`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twistVec_eq :
    twistVec = fun v => packL (c₁L v * conj (c₂L v) / ((‖c₂L v‖ : ℝ) : ℂ), c₂L v) :=
  rfl

/-- The twist of `ℝ⁴` is smooth at each point with `z₂ ≠ 0`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem contDiffAt_twistVec {v : ThreeSphere.E4} (hc : c₂ v ≠ 0) :
    ContDiffAt ℝ ∞ twistVec v := by
  rw [twistVec_eq]
  have h1 : ContDiffAt ℝ ∞ (fun v => c₁L v) v := c₁L.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun v => c₂L v) v := c₂L.contDiff.contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun v => ((‖c₂L v‖ : ℝ) : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v ((contDiffAt_norm ℝ hc).comp v h2)
  have hcj : ContDiffAt ℝ ∞ (fun v => conj (c₂L v)) v :=
    Complex.conjCLE.contDiff.contDiffAt.comp v h2
  have hq := (h1.mul hcj).mul (hn.inv (by
    show ((‖c₂ v‖ : ℝ) : ℂ) ≠ 0
    exact_mod_cast norm_ne_zero_iff.2 hc))
  have e : (fun v => c₁L v * conj (c₂L v) / ((‖c₂L v‖ : ℝ) : ℂ)) =
      fun v => c₁L v * conj (c₂L v) * (((‖c₂L v‖ : ℝ) : ℂ))⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  have hq' : ContDiffAt ℝ ∞ (fun v => c₁L v * conj (c₂L v) / ((‖c₂L v‖ : ℝ) : ℂ)) v := by
    rw [e]; exact hq
  exact packL.contDiff.contDiffAt.comp v (hq'.prodMk h2)

/-- The twist is homogeneous of degree one for positive scalars.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twistVec_smul {v : ThreeSphere.E4} {s : ℝ} (hs : 0 < s) :
    twistVec (s • v) = s • twistVec v := by
  simp only [twistVec]
  rw [← pack_smul]
  congr 1
  · rw [c₁_smul, c₂_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, map_mul,
      Complex.conj_ofReal]
    by_cases h : c₂ v = 0
    · simp [h]
    · have : ((‖c₂ v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
      have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast
      field_simp
  · exact c₂_smul s v

/-- The line `t ↦ v + t u` has velocity `u`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem hasDerivAt_line (v u : ThreeSphere.E4) : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v

/-- Along a line through `v`, the twist has velocity its derivative at `v` on the direction.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem hasDerivAt_twistVec_line {v : ThreeSphere.E4} (hc : c₂ v ≠ 0) (u : ThreeSphere.E4) :
    HasDerivAt (fun t : ℝ => twistVec (v + t • u)) (fderiv ℝ twistVec v u) 0 := by
  have hA := ((contDiffAt_twistVec hc).differentiableAt (by simp)).hasFDerivAt
  have hA' : HasFDerivAt twistVec (fderiv ℝ twistVec v) (v + (0 : ℝ) • u) := by simpa using hA
  exact hA'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line v u)

/-- A coordinate of the derivative of the twist, read off a line.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fderiv_twistVec_coord {v u : ThreeSphere.E4} (hc : c₂ v ≠ 0) (i : Fin 4) {c : ℝ}
    (h : HasDerivAt (fun t : ℝ => twistVec (v + t • u) i) c 0) :
    fderiv ℝ twistVec v u i = c := by
  have h2 := (EuclideanSpace.proj i : ThreeSphere.E4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_twistVec_line hc u)
  exact h2.unique h

/-- Euler's identity for the twist: its derivative at `v` takes `v` to the twist of `v`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fderiv_twistVec_self {v : ThreeSphere.E4} (hc : c₂ v ≠ 0) :
    fderiv ℝ twistVec v v = twistVec v := by
  have hB : HasDerivAt (fun t : ℝ => (1 + t) • twistVec v) (twistVec v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (twistVec v)
  have heq : (fun t : ℝ => twistVec (v + t • v)) =ᶠ[nhds 0] fun t => (1 + t) • twistVec v := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : (0 : ℝ) < 1 + t := by have := ht.out; linarith
    rw [show v + t • v = (1 + t) • v by rw [add_smul, one_smul], twistVec_smul ht']
  exact (hasDerivAt_twistVec_line hc v).unique (hB.congr_of_eventuallyEq heq)

/-- The real part of an affine complex line has velocity the real part of its direction.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem hasDerivAt_re_line (a b : ℂ) : HasDerivAt (fun t : ℝ => (a + t * b).re) b.re 0 := by
  have : (fun t : ℝ => (a + t * b).re) = fun t => a.re + t * b.re := by
    funext t; simp
  rw [this]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b.re).const_add a.re

/-- The imaginary part of an affine complex line has velocity the imaginary part of its direction.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem hasDerivAt_im_line (a b : ℂ) : HasDerivAt (fun t : ℝ => (a + t * b).im) b.im 0 := by
  have : (fun t : ℝ => (a + t * b).im) = fun t => a.im + t * b.im := by
    funext t; simp
  rw [this]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b.im).const_add a.im

/-- The last two rows of the derivative of the twist: the twist keeps `z₂`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fderiv_twistVec_high {v : ThreeSphere.E4} (hc : c₂ v ≠ 0) (u : ThreeSphere.E4) :
    fderiv ℝ twistVec v u 2 = (c₂ u).re ∧ fderiv ℝ twistVec v u 3 = (c₂ u).im := by
  have e : ∀ t : ℝ, c₂ (twistVec (v + t • u)) = c₂ v + t * c₂ u := fun t => by
    simp [twistVec, c₂_add]
  constructor
  · apply fderiv_twistVec_coord hc
    have : (fun t : ℝ => twistVec (v + t • u) 2) = fun t : ℝ => (c₂ v + t * c₂ u).re := by
      funext t; rw [← e t]; simp [c₂]
    rw [this]; exact hasDerivAt_re_line _ _
  · apply fderiv_twistVec_coord hc
    have : (fun t : ℝ => twistVec (v + t • u) 3) = fun t : ℝ => (c₂ v + t * c₂ u).im := by
      funext t; rw [← e t]; simp [c₂]
    rw [this]; exact hasDerivAt_im_line _ _

/-- The first two rows of the derivative of the twist on a direction `u` with `z₂(u) = 0`: the
rotation of the `z₁`-plane by `z̄₂ / |z₂|`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem fderiv_twistVec_low {v : ThreeSphere.E4} (hc : c₂ v ≠ 0) (u : ThreeSphere.E4)
    (hu : c₂ u = 0) :
    fderiv ℝ twistVec v u 0 = (c₁ u * (conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ))).re ∧
      fderiv ℝ twistVec v u 1 = (c₁ u * (conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ))).im := by
  set φ := conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ)
  have e : ∀ t : ℝ, c₁ (twistVec (v + t • u)) = c₁ v * φ + t * (c₁ u * φ) := fun t => by
    simp only [twistVec, c₁_pack, c₂_add, c₁_add, c₁_smul, c₂_smul, hu, mul_zero, add_zero, φ]
    ring
  constructor
  · apply fderiv_twistVec_coord hc
    have : (fun t : ℝ => twistVec (v + t • u) 0) =
        fun t : ℝ => (c₁ v * φ + t * (c₁ u * φ)).re := by
      funext t; rw [← e t]; simp [c₁]
    rw [this]; exact hasDerivAt_re_line _ _
  · apply fderiv_twistVec_coord hc
    have : (fun t : ℝ => twistVec (v + t • u) 1) =
        fun t : ℝ => (c₁ v * φ + t * (c₁ u * φ)).im := by
      funext t; rw [← e t]; simp [c₁]
    rw [this]; exact hasDerivAt_im_line _ _

/-- The Jacobian determinant of the twist is positive (`1`, not proved here; only positivity is proved):
the matrix is block triangular, a rotation of the `z₁`-plane over the identity of the `z₂`-plane.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem det_fderiv_twistVec_pos {v : ThreeSphere.E4} (hc : c₂ v ≠ 0) :
    0 < LinearMap.det ((fderiv ℝ twistVec v : ThreeSphere.E4 →L[ℝ] ThreeSphere.E4) :
      ThreeSphere.E4 →ₗ[ℝ] ThreeSphere.E4) := by
  set φ := conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ) with hφdef
  have hφ : φ.re ^ 2 + φ.im ^ 2 = 1 := by
    have h1 : ‖φ‖ = 1 := by
      rw [hφdef, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hc)]
    have h2 := Complex.sq_norm φ
    rw [h1, Complex.normSq_apply] at h2
    nlinarith
  have L0 := fderiv_twistVec_low hc (EuclideanSpace.single 0 1) (by simp [c₂])
  have L1 := fderiv_twistVec_low hc (EuclideanSpace.single 1 1) (by simp [c₂])
  have H0 := fderiv_twistVec_high hc (EuclideanSpace.single 0 1)
  have H1 := fderiv_twistVec_high hc (EuclideanSpace.single 1 1)
  have H2 := fderiv_twistVec_high hc (EuclideanSpace.single 2 1)
  have H3 := fderiv_twistVec_high hc (EuclideanSpace.single 3 1)
  rw [← hφdef] at L0 L1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, ThreeSphere.det4]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  rw [L0.1, L0.2, L1.1, L1.2, H0.1, H0.2, H1.1, H1.2, H2.1, H2.2, H3.1, H3.2]
  simp [c₁, c₂]
  nlinarith [hφ]

/-- The twist is injective at points with `z₂ ≠ 0`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twistVec_inj {v w : ThreeSphere.E4} (hv : c₂ v ≠ 0) (h : twistVec v = twistVec w) :
    v = w := by
  have h2 : c₂ v = c₂ w := by simpa [twistVec] using congrArg c₂ h
  have h1 := congrArg c₁ h
  simp only [twistVec, c₁_pack] at h1
  rw [← h2] at h1
  have hk : conj (c₂ v) / ((‖c₂ v‖ : ℝ) : ℂ) ≠ 0 := by
    refine div_ne_zero ((map_ne_zero _).2 hv) ?_
    exact_mod_cast norm_ne_zero_iff.2 hv
  rw [mul_div_assoc, mul_div_assoc] at h1
  exact ext_c (mul_right_cancel₀ hk h1) h2

/-- The twist extended to all of `S³`, valued in `ℝ⁴`: the identity on the circle `z₂ = 0`
(a junk value there, never read: every clause below is asked on `U'`, where `z₂ ≠ 0`).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def twistAll (x : ThreeSphere.S3) : ThreeSphere.E4 :=
  if c₂ x = 0 then (x : ThreeSphere.E4) else twistVec x

/-- The extended twist takes its values on the unit sphere.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twistAll_mem (x : ThreeSphere.S3) :
    twistAll x ∈ Metric.sphere (0 : ThreeSphere.E4) 1 := by
  unfold twistAll
  split_ifs with h
  · exact x.2
  · apply mem_sphere_of_sq
    simp only [twistVec, c₁_pack, c₂_pack]
    rw [norm_twist_c₁ h]
    exact sq_add_sq_of_mem x

/-- Chain rule for a map `S` of `ℝ³` into `S³`: the derivative of `S` in `ℝ⁴` is the derivative
of the inclusion after the derivative of `S` read in the chart at `S p`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem val_chain (S : ℝ × ℝ × ℝ → ThreeSphere.S3) (p : ℝ × ℝ × ℝ)
    (hS : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ S p) :
    fderiv ℝ (fun q => (S q : ThreeSphere.E4)) p =
      (ThreeSphere.J (S p)).comp (fderiv ℝ (fun q ↦ extChartAt (𝓡 3) (S p) (S q)) p) := by
  set x := S p with hx
  set h : ℝ × ℝ × ℝ → ThreeSphere.E3 := fun q ↦ extChartAt (𝓡 3) x (S q) with hh
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S p := hS.mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ThreeSphere.E3) (extChartAt (𝓡 3) x) (S p) :=
    mdifferentiableAt_extChartAt (mem_chart_source ThreeSphere.E3 x)
  have hh' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ThreeSphere.E3) h p := hchart.comp p hT
  have hd : DifferentiableAt ℝ h p := hh'.differentiableAt
  have heq : (fun q => (S q : ThreeSphere.E4)) =ᶠ[nhds p] ThreeSphere.G x ∘ h := by
    have hopen : IsOpen (extChartAt (𝓡 3) x).source := isOpen_extChartAt_source x
    have hmem : S ⁻¹' (extChartAt (𝓡 3) x).source ∈ nhds p :=
      hS.continuousAt.preimage_mem_nhds (hopen.mem_nhds (mem_extChartAt_source x))
    filter_upwards [hmem] with q hq
    simp only [Function.comp, ThreeSphere.G, hh]
    rw [(extChartAt (𝓡 3) x).left_inv hq]
  rw [heq.fderiv_eq, fderiv_comp p
    ((ThreeSphere.G_contDiff x).differentiable (by norm_num)).differentiableAt hd,
    ThreeSphere.J_eq]

/-- A point of the 3-sphere `RoundSphereHomology.threeSphere` read as a point of the unit sphere
of `ℝ⁴` (the same point).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
def ofCarrier (x : RoundSphereHomology.threeSphere) : ThreeSphere.S3 := x

/-- An oriented cube chart of `S³` lying off the tube of the unit-framed unknot, followed by the
twist, is an oriented cube chart of `S³`: the twist is smooth and injective near the chart, and
it carries the position vector and a positive frame to the position vector and a frame whose
determinant is multiplied by the Jacobian determinant `1`.

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twistChart_mem_orientedCharts (β : C(SkeinCube, RoundSphereHomology.threeSphere))
    (hβ : β ∈ SkeinCube.orientedCharts RoundSphereHomology.threeSphere.orientation)
    (hsub : range β ⊆ fatLink.tubeComplement) :
    twistChart β hsub ∈
      SkeinCube.orientedCharts RoundSphereHomology.threeSphere.orientation := by
  obtain ⟨hT2, U, T, hU, hmem, hsm, hinj, hder, hβT⟩ := hβ
  have hW : IsOpen {x : ThreeSphere.S3 | c₂ x ≠ 0} :=
    isOpen_ne_fun (continuous_c₂.comp continuous_subtype_val) continuous_const
  set U' : Set (ℝ × ℝ × ℝ) := U ∩ T ⁻¹' {x : ThreeSphere.S3 | c₂ x ≠ 0} with hU'def
  have hU' : IsOpen U' := hsm.continuousOn.isOpen_inter_preimage hU hW
  have hcube : ∀ q : Canon.Skein.StandardBall,
      ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) ∈ U' := fun q => by
    refine ⟨hmem q, ?_⟩
    show c₂ (ofCarrier (T ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ))) : ThreeSphere.E4) ≠ 0
    rw [← hβT q]
    exact c₂_ne_zero_of_le ((mem_tubeComplement_iff _).1 (hsub ⟨_, rfl⟩))
  have hTU : ∀ q ∈ U', twistAll (T q) = twistVec (ofCarrier (T q)) := fun q hq => if_neg hq.2
  let T' : ℝ × ℝ × ℝ → ThreeSphere.S3 := fun q => ⟨twistAll (T q), twistAll_mem (T q)⟩
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ThreeSphere.E4) ∞
      (fun q => (ofCarrier (T q) : ThreeSphere.E4)) U :=
    (contMDiff_coe_sphere (n := 3)).comp_contMDiffOn hsm
  have hsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ThreeSphere.E4) ∞
      (fun q => twistAll (T q)) U' := by
    intro q hq
    have h1 := ContMDiffAt.comp_contMDiffWithinAt (g := twistVec)
      (f := fun q => (ofCarrier (T q) : ThreeSphere.E4)) (s := U') q
      (contDiffAt_twistVec hq.2).contMDiffAt ((hF q hq.1).mono (inter_subset_left (t :=
        T ⁻¹' {x : ThreeSphere.S3 | c₂ x ≠ 0})))
    exact h1.congr (fun y hy => hTU y hy) (hTU q hq)
  have hT'sm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ T' U' :=
    contMDiffOn_codRestrict_sphere hsm' (fun q => twistAll_mem (T q))
  refine ⟨hT2, U', T', hU', hcube, hT'sm, ?_, ?_, ?_⟩
  · intro p hp q hq h
    have h' := congrArg Subtype.val h
    change twistAll (T p) = twistAll (T q) at h'
    rw [hTU p hp, hTU q hq] at h'
    exact hinj hp.1 hq.1 (Subtype.ext (twistVec_inj hp.2 h'))
  · intro p hp
    obtain ⟨e, he, ho⟩ := hder p hp.1
    have hTp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ T p := hsm.contMDiffAt (hU.mem_nhds hp.1)
    have hT'p : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ T' p :=
      hT'sm.contMDiffAt (hU'.mem_nhds hp)
    have hc : c₂ (ofCarrier (T p) : ThreeSphere.E4) ≠ 0 := hp.2
    set x' := T' p with hx'def
    set e₀ := fderiv ℝ (fun y ↦ extChartAt (𝓡 3) x' (T' y)) p with he₀
    set A := fderiv ℝ twistVec (ofCarrier (T p) : ThreeSphere.E4) with hA
    have hposT : 0 < ThreeSphere.form (ofCarrier (T p) : ThreeSphere.E4)
        (ThreeSphere.J (T p)) (fun i => e (ThreeSphere.sb i)) := by
      have h1 : (ThreeSphere.sb.map e.toLinearEquiv).orientation = rayOfNeZero ℝ
          (ThreeSphere.form (ofCarrier (T p) : ThreeSphere.E4) (ThreeSphere.J (T p)))
          (ThreeSphere.form_ne_zero _) := by
        rw [Module.Basis.orientation_map, ThreeSphere.sb_orientation, ho]
        exact ThreeSphere.reindex_oFun _
      have h2 := (ThreeSphere.orientation_eq_ray_iff _ _ _).1 h1
      have h3 : ⇑(ThreeSphere.sb.map e.toLinearEquiv) = fun i => e (ThreeSphere.sb i) :=
        funext fun i => Module.Basis.map_apply _ _ _
      rw [h3] at h2
      exact h2
    rw [ThreeSphere.form_apply'] at hposT
    have hdF : DifferentiableAt ℝ (fun q => (ofCarrier (T q) : ThreeSphere.E4)) p :=
      ((hF.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)).differentiableAt
    have hDF : fderiv ℝ (fun q => (ofCarrier (T q) : ThreeSphere.E4)) p =
        (ThreeSphere.J (T p)).comp (e : (ℝ × ℝ × ℝ) →L[ℝ] ThreeSphere.E3) := by
      rw [val_chain (fun q => ofCarrier (T q)) p hTp, he]
      rfl
    have hDF' : fderiv ℝ (fun q => ((T' q : ThreeSphere.S3) : ThreeSphere.E4)) p =
        A.comp (fderiv ℝ (fun q => (ofCarrier (T q) : ThreeSphere.E4)) p) := by
      have heq : (fun q => ((T' q : ThreeSphere.S3) : ThreeSphere.E4)) =ᶠ[nhds p]
          twistVec ∘ (fun q => (ofCarrier (T q) : ThreeSphere.E4)) := by
        filter_upwards [hU'.mem_nhds hp] with q hq
        exact hTU q hq
      rw [heq.fderiv_eq,
        fderiv_comp p ((contDiffAt_twistVec hc).differentiableAt (by simp)) hdF]
    have hpos : 0 < ThreeSphere.form (x' : ThreeSphere.E4) (ThreeSphere.J x')
        (fun i => e₀ (ThreeSphere.sb i)) := by
      rw [ThreeSphere.form_apply']
      have hv : ∀ v, ThreeSphere.J x' (e₀ v) =
          fderiv ℝ (fun q => ((T' q : ThreeSphere.S3) : ThreeSphere.E4)) p v := fun v => by
        rw [val_chain T' p hT'p]; rfl
      rw [hv, hv, hv, hDF', hDF]
      have hx' : (x' : ThreeSphere.E4) = A (ofCarrier (T p) : ThreeSphere.E4) := by
        show twistAll (T p) = _
        rw [hTU p hp]
        exact (fderiv_twistVec_self hc).symm
      rw [hx']
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hcomp : (![A (ofCarrier (T p) : ThreeSphere.E4),
          A (ThreeSphere.J (T p) (e (ThreeSphere.sb 0))),
          A (ThreeSphere.J (T p) (e (ThreeSphere.sb 1))),
          A (ThreeSphere.J (T p) (e (ThreeSphere.sb 2)))] : Fin 4 → ThreeSphere.E4) =
          (A : ThreeSphere.E4 →ₗ[ℝ] ThreeSphere.E4) ∘
            ![(ofCarrier (T p) : ThreeSphere.E4),
              ThreeSphere.J (T p) (e (ThreeSphere.sb 0)),
              ThreeSphere.J (T p) (e (ThreeSphere.sb 1)),
              ThreeSphere.J (T p) (e (ThreeSphere.sb 2))] := by
        funext j; fin_cases j <;> rfl
      rw [hcomp, ThreeSphere.D4, Basis.det_comp, ← ThreeSphere.D4]
      exact mul_pos (det_fderiv_twistVec_pos hc) hposT
    have hli : LinearIndependent ℝ (fun i ↦ e₀ (ThreeSphere.sb i)) := by
      by_contra h
      have h0 := (ThreeSphere.form (x' : ThreeSphere.E4)
        (ThreeSphere.J x')).map_linearDependent _ h
      rw [h0] at hpos
      exact lt_irrefl _ hpos
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ThreeSphere.E3 := by simp
    set b3 : Basis (Fin 3) ℝ ThreeSphere.E3 :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard with hb3def
    have hb3 : ⇑b3 = fun i ↦ e₀ (ThreeSphere.sb i) :=
      coe_basisOfLinearIndependentOfCardEqFinrank _ _
    set eL : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ThreeSphere.E3 := ThreeSphere.sb.equiv b3 (Equiv.refl _)
      with heL
    refine ⟨eL.toContinuousLinearEquiv, ?_, ?_⟩
    · apply ContinuousLinearMap.coe_injective
      apply ThreeSphere.sb.ext
      intro i
      show eL (ThreeSphere.sb i) = _
      rw [heL, Module.Basis.equiv_apply, Equiv.refl_apply, hb3]
      rfl
    · rw [← ThreeSphere.sb_orientation, ← Basis.orientation_map]
      have hmap : ThreeSphere.sb.map eL.toContinuousLinearEquiv.toLinearEquiv = b3 := by
        apply Basis.eq_of_apply_eq
        intro i
        simp [eL]
      rw [hmap]
      apply ThreeSphere.orientation_eq_of_pos
      rw [hb3]
      exact hpos
  · intro q
    apply Subtype.ext
    have h := hβT q
    simp only [ContinuousMap.comp_apply] at h
    show twistVec (ofCarrier (β (SkeinCube.ofStandardBall q)) : ThreeSphere.E4) =
      twistAll (T _)
    rw [h, hTU _ (hcube q)]

/-- The chart clause for the twist holds: each oriented cube chart of `S³` off the tube, carried
by the twist, is itself an oriented cube chart, hence isotopic to one through tame balls (the
constant isotopy).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem twistCarriesCharts : TwistCarriesCharts := fun β hβ hsub =>
  ⟨twistChart β hsub, twistChart_mem_orientedCharts β hβ hsub,
    SkeinCube.mem_isotopicBalls_self
      (SkeinCube.isTameBall_of_mem_orientedCharts _ (twistChart_mem_orientedCharts β hβ hsub))⟩

/-- `S³` is the result of surgery on `S³` along the unit-framed unknot, gluing by the framing,
orientations matched (`FramedLink.IsSurgeryResult`, its chart clause included).

See more: none.
Catalogue: none; auxiliary to qt-con-the-alternating-sum-of-surgeries-m-l. -/
theorem isSurgeryResult_unitUnknot :
    fatLink.IsSurgeryResult RoundSphereHomology.threeSphere.orientation (fun _ => id)
      RoundSphereHomology.threeSphere.orientation :=
  isSurgeryResult_of_twistCarriesCharts twistCarriesCharts

end UnitUnknotSurgery
