/-
Collars of the boundary which extend given charts along segments of the edge.
-/
import Canon.Lemmas.Manifold.HalfLineDerivative
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Lemmas.OpenClosedTFT.Smoothing.CornerModels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Collars which extend half plane charts and circle collars

In a compact surface with boundary let `e` be an injective local diffeomorphism from the half
plane, read in the coordinate `u + i t`, and `c` a germ of collar of the boundary.  With
`a = e⁻¹ ∘ c` and `ℓ (t, b) = e⁻¹ b + i t` the blend `a + w (ℓ - a)`, for a cut-off `w` with
values in `[0, 1]`, is again a germ of collar: at the bottom `a = ℓ`, so its differential is the
convex combination of those of `a` and `ℓ`, and the inward speeds of both are positive.  So some
collar of the boundary agrees with `ℓ` near the segment `[-1, 1]` of the edge of each of finitely
many disjoint charts, and with given collars of boundary circles.

## Main results

* `OpenClosedTFT.IsCollarGerm`: germs of collar.
* `OpenClosedTFT.IsCollarGerm.exists_step`: the blend along one chart.
* `OpenClosedTFT.exists_collar_extending`: the collar.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The boundary of a surface is a curve, with the restricted charts. -/
local instance boundaryCurve : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
  BoundaryChart.boundaryChartedSpace 2 S

/-- The boundary of a smooth surface is a smooth curve. -/
local instance isManifold_boundaryCurve : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) :=
  BoundaryChart.isManifold_boundary 2 S

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inverse of an injective local diffeomorphism is a local diffeomorphism on its image. -/
theorem isLocalDiffeomorphAt_invFun_apply {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] [Nonempty P] {f : P → S} (hf : IsLocalDiffeomorph J (𝓡∂ 2) ∞ f)
    (hi : Injective f) (y : P) : IsLocalDiffeomorphAt (𝓡∂ 2) J ∞ (invFun f) (f y) := by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (hf y).localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [(hf y).localInverse_eventuallyEq_right] with x hx
  conv_rhs => rw [show x = f ((hf y).localInverse x) from hx.symm]
  exact (leftInverse_invFun hi _).symm

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A boundary point in the image of a chart has a real coordinate. -/
theorem planeCoord_invFun_im_eq_zero {e : EuclideanHalfSpace 2 → S}
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hi : Injective e) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) (hr : x ∈ range e) : (planeCoord (invFun e x)).im = 0 := by
  obtain ⟨y, rfl⟩ := hr
  rw [leftInverse_invFun hi y]
  by_contra h0
  have hy : (𝓡∂ 2).IsInteriorPoint y := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => h0 ((mem_boundary_euclideanHalfSpace_iff y).1 hb)
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (((he y).isInteriorPoint_iff (by simp)).1 hy) hx

/-- The complex coordinate of the half plane has injective differential. -/
theorem injective_mfderiv_planeCoord (y : EuclideanHalfSpace 2) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planeCoord y) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (1 : Fin 2)).prod (EuclideanSpace.proj (0 : Fin 2)))
  have h : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) planeCoord y L :=
    ((hasMFDerivAt_iff_hasFDerivAt.2 L.hasFDerivAt).comp y
      (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2) (x := y))).congr_mfderiv
      (ContinuousLinearMap.comp_id L)
  rw [h.mfderiv]
  intro v w hvw
  have h1 := congrArg Complex.re hvw
  have h2 := congrArg Complex.im hvw
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  fin_cases i
  · exact h2
  · exact h1

/-- The inclusion of the boundary is smooth. -/
theorem contMDiff_boundary_val :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
  BoundaryChart.contMDiff_subtypeVal _ (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S)

/-- The differential of the inclusion of the boundary is injective. -/
theorem injective_mfderiv_boundary_val (b : (𝓡∂ 2).boundary S) :
    Injective (mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) b) := by
  intro (v : EuclideanSpace ℝ (Fin 1)) (v' : EuclideanSpace ℝ (Fin 1)) h
  have e := BoundaryChart.mfderiv_subtypeVal (n := 2) _
    (BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S) b
  have h' : BoundaryStatement.insertZero 2 v = BoundaryStatement.insertZero 2 v' :=
    (e v).symm.trans (h.trans (e v'))
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h'
  simpa [BoundaryStatement.insertZero] using this

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of a multiple of a map which vanishes at the point. -/
theorem hasMFDerivAt_smul_of_eq_zero {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {w : P → ℝ} {h : P → ℂ} {x : P} {w' : E' →L[ℝ] ℝ} {h' : E' →L[ℝ] ℂ}
    (hw : HasMFDerivAt J 𝓘(ℝ, ℝ) w x w') (hh : HasMFDerivAt J 𝓘(ℝ, ℂ) h x h') (h0 : h x = 0) :
    HasMFDerivAt J 𝓘(ℝ, ℂ) (w • h) x (w x • h') :=
  ⟨hw.1.smul hh.1, by simpa [h0, chartAt_self_eq, Pi.smul_def, Function.comp_def] using! hw.2.smul hh.2⟩

/-- A linear map of the tangent spaces of a product of two curves into that of a surface is
bijective when it is injective. -/
theorem bijective_of_injective
    {L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : Injective L) : Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).1 h⟩

/-- **The inward speed is not negative.**  The time derivative at `0` of a map of
`[0, ∞) × N` into the upper half plane which is real on the bottom has nonnegative imaginary
part. -/
theorem im_mfderiv_halfLine_nonneg {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] {a : EuclideanHalfSpace 1 × N → ℂ}
    (ha : ∀ p, 0 ≤ (a p).im) {b : N} (h0 : (a (halfLineMk 0, b)).im = 0)
    (hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) a (halfLineMk 0, b)) :
    0 ≤ Complex.im (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) a (halfLineMk 0, b)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))) := by
  set D := mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) a (halfLineMk 0, b)
  have h1 := hd.hasMFDerivAt.comp_hasMFDerivWithinAt (0 : ℝ)
    ((hasMFDerivWithinAt_halfLineMk le_rfl).prodMk (hasMFDerivWithinAt_const b (Ici (0 : ℝ)) 0))
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h1
  have h2 : HasDerivWithinAt (fun s : ℝ => (a (halfLineMk s, b)).im)
      (Complex.im (D ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1))))) (Ici 0) 0 := by
    refine ((Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ) h1).hasDerivWithinAt
      ).congr_deriv ?_
    show Complex.im (D (((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)),
      (0 : EuclideanSpace ℝ (Fin 1)))) = _
    rw [one_smul]
  have h3 := hasDerivWithinAt_iff_tendsto_slope.1 h2
  rw [Ici_sdiff_left] at h3
  refine ge_of_tendsto h3 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg (ha _) (le_of_lt hs)

/-- A germ of collar: smooth, the inclusion on the bottom, and with bijective differential
there. -/
structure IsCollarGerm (c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → S) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c
  apply_zero : ∀ b, c (halfLineMk 0, b) = b
  bijective : ∀ b, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b))

namespace IsCollarGerm

variable {c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → S} {e : EuclideanHalfSpace 2 → S}

/-- The straight map over the boundary points of a chart. -/
def straight (e : EuclideanHalfSpace 2 → S) (p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) : ℂ :=
  planeCoord (invFun e p.2.1) + halfLineCoord p.1 • Complex.I

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The straight map stays in the upper half plane. -/
theorem straight_mem (p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) :
    straight e p ∈ upperPlane := by
  show 0 ≤ (straight e p).im
  simpa [straight] using add_nonneg (planeCoord_mem (invFun e p.2.1)) (halfLineCoord_nonneg p.1)

/-- The coordinate of a boundary point in a chart is smooth. -/
theorem contMDiffAt_coord (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hi : Injective e)
    {b : (𝓡∂ 2).boundary S} (hb : b.1 ∈ range e) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun b' => planeCoord (invFun e b'.1)) b := by
  obtain ⟨y, hy⟩ := hb
  have h : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun e) b.1 :=
    hy ▸ (isLocalDiffeomorphAt_invFun_apply he hi y).contMDiffAt
  exact contMDiff_planeCoord.contMDiffAt.comp b (h.comp b contMDiff_boundary_val.contMDiffAt)

/-- **The blend of the differentials is injective.**  A blend of the coordinate of a germ of
collar with the straight map has injective differential on the bottom. -/
theorem injective_mfderiv_blend (hc : IsCollarGerm c)
    (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e) (hi : Injective e) {b : (𝓡∂ 2).boundary S}
    (hb : b.1 ∈ range e) {w : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → ℝ}
    (hw : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) w (halfLineMk 0, b))
    (hw01 : w (halfLineMk 0, b) ∈ Icc (0 : ℝ) 1) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (fun p => planeCoord (invFun e (c p)) +
      w p • (straight e p - planeCoord (invFun e (c p)))) (halfLineMk 0, b)) := by
  classical
  set p₀ : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S := (halfLineMk 0, b) with hp₀
  set U : (𝓡∂ 2).boundary S → ℂ := fun b' => planeCoord (invFun e b'.1) with hUdef
  set a : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → ℂ := fun p => planeCoord (invFun e (c p))
    with hadef
  obtain ⟨y, hy⟩ := hb
  have hcb : c p₀ = e y := (hc.apply_zero b).trans hy.symm
  have hinv : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun e) (c p₀) := by
    rw [hcb]
    exact isLocalDiffeomorphAt_invFun_apply he hi y
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p₀ :=
    hc.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hid : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) (invFun e ∘ c) p₀ :=
    (hinv.mdifferentiableAt (by simp)).comp p₀ hcd
  have hpc : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) planeCoord ((invFun e ∘ c) p₀) :=
    contMDiff_planeCoord.contMDiffAt.mdifferentiableAt (by simp)
  have had : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) a p₀ := hpc.comp p₀ hid
  have hUd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) U b :=
    (contMDiffAt_coord he hi ⟨y, hy⟩).mdifferentiableAt (by simp)
  -- the differential of the germ in the chart
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      A = mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) a p₀ := ⟨_, rfl⟩
  have hAinj : Injective A := by
    have e1 : mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) a p₀ = (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) planeCoord ((invFun e ∘ c) p₀)).comp
        ((mfderiv (𝓡∂ 2) (𝓡∂ 2) (invFun e) (c p₀)).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p₀)) := by
      rw [← mfderiv_comp p₀ (hinv.mdifferentiableAt (by simp)) hcd, ← mfderiv_comp p₀ hpc hid]
      rfl
    rw [hA, e1]
    exact (injective_mfderiv_planeCoord _).comp
      ((hinv.bijective_mfderiv (by simp)).1.comp (hc.bijective b).1)
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      T = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) U b := ⟨_, rfl⟩
  have hUim : ∀ᶠ b' in 𝓝 b, (U b').im = 0 := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (he.isOpen_range.mem_nhds ⟨y, hy⟩)] with b' hb'
    exact planeCoord_invFun_im_eq_zero he hi b'.2 hb'
  have hTim : ∀ v, Complex.im (T v) = 0 := by
    intro v
    have h1 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ U) b = 0 :=
      (Filter.EventuallyEq.mfderiv_eq (f := fun _ => (0 : ℝ)) hUim).trans mfderiv_const
    rw [mfderiv_comp b (Complex.imCLM.hasFDerivAt.differentiableAt.mdifferentiableAt) hUd,
      mfderiv_eq_fderiv, Complex.imCLM.fderiv] at h1
    rw [hT]
    exact DFunLike.congr_fun h1 v
  -- both maps restrict to the coordinate on the bottom
  have hA0 : ∀ v, A ((0 : EuclideanSpace ℝ (Fin 1)), v) = T v := by
    intro v
    have e1 : (fun b' : (𝓡∂ 2).boundary S => a (halfLineMk 0, b')) = U := funext fun b' => by
      simp only [hadef, hUdef, hc.apply_zero]
    have h := mfderiv_prod_eq_add_apply (v := ((0 : EuclideanSpace ℝ (Fin 1)), v)) had
    erw [map_zero, zero_add] at h
    rw [hA, hT, ← e1]
    exact h
  have hτ : ∀ τ v, A (τ, v) = τ 0 • A ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1))) + T v := by
    intro τ v
    have e1 : ((τ, v) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
        τ 0 • ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin 1))) + ((0 : EuclideanSpace ℝ (Fin 1)), v) := by
      refine Prod.ext ?_ (by simp)
      ext i
      rw [Subsingleton.elim i 0]
      simp
    rw [← hA0 v, ← map_smul, ← map_add]
    exact congrArg A e1
  -- the inward speed of the germ is positive
  have hβ : 0 < Complex.im (A ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1)))) := by
    refine lt_of_le_of_ne (hA ▸ im_mfderiv_halfLine_nonneg (fun p => planeCoord_mem _) ?_ had) ?_
    · show (planeCoord (invFun e (c p₀))).im = 0
      rw [hcb]
      exact planeCoord_invFun_im_eq_zero he hi (hy ▸ b.2) ⟨y, rfl⟩
    · intro h0
      set A₁ := A ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
        (0 : EuclideanSpace ℝ (Fin 1)))
      set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have hT1 : Complex.re (T e₁) ≠ 0 := by
        intro hre
        have : A ((0 : EuclideanSpace ℝ (Fin 1)), e₁) = A 0 := by
          rw [hA0, map_zero]
          exact Complex.ext hre (hTim _)
        simpa [e₁] using congrArg (fun q => q.2 0) (hAinj this)
      have : A (e₁, (-(Complex.re A₁ / Complex.re (T e₁))) • e₁) = A 0 := by
        rw [hτ, map_smul, map_zero]
        refine Complex.ext ?_ ?_
        · simp [e₁]
          rw [div_mul_cancel₀ _ (show Complex.re (T (EuclideanSpace.single 0 1)) ≠ 0 from hT1),
            add_neg_cancel]
        · simp [e₁, ← h0, hTim]
      simpa [e₁] using congrArg (fun q => q.1 0) (hAinj this)
  -- the differential of the straight map
  set ℓ : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → ℂ := straight e
  have htd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S => halfLineCoord p.1 • Complex.I) p₀ :=
    (((contMDiff_halfLineCoord (n := ∞)).comp (contMDiff_fst (I := 𝓡∂ 1) (J := 𝓡 1)
      (M := EuclideanHalfSpace 1) (N := (𝓡∂ 2).boundary S))).smul contMDiff_const
      ).contMDiffAt.mdifferentiableAt (by simp)
  have hUd' : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ)
      (fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S => U p.2) p₀ :=
    hUd.comp p₀ mdifferentiableAt_snd
  have hℓd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ℓ p₀ := hUd'.add htd
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      L = mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ℓ p₀ := ⟨_, rfl⟩
  have hLim : ∀ τ v, Complex.im (L (τ, v)) = τ 0 := by
    intro τ v
    have e1 : (Complex.imCLM ∘ ℓ) =ᶠ[𝓝 p₀]
        fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S => halfLineCoord p.1 := by
      filter_upwards [continuous_snd.continuousAt.eventually hUim] with p hp
      simpa [ℓ, straight, hUdef] using hp
    have hlin : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0)
        (EuclideanSpace.proj (0 : Fin 1)) :=
      ((hasMFDerivAt_iff_hasFDerivAt.2
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt).comp _
        (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 1) (x := halfLineMk 0))).congr_mfderiv
        (ContinuousLinearMap.comp_id _)
    have h1 := (hlin.comp p₀ (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 1) p₀)).mfderiv
    rw [show (halfLineCoord ∘ Prod.fst) = fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S =>
      halfLineCoord p.1 from rfl, ← e1.mfderiv_eq, mfderiv_comp p₀
      (Complex.imCLM.hasFDerivAt.differentiableAt.mdifferentiableAt) hℓd,
      mfderiv_eq_fderiv, Complex.imCLM.fderiv] at h1
    rw [hL]
    exact DFunLike.congr_fun h1 ((τ, v) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  have hL0 : ∀ v, L ((0 : EuclideanSpace ℝ (Fin 1)), v) = T v := by
    intro v
    have e1 : (fun b' : (𝓡∂ 2).boundary S => ℓ (halfLineMk 0, b')) = U := funext fun b' => by
      simp [ℓ, straight, hUdef]
    have h := mfderiv_prod_eq_add_apply (v := ((0 : EuclideanSpace ℝ (Fin 1)), v)) hℓd
    erw [map_zero, zero_add] at h
    rw [hL, hT, ← e1]
    exact h
  -- the differential of the blend
  have hzero : ℓ p₀ - a p₀ = 0 := by
    simp [ℓ, straight, hadef, hp₀, hc.apply_zero]
  have hG := had.hasMFDerivAt.add (hasMFDerivAt_smul_of_eq_zero hw.hasMFDerivAt
    (hℓd.hasMFDerivAt.sub had.hasMFDerivAt) hzero)
  show Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (a + w • (ℓ - a)) p₀)
  rw [hG.mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨τ, v⟩ := q
  have hq' : A (τ, v) + w p₀ • (L (τ, v) - A (τ, v)) = 0 := by
    refine Eq.trans ?_ hq
    rw [hA, hL]
    rfl
  have him := congrArg Complex.im hq'
  have hτA : Complex.im (A (τ, v)) = τ 0 * Complex.im (A ((EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))) := by
    rw [hτ τ v]
    simp [hTim]
  have hτ0 : τ 0 = 0 := by
    simp [hτA, hLim] at him
    rcases eq_or_ne (w p₀) 1 with h1 | h1
    · simpa [h1] using him
    · have hpos : 0 < w p₀ + (1 - w p₀) * Complex.im (A ((EuclideanSpace.single 0 1 :
          EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))) := by
        have hlt : w p₀ < 1 := lt_of_le_of_ne hw01.2 h1
        have := mul_pos (sub_pos.2 hlt) hβ
        linarith [hw01.1]
      have : τ 0 * (w p₀ + (1 - w p₀) * Complex.im (A ((EuclideanSpace.single 0 1 :
          EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))))) = 0 := by
        linear_combination him
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hτz : τ = 0 := by
    ext i
    rw [Subsingleton.elim i 0]
    simpa using hτ0
  subst hτz
  have hv : A ((0 : EuclideanSpace ℝ (Fin 1)), v) = A 0 := by
    rw [map_zero]
    simpa [hL0, hA0] using hq'
  exact hAinj hv

variable [T2Space S] [CompactSpace S]

/-- **One blend.**  Some germ of collar equals `c` over the boundary points outside the image of
the chart and is straight near the segment `[-1, 1]` of its edge. -/
theorem exists_step (hc : IsCollarGerm c) (he : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e)
    (hi : Injective e) :
    ∃ c', IsCollarGerm c' ∧
      (∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, p.2.1 ∉ range e → c' p = c p) ∧
      ∀ (b : (𝓡∂ 2).boundary S) (u : ℝ), |u| ≤ 1 → b.1 = e (planePoint u) →
        ∀ᶠ p in 𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S),
          c' p = e (planePoint (straight e p)) := by
  classical
  set V : Set (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) :=
    {p | p.2.1 ∈ range e ∧ c p ∈ range e} with hV
  have hVo : IsOpen V := (he.isOpen_range.preimage (continuous_subtype_val.comp continuous_snd)
    ).inter (he.isOpen_range.preimage hc.contMDiff.continuous)
  set Kb : Set ((𝓡∂ 2).boundary S) :=
    {b | ∃ u ∈ Icc (-3 : ℝ) 3, e (planePoint (u : ℂ)) = b.1} with hKb
  have hKc : IsClosed Kb :=
    ((isCompact_Icc.image ((he.contMDiff.continuous.comp continuous_planePoint).comp
      Complex.continuous_ofReal)).isClosed.preimage continuous_subtype_val :
      IsClosed (Subtype.val ⁻¹' _))
  have : CompactSpace ((𝓡∂ 2).boundary S) := compactSpace_boundary
  have hsub : ({halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ Kb ⊆ V := by
    rintro ⟨t, b⟩ ⟨rfl, u, -, hu⟩
    exact ⟨⟨_, hu⟩, hc.apply_zero b ▸ ⟨_, hu⟩⟩
  obtain ⟨O, O', hO, -, h0O, hKO, hOV⟩ :=
    generalized_tube_lemma isCompact_singleton hKc.isCompact hVo hsub
  obtain ⟨ε, hε, hεO⟩ := exists_halfLineCoord_lt_subset hO (h0O rfl)
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let ρ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set w : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → ℝ :=
    fun p => χ (planeCoord (invFun e p.2.1)).re * ρ (halfLineCoord p.1) with hw
  have hw01 : ∀ p, w p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg χ.nonneg ρ.nonneg, mul_le_one₀ χ.le_one ρ.nonneg ρ.le_one⟩
  set K : Set (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) :=
    {p | halfLineCoord p.1 ≤ ε / 2 ∧ p.2 ∈ Kb} with hK
  have hKcl : IsClosed K := (isClosed_le (continuous_halfLineCoord.comp continuous_fst)
    continuous_const).inter (hKc.preimage continuous_snd)
  have hKV : K ⊆ V := fun p hp => hOV ⟨hεO _ (by linarith [hp.1]), hKO hp.2⟩
  have hwK : ∀ p ∈ V, w p ≠ 0 → p ∈ K := by
    intro p hp hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    refine ⟨?_, (planeCoord (invFun e p.2.1)).re, ?_, ?_⟩
    · by_contra! hlt
      exact h2 (ρ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg _)]
        exact hlt.le))
    · by_contra hu
      refine h1 (χ.zero_of_le_dist ?_)
      rw [Real.dist_eq, sub_zero]
      rw [mem_Icc, ← abs_le, not_le] at hu
      exact hu.le
    · rw [show ((planeCoord (invFun e p.2.1)).re : ℂ) = planeCoord (invFun e p.2.1) from
        Complex.ext rfl (planeCoord_invFun_im_eq_zero he hi p.2.2 hp.1).symm,
        planePoint_planeCoord]
      exact invFun_eq hp.1
  set g : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → ℂ := fun p =>
    planeCoord (invFun e (c p)) + w p • (straight e p - planeCoord (invFun e (c p))) with hg
  have hgmem : ∀ p, g p ∈ upperPlane := by
    intro p
    show 0 ≤ (g p).im
    have h1 : 0 ≤ (straight e p).im := straight_mem p
    have h2 : 0 ≤ (planeCoord (invFun e (c p))).im := planeCoord_mem _
    simp only [hg, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
    nlinarith [(hw01 p).1, (hw01 p).2, mul_nonneg (hw01 p).1 h1,
      mul_nonneg (sub_nonneg.2 (hw01 p).2) h2]
  set c' : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → S :=
    fun p => if p ∈ V then e (planePoint (g p)) else c p with hc'
  have hout : ∀ p, p ∉ K → c' p = c p := by
    intro p hp
    by_cases hpV : p ∈ V
    · have : w p = 0 := not_not.1 fun h => hp (hwK p hpV h)
      simp only [hc', if_pos hpV, hg, this, zero_smul, add_zero, planePoint_planeCoord]
      exact invFun_eq hpV.2
    · exact if_neg hpV
  have hsmU : ∀ p ∈ V, ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S => planeCoord (invFun e q.2.1)) p :=
    fun p hp => (contMDiffAt_coord he hi hp.1).comp p contMDiffAt_snd
  have hwsm : ∀ p ∈ V, ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ w p := by
    intro p hp
    have h1 := (contMDiff_iff_contDiff.2 (χ.contDiff (n := (⊤ : ℕ∞)))).contMDiffAt.comp p
      ((contMDiff_iff_contDiff.2 Complex.reCLM.contDiff).contMDiffAt.comp p (hsmU p hp))
    have h2 := ((contMDiff_iff_contDiff.2 (ρ.contDiff (n := (⊤ : ℕ∞)))).comp
      (contMDiff_halfLineCoord.comp (contMDiff_fst (I := 𝓡∂ 1) (J := 𝓡 1)
        (M := EuclideanHalfSpace 1) (N := (𝓡∂ 2).boundary S)))).contMDiffAt (x := p)
    exact h1.mul h2
  have hgsm : ∀ p ∈ V, ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ g p := by
    intro p hp
    have h1 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (fun q => planeCoord (invFun e (c q)))
        p := by
      have h : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (invFun e) (c p) := by
        obtain ⟨y, hy⟩ := hp.2
        exact hy ▸ (isLocalDiffeomorphAt_invFun_apply he hi y).contMDiffAt
      exact contMDiff_planeCoord.contMDiffAt.comp p (h.comp p hc.contMDiff.contMDiffAt)
    have h2 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (straight e) p :=
      (hsmU p hp).add
        ((((contMDiff_halfLineCoord (n := ∞)).comp (contMDiff_fst (I := 𝓡∂ 1) (J := 𝓡 1)
      (M := EuclideanHalfSpace 1) (N := (𝓡∂ 2).boundary S))).smul contMDiff_const).contMDiffAt)
    exact h1.add ((hwsm p hp).smul (h2.sub h1))
  have hsm : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c' := by
    intro p
    by_cases hp : p ∈ K
    · refine (((he.contMDiff.contMDiffAt).comp p
        (contMDiffAt_planePoint hgmem (hgsm p (hKV hp))))).congr_of_eventuallyEq ?_
      filter_upwards [hVo.mem_nhds (hKV hp)] with q hq
      exact if_pos hq
    · refine hc.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hKcl.isOpen_compl.mem_nhds hp] with q hq
      exact hout q hq
  have hbot : ∀ b, c' (halfLineMk 0, b) = b := by
    intro b
    by_cases hb : ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) ∈ V
    · simp only [hc', if_pos hb, hg, straight, hc.apply_zero,
        halfLineCoord_mk_of_nonneg le_rfl, zero_smul, add_zero, sub_self, smul_zero,
        planePoint_planeCoord]
      exact invFun_eq hb.1
    · exact (if_neg hb).trans (hc.apply_zero b)
  refine ⟨c', ⟨hsm, hbot, fun b => ?_⟩, fun p hp => if_neg fun h => hp h.1, fun b u hu hb => ?_⟩
  · by_cases hb : ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) ∈ V
    · refine bijective_of_injective fun x y hxy => ?_
      have hev : (fun p => planeCoord (invFun e (c' p))) =ᶠ[𝓝 ((halfLineMk 0, b) :
          EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S)] g := by
        filter_upwards [hVo.mem_nhds hb] with q hq
        simp only [hc', if_pos hq, leftInverse_invFun hi _, planeCoord_planePoint (hgmem q)]
      refine injective_mfderiv_blend hc he hi hb.1 ((hwsm _ hb).mdifferentiableAt (by simp))
        (hw01 _) ?_
      have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (planeCoord ∘ invFun e)
          (c' (halfLineMk 0, b)) := by
        rw [hbot]
        obtain ⟨z, hz⟩ := hb.1
        rw [← hz]
        exact (contMDiff_planeCoord.contMDiffAt.comp _
          (isLocalDiffeomorphAt_invFun_apply he hi z).contMDiffAt).mdifferentiableAt (by simp)
      have e2 := (mfderiv_comp (halfLineMk 0, b) hd (hsm.contMDiffAt.mdifferentiableAt (by simp)))
      rw [show ((planeCoord ∘ invFun e) ∘ c') = fun p => planeCoord (invFun e (c' p)) from rfl,
        hev.mfderiv_eq] at e2
      rw [e2]
      exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (planeCoord ∘ invFun e) (c' (halfLineMk 0, b))) hxy
    · rw [Filter.EventuallyEq.mfderiv_eq (f := c)]
      · exact hc.bijective b
      · filter_upwards [hKcl.isOpen_compl.mem_nhds fun h => hb (hKV h)] with q hq
        exact hout q hq
  · have hbr : b.1 ∈ range e := ⟨_, hb.symm⟩
    have hb' : ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) ∈ V :=
      ⟨hbr, (hc.apply_zero b).symm ▸ hbr⟩
    have hre : (planeCoord (invFun e b.1)).re = u := by
      rw [hb, leftInverse_invFun hi _, planeCoord_planePoint (by simp [upperPlane])]
      rfl
    have h1 : ∀ᶠ p in 𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S),
        |(planeCoord (invFun e p.2.1)).re| < 2 :=
      ((Complex.continuous_re.continuousAt.comp (hsmU _ hb').continuousAt).abs).eventually_lt_const
        (by
          show |(planeCoord (invFun e b.1)).re| < 2
          linarith [hre ▸ hu])
    have h2 : ∀ᶠ p in 𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S),
        halfLineCoord p.1 < ε / 4 :=
      (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt_const (by
        show halfLineCoord (halfLineMk 0) < ε / 4
        rw [halfLineCoord_mk_of_nonneg le_rfl]
        positivity)
    filter_upwards [hVo.mem_nhds hb', h1, h2] with p hp hp1 hp2
    have hw1 : w p = 1 := by
      have hA : χ (planeCoord (invFun e p.2.1)).re = 1 :=
        χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hp1.le)
      have hB : ρ (halfLineCoord p.1) = 1 :=
        ρ.one_of_mem_closedBall (by
          simpa [Real.dist_eq, abs_of_nonneg (halfLineCoord_nonneg p.1)] using hp2.le)
      simp only [hw, hA, hB, mul_one]
    simp only [hc', if_pos hp, hg, hw1, one_smul, add_sub_cancel]

omit [CompactSpace S] in
/-- **A circle end.**  Some germ of collar equals a given collar over the circle which it covers
and `c` elsewhere. -/
theorem exists_circle_step (hc : IsCollarGerm c) {d : EuclideanHalfSpace 1 × Circle → S}
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ d) (hi : Injective d) :
    ∃ c', IsCollarGerm c' ∧
      (∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, p.2.1 ∉ range d → c' p = c p) ∧
      ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, p.2.1 ∈ range d →
        c' p = d (p.1, (invFun d p.2.1).2) := by
  classical
  -- a point of the range on the boundary lies over the bottom
  have hbottom : ∀ q, d q ∈ (𝓡∂ 2).boundary S → q.1 = halfLineMk 0 := by
    intro q hq
    have hqb : q ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle) := by
      by_contra h
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (((hd q).isInteriorPoint_iff (by simp)).1
          ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 h)) hq
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hqb
    refine halfLine_ext ?_
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact (mem_boundary_euclideanHalfSpace_iff _).1 hqb.1
  set K : Set ((𝓡∂ 2).boundary S) := Subtype.val ⁻¹' range d with hK
  have hKo : IsOpen K := hd.isOpen_range.preimage continuous_subtype_val
  have hKc : IsClosed K := by
    have e1 : K = Subtype.val ⁻¹' range fun z => d (halfLineMk 0, z) := by
      ext b
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q.2, by rw [← hbottom q (hq ▸ b.2)]; exact hq⟩
      · rintro ⟨z, hz⟩
        exact ⟨_, hz⟩
    rw [e1]
    exact (isCompact_range (hd.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))).isClosed.preimage continuous_subtype_val
  set φ : (𝓡∂ 2).boundary S → Circle := fun b => (invFun d b.1).2 with hφ
  set c' : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → S :=
    fun p => if p.2 ∈ K then d (p.1, φ p.2) else c p with hc'
  have hinv : ∀ b ∈ K, IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ (invFun d) b.1 := by
    rintro b ⟨q, hq⟩
    exact hq ▸ isLocalDiffeomorphAt_invFun_apply hd hi q
  have hval := contMDiff_boundary_val (S := S)
  have hφs : ∀ b ∈ K, ContMDiffAt (𝓡 1) (𝓡 1) ∞ φ b := fun b hb =>
    contMDiffAt_snd.comp b ((hinv b hb).contMDiffAt.comp b hval.contMDiffAt)
  have hnear : ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, p.2 ∈ K →
      c' =ᶠ[𝓝 p] fun q => d (q.1, φ q.2) := by
    intro p hp
    filter_upwards [(hKo.preimage continuous_snd).mem_nhds hp] with q hq
    exact if_pos hq
  have hfar : ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, p.2 ∉ K → c' =ᶠ[𝓝 p] c := by
    intro p hp
    filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq
    exact if_neg hq
  have hsm : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c' := by
    intro p
    by_cases hp : p.2 ∈ K
    · exact (hd.contMDiff.contMDiffAt.comp p (contMDiffAt_fst.prodMk
        ((hφs _ hp).comp p contMDiffAt_snd))).congr_of_eventuallyEq (hnear p hp)
    · exact hc.contMDiff.contMDiffAt.congr_of_eventuallyEq (hfar p hp)
  refine ⟨c', ⟨hsm, fun b => ?_, fun b => ?_⟩, fun p hp => if_neg hp, fun p hp => if_pos hp⟩
  · by_cases hb : b ∈ K
    · obtain ⟨q, hq⟩ := hb
      rw [hc']
      simp only [if_pos (show b ∈ K from ⟨q, hq⟩), hφ, ← hq, leftInverse_invFun hi q]
      rw [← hbottom q (hq ▸ b.2)]
    · exact (if_neg hb).trans (hc.apply_zero b)
  · by_cases hb : b ∈ K
    · set h : (𝓡∂ 2).boundary S → EuclideanHalfSpace 1 × Circle := fun b' => invFun d b'.1 with hh
      have hhd : MDifferentiableAt (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) h b :=
        ((hinv b hb).contMDiffAt.comp b hval.contMDiffAt).mdifferentiableAt (by simp)
      have hhi : Injective (mfderiv (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) h b) := by
        rw [show h = invFun d ∘ Subtype.val from rfl, mfderiv_comp b
          ((hinv b hb).mdifferentiableAt (by simp)) (hval.mdifferentiable (by simp) b)]
        exact ((hinv b hb).bijective_mfderiv (by simp)).1.comp (injective_mfderiv_boundary_val b)
      have hfst : (Prod.fst ∘ h) =ᶠ[𝓝 b] fun _ => halfLineMk 0 := by
        filter_upwards [hKo.mem_nhds hb] with b' hb'
        exact hbottom _ (by rw [hh, invFun_eq hb']; exact b'.2)
      have hφi : Injective (mfderiv (𝓡 1) (𝓡 1) φ b) := by
        intro v v' hv
        refine hhi (Prod.ext ?_ ?_)
        · have e1 := hfst.mfderiv_eq (I := 𝓡 1) (I' := 𝓡∂ 1)
          rw [mfderiv_comp b mdifferentiableAt_fst hhd, mfderiv_fst, mfderiv_const] at e1
          exact (DFunLike.congr_fun e1 v).trans (DFunLike.congr_fun e1 v').symm
        · rw [show φ = Prod.snd ∘ h from rfl, mfderiv_comp b mdifferentiableAt_snd hhd,
            mfderiv_snd] at hv
          exact hv
      refine bijective_of_injective ?_
      rw [(hnear (halfLineMk 0, b) hb).mfderiv_eq]
      rw [show (fun q : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S => d (q.1, φ q.2)) =
          d ∘ Prod.map id φ from rfl,
        mfderiv_comp (halfLineMk 0, b) (hd.mdifferentiable (by simp) _)
          (mdifferentiableAt_id.prodMap ((hφs b hb).mdifferentiableAt (by simp))),
        mfderiv_prodMap mdifferentiableAt_id ((hφs b hb).mdifferentiableAt (by simp)),
        mfderiv_id]
      exact ((hd _).bijective_mfderiv (by simp)).1.comp (Function.Injective.prodMap
        (f := id) (fun _ _ h => h) hφi)
    · rw [(hfar (halfLineMk 0, b) hb).mfderiv_eq]
      exact hc.bijective b

end IsCollarGerm

/-- **A collar which extends charts and circle collars.**  In a compact surface let finitely many
half plane charts and circle collars have pairwise disjoint images.  Then some collar of the
boundary is straight in each chart near the segment `[-1, 1]` of its edge and coincides with each
circle collar near its bottom. -/
theorem exists_collar_extending [T2Space S] [CompactSpace S] {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι → EuclideanHalfSpace 2 → S) (he : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (e i))
    (hei : ∀ i, Injective (e i)) (hee : Pairwise (Disjoint on fun i => range (e i)))
    (d : κ → EuclideanHalfSpace 1 × Circle → S)
    (hd : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (d k))
    (hdi : ∀ k, Injective (d k)) (hdd : Pairwise (Disjoint on fun k => range (d k)))
    (hed : ∀ i k, Disjoint (range (e i)) (range (d k))) :
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S → S,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Injective c ∧
      (∀ b, c (halfLineMk 0, b) = b) ∧
      (∀ i (b : (𝓡∂ 2).boundary S) (u : ℝ), |u| ≤ 1 → b.1 = e i (planePoint u) →
        ∀ᶠ p in 𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S),
          c p = e i (planePoint (IsCollarGerm.straight (e i) p))) ∧
      ∀ k (b : (𝓡∂ 2).boundary S), b.1 ∈ range (d k) →
        ∀ᶠ p in 𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S),
          c p = d k (p.1, (invFun (d k) p.2.1).2) := by
  classical
  obtain ⟨c₀, hc₀, -, hb₀, -, -⟩ := exists_collar_boundary (F := S)
  have hg₀ : IsCollarGerm c₀ := ⟨hc₀.contMDiff, hb₀, fun b => (hc₀ _).bijective_mfderiv (by simp)⟩
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  -- the charts
  have h1 : ∀ s : Finset ι, ∃ c, IsCollarGerm c ∧ ∀ i ∈ s, ∀ (b : (𝓡∂ 2).boundary S) (u : ℝ),
      |u| ≤ 1 → b.1 = e i (planePoint u) →
        ∀ᶠ p in 𝓝 ((halfLineMk 0, b) : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S),
          c p = e i (planePoint (IsCollarGerm.straight (e i) p)) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨c₀, hg₀, by simp⟩
    | insert j s hj ih =>
      obtain ⟨c, hc, hs⟩ := ih
      obtain ⟨c', hc', hout, hin⟩ := hc.exists_step (he j) (hei j)
      refine ⟨c', hc', fun i hi b u hu hb => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hin b u hu hb
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        filter_upwards [hs i hi b u hu hb, (((he i).isOpen_range.preimage
          continuous_subtype_val).preimage continuous_snd).mem_nhds
            (show b.1 ∈ range (e i) from ⟨_, hb.symm⟩)] with p hp hpr
        rw [hout p fun h => Set.disjoint_left.1 (hee hne) hpr h]
        exact hp
  obtain ⟨c₁, hc₁, hs₁⟩ := h1 Finset.univ
  -- the circles
  have h2 : ∀ s : Finset κ, ∃ c, IsCollarGerm c ∧
      (∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, (∀ k, p.2.1 ∉ range (d k)) → c p = c₁ p) ∧
      ∀ k ∈ s, ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S, p.2.1 ∈ range (d k) →
        c p = d k (p.1, (invFun (d k) p.2.1).2) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨c₁, hc₁, fun p _ => rfl, by simp⟩
    | insert j s hj ih =>
      obtain ⟨c, hc, hcout, hs⟩ := ih
      obtain ⟨c', hc', hout, hin⟩ := hc.exists_circle_step (hd j) (hdi j)
      refine ⟨c', hc', fun p hp => (hout p (hp j)).trans (hcout p hp), fun k hk p hp => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hin p hp
      · have hne : k ≠ j := fun h => hj (h ▸ hk)
        rw [hout p fun h => Set.disjoint_left.1 (hdd hne) hp h]
        exact hs k hk p hp
  obtain ⟨c₂, hc₂, hout₂, hs₂⟩ := h2 Finset.univ
  obtain ⟨c, hc, hci, hc0, hcg, -⟩ :=
    exists_collar_of_germ hc₂.contMDiff hc₂.apply_zero hc₂.bijective
  refine ⟨c, hc, hci, hc0, fun i b u hu hb => ?_, fun k b hb => ?_⟩
  · filter_upwards [hcg b, hs₁ i (Finset.mem_univ i) b u hu hb,
      (((he i).isOpen_range.preimage continuous_subtype_val).preimage continuous_snd).mem_nhds
        (show b.1 ∈ range (e i) from ⟨_, hb.symm⟩)] with p h1 h2 h3
    rw [h1, hout₂ p fun k h => Set.disjoint_left.1 (hed i k) h3 h, h2]
  · filter_upwards [hcg b, (((hd k).isOpen_range.preimage
      continuous_subtype_val).preimage continuous_snd).mem_nhds hb] with p h1 h2
    rw [h1, hs₂ k (Finset.mem_univ k) p h2]

end OpenClosedTFT
