/-
A collar of the boundary line of the closed half-plane, and the shifts of the half-plane.
-/
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# A collar of the boundary line of the closed half-plane

The closed half-plane `EuclideanHalfSpace 2` is the set of points `(x₀, x₁)` of the plane with
`x₀ ≥ 0`; its boundary is the line `x₀ = 0`. This file studies two families of maps.

* `Manifold.HalfPlaneCollar.collar σ τ` sends a point `c` of the line and a real `s` to the
  point `((1 - u) / (1 + u), c)` with `u = σ s + τ`. For `u` in `(-1, 1]` the height
  `(1 - u) / (1 + u)` runs once through `[0, ∞)`, with `u = 1` at the boundary line, so the
  collar is a smooth embedding of the line times the set of `s` with `u ∈ (-1, 1]`, onto the
  half-plane.
* `Manifold.HalfPlaneCollar.shift b` moves the half-plane by `b ≥ 0` along the first
  coordinate. It is a smooth embedding of the half-plane into itself, and the shifts form a
  smooth family.
-/

open Set Function Topology
open scoped ContDiff Manifold

open Skein.HalfPlaneBand

namespace Manifold.HalfPlaneCollar

/-! ### Maps into the half-plane -/

section Target

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace N] [ChartedSpace H N] {J : ModelWithCorners ℝ E H}
  {f : N → EuclideanHalfSpace 2} {s : Set N} {x : N} {n : WithTop ℕ∞}

/-- A map from a manifold into the closed half-plane is smooth within a set at a point exactly
when its underlying map into the plane is. -/
theorem contMDiffWithinAt_halfPlane_iff :
    ContMDiffWithinAt J (𝓡∂ 2) n f s x ↔
      ContMDiffWithinAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) n (fun q => (f q).1) s x := by
  rw [contMDiffWithinAt_iff_target]
  have e : (extChartAt (𝓡∂ 2) (f x)) ∘ f = fun q => (f q).1 := by
    rw [extChartAt_self_eq]
    rfl
  rw [e]
  exact ⟨fun h => h.2,
    fun h => ⟨IsEmbedding.subtypeVal.continuousWithinAt_iff.2 h.continuousWithinAt, h⟩⟩

/-- A map into the closed half-plane whose underlying map agrees on a set with a map into the
plane that is smooth on the set is smooth on the set. -/
theorem contMDiffOn_halfPlane_of_eqOn {g : N → EuclideanSpace ℝ (Fin 2)}
    (hg : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) n g s) (h : ∀ q ∈ s, (f q).1 = g q) :
    ContMDiffOn J (𝓡∂ 2) n f s := fun x hx =>
  contMDiffWithinAt_halfPlane_iff.2 ((hg x hx).congr h (h x hx))

end Target

/-- A point of the closed half-plane lies on its boundary exactly when its first coordinate
vanishes. -/
theorem mem_boundary_iff (x : EuclideanHalfSpace 2) :
    x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.boundary, mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    extChartAt_self_apply, frontier_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
    modelWithCornersEuclideanHalfSpace_toFun]
  exact eq_comm

/-! ### The height of the collar -/

/-- The height `(1 - u) / (1 + u)` of the collar at the collar coordinate `u`. -/
noncomputable def height (u : ℝ) : ℝ := (1 - u) / (1 + u)

/-- The height is nonnegative on `(-1, 1]`. -/
theorem height_nonneg {u : ℝ} (hu : u ∈ Ioc (-1 : ℝ) 1) : 0 ≤ height u :=
  div_nonneg (by linarith [hu.2]) (by linarith [hu.1])

/-- The height is an involution. -/
theorem height_height {u : ℝ} (hu : 1 + u ≠ 0) : height (height u) = u := by
  unfold height
  field_simp
  ring

/-- The height vanishes at `1`. -/
theorem height_one : height 1 = 0 := by simp [height]

/-- The height is at most `1` on `[0, 1]`. -/
theorem height_le_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : height u ≤ 1 := by
  unfold height
  rw [div_le_one (by linarith [hu.1])]
  linarith [hu.1]

/-- The height sends the nonnegative reals into `(-1, 1]`. -/
theorem height_mem_Ioc {y : ℝ} (hy : 0 ≤ y) : height y ∈ Ioc (-1 : ℝ) 1 := by
  unfold height
  constructor
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_one (by linarith)]
    linarith

/-- The derivative of the height. -/
theorem hasDerivAt_height {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt height (-2 / (1 + u) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have h2 : HasDerivAt (fun u : ℝ => 1 + u) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have h := h1.div h2 hu
  have e : (-2 / (1 + u) ^ 2 : ℝ) = (-1 * (1 + u) - (1 - u) * 1) / (1 + u) ^ 2 := by ring
  rw [e]
  exact h

/-! ### The collar -/

/-- The collar of the boundary line of the half-plane, in the collar coordinate `u = σ s + τ`:
the point `c` of the line and the real `s` go to the point of the half-plane with the
coordinates `(1 - u) / (1 + u)` and `c`. -/
noncomputable def collar (σ τ : ℝ) (p : EuclideanSpace ℝ (Fin 1) × ℝ) : EuclideanHalfSpace 2 :=
  pt (height (σ * p.2 + τ)) (p.1 0)

variable {σ τ : ℝ} {T : Set ℝ}

/-- The coordinates of a point of the collar. -/
theorem collar_val {p : EuclideanSpace ℝ (Fin 1) × ℝ} (hp : σ * p.2 + τ ∈ Ioc (-1 : ℝ) 1) :
    (collar σ τ p).1 = !₂[height (σ * p.2 + τ), p.1 0] := by
  rw [collar, pt_val, max_eq_left (height_nonneg hp)]

/-- The height of the collar is smooth where the collar coordinate lies in `(-1, 1]`. -/
theorem contDiffOn_height_comp (hT : ∀ s ∈ T, σ * s + τ ∈ Ioc (-1 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => height (σ * q.2 + τ))
      (univ ×ˢ T) := by
  unfold height
  refine ContDiffOn.div (by fun_prop) (by fun_prop) fun q hq => ?_
  linarith [(hT _ hq.2).1]

/-- The coordinate of the point of the line is smooth. -/
theorem contDiff_coord : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => q.1 0) := by
  fun_prop

/-- The collar is smooth on the line times a set on which the collar coordinate lies in
`(-1, 1]`. -/
theorem contMDiffOn_collar (hT : ∀ s ∈ T, σ * s + τ ∈ Ioc (-1 : ℝ) 1) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (collar σ τ) (univ ×ˢ T) := by
  have h : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (𝓡∂ 2) ∞ (collar σ τ)
      (univ ×ˢ T) :=
    contMDiffOn_pt (contDiffOn_height_comp hT) contDiff_coord.contDiffOn
      fun _ hq => height_nonneg (hT _ hq.2)
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- The differential of the collar within the line times a set on which the collar coordinate
lies in `(-1, 1]` is injective. -/
theorem injective_mfderivWithin_collar (hσ : σ ≠ 0)
    (hT : ∀ s ∈ T, σ * s + τ ∈ Ioc (-1 : ℝ) 1) (hU : UniqueDiffOn ℝ T)
    {p : EuclideanSpace ℝ (Fin 1) × ℝ} (hp : p ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ T) :
    Injective (mfderivWithin ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (collar σ τ) (univ ×ˢ T) p) := by
  have hu : 1 + (σ * p.2 + τ) ≠ 0 := by linarith [(hT _ hp.2).1]
  have hx : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => height (σ * q.2 + τ))
      ((-2 / (1 + (σ * p.2 + τ)) ^ 2 * σ) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) p := by
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => σ * q.2 + τ)
        (σ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) p :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1)) (F := ℝ)
        (p := p)).const_mul σ).add_const τ
    exact ((hasDerivAt_height hu).comp_hasFDerivAt p h1).congr_fderiv (smul_smul _ _ _)
  have hy : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => q.1 0)
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) p :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.comp p
      hasFDerivAt_fst
  have h : Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (𝓡∂ 2) (collar σ τ)
      (univ ×ˢ T) p) := by
    refine injective_mfderivWithin_pt hp
      ((uniqueDiffOn_univ.prod hU) p hp).uniqueMDiffWithinAt hx.hasFDerivWithinAt
      hy.hasFDerivWithinAt (fun _ hq => height_nonneg (hT _ hq.2)) fun v h1 h2 => ?_
    have hc : (-2 / (1 + (σ * p.2 + τ)) ^ 2 * σ) ≠ 0 :=
      mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hu)) hσ
    have h3 : v.2 = 0 := by
      have : (-2 / (1 + (σ * p.2 + τ)) ^ 2 * σ) * v.2 = 0 := by simpa using h1
      exact (mul_eq_zero.1 this).resolve_left hc
    have h4 : v.1 = 0 := by
      ext i
      fin_cases i
      simpa using h2
    exact Prod.ext h4 h3
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- A continuous left inverse of the collar: a point `(x₀, x₁)` of the half-plane goes to the
point `x₁` of the line and the real `s` with `σ s + τ = (1 - x₀) / (1 + x₀)`. -/
noncomputable def collarInv (σ τ : ℝ) (x : EuclideanHalfSpace 2) :
    EuclideanSpace ℝ (Fin 1) × ℝ :=
  (x.1 1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (height (x.1 0) - τ) / σ)

/-- The left inverse of the collar is continuous. -/
theorem continuous_collarInv : Continuous (collarInv σ τ) := by
  have h0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have h1 : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  refine (h1.smul continuous_const).prodMk ((Continuous.sub ?_ continuous_const).div_const σ)
  unfold height
  exact (continuous_const.sub h0).div (continuous_const.add h0) fun x => by
    linarith [x.2]

/-- The left inverse undoes the collar where the collar coordinate lies in `(-1, 1]`. -/
theorem collarInv_collar (hσ : σ ≠ 0) {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (hp : σ * p.2 + τ ∈ Ioc (-1 : ℝ) 1) : collarInv σ τ (collar σ τ p) = p := by
  have hu : 1 + (σ * p.2 + τ) ≠ 0 := by linarith [hp.1]
  have h0 : (collar σ τ p).1 0 = height (σ * p.2 + τ) := by rw [collar_val hp]; rfl
  have h1 : (collar σ τ p).1 1 = p.1 0 := by rw [collar_val hp]; rfl
  refine Prod.ext ?_ ?_
  · change (collar σ τ p).1 1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = p.1
    rw [h1]
    ext i
    fin_cases i
    simp
  · change (height ((collar σ τ p).1 0) - τ) / σ = p.2
    rw [h0, height_height hu]
    field_simp
    ring

/-- The restriction of the collar to the line times a set on which the collar coordinate lies
in `(-1, 1]` is a homeomorphism onto its image. -/
theorem isEmbedding_domRestrict_collar (hσ : σ ≠ 0)
    (hT : ∀ s ∈ T, σ * s + τ ∈ Ioc (-1 : ℝ) 1) :
    IsEmbedding (((univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ T).domRestrict (collar σ τ)) := by
  have hc : Continuous
      (((univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ T).domRestrict (collar σ τ)) := by
    rw [← continuousOn_iff_continuous_domRestrict]
    exact (contMDiffOn_collar hT).continuousOn
  refine IsEmbedding.of_comp hc (continuous_collarInv (σ := σ) (τ := τ)) ?_
  have e : collarInv σ τ ∘
      ((univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ T).domRestrict (collar σ τ) = Subtype.val :=
    funext fun p => collarInv_collar hσ (hT _ p.2.2)
  rw [e]
  exact IsEmbedding.subtypeVal

/-- The level `u = 1` of the collar lies in the boundary of the half-plane. -/
theorem collar_mem_boundary {p : EuclideanSpace ℝ (Fin 1) × ℝ} (hp : σ * p.2 + τ = 1) :
    collar σ τ p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [collar, pt_mem_boundary_iff, hp, height_one]

/-- Every point of the half-plane is a point of the collar, with collar coordinate in
`(-1, 1]`. -/
theorem exists_collar_eq (hσ : σ ≠ 0) (x : EuclideanHalfSpace 2) :
    ∃ p : EuclideanSpace ℝ (Fin 1) × ℝ, σ * p.2 + τ ∈ Ioc (-1 : ℝ) 1 ∧ collar σ τ p = x := by
  have hx : (0 : ℝ) ≤ x.1 0 := x.2
  have hu : σ * (collarInv σ τ x).2 + τ = height (x.1 0) := by
    change σ * ((height (x.1 0) - τ) / σ) + τ = _
    field_simp
    ring
  refine ⟨collarInv σ τ x, hu ▸ height_mem_Ioc hx, ?_⟩
  apply EuclideanHalfSpace.ext
  rw [collar_val (hu ▸ height_mem_Ioc hx), hu, height_height (by linarith)]
  ext i
  fin_cases i
  · rfl
  · simp [collarInv]

/-- Where the collar coordinate lies in `[0, 1]` the first coordinate of the collar is at most
`1`. -/
theorem collar_val_zero_le_one {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (hp : σ * p.2 + τ ∈ Icc (0 : ℝ) 1) : (collar σ τ p).1 0 ≤ 1 := by
  rw [collar_val ⟨by linarith [hp.1], hp.2⟩]
  exact height_le_one hp

/-- Where the collar coordinate lies in `(0, 1)` the first coordinate of the collar is less
than `1`. -/
theorem collar_val_zero_lt_one {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (hp : σ * p.2 + τ ∈ Ioo (0 : ℝ) 1) : (collar σ τ p).1 0 < 1 := by
  rw [collar_val ⟨by linarith [hp.1], hp.2.le⟩]
  change height (σ * p.2 + τ) < 1
  unfold height
  rw [div_lt_one (by linarith [hp.1])]
  linarith [hp.1]

/-- At the collar coordinate `0` the first coordinate of the collar is `1`. -/
theorem collar_val_zero_of_eq_zero {p : EuclideanSpace ℝ (Fin 1) × ℝ}
    (hp : σ * p.2 + τ = 0) : (collar σ τ p).1 = !₂[1, p.1 0] := by
  rw [collar_val (by rw [hp]; exact ⟨by norm_num, zero_le_one⟩), hp]
  simp [height]

/-! ### The shifts -/

/-- The shift of the half-plane by `b` along its first coordinate. -/
noncomputable def shift (b : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (x.1 0 + b) (x.1 1)

/-- The shift by `b ≥ 0` adds the vector `(b, 0)`. -/
theorem shift_val {b : ℝ} (hb : 0 ≤ b) (x : EuclideanHalfSpace 2) :
    (shift b x).1 = x.1 + !₂[b, 0] := by
  have hx : (0 : ℝ) ≤ x.1 0 := x.2
  rw [shift, pt_val, max_eq_left (by linarith)]
  ext i
  fin_cases i <;> simp

/-- The shift by `0` is the identity. -/
theorem shift_zero : shift 0 = id := by
  funext x
  apply EuclideanHalfSpace.ext
  rw [shift_val le_rfl]
  ext i
  fin_cases i <;> simp

/-- The first coordinate of a point of the image of the shift by `b ≥ 0` is at least `b`. -/
theorem le_shift_val_zero {b : ℝ} (hb : 0 ≤ b) (x : EuclideanHalfSpace 2) :
    b ≤ (shift b x).1 0 := by
  have hx : (0 : ℝ) ≤ x.1 0 := x.2
  rw [shift_val hb]
  simpa using hx

/-- The shifts by `k t`, for a smooth function `k` that is nonnegative on `[0, 1]`, form a
smooth family over the times `t ∈ [0, 1]`. -/
theorem contMDiffOn_shift {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k t) :
    ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : EuclideanHalfSpace 2 × ℝ => shift (k p.2) p.1) (univ ×ˢ Icc 0 1) := by
  have hΨ : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ =>
      q.1 + k q.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    fun_prop
  have hΨ' : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ =>
      q.1 + k q.2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    have h := hΨ.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hj : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : EuclideanHalfSpace 2 × ℝ => ((𝓡∂ 2) p.1, p.2)) :=
    ((𝓡∂ 2).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine contMDiffOn_halfPlane_of_eqOn (hΨ'.comp hj).contMDiffOn fun p hp => ?_
  rw [shift_val (h0 _ hp.2)]
  ext i
  fin_cases i <;> simp

/-- The shift by `b ≥ 0` is smooth. -/
theorem contMDiff_shift {b : ℝ} (hb : 0 ≤ b) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (shift b) := by
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x : EuclideanHalfSpace 2 => (𝓡∂ 2) x + !₂[b, 0]) :=
    (contDiff_id.add contDiff_const).contMDiff.comp (𝓡∂ 2).contMDiff
  rw [← contMDiffOn_univ]
  exact contMDiffOn_halfPlane_of_eqOn hg.contMDiffOn fun x _ => shift_val hb x

/-- The differential of the shift by `b ≥ 0` is the identity. -/
theorem hasMFDerivAt_shift {b : ℝ} (hb : 0 ≤ b) (x : EuclideanHalfSpace 2) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (shift b) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨(contMDiff_shift hb).continuous.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 2) => y + !₂[b, 0])
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) x x) :=
    ((hasFDerivAt_id _).add_const _).hasFDerivWithinAt
  have hw : ∀ y ∈ range (𝓡∂ 2), writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x (shift b) y =
      y + !₂[b, 0] := by
    rintro _ ⟨z, rfl⟩
    simp only [writtenInExtChartAt, extChartAt_self_eq, Function.comp_apply]
    rw [extChartAt, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      (𝓡∂ 2).left_inv]
    exact shift_val hb z
  exact h.congr hw (hw _ (mem_range_self _))

/-- The differential of the shift by `b ≥ 0` is injective. -/
theorem injective_mfderiv_shift {b : ℝ} (hb : 0 ≤ b) (x : EuclideanHalfSpace 2) :
    Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (shift b) x) := by
  rw [(hasMFDerivAt_shift hb x).mfderiv]
  exact injective_id

/-- The shift by `b ≥ 0` is a homeomorphism onto its image. -/
theorem isEmbedding_shift {b : ℝ} (hb : 0 ≤ b) : IsEmbedding (shift b) := by
  have hc : Continuous fun x : EuclideanHalfSpace 2 => pt (x.1 0 - b) (x.1 1) := by
    refine continuous_induced_rng.2 ?_
    have e : (Subtype.val ∘ fun x : EuclideanHalfSpace 2 => pt (x.1 0 - b) (x.1 1)) =
        fun x : EuclideanHalfSpace 2 => !₂[max (x.1 0 - b) 0, x.1 1] :=
      funext fun x => pt_val _ _
    rw [e]
    have h0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val
    have h1 : Continuous fun x : EuclideanHalfSpace 2 => x.1 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (h0.sub continuous_const).max continuous_const
    · exact h1
  refine LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => pt (x.1 0 - b) (x.1 1))
    (fun x => ?_) hc (contMDiff_shift hb).continuous
  have hx : (0 : ℝ) ≤ x.1 0 := x.2
  apply EuclideanHalfSpace.ext
  rw [pt_val, shift_val hb]
  ext i
  fin_cases i <;> simp [hx]

end Manifold.HalfPlaneCollar
