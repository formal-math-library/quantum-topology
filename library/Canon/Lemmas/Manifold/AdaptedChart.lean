/-
Charts of a 3-manifold adapted to functions with independent differentials.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Adapted charts of a 3-manifold

On a smooth manifold `M` modelled on `ℝ³`, smooth functions with independent differentials at a
point are the first coordinates of a chart of the smooth structure near that point.  This is the
inverse function theorem; it is the tool which turns a description of a surface in `M` by
equations and inequalities into the flattening charts asked for by `Knot.IsSurfaceAt` and
`Knot.IsSurfaceWithEdgeAt`.

## Main results

* `Manifold.exists_openPartialHomeomorph_contDiffOn`: the inverse function theorem, with the
  inverse smooth on the whole range.
* `Manifold.exists_linearCoords`: two functionals on `ℝ³` in triangular position are the first
  two coordinates of a linear equivalence.
* `Manifold.exists_mem_maximalAtlas_of_mfderiv`: two smooth functions `f`, `h` near `p` with
  `df v ≠ 0`, `df w = 0`, `dh w ≠ 0` are the first two coordinates of a chart at `p`.
* `Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero`: a smooth function with nonzero
  differential at `p` is the first coordinate of a chart at `p`.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Manifold

/-- **Inverse function theorem with smooth inverse on a whole range.**  If `G` is smooth on the
open set `V` and its derivative at `a ∈ V` is a linear equivalence, then `G` agrees with an open
partial homeomorphism whose domain is a neighbourhood of `a` inside `V`, which is smooth on its
domain and whose inverse is smooth on its range. -/
theorem exists_openPartialHomeomorph_contDiffOn {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : E → E'}
    {V : Set E} (hV : IsOpen V) {a : E} (ha : a ∈ V) (hG : ContDiffOn ℝ ∞ G V) {A : E ≃L[ℝ] E'}
    (hA : HasFDerivAt G (A : E →L[ℝ] E') a) :
    ∃ Γ : OpenPartialHomeomorph E E', a ∈ Γ.source ∧ Γ.source ⊆ V ∧ (∀ x, Γ x = G x) ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hGa : ContDiffAt ℝ ∞ G a := hG.contDiffAt (hV.mem_nhds ha)
  let Γ₀ : OpenPartialHomeomorph E E' := hGa.toOpenPartialHomeomorph G hA hn
  -- the open set on which the derivative of `G` is invertible
  let W : Set E := Γ₀.source ∩ (V ∩
    (fderiv ℝ G) ⁻¹' range ((↑) : (E ≃L[ℝ] E') → E →L[ℝ] E'))
  have hWopen : IsOpen W := by
    refine Γ₀.open_source.inter ?_
    exact (hG.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage hV
      ContinuousLinearEquiv.isOpen
  have haW : a ∈ W :=
    ⟨hGa.mem_toOpenPartialHomeomorph_source hA hn, ha, A, hA.fderiv.symm⟩
  let Γ : OpenPartialHomeomorph E E' := Γ₀.restrOpen W hWopen
  have hΓsrc : Γ.source = W := by
    simp only [Γ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr inter_subset_left
  refine ⟨Γ, hΓsrc ▸ haW, ?_, fun x => rfl, ?_, ?_⟩
  · rw [hΓsrc]; exact fun x hx => hx.2.1
  · rw [hΓsrc]; exact hG.mono fun x hx => hx.2.1
  · intro y hy
    have hy' : Γ.symm y ∈ W := hΓsrc ▸ Γ.map_target hy
    obtain ⟨f', hf'⟩ := hy'.2.2
    have hd : HasFDerivAt Γ (f' : E →L[ℝ] E') (Γ.symm y) := by
      rw [hf']
      exact ((hG.contDiffAt (hV.mem_nhds hy'.2.1)).differentiableAt hn).hasFDerivAt
    exact (Γ.contDiffAt_symm hy hd (hG.contDiffAt (hV.mem_nhds hy'.2.1))).contDiffWithinAt

/-- **Completing two functionals to linear coordinates of `ℝ³`.**  Let `D₀`, `D₁` be linear
functionals on `ℝ³` and `v`, `w` vectors with `D₀ v ≠ 0`, `D₀ w = 0` and `D₁ w ≠ 0`.  Then there
is a third functional `ℓ` such that `x ↦ (D₀ x, D₁ x, ℓ x)` is a linear equivalence of `ℝ³`. -/
theorem exists_linearCoords (D₀ D₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : D₀ v ≠ 0) (hw : D₀ w = 0) (hw' : D₁ w ≠ 0) :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ∀ x, A x = WithLp.toLp 2 ![D₀ x, D₁ x, ℓ x] := by
  -- a nonzero vector killed by both functionals
  obtain ⟨u, hu, hu0⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), (D₀ u = 0 ∧ D₁ u = 0) ∧ u ≠ 0 := by
    have hker : LinearMap.ker ((D₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).prod
        (D₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hker
    refine ⟨u, ?_, hu0⟩
    simpa [LinearMap.mem_ker, Prod.ext_iff] using hu
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ u
  have hℓu : ℓ u ≠ 0 := by
    simp only [ℓ, innerSL_apply_apply]
    exact fun h => hu0 (inner_self_eq_zero.mp h)
  let A₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![D₀ x, D₁ x, ℓ x]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp }
  -- the map `B` sends the standard basis to `v`, `w`, `u`; then `A₀ ∘ B` is triangular
  let B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => x 0 • v + x 1 • w + x 2 • u
      map_add' := by
        intro x y; simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := by
        intro c x; simp [mul_smul, smul_add] }
  have hAB : ∀ x, A₀ (B x) = 0 → x = 0 := by
    intro x hx
    have h0 : D₀ (x 0 • v + x 1 • w + x 2 • u) = 0 := by
      simpa [A₀, B] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hx
    have h1 : D₁ (x 0 • v + x 1 • w + x 2 • u) = 0 := by
      simpa [A₀, B] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) hx
    have h2 : ℓ (x 0 • v + x 1 • w + x 2 • u) = 0 := by
      simpa [A₀, B] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hx
    have hx0 : x 0 = 0 := by
      simpa [hw, hu.1, hv] using h0
    have hx1 : x 1 = 0 := by
      simpa [hx0, hu.2, hw'] using h1
    have hx2 : x 2 = 0 := by
      simpa [hx0, hx1, hℓu] using h2
    ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  have hBinj : Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hAB x (by rw [hx, map_zero])
  have hBsurj : Surjective B := LinearMap.injective_iff_surjective.mp hBinj
  have hAinj : Injective A₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨x, rfl⟩ := hBsurj y
    rw [hAB x hy, map_zero]
  exact ⟨ℓ, (LinearEquiv.ofInjectiveEndo A₀ hAinj).toContinuousLinearEquiv, fun x => rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A smooth change of coordinates after a chart is a chart.**  Let `c` be a chart of the
smooth structure of `M` and `G` a smooth map on an open subset `V` of the range of `c` whose
derivative at `a ∈ V` is a linear equivalence.  Then some chart `φ` of the smooth structure,
defined at `c.symm a`, has its domain inside `c ⁻¹' V` and equals `G ∘ c` there. -/
theorem exists_mem_maximalAtlas_comp {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) (hVc : V ⊆ c.target) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ V)
    {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hG : ContDiffOn ℝ ∞ G V)
    {A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : HasFDerivAt G (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) a) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, c.symm a ∈ φ.source ∧
      ∀ x ∈ φ.source, x ∈ c.source ∧ c x ∈ V ∧ φ x = G (c x) := by
  obtain ⟨Γ, haΓ, hΓV, hΓG, hΓ, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn hV ha hG hA
  refine ⟨c.trans Γ, ?_, ?_, ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Γ Γ.source := contMDiffOn_iff_contDiffOn.mpr hΓ
      exact h1.comp ((contMDiffOn_of_mem_maximalAtlas hc).mono fun x hx => hx.1)
        fun x hx => hx.2
    · have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Γ.symm Γ.target := contMDiffOn_iff_contDiffOn.mpr hΓs
      exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp (h1.mono fun x hx => hx.1)
        fun x hx => hx.2
  · simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    have hac : a ∈ c.target := hVc ha
    exact ⟨c.map_target hac, by rw [c.right_inv hac]; exact haΓ⟩
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hx
    exact ⟨hx.1, hΓV hx.2, by simp [hΓG]⟩

/-- **Two functions with independent derivatives are the first two coordinates of a chart,
read in a given chart.**  Let `c` be a chart of the smooth structure of `M`, and `f`, `h` smooth
functions on an open subset `V` of the range of `c`, with derivatives `D₀`, `D₁` at `a ∈ V` such
that `D₀ v ≠ 0`, `D₀ w = 0` and `D₁ w ≠ 0` for some vectors `v`, `w`.  Then some chart `φ` of
the smooth structure, defined at `c.symm a`, has its domain inside `c ⁻¹' V` and has `f ∘ c` and
`h ∘ c` as its first two coordinates. -/
theorem exists_mem_maximalAtlas_coords {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V) (hVc : V ⊆ c.target) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ V)
    {f h : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hh : ContDiffOn ℝ ∞ h V)
    {D₀ D₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hD₀ : HasFDerivAt f D₀ a)
    (hD₁ : HasFDerivAt h D₁ a) {v w : EuclideanSpace ℝ (Fin 3)} (hv : D₀ v ≠ 0) (hw : D₀ w = 0)
    (hw' : D₁ w ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, c.symm a ∈ φ.source ∧
      ∀ x ∈ φ.source, x ∈ c.source ∧ c x ∈ V ∧ φ x 0 = f (c x) ∧ φ x 1 = h (c x) := by
  obtain ⟨ℓ, A, hA⟩ := exists_linearCoords D₀ D₁ hv hw hw'
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x => WithLp.toLp 2 ![f x, h x, ℓ x]
  have hG : ContDiffOn ℝ ∞ G V := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · simpa [G] using hf
    · simpa [G] using hh
    · simpa [G] using ℓ.contDiff.contDiffOn
  have hGA : HasFDerivAt G (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) a := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · have : (EuclideanSpace.proj (0 : Fin 3)).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D₀ := by
        ext x; simp [hA]
      simpa [G, this] using hD₀
    · have : (EuclideanSpace.proj (1 : Fin 3)).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D₁ := by
        ext x; simp [hA]
      simpa [G, this] using hD₁
    · have : (EuclideanSpace.proj (2 : Fin 3)).comp
          (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = ℓ := by
        ext x; simp [hA]
      simpa [G, this] using ℓ.hasFDerivAt
  obtain ⟨φ, hφ, haφ, hφG⟩ := exists_mem_maximalAtlas_comp hc hV hVc ha hG hGA
  refine ⟨φ, hφ, haφ, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hφG x hx
  exact ⟨h1, h2, by simp [h3, G], by simp [h3, G]⟩

/-- A function on `M` which is smooth on the open set `U` is smooth when read in the preferred
chart at a point `p`, on the part of the range of the chart that lies over `U`. -/
theorem contDiffOn_comp_chartAt_symm {U : Set M} {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (p : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm)
      ((chartAt (EuclideanSpace ℝ (Fin 3)) p).target ∩
        (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm ⁻¹' U) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hf.comp ((contMDiffOn_chart_symm (I := 𝓡 3) (x := p)).mono inter_subset_left)
    fun x hx => hx.2

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a function on `M` at `p` is the derivative, at the image of `p`, of the
function read in the preferred chart at `p`. -/
theorem hasFDerivAt_comp_chartAt_symm {f : M → ℝ} {p : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f p) :
    HasFDerivAt (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm)
      (mfderiv (𝓡 3) 𝓘(ℝ) f p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (chartAt (EuclideanSpace ℝ (Fin 3)) p p) := by
  have h := hf.hasMFDerivAt.2
  refine hasFDerivWithinAt_univ.mp ?_
  simpa [writtenInExtChartAt, chartAt_self_eq, mfld_simps] using h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of `p` under the preferred chart at `p` lies in the part of the range of that chart
over any set `U` containing `p`. -/
theorem chartAt_mem_target_inter_preimage {U : Set M} {p : M} (hp : p ∈ U) :
    chartAt (EuclideanSpace ℝ (Fin 3)) p p ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).target ∩
      (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm ⁻¹' U :=
  ⟨mem_chart_target _ p, by
    rw [mem_preimage, (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv (mem_chart_source _ p)]
    exact hp⟩

/-- **Two functions with independent differentials are the first two coordinates of a chart.**
Let `f`, `h` be smooth functions on an open set `U` of `M` and `p ∈ U` a point at which, for some
tangent vectors `v`, `w`, one has `df v ≠ 0`, `df w = 0` and `dh w ≠ 0`.  Then some chart `φ` of
the smooth structure of `M`, defined at `p`, has its domain inside `U` and has `f` and `h` as
its first two coordinates. -/
theorem exists_mem_maximalAtlas_of_mfderiv {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {f h : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ h U)
    {v w : TangentSpace (𝓡 3) p} (hv : mfderiv (𝓡 3) 𝓘(ℝ) f p v ≠ 0)
    (hw : mfderiv (𝓡 3) 𝓘(ℝ) f p w = 0) (hw' : mfderiv (𝓡 3) 𝓘(ℝ) h p w ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧ φ.source ⊆ U ∧
      ∀ x ∈ φ.source, φ x 0 = f x ∧ φ x 1 = h x := by
  have hpc : p ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source := mem_chart_source _ p
  have hfp : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f p :=
    (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hhp : MDifferentiableAt (𝓡 3) 𝓘(ℝ) h p :=
    (hh.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨φ, hφ, hpφ, hφx⟩ := exists_mem_maximalAtlas_coords
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) p)
    ((chartAt (EuclideanSpace ℝ (Fin 3)) p).isOpen_inter_preimage_symm hU) inter_subset_left
    (chartAt_mem_target_inter_preimage hp)
    (contDiffOn_comp_chartAt_symm hf p) (contDiffOn_comp_chartAt_symm hh p)
    (hasFDerivAt_comp_chartAt_symm hfp) (hasFDerivAt_comp_chartAt_symm hhp) hv hw hw'
  rw [(chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv hpc] at hpφ
  refine ⟨φ, hφ, hpφ, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hφx x hx
    have := h2.2
    rwa [mem_preimage, (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv h1] at this
  · obtain ⟨h1, -, h3, h4⟩ := hφx x hx
    simp only [comp_apply, (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv h1] at h3 h4
    exact ⟨h3, h4⟩

/-- **A function with nonzero differential is the first coordinate of a chart.**  Let `f` be a
smooth function on an open set `U` of `M` whose differential at `p ∈ U` is not zero.  Then some
chart `φ` of the smooth structure of `M`, defined at `p`, has its domain inside `U` and has `f`
as its first coordinate. -/
theorem exists_mem_maximalAtlas_of_mfderiv_ne_zero {U : Set M} (hU : IsOpen U) {p : M}
    (hp : p ∈ U) {f : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U)
    (hdf : mfderiv (𝓡 3) 𝓘(ℝ) f p ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧ φ.source ⊆ U ∧
      ∀ x ∈ φ.source, φ x 0 = f x := by
  have hpc : p ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source := mem_chart_source _ p
  have hfp : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f p :=
    (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  -- a vector on which the differential does not vanish, and a nonzero vector in its kernel
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) f p
  have hDf : HasFDerivAt (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm) D
      (chartAt (EuclideanSpace ℝ (Fin 3)) p p) := hasFDerivAt_comp_chartAt_symm hfp
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), D v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hdf (ContinuousLinearMap.ext hcon)
  obtain ⟨w, hw, hw0⟩ : ∃ w : EuclideanSpace ℝ (Fin 3), D w = 0 ∧ w ≠ 0 := by
    have hker : LinearMap.ker (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
    exact ⟨w, by simpa [LinearMap.mem_ker] using hw, hw0⟩
  have hww : (innerSL ℝ w : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) w ≠ 0 := by
    simp only [innerSL_apply_apply]
    exact fun h => hw0 (inner_self_eq_zero.mp h)
  obtain ⟨φ, hφ, hpφ, hφx⟩ := exists_mem_maximalAtlas_coords
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) p)
    ((chartAt (EuclideanSpace ℝ (Fin 3)) p).isOpen_inter_preimage_symm hU) inter_subset_left
    (chartAt_mem_target_inter_preimage hp)
    (contDiffOn_comp_chartAt_symm hf p) (innerSL ℝ w).contDiff.contDiffOn
    hDf (innerSL ℝ w).hasFDerivAt hv hw hww
  rw [(chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv hpc] at hpφ
  refine ⟨φ, hφ, hpφ, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hφx x hx
    have := h2.2
    rwa [mem_preimage, (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv h1] at this
  · obtain ⟨h1, -, h3, -⟩ := hφx x hx
    simpa only [comp_apply, (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv h1] using h3

end Manifold
