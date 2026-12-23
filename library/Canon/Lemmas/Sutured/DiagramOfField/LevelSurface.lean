/-
A regular level in the interior of an oriented 3-manifold as a Riemann surface.
-/
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.SurfaceComplexStructure
import Canon.Lemmas.Sutured.DiagramOfField.Frames

/-!
# Regular levels as Riemann surfaces

At an interior point where the differential of `f` is not zero there is a chart to `ℝ × ℂ` with
first coordinate `f`, whose plane directions follow a given transverse field as a positive frame.
The second coordinate is then a chart of the level, and the changes of these charts have positive
Jacobians, so the level is a Riemann surface, smoothly included and oriented with the field as
positive normal.

## Main results

* `Sutured.exists_levelChart`, `Sutured.exists_positive_levelChart`.
* `Sutured.exists_levelSurface`.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} {f : M → ℝ}

/-- At a regular interior point the function is the first coordinate of a chart to `ℝ × ℂ`. -/
theorem exists_levelChart (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : p ∈ (𝓡∂ 3).interior M) (hdf : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph M (ℝ × ℂ), p ∈ Φ.source ∧ Φ.source ⊆ (𝓡∂ 3).interior M ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ Φ.symm Φ.target ∧ ∀ x ∈ Φ.source, (Φ x).1 = f x := by
  obtain ⟨e, hpe, he0, -, het, hes, hes', hei⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡∂ 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) hp (Filter.univ_mem (f := 𝓝 p))
  set F := f ∘ e.symm
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (hf.comp hes')
  set D := fderiv ℝ F 0
  -- the reading has non-zero differential
  have hD : D ≠ 0 := fun hD0 => hdf <| by
    have h1 : f =ᶠ[𝓝 p] F ∘ e :=
      eventually_of_mem (e.open_source.mem_nhds hpe) fun x hx => by simp [F, e.left_inv hx]
    rw [h1.mfderiv_eq, mfderiv_comp p
      (hF.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((hes.contMDiffAt (e.open_source.mem_nhds hpe)).mdifferentiableAt (by simp))]
    rw [show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) F (e p) = D by
      rw [he0, mfderiv_eq_fderiv], hD0]
    exact ContinuousLinearMap.zero_comp _
  have hker : finrank ℝ D.ker = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [show finrank ℝ (LinearMap.range D.toLinearMap) = 1 by
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective
        (fun h => hD (ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x))),
        finrank_top, finrank_self], finrank_euclideanSpace_fin] at h
    change finrank ℝ (LinearMap.ker D.toLinearMap) = 2
    omega
  obtain ⟨P, hP⟩ := (D.ker).exists_isCompl
  set ε : D.ker ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [hker, Complex.finrank_real_complex])
  set ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    (ε.toLinearMap ∘ₗ (D.ker).projectionOnto P hP).toContinuousLinearMap
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := D.prod ℓ
  have hA : Injective A := (injective_iff_map_eq_zero A).2 fun x hx => by
    have h1 : x ∈ D.ker := congrArg Prod.fst hx
    have h2 : ε ((D.ker).projectionOnto P hP x) = 0 := congrArg Prod.snd hx
    rw [LinearEquiv.map_eq_zero_iff] at h2
    have := Submodule.projectionOnto_apply_left hP ⟨x, h1⟩
    rw [h2] at this
    exact (congrArg Subtype.val this).symm
  set A' := (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hA (by
    rw [finrank_prod, finrank_self, Complex.finrank_real_complex, finrank_euclideanSpace_fin])
      ).toContinuousLinearEquiv
  obtain ⟨Γ, h0Γ, -, hΓ, hΓs, hΓs'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (G := fun y => (F y, ℓ y)) isOpen_univ (mem_univ (0 : EuclideanSpace ℝ (Fin 3)))
    (hF.prodMk ℓ.contDiff).contDiffOn (A := A')
    ((hF.differentiable (by simp) 0).hasFDerivAt.prodMk ℓ.hasFDerivAt)
  refine ⟨e.trans Γ, ⟨hpe, by simpa [he0] using h0Γ⟩, fun x hx => hei x hx.1,
    hΓs.contMDiffOn.comp (hes.mono inter_subset_left) fun x hx => hx.2,
    hes'.comp_contMDiffOn (hΓs'.contMDiffOn.mono inter_subset_left), fun x hx => ?_⟩
  simp [hΓ, F, e.left_inv hx.1]

/-- The direction `u` of the model, carried by the inverse of a chart. -/
def chartDirection (Φ : OpenPartialHomeomorph M (ℝ × ℂ)) (y : ℝ × ℂ) (u : ℝ × ℂ) :
    TangentSpace (𝓡∂ 3) (Φ.symm y) :=
  mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) Φ.symm y u

/-- The frame of the field and the two plane directions of a chart to `ℝ × ℂ`. -/
def chartFrame (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Φ : OpenPartialHomeomorph M (ℝ × ℂ))
    (y : ℝ × ℂ) : Fin 3 → TangentSpace (𝓡∂ 3) (Φ.symm y) :=
  ![w (Φ.symm y), chartDirection Φ y (0, 1), chartDirection Φ y (0, Complex.I)]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- At a point of the target the differential of a smooth chart undoes that of its inverse. -/
theorem mfderiv_chartDirection {Φ : OpenPartialHomeomorph M (ℝ × ℂ)}
    (h1 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ Φ.source)
    (h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ Φ.symm Φ.target) {y : ℝ × ℂ} (hy : y ∈ Φ.target)
    (u : ℝ × ℂ) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) Φ (Φ.symm y) (chartDirection Φ y u) = u := by
  have hid : (Φ ∘ Φ.symm) =ᶠ[𝓝 y] id :=
    eventually_of_mem (Φ.open_target.mem_nhds hy) fun z hz => Φ.right_inv hz
  have h := mfderiv_comp y
    ((h1.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target hy))).mdifferentiableAt (by simp))
    ((h2.contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at h
  exact (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => L u) h).symm

/-- A smooth function that increases along a smooth field at an interior point is the first
coordinate of a chart whose frames follow the field positively. -/
theorem exists_positive_levelChart (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {p : M} (hp : p ∈ (𝓡∂ 3).interior M)
    (hwp : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p (w p))) :
    ∃ Φ : OpenPartialHomeomorph M (ℝ × ℂ), p ∈ Φ.source ∧ Φ.source ⊆ (𝓡∂ 3).interior M ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ Φ.symm Φ.target ∧ (∀ x ∈ Φ.source, (Φ x).1 = f x) ∧
      ∀ y ∈ Φ.target, IsPositiveFrame o (Φ.symm y) (chartFrame w Φ y) := by
  obtain ⟨Φ, hpΦ, hΦi, hΦs, hΦs', hΦf⟩ := exists_levelChart hf hp fun h0 => by
    rw [h0] at hwp; exact lt_irrefl (0 : ℝ) hwp
  set y₀ := Φ p
  have hy₀ : y₀ ∈ Φ.target := Φ.map_source hpΦ
  have hp0 : Φ.symm y₀ = p := Φ.left_inv hpΦ
  -- the frame at the point is independent
  have hdet : frameDet (chartFrame w Φ y₀) ≠ 0 := by
    set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × ℂ) Φ (Φ.symm y₀)
    have hfst : (L (w (Φ.symm y₀))).1 =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (Φ.symm y₀) (w (Φ.symm y₀))) := by
      have h1 : (Prod.fst ∘ Φ) =ᶠ[𝓝 (Φ.symm y₀)] f :=
        eventually_of_mem (Φ.open_source.mem_nhds (Φ.map_target hy₀)) fun x hx => hΦf x hx
      rw [← h1.mfderiv_eq, mfderiv_comp (Φ.symm y₀)
        (differentiableAt_fst.mdifferentiableAt)
        ((hΦs.contMDiffAt (Φ.open_source.mem_nhds (Φ.map_target hy₀))).mdifferentiableAt
          (by simp)), mfderiv_eq_fderiv, fderiv_fst]
      rfl
    have hpos : 0 < (L (w (Φ.symm y₀))).1 := by rw [hfst, hp0]; exact hwp
    set F₀ : Fin 3 → EuclideanSpace ℝ (Fin 3) := chartFrame w Φ y₀
    have hli : LinearIndependent ℝ F₀ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 := congrArg L hg
      rw [map_sum, map_zero, Fin.sum_univ_three, map_smul, map_smul, map_smul] at h1
      have e1 : L (F₀ 1) = ((0 : ℝ), (1 : ℂ)) :=
        mfderiv_chartDirection hΦs hΦs' hy₀ _
      have e2 : L (F₀ 2) = ((0 : ℝ), Complex.I) :=
        mfderiv_chartDirection hΦs hΦs' hy₀ _
      have e0 : L (F₀ 0) = L (w (Φ.symm y₀)) := rfl
      rw [e0, e1, e2] at h1
      have hg0 : g 0 = 0 := by
        have := congrArg Prod.fst h1
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul, mul_zero,
          add_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hpos.ne'
      have h2 := congrArg Prod.snd h1
      simp only [hg0, zero_smul, Prod.snd_add, Prod.smul_snd, Prod.snd_zero, zero_add,
        Complex.real_smul, mul_one] at h2
      have hg1 : g 1 = 0 := by simpa using congrArg Complex.re h2
      have hg2 : g 2 = 0 := by simpa using congrArg Complex.im h2
      intro i; fin_cases i <;> assumption
    exact (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).1
      ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩).ne_zero
  -- along the target the frames form continuous sections
  have hdir : ∀ u, ContinuousOn
      (fun y => (⟨Φ.symm y, chartDirection Φ y u⟩ : TangentBundle (𝓡∂ 3) M)) Φ.target := by
    intro u
    have h1 := (hΦs'.contMDiffOn_tangentMapWithin (m := 0) (by simp)
      Φ.open_target.uniqueMDiffOn).continuousOn
    have h2 : Continuous fun y : ℝ × ℂ => (⟨y, u⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (h1.comp h2.continuousOn fun y hy => hy).congr fun y hy => ?_
    simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen Φ.open_target hy,
      chartDirection]
  have hfield : ContinuousAt
      (fun y => (⟨Φ.symm y, w (Φ.symm y)⟩ : TangentBundle (𝓡∂ 3) M)) y₀ :=
    hw.continuous.continuousAt.comp (Φ.continuousAt_symm hy₀)
  have hnhds := Φ.open_target.mem_nhds hy₀
  rcases isPositiveFrame_or_neg (o := o) hdet with hpos | hpos
  · have hev : ∀ᶠ y in 𝓝 y₀, IsPositiveFrame o (Φ.symm y) (chartFrame w Φ y) := by
      refine eventually_isPositiveFrame (v := chartFrame w Φ) (fun i => ?_) hpos
      fin_cases i
      · exact hfield
      · exact (hdir _).continuousAt hnhds
      · exact (hdir _).continuousAt hnhds
    obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hev
    refine ⟨(Φ.symm.restrOpen W hWo).symm, ⟨?_, ?_⟩, fun x hx => hΦi hx.1,
      hΦs.mono inter_subset_left, hΦs'.mono inter_subset_left, fun x hx => hΦf x hx.1,
      fun y hy => hW y hy.2⟩
    · exact hpΦ
    · exact hyW
  · -- reverse the plane
    have hev : ∀ᶠ y in 𝓝 y₀, IsPositiveFrame o (Φ.symm y)
        ![w (Φ.symm y), chartDirection Φ y (0, 1), chartDirection Φ y (0, -Complex.I)] := by
      refine eventually_isPositiveFrame (v := fun y =>
        ![w (Φ.symm y), chartDirection Φ y (0, 1), chartDirection Φ y (0, -Complex.I)])
        (fun i => ?_) ?_
      · fin_cases i
        · exact hfield
        · exact (hdir _).continuousAt hnhds
        · exact (hdir _).continuousAt hnhds
      · have : chartDirection Φ y₀ (0, -Complex.I) = -chartDirection Φ y₀ (0, Complex.I) := by
          rw [show ((0 : ℝ), -Complex.I) = -((0 : ℝ), Complex.I) by simp]
          exact (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) Φ.symm y₀).map_neg _
        show IsPositiveFrame o (Φ.symm y₀) ![w (Φ.symm y₀), chartDirection Φ y₀ (0, 1),
          chartDirection Φ y₀ (0, -Complex.I)]
        rw [this]
        exact hpos
    obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 hev
    set σ : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
    set Φ₁ := (Φ.symm.restrOpen W hWo).symm
    refine ⟨Φ₁.transHomeomorph σ.toHomeomorph, ⟨hpΦ, hyW⟩, fun x hx => hΦi hx.1,
      σ.contDiff.contMDiff.comp_contMDiffOn (hΦs.mono inter_subset_left),
      (hΦs'.mono inter_subset_left).comp σ.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy,
      fun x hx => hΦf x hx.1, fun y hy => ?_⟩
    have hd : ∀ u, chartDirection (Φ₁.transHomeomorph σ.toHomeomorph) y u =
        chartDirection Φ (σ.symm y) (σ.symm u) := by
      intro u
      show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (Φ.symm ∘ σ.symm) y u = _
      rw [mfderiv_comp (g := Φ.symm) (f := σ.symm) y
        ((hΦs'.contMDiffAt (Φ.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp))
        σ.symm.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        σ.symm.fderiv]
      rfl
    show IsPositiveFrame o (Φ.symm (σ.symm y))
      ![w (Φ.symm (σ.symm y)), chartDirection (Φ₁.transHomeomorph σ.toHomeomorph) y (0, 1),
        chartDirection (Φ₁.transHomeomorph σ.toHomeomorph) y (0, Complex.I)]
    rw [hd, hd]
    have h1 : σ.symm ((0 : ℝ), (1 : ℂ)) = ((0 : ℝ), (1 : ℂ)) := by
      refine σ.injective ?_
      rw [σ.apply_symm_apply]
      simp [σ]
    have h2 : σ.symm ((0 : ℝ), Complex.I) = ((0 : ℝ), -Complex.I) := by
      refine σ.injective ?_
      rw [σ.apply_symm_apply]
      simp [σ]
    rw [h1, h2]
    exact hW _ hy.2

/-- A linear map on `ℝ × ℂ` in the basis of the plane. -/
theorem map_zero_prod_eq (T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v : ℂ) :
    T (0, v) = v.re • T (0, 1) + v.im • T (0, Complex.I) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp [Complex.re_add_im])

variable [T2Space M] [CompactSpace M]

/-- **A regular level in the interior is a Riemann surface**: if `f` increases along the field at
its interior points of the level `c`, those points form a Riemann surface which is smoothly
included, has the field as positive normal and has locally smooth retractions read in its
charts. -/
theorem exists_levelSurface (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {c : ℝ} (hwc : ∀ q ∈ (𝓡∂ 3).interior M, f q = c →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))) :
    ∃ _ : ChartedSpace ℂ {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c},
      RiemannSurface {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c} ∧
      let ι : {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c} → M := Subtype.val
      ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι ∧
        (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) ∧
        (∀ z, IsPositiveFrame o (ι z) ![w (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I]) ∧
        ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
          ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x := by
  classical
  set S := {q : M | q ∈ (𝓡∂ 3).interior M ∧ f q = c}
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology S :=
    Topology.IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  choose Φ hmem hΦi hΦs hΦs' hΦf hΦp using fun z : S =>
    exists_positive_levelChart (o := o) hf hw z.2.1 (hwc z z.2.1 z.2.2)
  have hfc : ∀ z : S, ∀ x : S, (x : M) ∈ (Φ z).source → Φ z x = (c, (Φ z x).2) :=
    fun z x hx => Prod.ext ((hΦf z x hx).trans x.2.2) rfl
  have hin : ∀ (z : S) (u : ℂ), (c, u) ∈ (Φ z).target → (Φ z).symm (c, u) ∈ S := fun z u hu =>
    ⟨hΦi z ((Φ z).map_target hu), by
      rw [← hΦf z _ ((Φ z).map_target hu), (Φ z).right_inv hu]⟩
  -- the charts of the level
  let ch : S → OpenPartialHomeomorph S ℂ := fun z =>
    { toFun := fun x => (Φ z x).2
      invFun := fun u => if hu : (c, u) ∈ (Φ z).target then ⟨(Φ z).symm (c, u), hin z u hu⟩ else z
      source := {x | (x : M) ∈ (Φ z).source}
      target := {u | (c, u) ∈ (Φ z).target}
      map_source' := fun x hx => show (c, (Φ z x).2) ∈ (Φ z).target from
        hfc z x hx ▸ (Φ z).map_source hx
      map_target' := fun u hu => by
        show ((if hu : (c, u) ∈ (Φ z).target then _ else z : S) : M) ∈ (Φ z).source
        rw [dif_pos (show (c, u) ∈ (Φ z).target from hu)]
        exact (Φ z).map_target hu
      left_inv' := fun x hx => by
        have h1 : (c, (Φ z x).2) ∈ (Φ z).target := hfc z x hx ▸ (Φ z).map_source hx
        rw [dif_pos h1]
        refine Subtype.ext ?_
        show (Φ z).symm (c, (Φ z x).2) = x
        rw [← hfc z x hx, (Φ z).left_inv hx]
      right_inv' := fun u hu => by
        rw [dif_pos (show (c, u) ∈ (Φ z).target from hu)]
        show (Φ z ((Φ z).symm (c, u))).2 = u
        rw [(Φ z).right_inv hu]
      open_source := (Φ z).open_source.preimage continuous_subtype_val
      open_target := (Φ z).open_target.preimage (Continuous.prodMk_right c)
      continuousOn_toFun := continuous_snd.comp_continuousOn
        ((Φ z).continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx)
      continuousOn_invFun := by
        rw [Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
        refine ((Φ z).continuousOn_symm.comp (Continuous.prodMk_right c).continuousOn
          fun u hu => hu).congr fun u hu => ?_
        simp only [comp_apply, dif_pos (show (c, u) ∈ (Φ z).target from hu)] }
  have hval : ∀ z u, (c, u) ∈ (Φ z).target → (((ch z).symm u : S) : M) = (Φ z).symm (c, u) :=
    fun z u hu => by
      show ((if hu : (c, u) ∈ (Φ z).target then _ else z : S) : M) = _
      rw [dif_pos hu]
  -- the change of charts in space
  set Ψ : S → S → ℝ × ℂ → ℝ × ℂ := fun a b y => Φ b ((Φ a).symm y) with hΨ
  have hdom : ∀ a b u, u ∈ ((ch a).symm.trans (ch b)).source →
      (c, u) ∈ (Φ a).target ∧ (Φ a).symm (c, u) ∈ (Φ b).source :=
    fun a b u hu => ⟨hu.1, hval a u hu.1 ▸ hu.2⟩
  have hΨs : ∀ a b y, y ∈ (Φ a).target → (Φ a).symm y ∈ (Φ b).source →
      ContDiffAt ℝ ∞ (Ψ a b) y := fun a b y h1 h2 =>
    contMDiffAt_iff_contDiffAt.1 (((hΦs b).contMDiffAt ((Φ b).open_source.mem_nhds h2)).comp y
      ((hΦs' a).contMDiffAt ((Φ a).open_target.mem_nhds h1)))
  have heq : ∀ a b u, u ∈ ((ch a).symm.trans (ch b)).source →
      (fun x => (Ψ a b (c, x)).2) =ᶠ[𝓝 u] (ch b ∘ (ch a).symm) := fun a b u hu =>
    eventually_of_mem ((ch a).open_target.mem_nhds hu.1) fun x hx => by
      show _ = (Φ b _).2
      rw [hval a x hx]
  have hsmooth : ∀ a b, ContDiffOn ℝ ∞ (ch b ∘ (ch a).symm) ((ch a).symm.trans (ch b)).source := by
    intro a b u hu
    refine (ContDiffAt.congr_of_eventuallyEq ?_ (heq a b u hu).symm).contDiffWithinAt
    obtain ⟨h1, h2⟩ := hdom a b u hu
    exact contDiffAt_snd.comp u ((hΨs a b _ h1 h2).comp u
      (contDiffAt_const.prodMk contDiffAt_id))
  have hdet : ∀ a b, ∀ u ∈ ((ch a).symm.trans (ch b)).source,
      0 < (fderiv ℝ (ch b ∘ (ch a).symm) u).det := by
    intro a b u hu
    obtain ⟨h1, h2⟩ := hdom a b u hu
    set D := fderiv ℝ (ch b ∘ (ch a).symm) u
    set L := fderiv ℝ (Ψ a b) (c, u)
    have hL : HasFDerivAt (Ψ a b) L (c, u) :=
      ((hΨs a b _ h1 h2).differentiableAt (by simp)).hasFDerivAt
    have hD : ∀ v, L (0, v) = (0, D v) := by
      intro v
      refine Prod.ext ?_ ?_
      · have e1 : (fun y => (Ψ a b y).1) =ᶠ[𝓝 (c, u)] Prod.fst := by
          filter_upwards [(Φ a).open_target.mem_nhds h1, ((Φ a).continuousAt_symm
            h1).preimage_mem_nhds ((Φ b).open_source.mem_nhds h2)] with y hy hy'
          show (Φ b ((Φ a).symm y)).1 = y.1
          rw [hΦf b _ hy', ← hΦf a _ ((Φ a).map_target hy), (Φ a).right_inv hy]
        have e2 : HasFDerivAt (fun y => (Ψ a b y).1) ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp L)
            (c, u) :=
          hasFDerivAt_fst.comp (c, u) hL
        have e3 := e2.unique (hasFDerivAt_fst.congr_of_eventuallyEq e1)
        exact (DFunLike.congr_fun e3 (0, v)).trans rfl
      · have e2 : HasFDerivAt (fun x => (Ψ a b (c, x)).2)
            (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp L).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) u :=
          (hasFDerivAt_snd.comp (c, u) hL).comp u (hasFDerivAt_prodMk_right c u)
        rw [show D = _ from (heq a b u hu).symm.fderiv_eq, e2.fderiv]
        rfl
    -- plane directions of the first chart in those of the second
    set p := (Φ a).symm (c, u)
    set T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (Φ b).symm (Ψ a b (c, u))
    have hdir : ∀ v, (chartDirection (Φ a) (c, u) (0, v) : EuclideanSpace ℝ (Fin 3)) =
        T (0, D v) := by
      intro v
      have e1 : (Φ a).symm =ᶠ[𝓝 (c, u)] (Φ b).symm ∘ Ψ a b := by
        filter_upwards [((Φ a).continuousAt_symm h1).preimage_mem_nhds
          ((Φ b).open_source.mem_nhds h2)] with y hy
        exact ((Φ b).left_inv hy).symm
      unfold chartDirection
      rw [e1.mfderiv_eq, mfderiv_comp (c, u)
        (((hΦs' b).contMDiffAt ((Φ b).open_target.mem_nhds ((Φ b).map_source h2))).mdifferentiableAt
          (by simp)) hL.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, ← hD]
      rfl
    have hb := hΦp b (Ψ a b (c, u)) ((Φ b).map_source h2)
    have ha := hΦp a (c, u) h1
    have hp : (Φ b).symm (Ψ a b (c, u)) = p := (Φ b).left_inv h2
    have hb' : IsPositiveFrame o p
        ![w p, (T (0, 1) : EuclideanSpace ℝ (Fin 3)), T (0, Complex.I)] := by
      have key : ∀ q, (Φ b).symm (Ψ a b (c, u)) = q → IsPositiveFrame o q
          ![w q, (T (0, 1) : EuclideanSpace ℝ (Fin 3)), T (0, Complex.I)] := by
        rintro q rfl
        exact hb
      exact key p hp
    have hsplit := map_zero_prod_eq T
    have ha' : IsPositiveFrame o p ![w p, (T (0, D 1) : EuclideanSpace ℝ (Fin 3)),
        T (0, D Complex.I)] := by
      rw [← hdir, ← hdir]
      exact ha
    rw [hsplit (D 1), hsplit (D Complex.I)] at ha'
    have := (isPositiveFrame_combine_iff hb' (a := (D 1).re) (b := (D 1).im)
      (c := (D Complex.I).re) (d := (D Complex.I).im)).1 ha'
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, mul_comm] using this
  have : LocallyCompactSpace S := by
    let _ : ChartedSpace ℂ S :=
      { atlas := range ch, chartAt := ch, mem_chart_source := hmem,
        chart_mem_atlas := mem_range_self }
    exact ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨cs, hR, hcompat⟩ := Manifold.exists_riemannSurface_of_positiveCharts ch hmem hsmooth hdet
  let _ := cs
  have := hR
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set ι : S → M := Subtype.val
  -- the smooth inclusion in the chart of the point
  set g : S → ℂ → M := fun z u => (Φ z).symm (c, (ch z ∘ (chartAt ℂ z).symm) u)
  have hg : ∀ z, ι =ᶠ[𝓝 z] g z ∘ chartAt ℂ z := fun z => by
    filter_upwards [(chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z),
      (ch z).open_source.mem_nhds (hmem z)] with x hx hx'
    show (x : M) = (Φ z).symm (c, ch z ((chartAt ℂ z).symm (chartAt ℂ z x)))
    rw [(chartAt ℂ z).left_inv hx]
    show (x : M) = (Φ z).symm (c, (Φ z x).2)
    rw [← hfc z x hx', (Φ z).left_inv hx']
  have hsrc : ∀ z, chartAt ℂ z z ∈ ((chartAt ℂ z).symm.trans (ch z)).source := fun z =>
    ⟨mem_chart_target ℂ z, show (chartAt ℂ z).symm (chartAt ℂ z z) ∈ (ch z).source by
      rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]; exact hmem z⟩
  have hcz : ∀ z, (c, (ch z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) = Φ z z := fun z => by
    simp only [comp_apply, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
    exact (hfc z z (hmem z)).symm
  have hτ : ∀ z, ContDiffAt ℝ ∞ (ch z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := fun z =>
    (hcompat z z).2.1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds (hsrc z))
  have hgs : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (g z) (chartAt ℂ z z) := fun z =>
    ((hΦs' z).contMDiffAt (hcz z ▸ (Φ z).open_target.mem_nhds ((Φ z).map_source (hmem z)))).comp
      (chartAt ℂ z z) (contDiffAt_const.prodMk (hτ z)).contMDiffAt
  have hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι := fun z =>
    ((hgs z).comp z (contMDiffOn_chart.contMDiffAt
      ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)))).congr_of_eventuallyEq (hg z)
  have hsrc' : ∀ z, ch z z ∈ ((ch z).symm.trans (chartAt ℂ z)).source := fun z =>
    ⟨(ch z).map_source (hmem z), by simp [(ch z).left_inv (hmem z), mem_chart_source ℂ z]⟩
  have hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x := by
    intro z
    refine ⟨fun q => (chartAt ℂ z ∘ (ch z).symm) (Φ z q).2, ?_, ?_⟩
    · exact ContMDiffAt.comp (g := chartAt ℂ z ∘ (ch z).symm) (f := fun q => (Φ z q).2) (ι z)
        ((hcompat z z).1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
          (hsrc' z))).contMDiffAt
        (ContMDiffAt.comp (g := Prod.snd) (f := Φ z) (ι z) contDiff_snd.contMDiff.contMDiffAt
          ((hΦs z).contMDiffAt ((Φ z).open_source.mem_nhds (hmem z))))
    · filter_upwards [(ch z).open_source.mem_nhds (hmem z)] with x hx
      show chartAt ℂ z ((ch z).symm (ch z x)) = chartAt ℂ z x
      rw [(ch z).left_inv hx]
  have hid : ∀ z : S,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z) z = ContinuousLinearMap.id ℝ ℂ := by
    intro z
    have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ z)
    rw [h]
    ext v
    exact tangentCoordChange_self (mem_extChartAt_source z)
  refine ⟨cs, hR, hι, fun z => ?_, fun z => ?_, hπ⟩
  · obtain ⟨π, hπs, hπe⟩ := hπ z
    have h := mfderiv_comp z (hπs.mdifferentiableAt (by simp)) ((hι z).mdifferentiableAt (by simp))
    have hπe' : (π ∘ ι) =ᶠ[𝓝 z] chartAt ℂ z := hπe
    rw [hπe'.mfderiv_eq, hid] at h
    refine LeftInverse.injective (g := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ) π (ι z)) fun v => ?_
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h).symm
  · set D := fderiv ℝ (ch z ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)
    have hdι : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z v : EuclideanSpace ℝ (Fin 3)) =
        chartDirection (Φ z) (Φ z z) (0, D v) := by
      intro v
      have h1 : HasFDerivAt (fun u => (c, (ch z ∘ (chartAt ℂ z).symm) u))
          ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp D) (chartAt ℂ z z) :=
        (hasFDerivAt_prodMk_right c _).comp _ ((hτ z).differentiableAt (by simp)).hasFDerivAt
      rw [(hg z).mfderiv_eq, mfderiv_comp z ((hgs z).mdifferentiableAt (by simp))
        ((contMDiffOn_chart (n := ∞)).contMDiffAt
          ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)) |>.mdifferentiableAt
            (by simp)), hid]
      show mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ((Φ z).symm ∘
        fun u => (c, (ch z ∘ (chartAt ℂ z).symm) u)) (chartAt ℂ z z) v = _
      rw [mfderiv_comp (chartAt ℂ z z) (((hΦs' z).contMDiffAt
        ((Φ z).open_target.mem_nhds (hcz z ▸ (Φ z).map_source (hmem z)))).mdifferentiableAt
          (by simp)) h1.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h1.fderiv]
      rw [hcz z]
      rfl
    have hz : (Φ z).symm (Φ z z) = z := (Φ z).left_inv (hmem z)
    have hb : IsPositiveFrame o (ι z) ![w (ι z),
        (chartDirection (Φ z) (Φ z z) (0, 1) : EuclideanSpace ℝ (Fin 3)),
        chartDirection (Φ z) (Φ z z) (0, Complex.I)] := by
      have key : ∀ q, (Φ z).symm (Φ z z) = q → IsPositiveFrame o q ![w q,
          (chartDirection (Φ z) (Φ z z) (0, 1) : EuclideanSpace ℝ (Fin 3)),
          chartDirection (Φ z) (Φ z z) (0, Complex.I)] := by
        rintro q rfl
        exact hΦp z _ ((Φ z).map_source (hmem z))
      exact key _ hz
    have hsplit : ∀ v : ℂ, (chartDirection (Φ z) (Φ z z) (0, v) : EuclideanSpace ℝ (Fin 3)) =
        v.re • (chartDirection (Φ z) (Φ z z) (0, 1) : EuclideanSpace ℝ (Fin 3)) +
          v.im • chartDirection (Φ z) (Φ z z) (0, Complex.I) := by
      intro v
      exact map_zero_prod_eq (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (Φ z).symm (Φ z z)) v
    have hu : chartAt ℂ z z ∈ ((chartAt ℂ z).symm.trans (ch z)).source := hsrc z
    have hDpos : 0 < D.det := by
      obtain ⟨h1, h2, h3⟩ := hcompat z z
      have hpos := h3 (ch z z) (hsrc' z)
      have hcz' : (chartAt ℂ z ∘ (ch z).symm) (ch z z) = chartAt ℂ z z := by
        simp [(ch z).left_inv (hmem z)]
      have e1 : HasFDerivAt (ch z ∘ (chartAt ℂ z).symm) D
          ((chartAt ℂ z ∘ (ch z).symm) (ch z z)) := by
        rw [hcz']
        exact ((hτ z).differentiableAt (by simp)).hasFDerivAt
      have e2 := e1.comp (ch z z) ((h1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
        (hsrc' z))).differentiableAt (by simp)).hasFDerivAt
      have e3 : (ch z ∘ (chartAt ℂ z).symm) ∘ (chartAt ℂ z ∘ (ch z).symm) =ᶠ[𝓝 (ch z z)] id := by
        filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds (hsrc' z)] with x hx
        show ch z ((chartAt ℂ z).symm (chartAt ℂ z ((ch z).symm x))) = x
        rw [(chartAt ℂ z).left_inv (x := (ch z).symm x) hx.2]
        exact (ch z).right_inv hx.1
      have e4 := e2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq e3)
      have e5 : D.det * (fderiv ℝ (chartAt ℂ z ∘ (ch z).symm) (ch z z)).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
        exact (congrArg ContinuousLinearMap.det e4).trans LinearMap.det_id
      exact (pos_iff_pos_of_mul_pos (e5 ▸ one_pos)).2 hpos
    rw [hdι, hdι, hsplit (D 1), hsplit (D Complex.I)]
    refine (isPositiveFrame_combine_iff hb).2 ?_
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two] at hDpos
    simpa [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, mul_comm] using hDpos

end Sutured
