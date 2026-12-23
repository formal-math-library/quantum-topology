/-
A surface continued beyond its boundary meets a transverse submanifold once.
-/
import Canon.Lemmas.Manifold.CrossingPersistence
import Canon.Lemmas.SkeinCount.Stability.BoundaryHit
import Canon.Lemmas.SkeinCount.Return.StrictLimit

/-!
# A bent surface meets a submanifold once

Let the maps `h a` of a surface with boundary tend to `u`, and let the maps `P a` of the plane
continue them beyond the boundary, at an angle which is invisible modulo the tangent space of a
submanifold `g a` of codimension two.  If `u` crosses the limit of the `g a` at a boundary point,
then late `g a` meet the bent surface in exactly one point near it: either `h a` inside its
boundary or `P a`.

## Main results

* `Manifold.exists_eventually_bent_hit`.
-/

open Set Filter Function Metric Module SkeinsOnBranes
open scoped Topology Manifold ContDiff

noncomputable section

namespace Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {Λ : Type*} {l : Filter Λ} {h : Λ → S → N} {u : S → N} {g : Λ → B → N} {v : B → N}
  {P : Λ → ℂ → N} {P₀ : ℂ → N} {b₀ : B} {γ : ℝ → S} {θ₀ r : ℝ}

omit [FiniteDimensional ℝ EN] in
/-- The strict limit in the chart at a given name of the limit point. -/
theorem TendstoC1At.strictLimit_of_eq {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [FiniteDimensional ℝ EA] {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
    {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
    {h : Λ → A → N} {u : A → N} {q₀ : A} (H : TendstoC1At IA IN l h u q₀) {y : N} (hy : u q₀ = y) :
    StrictLimit l (fun a z => extChartAt IN y (h a ((extChartAt IA q₀).symm z)))
      (show EA →L[ℝ] EN from mfderiv IA IN u q₀) (range IA) (extChartAt IA q₀ q₀) := by
  subst hy
  exact H.strictLimit

/-- The coordinates of the point `z` of the plane, to the left of the imaginary axis, on the surface
with the boundary curve `γ`. -/
def collar (γ : ℝ → S) (θ₀ : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  extChartAt (𝓡∂ 2) (γ θ₀) (γ z.im) - z.re • EuclideanSpace.single 0 1

/-- The differential of the coordinates. -/
def collarDeriv (r : ℝ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.imCLM.smulRight (r • EuclideanSpace.single 1 1) -
    Complex.reCLM.smulRight (EuclideanSpace.single 0 1)

theorem bijective_collarDeriv (hr : 0 < r) : Bijective (collarDeriv r) := by
  have hinj : Injective (collarDeriv r) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hz
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hz
    simp [collarDeriv] at e0 e1
    exact Complex.ext e0 (e1.resolve_right hr.ne')
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (collarDeriv r).toLinearMap)
    (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 hinj⟩

theorem hasStrictFDerivAt_collar (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hr : (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ θ₀ (1 : ℝ)) =
      r • EuclideanSpace.single 1 1) :
    HasStrictFDerivAt (collar γ θ₀) (collarDeriv r) (θ₀ * Complex.I) := by
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (extChartAt (𝓡∂ 2) (γ θ₀) ∘ γ) θ₀ :=
    (contMDiffAt_extChartAt (I := 𝓡∂ 2) (x := γ θ₀)).comp θ₀ (hγ θ₀)
  have hd : HasDerivAt (extChartAt (𝓡∂ 2) (γ θ₀) ∘ γ) (r • EuclideanSpace.single 1 1) θ₀ := by
    have h1 := (contMDiffAt_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := γ θ₀)).mdifferentiableAt
      (by simp)
    have h2 := h1.hasMFDerivAt.comp θ₀ ((hγ θ₀).mdifferentiableAt (by simp)).hasMFDerivAt
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) (γ θ₀)) (γ θ₀)).comp
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ θ₀)
    have h3 : HasFDerivAt (extChartAt (𝓡∂ 2) (γ θ₀) ∘ γ) D θ₀ := hasMFDerivAt_iff_hasFDerivAt.1 h2
    have h4 : D 1 = r • EuclideanSpace.single 1 1 :=
      (DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓡∂ 2) (x := γ θ₀)) _).trans hr
    exact h4 ▸ h3.hasDerivAt
  have hs := hc.contDiffAt.hasStrictDerivAt' hd (by simp)
  have him : HasStrictFDerivAt (fun z : ℂ => z.im) Complex.imCLM (θ₀ * Complex.I) :=
    Complex.imCLM.hasStrictFDerivAt
  have hre : HasStrictFDerivAt (fun z : ℂ => z.re) Complex.reCLM (θ₀ * Complex.I) :=
    Complex.reCLM.hasStrictFDerivAt
  have e : (θ₀ * Complex.I : ℂ).im = θ₀ := by simp
  have h1 := HasStrictFDerivAt.comp (θ₀ * Complex.I : ℂ) (g := extChartAt (𝓡∂ 2) (γ θ₀) ∘ γ)
    (by rw [e]; exact hs.hasStrictFDerivAt) him
  have h2 := h1.sub (hre.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  exact HasStrictFDerivAt.congr_fderiv h2 (ContinuousLinearMap.ext fun z => rfl)

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem collar_base : collar γ θ₀ (θ₀ * Complex.I) = extChartAt (𝓡∂ 2) (γ θ₀) (γ θ₀) := by
  simp [collar]

omit [IsManifold (𝓡∂ 2) ∞ S] in
theorem collar_mem_range {z : ℂ} (hz : z.re ≤ 0) : collar γ θ₀ z ∈ range (𝓡∂ 2) := by
  have h0 : extChartAt (𝓡∂ 2) (γ θ₀) (γ z.im) ∈ range (𝓡∂ 2) := mem_range_self _
  rw [range_modelWithCornersEuclideanHalfSpace] at h0 ⊢
  have h0' : 0 ≤ extChartAt (𝓡∂ 2) (γ θ₀) (γ z.im) 0 := h0
  show 0 ≤ (collar γ θ₀ z) 0
  simp only [collar, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one]
  linarith

/-- The depth of a point of the collar. -/
theorem collar_apply_zero (hγb : ∀ θ, γ θ ∈ (𝓡∂ 2).boundary S) {z : ℂ}
    (hz : γ z.im ∈ (extChartAt (𝓡∂ 2) (γ θ₀)).source) : collar γ θ₀ z 0 = -z.re := by
  have h0 := (mem_boundary_iff_extChartAt_zero (p := γ θ₀)
    (by rwa [← extChartAt_source (𝓡∂ 2)])).1 (hγb z.im)
  simp only [collar, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    mul_one, h0, zero_sub]

omit [FiniteDimensional ℝ EN] in
/-- **The bent surface meets the submanifold once.** -/
theorem exists_eventually_bent_hit (Hh : TendstoC1At (𝓡∂ 2) IN l h u (γ θ₀))
    (Hg : TendstoC1At IB IN l g v b₀) (HP : TendstoC1At 𝓘(ℝ, ℂ) IN l P P₀ (θ₀ * Complex.I))
    (hb₀ : IB.IsInteriorPoint b₀) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hγb : ∀ θ, γ θ ∈ (𝓡∂ 2).boundary S) (hr0 : 0 < r)
    (hr : (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ θ₀ (1 : ℝ)) =
      r • EuclideanSpace.single 1 1)
    (hmatch : ∀ᶠ q : Λ × ℝ in l ×ˢ 𝓝 θ₀, P q.1 (q.2 * Complex.I) = h q.1 (γ q.2))
    (h₀ : v b₀ = u (γ θ₀)) (hP₀ : P₀ (θ₀ * Complex.I) = u (γ θ₀))
    (hbij : Bijective (sumDeriv (𝓡∂ 2) IB IN u v (γ θ₀) b₀)) {k : EB}
    (hk : ∀ z : ℂ, (show ℂ →L[ℝ] EN from mfderiv 𝓘(ℝ, ℂ) IN P₀ (θ₀ * Complex.I)) z =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EN from mfderiv (𝓡∂ 2) IN u (γ θ₀)) (collarDeriv r z) +
        z.re • (show EB →L[ℝ] EN from mfderiv IB IN v b₀) k) :
    ∃ N₁ ∈ 𝓝 (γ θ₀, b₀), ∃ N₂ ∈ 𝓝 ((θ₀ * Complex.I : ℂ), b₀),
      ∀ N₁' ∈ 𝓝 (γ θ₀, b₀), ∀ N₂' ∈ 𝓝 ((θ₀ * Complex.I : ℂ), b₀), ∀ᶠ a in l,
        (∃ x ∈ N₁', x.1 ∈ (𝓡∂ 2).interior S ∧ h a x.1 = g a x.2 ∧
          (∀ y ∈ N₁, y.1 ∈ (𝓡∂ 2).interior S → h a y.1 = g a y.2 → y = x) ∧
          ∀ y ∈ N₂, 0 ≤ y.1.re → P a y.1 ≠ g a y.2) ∨
        ∃ x ∈ N₂', 0 ≤ x.1.re ∧ P a x.1 = g a x.2 ∧
          (∀ y ∈ N₂, 0 ≤ y.1.re → P a y.1 = g a y.2 → y = x) ∧
          ∀ y ∈ N₁, y.1 ∈ (𝓡∂ 2).interior S → h a y.1 ≠ g a y.2 := by
  set z₀ : ℂ := θ₀ * Complex.I with hz₀
  set α := extChartAt (𝓡∂ 2) (γ θ₀) with hα
  set β := extChartAt IB b₀ with hβ
  set φ := extChartAt IN (u (γ θ₀)) with hφ
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EN := mfderiv (𝓡∂ 2) IN u (γ θ₀) with hDu
  set Dv : EB →L[ℝ] EN := mfderiv IB IN v b₀ with hDv
  set DP : ℂ →L[ℝ] EN := mfderiv 𝓘(ℝ, ℂ) IN P₀ z₀ with hDP
  set T := collarDeriv r with hT
  set τ := collar γ θ₀ with hτ
  have hτs : HasStrictFDerivAt τ T z₀ := hasStrictFDerivAt_collar hγ hr
  have hτ0 : τ z₀ = α (γ θ₀) := collar_base
  have hranB : range IB ∈ 𝓝 (β b₀) := mem_interior_iff_mem_nhds.1 hb₀
  let x₀ : ℂ × EB := (z₀, β b₀)
  let ℓ : ℂ × EB →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ EB)
  let sh : ℂ × EB →L[ℝ] EB := ContinuousLinearMap.snd ℝ ℂ EB + ℓ.smulRight k
  have hsh : ∀ x : ℂ × EB, sh x = x.2 + x.1.re • k := fun x => rfl
  have hz₀re : z₀.re = 0 := by simp [hz₀]
  have hsh0 : sh x₀ = β b₀ := by simp [hsh, x₀, hz₀re]
  -- the pieces
  have hfst : Tendsto (fun p : Λ × ℂ × EB => p.2.1) (l ×ˢ 𝓝 x₀) (𝓝 z₀) :=
    (continuous_fst.tendsto x₀).comp tendsto_snd
  have hsnd : Tendsto (fun p : Λ × ℂ × EB => p.2.2) (l ×ˢ 𝓝 x₀) (𝓝 (β b₀)) :=
    (continuous_snd.tendsto x₀).comp tendsto_snd
  have hshl : Tendsto (fun p : Λ × ℂ × EB => sh p.2) (l ×ˢ 𝓝 x₀) (𝓝 (β b₀)) := by
    have := (sh.continuous.tendsto x₀).comp (tendsto_snd (f := l) (g := 𝓝 x₀))
    rwa [hsh0] at this
  have hle : ∀ A : Set (ℂ × EB), l ×ˢ 𝓝[A] x₀ ≤ l ×ˢ 𝓝 x₀ := fun A =>
    prod_mono le_rfl nhdsWithin_le_nhds
  have hτl : Tendsto (fun p : Λ × ℂ × EB => τ p.2.1) (l ×ˢ 𝓝[{x | ℓ x ≤ 0}] x₀)
      (𝓝[range (𝓡∂ 2)] (α (γ θ₀))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hτ0]
      exact (hτs.continuousAt.tendsto.comp hfst).mono_left (hle _)
    · filter_upwards [tendsto_snd.eventually (eventually_mem_nhdsWithin (a := x₀)
        (s := {x | ℓ x ≤ 0}))] with p hp
      exact collar_mem_range hp
  have F1 : StrictLimit l (fun a (x : ℂ × EB) => φ (h a (α.symm (τ x.1))))
      (Du.comp (T.comp (ContinuousLinearMap.fst ℝ ℂ EB))) {x | ℓ x ≤ 0} x₀ :=
    (Hh.strictLimit_of_eq rfl).comp (StrictLimit.of_hasStrictFDerivAt
      (f := fun x : ℂ × EB => τ x.1) (hτs.comp x₀ hasStrictFDerivAt_fst)) hτl
  have F2 : StrictLimit l (fun a (x : ℂ × EB) => φ (P a x.1))
      (DP.comp (ContinuousLinearMap.fst ℝ ℂ EB)) univ x₀ := by
    have := HP.strictLimit_of_eq hP₀
    refine this.comp (StrictLimit.of_hasStrictFDerivAt (f := fun x : ℂ × EB => x.1)
      hasStrictFDerivAt_fst) ?_
    simp only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ]
    exact hfst
  have F3 : ∀ (s : ℂ × EB →L[ℝ] EB), s x₀ = β b₀ →
      StrictLimit l (fun a (x : ℂ × EB) => φ (g a (β.symm (s x)))) (Dv.comp s) univ x₀ :=
    fun s hs => (Hg.strictLimit_of_eq h₀).comp (StrictLimit.of_hasStrictFDerivAt
      (f := fun x : ℂ × EB => s x) s.hasStrictFDerivAt) (by
        rw [nhdsWithin_univ, nhdsWithin_eq_nhds.2 hranB, ← hs]
        exact (s.continuous.tendsto x₀).comp tendsto_snd)
  have G1 := F1.sub ((F3 (ContinuousLinearMap.snd ℝ ℂ EB) rfl).mono (subset_univ _))
  have G2 := (F2.sub (F3 sh hsh0)).mono (subset_univ {x : ℂ × EB | 0 ≤ ℓ x})
  have hlin : DP.comp (ContinuousLinearMap.fst ℝ ℂ EB) - Dv.comp sh =
      Du.comp (T.comp (ContinuousLinearMap.fst ℝ ℂ EB)) -
        Dv.comp (ContinuousLinearMap.snd ℝ ℂ EB) := by
    refine ContinuousLinearMap.ext fun x => ?_
    show DP x.1 - Dv (sh x) = Du (T x.1) - Dv x.2
    rw [hk x.1, hsh, map_add, map_smul]
    abel
  rw [hlin] at G2
  -- the linear map
  have hTbij : Bijective T := bijective_collarDeriv hr0
  set A₀ : ℂ × EB →L[ℝ] EN := Du.comp (T.comp (ContinuousLinearMap.fst ℝ ℂ EB)) -
    Dv.comp (ContinuousLinearMap.snd ℝ ℂ EB) with hA₀
  have hA₀b : Bijective A₀ := by
    have : ⇑A₀ = sumDeriv (𝓡∂ 2) IB IN u v (γ θ₀) b₀ ∘ Prod.map T (LinearEquiv.neg ℝ) :=
      funext fun x => by
        show Du (T x.1) - Dv x.2 = Du (T x.1) + Dv (-x.2)
        rw [map_neg, sub_eq_add_neg]
    rw [this]
    exact hbij.comp (hTbij.prodMap (LinearEquiv.bijective _))
  let A : (ℂ × EB) ≃L[ℝ] EN := (LinearEquiv.ofBijective A₀.toLinearMap hA₀b).toContinuousLinearEquiv
  -- what holds close to the hit
  have hsrcN : φ.source ∈ 𝓝 (u (γ θ₀)) := extChartAt_source_mem_nhds _
  have hβl : ∀ {s : Λ × ℂ × EB → EB}, Tendsto s (l ×ˢ 𝓝 x₀) (𝓝 (β b₀)) →
      ∀ᶠ p in l ×ˢ 𝓝 x₀, s p ∈ β.target ∧ g p.1 (β.symm (s p)) ∈ φ.source := fun {s} hs => by
    have h1 : β.target ∈ 𝓝 (β b₀) := by
      rw [← nhdsWithin_eq_nhds.2 hranB]; exact extChartAt_target_mem_nhdsWithin b₀
    refine (hs.eventually h1).and ?_
    have h2 := Hg.tendsto_comp_symm
    rw [nhdsWithin_eq_nhds.2 hranB, h₀] at h2
    exact (h2.comp (tendsto_fst.prodMk hs)).eventually hsrcN
  have him : Tendsto (fun p : Λ × ℂ × EB => p.2.1.im) (l ×ˢ 𝓝 x₀) (𝓝 θ₀) := by
    have := (Complex.continuous_im.tendsto z₀).comp hfst
    rwa [show z₀.im = θ₀ by simp [hz₀]] at this
  have hev : ∀ᶠ p : Λ × ℂ × EB in l ×ˢ 𝓝 x₀,
      (p.2.2 ∈ β.target ∧ g p.1 (β.symm p.2.2) ∈ φ.source) ∧
      (sh p.2 ∈ β.target ∧ g p.1 (β.symm (sh p.2)) ∈ φ.source) ∧
      P p.1 p.2.1 ∈ φ.source ∧ γ p.2.1.im ∈ α.source ∧
      P p.1 (p.2.1.im * Complex.I) = h p.1 (γ p.2.1.im) ∧
      (p.2.1.re ≤ 0 → τ p.2.1 ∈ α.target ∧ h p.1 (α.symm (τ p.2.1)) ∈ φ.source) := by
    refine (hβl hsnd).and ((hβl hshl).and (Eventually.and ?_ (Eventually.and ?_ (Eventually.and
      ?_ ?_))))
    · exact ((hP₀ ▸ HP.tendsto).comp (tendsto_fst.prodMk hfst)).eventually hsrcN
    · exact ((hγ.continuous.tendsto θ₀).comp him).eventually (extChartAt_source_mem_nhds _)
    · exact (tendsto_fst.prodMk him).eventually hmatch
    · have h1 := hτl.eventually (extChartAt_target_mem_nhdsWithin (γ θ₀))
      have h2 := (Hh.tendsto_comp_symm.comp (tendsto_fst.prodMk hτl)).eventually hsrcN
      obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 (h1.and h2)
      exact (hpa.prod_mk (eventually_nhdsWithin_iff.1 hpz)).mono fun p hp' hx =>
        hp hp'.1 (hp'.2 hx)
  -- the bent surface against the submanifold
  let G : Λ → ℂ × EB → EN := fun a x => if x.1.re < 0 then
    φ (h a (α.symm (τ x.1))) - φ (g a (β.symm x.2)) else φ (P a x.1) - φ (g a (β.symm (sh x)))
  have hG1 : ∀ a x, ℓ x < 0 → G a x = φ (h a (α.symm (τ x.1))) - φ (g a (β.symm x.2)) :=
    fun a x hx => if_pos hx
  have hG2 : ∀ a x, 0 ≤ ℓ x → G a x = φ (P a x.1) - φ (g a (β.symm (sh x))) :=
    fun a x hx => if_neg (not_lt.2 hx)
  have hG : StrictLimit l G A₀ univ x₀ := by
    refine G1.glue (ℓ := ℓ) (t₀ := 0) G2 ?_ hG1 hG2
    filter_upwards [hev] with p hp hp0
    have hre : p.2.1.re = 0 := hp0
    have e1 : α.symm (τ p.2.1) = γ p.2.1.im := by
      rw [show τ p.2.1 = α (γ p.2.1.im) by simp [hτ, collar, hre, hα], α.left_inv hp.2.2.2.1]
    have e2 : (p.2.1.im * Complex.I : ℂ) = p.2.1 := Complex.ext (by simp [hre]) (by simp)
    have e3 := hp.2.2.2.2.1
    rw [e2] at e3
    show φ (h p.1 (α.symm (τ p.2.1))) - φ (g p.1 (β.symm p.2.2)) =
      φ (P p.1 p.2.1) - φ (g p.1 (β.symm (sh p.2)))
    rw [e1, e3, hsh, hre, zero_smul, add_zero]
  have hG0 : Tendsto (fun a => G a x₀) l (𝓝 0) := by
    have t1 : Tendsto (fun a => P a z₀) l (𝓝 (u (γ θ₀))) :=
      (hP₀ ▸ HP.tendsto).comp (tendsto_id.prodMk tendsto_const_nhds)
    have t2 : Tendsto (fun a => g a b₀) l (𝓝 (u (γ θ₀))) :=
      (h₀ ▸ Hg.tendsto).comp (tendsto_id.prodMk tendsto_const_nhds)
    have := ((continuousAt_extChartAt (I := IN) (u (γ θ₀))).tendsto.comp t1).sub
      ((continuousAt_extChartAt (I := IN) (u (γ θ₀))).tendsto.comp t2)
    rw [sub_self] at this
    refine this.congr fun a => ?_
    rw [hG2 a x₀ hz₀re.ge, hsh0, β.left_inv (mem_extChartAt_source b₀)]
    rfl
  obtain ⟨r₁, hr₁, hz⟩ := StrictLimit.exists_eventually_existsUnique (A := A)
    (show StrictLimit l G (A : ℂ × EB →L[ℝ] EN) univ x₀ from hG) hG0
  obtain ⟨pa, hpa, pz, hpz, hp⟩ := eventually_prod_iff.1 hev
  obtain ⟨r₂, hr₂, hr₂z⟩ := nhds_basis_closedBall.mem_iff.1 hpz
  set D := closedBall x₀ (min r₁ r₂) with hDdef
  have hD : D ∈ 𝓝 x₀ := closedBall_mem_nhds _ (lt_min hr₁ hr₂)
  have hD1 : D ⊆ closedBall x₀ r₁ := closedBall_subset_closedBall (min_le_left _ _)
  have hD2 : ∀ x ∈ D, pz x := fun x hx => hr₂z (closedBall_subset_closedBall (min_le_right _ _) hx)
  obtain ⟨D₁, hD₁, D₂, hD₂, hDD⟩ := mem_nhds_prod_iff.1 hD
  have hτmap : map τ (𝓝 z₀) = 𝓝 (α (γ θ₀)) := by
    rw [← hτ0]
    exact hτs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hTbij.2)
  let N₁ : Set (S × B) := {x | (x.1 ∈ α.source ∧ x.2 ∈ β.source) ∧
    ∃ z, (z, β x.2) ∈ D ∧ τ z = α x.1}
  let N₂ : Set (ℂ × B) := {x | x.2 ∈ β.source ∧ (x.1, β x.2 - x.1.re • k) ∈ D}
  have hN₁ : N₁ ∈ 𝓝 (γ θ₀, b₀) := by
    have h1 : τ '' D₁ ∈ 𝓝 (α (γ θ₀)) := hτmap ▸ image_mem_map hD₁
    refine mem_of_superset (prod_mem_nhds
      (inter_mem (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (γ θ₀))
        ((continuousAt_extChartAt (I := 𝓡∂ 2) (γ θ₀)).preimage_mem_nhds h1))
      (inter_mem (extChartAt_source_mem_nhds (I := IB) b₀)
        ((continuousAt_extChartAt (I := IB) b₀).preimage_mem_nhds hD₂))) fun x hx => ?_
    obtain ⟨z, hz, hzx⟩ := hx.1.2
    exact ⟨⟨hx.1.1, hx.2.1⟩, z, hDD ⟨hz, hx.2.2⟩, hzx⟩
  have hN₂ : N₂ ∈ 𝓝 (z₀, b₀) := by
    have hc : ContinuousAt (fun x : ℂ × B => (x.1, β x.2 - x.1.re • k)) (z₀, b₀) :=
      continuousAt_fst.prodMk (((continuousAt_extChartAt (I := IB) b₀).comp
        (x := ((z₀, b₀) : ℂ × B)) continuousAt_snd).sub
        ((Complex.continuous_re.continuousAt.comp continuousAt_fst).smul continuousAt_const))
    have h1 : (fun x : ℂ × B => x.2) ⁻¹' β.source ∈ 𝓝 (z₀, b₀) :=
      continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := IB) b₀)
    have h2 : (fun x : ℂ × B => (x.1, β x.2 - x.1.re • k)) ⁻¹' D ∈ 𝓝 (z₀, b₀) :=
      hc.preimage_mem_nhds (by simpa [hz₀re] using hD)
    exact inter_mem h1 h2
  refine ⟨N₁, hN₁, N₂, hN₂, fun N₁' hN₁' N₂' hN₂' => ?_⟩
  -- the zero is close to the hit
  let O : Set (ℂ × EB) := {x | x ∈ D ∧ (α.symm (τ x.1), β.symm x.2) ∈ N₁' ∧
    (x.1, β.symm (sh x)) ∈ N₂'}
  have hO : O ∈ 𝓝 x₀ := by
    have c1 : ContinuousAt (fun x : ℂ × EB => (α.symm (τ x.1), β.symm x.2)) x₀ := by
      refine ContinuousAt.prodMk ?_ ?_
      · refine ContinuousAt.comp (f := fun x : ℂ × EB => τ x.1) (g := α.symm) ?_
          (ContinuousAt.comp (x := x₀) (f := Prod.fst) (g := τ) hτs.continuousAt continuousAt_fst)
        show ContinuousAt α.symm (τ z₀)
        rw [hτ0]
        exact continuousAt_extChartAt_symm _
      · exact ContinuousAt.comp (f := fun x : ℂ × EB => x.2) (g := β.symm)
          (continuousAt_extChartAt_symm b₀) continuousAt_snd
    have c2 : ContinuousAt (fun x : ℂ × EB => (x.1, β.symm (sh x))) x₀ := by
      refine continuousAt_fst.prodMk (ContinuousAt.comp (f := fun x : ℂ × EB => sh x)
        (g := β.symm) ?_ sh.continuous.continuousAt)
      rw [hsh0]
      exact continuousAt_extChartAt_symm b₀
    refine inter_mem hD (inter_mem (c1.preimage_mem_nhds ?_) (c2.preimage_mem_nhds ?_))
    · show N₁' ∈ 𝓝 (α.symm (τ z₀), β.symm (β b₀))
      rwa [hτ0, α.left_inv (mem_extChartAt_source _), β.left_inv (mem_extChartAt_source _)]
    · show N₂' ∈ 𝓝 (z₀, β.symm (sh x₀))
      rwa [hsh0, β.left_inv (mem_extChartAt_source _)]
  filter_upwards [hz O hO, hpa] with a ⟨x, hx, hx0, hxu⟩ ha
  -- hits are zeros
  have key1 : ∀ y ∈ N₁, y.1 ∈ (𝓡∂ 2).interior S → h a y.1 = g a y.2 →
      ∃ z, z.re < 0 ∧ τ z = α y.1 ∧ (z, β y.2) = x := fun y ⟨⟨hy1, hy2⟩, z, hzD, hzy⟩ hyi hy => by
    have hs := (hp ha (hD2 _ hzD)).2.2.2.1
    have hzre : z.re < 0 := by
      have h1 := collar_apply_zero hγb hs
      rw [← hτ, hzy] at h1
      have h2 : α y.1 0 ≠ 0 := fun hc => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
        (I := 𝓡∂ 2) y.1).1 hyi ((mem_boundary_iff_extChartAt_zero (p := γ θ₀)
          (by rwa [← extChartAt_source (𝓡∂ 2)])).2 hc)
      have h3 : α y.1 ∈ range (𝓡∂ 2) := mem_range_self _
      rw [range_modelWithCornersEuclideanHalfSpace] at h3
      have h3' : 0 ≤ α y.1 0 := h3
      have := lt_of_le_of_ne h3' h2.symm
      linarith
    refine ⟨z, hzre, hzy, hxu _ (hD1 hzD) ?_⟩
    rw [hG1 _ _ hzre]
    show φ (h a (α.symm (τ z))) - φ (g a (β.symm (β y.2))) = 0
    rw [hzy, α.left_inv hy1, β.left_inv hy2, hy, sub_self]
  have key2 : ∀ y ∈ N₂, 0 ≤ y.1.re → P a y.1 = g a y.2 → (y.1, β y.2 - y.1.re • k) = x :=
    fun y ⟨hy1, hyD⟩ hyr hy => by
      refine hxu _ (hD1 hyD) ?_
      rw [hG2 _ _ hyr, hsh]
      show φ (P a y.1) - φ (g a (β.symm (β y.2 - y.1.re • k + y.1.re • k))) = 0
      rw [sub_add_cancel, β.left_inv hy1, hy, sub_self]
  obtain ⟨⟨ht1, hs1⟩, ⟨ht2, hs2⟩, hsP, hsγ, -, hneg⟩ := hp ha (hD2 x hx.1)
  rcases lt_or_ge x.1.re 0 with hxr | hxr
  · obtain ⟨htα, hsh'⟩ := hneg hxr.le
    have hhit : h a (α.symm (τ x.1)) = g a (β.symm x.2) :=
      φ.injOn hsh' hs1 (sub_eq_zero.1 ((hG1 a x hxr).symm.trans hx0))
    refine Or.inl ⟨(α.symm (τ x.1), β.symm x.2), hx.2.1, ?_, hhit, fun y hy hyi hyh => ?_,
      fun y hy hyr hyh => ?_⟩
    · refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (I := 𝓡∂ 2) _).2 fun hc => ?_
      have h1 := (mem_boundary_iff_extChartAt_zero (p := γ θ₀)
        (by rw [← extChartAt_source (𝓡∂ 2)]; exact α.map_target htα)).1 hc
      rw [← hα, α.right_inv htα, collar_apply_zero hγb hsγ] at h1
      linarith
    · obtain ⟨z, -, hzy, hzx⟩ := key1 y hy hyi hyh
      refine Prod.ext ?_ ?_
      · rw [← hzx, hzy, α.left_inv hy.1.1]
      · rw [← hzx, β.left_inv hy.1.2]
    · have := congrArg (fun x : ℂ × EB => x.1.re) (key2 y hy hyr hyh)
      exact absurd (hyr.trans_eq this) (not_le.2 hxr)
  · have hhit : P a x.1 = g a (β.symm (sh x)) :=
      φ.injOn hsP hs2 (sub_eq_zero.1 ((hG2 a x hxr).symm.trans hx0))
    refine Or.inr ⟨(x.1, β.symm (sh x)), hx.2.2, hxr, hhit, fun y hy hyr hyh => ?_,
      fun y hy hyi hyh => ?_⟩
    · have := key2 y hy hyr hyh
      refine Prod.ext (congrArg (fun x : ℂ × EB => x.1) this) ?_
      rw [← this, hsh]
      show y.2 = β.symm (β y.2 - y.1.re • k + y.1.re • k)
      rw [sub_add_cancel, β.left_inv hy.1]
    · obtain ⟨z, hzr, -, hzx⟩ := key1 y hy hyi hyh
      rw [← hzx] at hxr
      exact absurd hxr (not_le.2 hzr)

end Manifold
