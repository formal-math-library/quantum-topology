/-
The quotient map onto the symmetric product of a Riemann surface is holomorphic, and its
derivative is bijective at the tuples of distinct points.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The quotient map onto the symmetric product is holomorphic

Let `S` be a Riemann surface.  The quotient map from the `d`-fold product of `S` onto the
symmetric product `Sym^d(S)` is holomorphic: in the chart of `Sym^d(S)` given by a chart `φ` of
`S` it sends a tuple to the coefficients of the product of the factors `X - φ x` over the entries
`x` of the tuple, which are polynomials in the numbers `φ x`.  At a tuple of distinct points its
derivative is bijective: the derivatives of the product of the factors `X - w k` in the
directions of the `w k` are, up to sign, the products of all factors but one, and these are
linearly independent when the `w k` are distinct, as their values at the `w k` show.

## Main results

* `SymmetricProductSpace.mdifferentiable_mk`: the quotient map is holomorphic.
* `SymmetricProductSpace.bijective_mfderiv_mk`: its derivative at a tuple of distinct points is
  bijective.
-/

open Polynomial Topology

open scoped Manifold ContDiff

/-- The coefficients of a finite product of polynomials are differentiable functions of a
parameter at a point where the coefficients of the factors are. -/
theorem Polynomial.differentiableAt_coeff_prod {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E} (s : Finset ι) (P : ι → E → 𝕜[X])
    (h : ∀ k ∈ s, ∀ n, DifferentiableAt 𝕜 (fun y => (P k y).coeff n) x) (n : ℕ) :
    DifferentiableAt 𝕜 (fun y => (∏ k ∈ s, P k y).coeff n) x := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, coeff_one]
    exact differentiableAt_const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, coeff_mul]
    refine DifferentiableAt.fun_sum fun x _ => ?_
    exact (h a (Finset.mem_insert_self a s) x.1).mul
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) x.2)

namespace SymmetricProductSpace

universe u

variable {d : ℕ}

/-! ### The coefficients of the product of the factors `X - w k` -/

/-- The coordinates of the unordered tuple of the values of functions `g k` are differentiable
at a point where the functions `g k` are. -/
theorem differentiableAt_coefficients_id_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → Fin d → ℂ} {x : E} (hg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun y => coefficients (fun z : ℂ => z) (mk (g y))) x := by
  rw [differentiableAt_pi]
  intro i
  simp only [coefficients_mk]
  apply Polynomial.differentiableAt_coeff_prod
  intro k _ n
  simp only [coeff_sub, coeff_X, coeff_C]
  refine (differentiableAt_const _).sub ?_
  by_cases hn : n = 0
  · simp only [hn, if_true]
    exact differentiableAt_pi.1 hg k
  · simp only [hn, if_false]
    exact differentiableAt_const _

/-- The product of the numbers `x - w k` is the value at `x` of the monic polynomial whose lower
coefficients are the coordinates of the unordered tuple of the numbers `w k`. -/
theorem prod_sub_eq (w : Fin d → ℂ) (x : ℂ) :
    ∏ k, (x - w k) =
      x ^ d + ∑ i : Fin d, coefficients (fun z : ℂ => z) (mk w) i * x ^ (i : ℕ) := by
  rw [← eval_monicPolynomial, monicPolynomial_coefficients, points_mk, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, eval_prod]
  simp

/-- The derivative of the coordinates of the unordered tuple of the entries of a tuple of
complex numbers is injective at a tuple of distinct numbers. -/
theorem injective_fderiv_coefficients_id_mk {w : Fin d → ℂ} (hw : Function.Injective w) :
    Function.Injective
      (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) w) := by
  classical
  set V := fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w) with hV
  have hVd : DifferentiableAt ℂ V w := differentiableAt_coefficients_id_mk differentiableAt_id
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext j
  have hE : HasFDerivAt (fun u : Fin d → ℂ => ∏ k, (w j - u k))
      (∑ i, (∏ k ∈ Finset.univ.erase i, (w j - w k)) •
        (0 - ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i)) w :=
    HasFDerivAt.finsetProd fun i _ => (hasFDerivAt_const (w j) w).sub (hasFDerivAt_apply i w)
  set ℓ : (Fin d → ℂ) →L[ℂ] ℂ :=
    ∑ i : Fin d, (w j ^ (i : ℕ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i
    with hℓ
  have hE' : HasFDerivAt (fun u : Fin d → ℂ => ∏ k, (w j - u k)) (ℓ.comp (fderiv ℂ V w)) w := by
    have h1 : (fun u : Fin d → ℂ => ∏ k, (w j - u k)) = fun u => w j ^ d + ℓ (V u) := by
      funext u
      rw [prod_sub_eq]
      simp [hℓ, hV, mul_comm]
    rw [h1]
    exact ((ℓ.hasFDerivAt).comp w hVd.hasFDerivAt).const_add (w j ^ d)
  have key := congrArg (fun L : (Fin d → ℂ) →L[ℂ] ℂ => L v) (hE.unique hE')
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, sum_apply, smul_apply, zero_sub,
    smul_eq_mul] at key
  rw [Finset.sum_eq_single j] at key
  · have hne : ∏ k ∈ Finset.univ.erase j, (w j - w k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hk) (hw h).symm
    simpa [hne] using key
  · intro i _ hij
    have : ∏ k ∈ Finset.univ.erase i, (w j - w k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩) (sub_self _)
    rw [this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-! ### Changes of charts of a Riemann surface -/

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The change of coordinates between two charts of the maximal atlas of a Riemann surface is
differentiable at the coordinate of a point of both domains, and its derivative there is not
zero. -/
theorem differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas {e φ : OpenPartialHomeomorph S ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {x : S} (hxe : x ∈ e.source) (hxφ : x ∈ φ.source) :
    DifferentiableAt ℂ (φ ∘ e.symm) (e x) ∧ deriv (φ ∘ e.symm) (e x) ≠ 0 := by
  have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas he hφ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have h1 : ContDiffOn ℂ ω (φ ∘ e.symm) (e.symm ≫ₕ φ).source := by
    have := hcomp.1
    simpa [contDiffPregroupoid, Function.comp_def] using this
  have h2 : ContDiffOn ℂ ω (e ∘ φ.symm) (e.symm ≫ₕ φ).target := by
    have := hcomp.2
    simpa [contDiffPregroupoid, Function.comp_def] using this
  have hmem : e x ∈ (e.symm ≫ₕ φ).source := by
    refine ⟨e.map_source hxe, ?_⟩
    show e.symm (e x) ∈ φ.source
    rwa [e.left_inv hxe]
  have hval : (φ ∘ e.symm) (e x) = φ x := by
    simp only [Function.comp_apply, e.left_inv hxe]
  have hmem' : φ x ∈ (e.symm ≫ₕ φ).target := by
    rw [← hval]
    exact (e.symm ≫ₕ φ).map_source hmem
  have hd1 : DifferentiableAt ℂ (φ ∘ e.symm) (e x) :=
    (h1.contDiffAt ((e.symm ≫ₕ φ).open_source.mem_nhds hmem)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℂ (e ∘ φ.symm) ((φ ∘ e.symm) (e x)) := by
    rw [hval]
    exact (h2.contDiffAt ((e.symm ≫ₕ φ).open_target.mem_nhds hmem')).differentiableAt (by simp)
  refine ⟨hd1, fun h0 => ?_⟩
  have hid : (e ∘ φ.symm) ∘ (φ ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [(e.symm ≫ₕ φ).open_source.mem_nhds hmem] with z hz
    have hz1 : z ∈ e.target := hz.1
    have hz2 : e.symm z ∈ φ.source := hz.2
    simp only [Function.comp_apply, id, φ.left_inv hz2, e.right_inv hz1]
  have hc : HasDerivAt ((e ∘ φ.symm) ∘ (φ ∘ e.symm))
      (deriv (e ∘ φ.symm) ((φ ∘ e.symm) (e x)) * deriv (φ ∘ e.symm) (e x)) (e x) :=
    hd2.hasDerivAt.comp (e x) hd1.hasDerivAt
  have h1' := (hc.congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id (e x))
  rw [h0, mul_zero] at h1'
  exact zero_ne_one h1'

/-! ### The quotient map -/

variable [RiemannSurface S] [Nonempty S]

/-- The quotient map from the `d`-fold product of a Riemann surface onto its symmetric product,
written in the charts at a tuple `p` and at its image, sends the coordinates `z` to the
coordinates of the unordered tuple of the numbers obtained from the `z k` by the changes of
charts of the surface. -/
theorem writtenInExtChartAt_mk (p : Fin d → S) :
    writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
        (mk : (Fin d → S) → SymmetricProductSpace S d) =
      fun z : Fin d → ℂ => coefficients (fun z : ℂ => z)
        (mk fun k => Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p))
          ((chartAt ℂ (p k)).symm (z k))) := by
  funext z i
  rw [coefficients_mk]
  exact coefficients_mk _ _ i

/-- The quotient map from the `d`-fold product of a Riemann surface onto its symmetric product is
holomorphic. -/
theorem mdifferentiable_mk :
    MDifferentiable (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) := by
  intro p
  rw [mdifferentiableAt_iff]
  refine ⟨mk.continuous.continuousAt, ?_⟩
  rw [writtenInExtChartAt_mk]
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk p))
  refine DifferentiableAt.differentiableWithinAt (differentiableAt_coefficients_id_mk ?_)
  rw [differentiableAt_pi]
  intro k
  have h := (differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) hφ
    (mem_chart_source ℂ (p k)) (hsrc (p k) (mem_points_mk.2 ⟨k, rfl⟩))).1
  exact DifferentiableAt.comp (g := _ ∘ (chartAt ℂ (p k)).symm)
    (f := fun z : Fin d → ℂ => z k) _ h (differentiableAt_apply k _)

/-- The derivative of the quotient map from the `d`-fold product of a Riemann surface onto its
symmetric product is bijective at a tuple of distinct points. -/
theorem bijective_mfderiv_mk {p : Fin d → S} (hp : Function.Injective p) :
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) p) := by
  classical
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk p))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p)) with hφdef
  have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  set z₀ : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with hz₀
  set g : (Fin d → ℂ) → Fin d → ℂ := fun z k => φ ((chartAt ℂ (p k)).symm (z k)) with hg
  have hk : ∀ k, DifferentiableAt ℂ (φ ∘ (chartAt ℂ (p k)).symm) (chartAt ℂ (p k) (p k)) ∧
      deriv (φ ∘ (chartAt ℂ (p k)).symm) (chartAt ℂ (p k) (p k)) ≠ 0 := fun k =>
    differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) hφ
      (mem_chart_source ℂ (p k)) (hsrc (p k) (mem_points_mk.2 ⟨k, rfl⟩))
  have hgk : ∀ k, HasFDerivAt (fun z : Fin d → ℂ => g z k)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (deriv (φ ∘ (chartAt ℂ (p k)).symm) (z₀ k))).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k)) z₀ := fun k =>
    HasFDerivAt.comp (g := φ ∘ (chartAt ℂ (p k)).symm) (f := fun z : Fin d → ℂ => z k) z₀
      (hk k).1.hasDerivAt.hasFDerivAt (hasFDerivAt_apply k z₀)
  have hgd := hasFDerivAt_pi.2 hgk
  have hgz : g z₀ = fun k => φ (p k) :=
    funext fun k => by simp [hg, hz₀, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hinj_w : Function.Injective (g z₀) := by
    rw [hgz]
    intro i j hij
    exact hp (φ.injOn (hsrc _ (mem_points_mk.2 ⟨i, rfl⟩)) (hsrc _ (mem_points_mk.2 ⟨j, rfl⟩)) hij)
  have hVd : DifferentiableAt ℂ
      (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) (g z₀) :=
    differentiableAt_coefficients_id_mk differentiableAt_id
  have hF : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) p =
      (fderiv ℂ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) (g z₀)).comp
        (fderiv ℂ g z₀) := by
    rw [(mdifferentiable_mk p).mfderiv, writtenInExtChartAt_mk, hrange, fderivWithin_univ]
    exact fderiv_comp z₀ hVd hgd.differentiableAt
  have hinj : Function.Injective ((fderiv ℂ
      (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) (g z₀)).comp
        (fderiv ℂ g z₀)) := by
    refine (injective_fderiv_coefficients_id_mk hinj_w).comp ?_
    rw [hgd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    funext k
    have h0 : v k • deriv (φ ∘ (chartAt ℂ (p k)).symm) (z₀ k) = 0 := congrFun hv k
    exact (smul_eq_zero.1 h0).resolve_right (hk k).2
  rw [hF]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := ((fderiv ℂ
      (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) (g z₀)).comp
        (fderiv ℂ g z₀)).toLinearMap)).1 hinj⟩

end SymmetricProductSpace
