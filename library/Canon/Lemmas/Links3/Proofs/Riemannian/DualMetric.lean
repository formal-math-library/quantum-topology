/-
Riemannian metrics from scalar products on the cotangent spaces.
-/
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Riemannian metrics from scalar products of covectors

A scalar product on the cotangent spaces whose coefficients in charts are smooth has a dual, which
is a Riemannian metric.

## Main result

* `Published3.Links.DualMetric.exists_metric_of_dual`: the metric.
-/

open Bundle Module Set Manifold
open scoped ContDiff Manifold Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.DualMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- A field of forms is smooth where its coefficients in a chart are smooth. -/
theorem contMDiffOn_form {c : M} {f P : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hP : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ P (chartAt E c).source)
    (L : M → E →L[ℝ] E) (hL : ∀ x, L x = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x)
    (hf : ∀ x ∈ (chartAt E c).source, ∀ v w, f x (L x v) (L x w) = P x v w) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) y (f y))
      (chartAt E c).source := by
  rw [Trivialization.contMDiffOn_section_iff (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) c)
    (chartAt E c).open_source (fun z hz => by simpa [hom_trivializationAt_baseSet] using hz)]
  refine hP.congr fun z hz => ?_
  ext v w
  rw [← hf z hz, hL]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hz]

variable {ι : Type*}

/-- A covector is determined by its values on the vectors of a basis in a chart. -/
theorem eq_zero_of_apply (v : Basis ι ℝ E) {c x : M} (hx : x ∈ (chartAt E c).source) {ξ : E →L[ℝ] ℝ}
    (h : ∀ i, ξ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x (v i)) = 0) : ξ = 0 := by
  let L : E →L[ℝ] E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x
  have h0 : (ξ ∘L L : E →ₗ[ℝ] ℝ) = 0 := v.ext h
  refine ContinuousLinearMap.ext fun u => ?_
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL_continuousLinearMapAt (R := ℝ)
    (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).baseSet from hx) u]
  exact DFunLike.congr_fun h0 _

variable [FiniteDimensional ℝ E]

/-- A covector has prescribed values on the vectors of a basis in a chart. -/
theorem exists_apply_eq (v : Basis ι ℝ E) {c x : M} (hx : x ∈ (chartAt E c).source) (r : ι → ℝ) :
    ∃ ξ : E →L[ℝ] ℝ, ∀ i,
      ξ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x (v i)) = r i := by
  classical
  let K : E →L[ℝ] E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).continuousLinearMapAt ℝ x
  refine ⟨(LinearMap.toContinuousLinearMap (v.constr ℝ r)) ∘L K, fun i => ?_⟩
  exact (congrArg (v.constr ℝ r)
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).continuousLinearMapAt_symmL
      (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).baseSet from hx) (v i))).trans
        (v.constr_basis ℝ r i)

/-- Every covector is the inner product with a vector. -/
theorem exists_inner_eq
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) : ∃ u, g.inner x u = ξ := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : T2Space (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (T2Space E)
  let e : (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    LinearMap.toContinuousLinearMap.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (g.inner x : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))
    (by rw [e.finrank_eq, Subspace.dual_finrank_eq])).1
      ((injective_iff_map_eq_zero _).2 fun u hu => by_contra fun h0 =>
        (g.pos x u h0).ne' (DFunLike.congr_fun hu u)) ξ

variable [Fintype ι]

/-- The form dual to a scalar product given by a matrix in a chart. -/
theorem exists_local_form (v : Basis ι ℝ E) {c : M} {Q : M → (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ}
    (hp : ∀ x ξ, ξ ≠ 0 → 0 < Q x ξ ξ) {G : E → Matrix ι ι ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (extChartAt 𝓘(ℝ, E) c).target)
    (L : M → E →L[ℝ] E) (hL : ∀ x, L x = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x)
    (hQ : ∀ x ∈ (chartAt E c).source, ∀ ξ η, Q x ξ η =
      ∑ i, ∑ j, G (extChartAt 𝓘(ℝ, E) c x) i j * (ξ (L x (v i)) * η (L x (v j)))) :
    ∃ f : M → E →L[ℝ] E →L[ℝ] ℝ, ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) y (f y))
      (chartAt E c).source ∧ ∀ x ∈ (chartAt E c).source, ∀ u ξ, Q x (f x u) ξ = ξ u := by
  classical
  let K : M → E →L[ℝ] E := fun x =>
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).continuousLinearMapAt ℝ x
  have hKL : ∀ x ∈ (chartAt E c).source, ∀ u, K x (L x u) = u := fun x hx u => by
    rw [hL]
    exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).continuousLinearMapAt_symmL
      (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).baseSet from hx) u
  have hLK : ∀ x ∈ (chartAt E c).source, ∀ u, L x (K x u) = u := fun x hx u => by
    rw [hL]
    exact (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL_continuousLinearMapAt
      (show x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).baseSet from hx) u
  let r : ι → E →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (v.coord i)
  have hr : ∀ i j, r i (v j) = if j = i then 1 else 0 := fun i j => by
    simp [r, Finsupp.single_apply]
  have hdet : ∀ x ∈ (chartAt E c).source, (G (extChartAt 𝓘(ℝ, E) c x)).det ≠ 0 := fun x hx h0 => by
    obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨ξ, h1⟩ := exists_apply_eq v hx w
    have hξ : ∀ i, ξ (L x (v i)) = w i := fun i =>
      (congrArg (fun B => ξ (B (v i))) (hL x)).trans (h1 i)
    refine (hp x ξ fun h1 => hw (funext fun i => ?_)).ne' ?_
    · rw [← hξ, h1]
      rfl
    · rw [hQ _ hx]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _, ← Finset.mul_sum]
      simp only [hξ]
      exact mul_eq_zero_of_right _ (congrFun h i)
  let P : E → E →L[ℝ] E →L[ℝ] ℝ := fun y => ∑ k, ∑ l, (G y)⁻¹ k l • (r k).smulRight (r l)
  have hP : ContDiffOn ℝ ∞ P (extChartAt 𝓘(ℝ, E) c).target :=
    ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
      (FurtherProofs.PropertyP.contDiffOn_matrix_inv_apply hG (fun y hy => by
        rw [← (extChartAt 𝓘(ℝ, E) c).right_inv hy]
        exact hdet _ (by simpa using (extChartAt 𝓘(ℝ, E) c).map_target hy)) k l).smul
          contDiffOn_const
  have hPv : ∀ y u i, P y u (v i) = ((fun k => r k u) ᵥ* (G y)⁻¹) i := fun y u i => by
    simp [P, hr, Matrix.vecMul, dotProduct, mul_comm]
  refine ⟨fun x => (P (extChartAt 𝓘(ℝ, E) c x)).bilinearComp (K x) (K x),
    contMDiffOn_form (P := fun x => P (extChartAt 𝓘(ℝ, E) c x)) ?_ L hL fun x hx u w => ?_,
    fun x hx u ξ => ?_⟩
  · refine hP.contMDiffOn.comp contMDiffOn_extChartAt fun x hx =>
      (extChartAt 𝓘(ℝ, E) c).map_source (by simpa using hx)
  · rw [ContinuousLinearMap.bilinearComp_apply, hKL x hx, hKL x hx]
  · rw [hQ x hx]
    simp only [ContinuousLinearMap.bilinearComp_apply, hKL x hx, hPv]
    rw [Finset.sum_comm]
    have h1 := congrFun (Matrix.vecMul_vecMul (fun k => r k (K x u))
      (G (extChartAt 𝓘(ℝ, E) c x))⁻¹ (G (extChartAt 𝓘(ℝ, E) c x)))
    rw [Matrix.nonsing_inv_mul _ (hdet x hx).isUnit, Matrix.vecMul_one] at h1
    have h2 : u = ∑ j, r j (K x u) • L x (v j) := by
      conv_lhs => rw [← hLK x hx u, ← v.sum_repr (K x u), map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    conv_rhs => rw [h2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← h1]
    rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The metric dual to a scalar product on the covectors.** -/
theorem exists_metric_of_dual [T2Space M] [SigmaCompactSpace M] (v : Basis ι ℝ E)
    {Q : M → (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ} (hs : ∀ x ξ η, Q x ξ η = Q x η ξ)
    (hp : ∀ x ξ, ξ ≠ 0 → 0 < Q x ξ ξ)
    (hQ : ∀ x₀ : M, ∃ c : M, x₀ ∈ (chartAt E c).source ∧ ∃ G : E → Matrix ι ι ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (extChartAt 𝓘(ℝ, E) c).target) ∧
      ∀ x ∈ (chartAt E c).source, ∀ ξ η : E →L[ℝ] ℝ, Q x ξ η =
        ∑ i, ∑ j, G (extChartAt 𝓘(ℝ, E) c x) i j *
          (ξ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x (v i)) *
            η ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x (v j)))) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x,
      ∀ (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (ξ : E →L[ℝ] ℝ), Q x (g.inner x u) ξ = ξ u := by
  have hconv : ∀ x, Convex ℝ {B : E →L[ℝ] E →L[ℝ] ℝ | ∀ u ξ, Q x (B u) ξ = ξ u} :=
    fun x B hB B' hB' a b _ _ hab u ξ => by
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, map_add, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hB, hB', ← add_smul, hab,
        one_smul]
  obtain ⟨B, hB⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤)
    (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (fun x => {B : E →L[ℝ] E →L[ℝ] ℝ | ∀ u ξ, Q x (B u) ξ = ξ u})
    (fun x => hconv x) fun x₀ => by
      obtain ⟨c, hc, G, hG, h⟩ := hQ x₀
      obtain ⟨f, hf, h'⟩ := exists_local_form v hp hG
        (fun x => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).symmL ℝ x) (fun x => rfl) h
      exact ⟨_, (chartAt E c).open_source.mem_nhds hc, f, hf, h'⟩
  have hpos : ∀ x (u : E), u ≠ 0 → 0 < (B x : E →L[ℝ] E →L[ℝ] ℝ) u u := fun x u hu =>
    (hp x _ fun h0 => hu (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ξ =>
      ((hB x u ξ).symm.trans (by rw [h0]; simp)))).trans_eq (hB x u _)
  exact ⟨⟨fun x => B x, fun x u w => (hB x w _).symm.trans ((hs x _ _).trans (hB x u _)),
    fun x u hu => hpos x u hu, fun x => isVonNBounded_setOf_posDef_lt_one (F := E) _ (hpos x),
    B.contMDiff⟩, fun x u ξ => hB x u ξ⟩

end Published3.Links.DualMetric
