import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology

/-!
# The tangent space of a submanifold of a manifold with corners is the kernel of any equation

`HigherTangle.tangentSpaceAt I M₀ x` is defined as the intersection of the kernels of the
derivatives of all transverse local equations of `M₀` at `x`.  At a point `x` of `M₀`, in the
interior, on the boundary or at a corner of the ambient manifold, these kernels all coincide:
the choice of the equation is harmless.  Consequently the tangent space of a submanifold of
codimension `c` has codimension `c`, and its Gauss plane for a stable framing has dimension `c`.

The proof: a local equation `F` is smooth on the whole model vector space, so that every vector
of the kernel of its derivative is the velocity of a curve in its zero set.  Such a curve lies in
the range of the model for small positive times when its velocity points strictly inwards, and
then a second local equation vanishes along it; transversality provides a vector of the kernel
that points strictly inwards, and those span the kernel.

## Main statements

* `HigherTangle.IsLocalEquationAt.ker_fderiv_le`: the kernels of two local equations agree.
* `HigherTangle.tangentSpaceAt_eq_ker`: the tangent space is the kernel of each of them.
* `HigherTangle.finrank_tangentSpaceAt_add`: its codimension.
* `HigherTangle.StableFraming.finrank_gaussPlane`: the dimension of the Gauss plane.
-/

open scoped Manifold ContDiff Topology

open Filter Set

namespace HigherTangle

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `R` be a convex set, `p` a point of `R`, `q` an interior point of `R` and `v` a vector
whose opposite lies in the positive tangent cone of `R` at `p`.  Then `q - p - v` points strictly
into `R` at `p`: for all vectors `y` near it and all small positive times `s`, the point
`p + s y` lies in `R`. -/
theorem exists_ball_add_smul_mem_of_neg_mem_posTangentConeAt {R : Set E} (hR : Convex ℝ R)
    {p q v : E} (hp : p ∈ R) (hq : q ∈ interior R) (hv : -v ∈ posTangentConeAt R p) :
    ∃ δ > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ y ∈ Metric.ball (q - p - v) δ,
      p + s • y ∈ R := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hq)
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hnear : ∀ᶠ n in l, c n • d n ∈ Metric.ball (-v) (δ / 2) :=
    hcd (Metric.ball_mem_nhds _ (half_pos hδ))
  obtain ⟨n, hn1, hn2⟩ := (hds.and hnear).exists
  set a : ℝ := (c n : ℝ) with ha
  have ha0 : 0 ≤ a := (c n).2
  have hn2' : ‖a • d n + v‖ < δ / 2 := by
    have h1 : dist (c n • d n) (-v) < δ / 2 := hn2
    rw [dist_eq_norm, sub_neg_eq_add] at h1
    exact h1
  refine ⟨δ / 2, half_pos hδ, 1 / (1 + a), by positivity, fun s hs hs' y hy => ?_⟩
  have hy' : ‖y - (q - p - v)‖ < δ / 2 := by
    rw [← dist_eq_norm]
    exact hy
  have hq' : p + (y - a • d n) ∈ R := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h2 : p + (y - a • d n) - q = (y - (q - p - v)) - (a • d n + v) := by abel
    rw [h2]
    calc ‖(y - (q - p - v)) - (a • d n + v)‖ ≤ ‖y - (q - p - v)‖ + ‖a • d n + v‖ :=
          norm_sub_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hy' hn2'
      _ = δ := add_halves δ
  have h1a : 0 < 1 + a := by positivity
  have hz : (1 / (1 + a)) • (p + (y - a • d n)) + (a / (1 + a)) • (p + d n) ∈ R :=
    hR hq' hn1 (by positivity) (by positivity) (by field_simp)
  have hs1 : s * (1 + a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hs' h1a.le
    rwa [one_div, inv_mul_cancel₀ h1a.ne'] at this
  have hcomb : p + s • y = (1 - s * (1 + a)) • p +
      (s * (1 + a)) • ((1 / (1 + a)) • (p + (y - a • d n)) + (a / (1 + a)) • (p + d n)) := by
    have e1 : s * (1 + a) * (1 / (1 + a)) = s := by field_simp
    have e2 : s * (1 + a) * (a / (1 + a)) = s * a := by field_simp
    rw [smul_add, smul_smul, smul_smul, e1, e2]
    module
  rw [hcomb]
  exact hR hp hz (by linarith) (by positivity) (by ring)

end Convex

section Ker

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A local equation vanishes at the point of the chart that corresponds to a point of the
subset. -/
theorem IsLocalEquationAt.apply_eq_zero {M₀ : Set X} {x : X} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquationAt I M₀ x F) (hx : x ∈ M₀) : F (extChartAt I x x) = 0 := by
  obtain ⟨-, -, U, -, hpU, hU⟩ := hF
  have h1 : extChartAt I x x ∈ (extChartAt I x).symm ⁻¹' M₀ ∩ (extChartAt I x).target ∩ U := by
    refine ⟨⟨?_, mem_extChartAt_target x⟩, hpU⟩
    rw [mem_preimage, (extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact hx
  rw [hU] at h1
  exact h1.1.1

/-- A local equation in a chart is a local equation, in the model vector space, of its own zero
set. -/
theorem IsLocalEquationAt.isLocalEquation_preimage {M₀ : Set X} {x : X} {c : ℕ}
    {F : E → Fin c → ℝ} (hF : IsLocalEquationAt I M₀ x F) :
    HigherBord.IsLocalEquation (F ⁻¹' {0}) (extChartAt I x x) F := by
  refine ⟨hF.1, fun w => ?_, univ, isOpen_univ, mem_univ _, rfl⟩
  obtain ⟨v, -, -, hv⟩ := hF.2.1 w
  exact ⟨v, hv⟩

variable [CompleteSpace E]

/-- Let `F` be a transverse local equation of `M₀` at the point `x` of `M₀`.  A vector `k` of
the kernel of its derivative that points strictly into the range of the model (all `p + s y`
with `y` near `k` and `s` small and positive lie in the range) is killed by the derivative of
every other transverse local equation of `M₀` at `x`. -/
theorem IsLocalEquationAt.fderiv_apply_eq_zero_of_inward {M₀ : Set X} {x : X} (hx : x ∈ M₀)
    {c c' : ℕ} {F : E → Fin c → ℝ} {G : E → Fin c' → ℝ} (hF : IsLocalEquationAt I M₀ x F)
    (hG : IsLocalEquationAt I M₀ x G) {k : E} (hk : fderiv ℝ F (extChartAt I x x) k = 0)
    {δ s₀ : ℝ} (hδ : 0 < δ) (hs₀ : 0 < s₀)
    (hin : ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ y ∈ Metric.ball k δ, extChartAt I x x + s • y ∈ range I) :
    fderiv ℝ G (extChartAt I x x) k = 0 := by
  set p := extChartAt I x x with hp
  -- a curve in the zero set of `F` with velocity `k`
  obtain ⟨γ, hγ, hγ0, hγF⟩ := hF.isLocalEquation_preimage.exists_curve
    (show p ∈ F ⁻¹' {0} from hF.apply_eq_zero hx) hk
  obtain ⟨-, -, U, hU, hpU, hUF⟩ := hF
  obtain ⟨hGs, -, U', hU', hpU', hUG⟩ := hG
  have hcont : Tendsto γ (𝓝 0) (𝓝 p) := by
    have := hγ.continuousAt.tendsto
    rwa [hγ0] at this
  -- for small positive times the curve lies in the range of the model
  have hrange : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ range I := by
    have hslope : Tendsto (slope γ 0) (𝓝[>] 0) (𝓝 k) :=
      (hasDerivAt_iff_tendsto_slope.1 hγ).mono_left (nhdsGT_le_nhdsNE 0)
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope γ 0 t ∈ Metric.ball k δ :=
      hslope (Metric.ball_mem_nhds k hδ)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) s₀ := Ioc_mem_nhdsGT hs₀
    filter_upwards [h1, h2] with t ht1 ht2
    have h3 := hin t ht2.1 ht2.2 _ ht1
    have h4 : p + t • slope γ 0 t = γ t := by
      rw [slope_def_module, sub_zero, smul_smul, mul_inv_cancel₀ ht2.1.ne', one_smul, hγ0]
      abel
    rwa [h4] at h3
  -- hence in the target of the chart, where the two equations have the same zero set
  have htarget : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ (extChartAt I x).target := by
    have h1 : Tendsto γ (𝓝[>] 0) (𝓝[range I] p) :=
      tendsto_nhdsWithin_iff.2 ⟨hcont.mono_left nhdsWithin_le_nhds, hrange⟩
    exact h1 (extChartAt_target_mem_nhdsWithin x)
  have hGzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (γ t) = 0 := by
    have hU1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U :=
      (hcont.mono_left nhdsWithin_le_nhds) (hU.mem_nhds hpU)
    have hU2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U' :=
      (hcont.mono_left nhdsWithin_le_nhds) (hU'.mem_nhds hpU')
    have hF0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ F ⁻¹' {0} := hγF.filter_mono nhdsWithin_le_nhds
    filter_upwards [htarget, hU1, hU2, hF0] with t h1 h2 h3 h4
    have h5 : γ t ∈ (extChartAt I x).symm ⁻¹' M₀ ∩ (extChartAt I x).target ∩ U := by
      rw [hUF]
      exact ⟨⟨h4, h1⟩, h2⟩
    have h6 : γ t ∈ G ⁻¹' {0} ∩ (extChartAt I x).target ∩ U' := by
      rw [← hUG]
      exact ⟨⟨h5.1.1, h1⟩, h3⟩
    exact h6.1.1
  -- the derivative of `G` along the curve, from the right
  have hGp : G p = 0 := by
    have h1 : p ∈ (extChartAt I x).symm ⁻¹' M₀ ∩ (extChartAt I x).target ∩ U' := by
      refine ⟨⟨?_, mem_extChartAt_target x⟩, hpU'⟩
      rw [mem_preimage, hp, (extChartAt I x).left_inv (mem_extChartAt_source x)]
      exact hx
    rw [hUG] at h1
    exact h1.1.1
  have hGd : HasFDerivAt G (fderiv ℝ G p) (γ 0) := by
    rw [hγ0]
    exact (hGs.differentiable (by simp) p).hasFDerivAt
  have hcomp : HasDerivWithinAt (fun t => G (γ t)) (fderiv ℝ G p k) (Ici 0) 0 :=
    (hGd.comp_hasDerivAt 0 hγ).hasDerivWithinAt
  have hzero : HasDerivWithinAt (fun t => G (γ t)) 0 (Ici 0) 0 := by
    have h0 : G (γ 0) = 0 := by
      rw [hγ0]
      exact hGp
    refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : Fin c' → ℝ)).congr_of_eventuallyEq
      ?_ h0
    rw [← nhdsGT_sup_nhdsWithin_singleton, EventuallyEq, eventually_sup]
    refine ⟨hGzero, ?_⟩
    rw [nhdsWithin_singleton, eventually_pure]
    exact h0
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hcomp hzero

/-- **The choice of the local equation is harmless.**  At a point `x` of `M₀`, in the interior,
on the boundary or at a corner of the manifold, the derivatives of any two transverse local
equations of `M₀` at `x` have the same kernel; here one inclusion. -/
theorem IsLocalEquationAt.ker_fderiv_le {M₀ : Set X} {x : X} (hx : x ∈ M₀) {c c' : ℕ}
    {F : E → Fin c → ℝ} {G : E → Fin c' → ℝ} (hF : IsLocalEquationAt I M₀ x F)
    (hG : IsLocalEquationAt I M₀ x G) :
    LinearMap.ker (fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ) ≤
      LinearMap.ker (fderiv ℝ G (extChartAt I x x) : E →ₗ[ℝ] Fin c' → ℝ) := by
  set p := extChartAt I x x with hp
  have hpR : p ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  -- a vector of the kernel that points strictly inwards
  obtain ⟨q, hq⟩ := I.nonempty_interior
  obtain ⟨v, -, hv, hvF⟩ := hF.2.1 (fderiv ℝ F p (q - p))
  obtain ⟨δ, hδ, s₀, hs₀, hin⟩ :=
    exists_ball_add_smul_mem_of_neg_mem_posTangentConeAt I.convex_range hpR hq hv
  have hk₀ : fderiv ℝ F p (q - p - v) = 0 := by
    rw [map_sub, hvF, sub_self]
  have hG₀ : fderiv ℝ G p (q - p - v) = 0 :=
    IsLocalEquationAt.fderiv_apply_eq_zero_of_inward hx hF hG hk₀ hδ hs₀ hin
  -- the vectors near it still point inwards, and span the kernel
  intro k hk
  rw [LinearMap.mem_ker] at hk ⊢
  have hk' : fderiv ℝ F p k = 0 := hk
  show fderiv ℝ G p k = 0
  obtain ⟨ε, hε, hεk⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖ε • k‖ < δ / 2 := by
    refine ⟨δ / (2 * (‖k‖ + 1)), by positivity, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖k‖ < ‖k‖ + 1 := lt_add_one _
    have h2 : δ / (2 * (‖k‖ + 1)) * ‖k‖ < δ / (2 * (‖k‖ + 1)) * (‖k‖ + 1) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h3 : δ / (2 * (‖k‖ + 1)) * (‖k‖ + 1) = δ / 2 := by
      field_simp
    linarith
  have hk₁ : fderiv ℝ F p (q - p - v + ε • k) = 0 := by
    rw [map_add, hk₀, map_smul, hk', smul_zero, add_zero]
  have hin₁ : ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ y ∈ Metric.ball (q - p - v + ε • k) (δ / 2),
      p + s • y ∈ range I := by
    intro s hs hs' y hy
    refine hin s hs hs' y ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have h1 : y - (q - p - v) = (y - (q - p - v + ε • k)) + ε • k := by abel
    rw [h1]
    calc ‖(y - (q - p - v + ε • k)) + ε • k‖ ≤ ‖y - (q - p - v + ε • k)‖ + ‖ε • k‖ :=
          norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hy hεk
      _ = δ := add_halves δ
  have hG₁ : fderiv ℝ G p (q - p - v + ε • k) = 0 :=
    IsLocalEquationAt.fderiv_apply_eq_zero_of_inward hx hF hG hk₁ (half_pos hδ) hs₀ hin₁
  rw [map_add, hG₀, zero_add, map_smul] at hG₁
  exact (smul_eq_zero.1 hG₁).resolve_left hε.ne'

/-- At a point `x` of `M₀`, the tangent space of `M₀` is the kernel of the derivative of any
transverse local equation of `M₀` at `x`, also on the boundary and at the corners. -/
theorem tangentSpaceAt_eq_ker {M₀ : Set X} {x : X} (hx : x ∈ M₀) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquationAt I M₀ x F) :
    tangentSpaceAt I M₀ x =
      LinearMap.ker (fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ) := by
  refine le_antisymm (tangentSpaceAt_le_ker hF) fun v hv => ?_
  rw [mem_tangentSpaceAt_iff]
  intro c' G hG
  exact LinearMap.mem_ker.1 (IsLocalEquationAt.ker_fderiv_le hx hF hG hv)

omit [CompleteSpace E] in
/-- The derivative of a transverse local equation is onto. -/
theorem IsLocalEquationAt.surjective_fderiv {M₀ : Set X} {x : X} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquationAt I M₀ x F) :
    Function.Surjective (fderiv ℝ F (extChartAt I x x)) := fun w => by
  obtain ⟨v, -, -, hv⟩ := hF.2.1 w
  exact ⟨v, hv⟩

omit [CompleteSpace E] in
/-- At a point of a submanifold of codimension `c` of a manifold of finite dimension, the tangent
space of the submanifold has codimension `c` in the tangent space of the manifold. -/
theorem finrank_tangentSpaceAt_add [FiniteDimensional ℝ E] {M₀ : Set X} {x : X} (hx : x ∈ M₀)
    {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquationAt I M₀ x F) :
    Module.finrank ℝ (tangentSpaceAt I M₀ x) + c = Module.finrank ℝ E := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [tangentSpaceAt_eq_ker hx hF]
  have h := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ)
  rw [LinearMap.range_eq_top.2 hF.surjective_fderiv, finrank_top, Module.finrank_fin_fun] at h
  rw [← h]
  exact add_comm _ _

end Ker

section Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- At a point `x` of `M₀` with a transverse local equation `F`, the image under the framing of
the stabilised tangent space of `M₀` is the kernel of the linear map `V → ℝ^c` that undoes the
framing, forgets the stabilising summand and applies the derivative of `F`. -/
theorem StableFraming.map_tangentSpaceAt_prod_top (τ : StableFraming I X W V) {M₀ : Set X}
    {x : X} (hx : x ∈ M₀) {c : ℕ} {F : E → Fin c → ℝ} (hF : IsLocalEquationAt I M₀ x F) :
    ((tangentSpaceAt I M₀ x).prod ⊤).map (τ.1 x : TangentSpace I x × W →ₗ[ℝ] V) =
      LinearMap.ker
        (((fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ) :
            TangentSpace I x →ₗ[ℝ] Fin c → ℝ) ∘ₗ
          LinearMap.fst ℝ (TangentSpace I x) W ∘ₗ
            (((τ.1 x).symm : V ≃ₗ[ℝ] TangentSpace I x × W) : V →ₗ[ℝ] TangentSpace I x × W)) := by
  rw [tangentSpaceAt_eq_ker hx hF]
  ext u
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : (τ.1 x).symm (τ.1 x y) = y := (τ.1 x).symm_apply_apply y
    show fderiv ℝ F (extChartAt I x x) ((τ.1 x).symm (τ.1 x y)).1 = 0
    rw [h1]
    exact hy.1
  · intro hu
    exact ⟨(τ.1 x).symm u, ⟨hu, Submodule.mem_top⟩, (τ.1 x).apply_symm_apply u⟩

/-- **The Gauss plane of a submanifold of codimension `c` has dimension `c`**, at every point of
the submanifold, in the interior, on the boundary or at a corner of the framed manifold. -/
theorem StableFraming.finrank_gaussPlane [FiniteDimensional ℝ V] (τ : StableFraming I X W V)
    {M₀ : Set X} {x : X} (hx : x ∈ M₀) {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquationAt I M₀ x F) : Module.finrank ℝ (τ.gaussPlane M₀ x) = c := by
  rw [StableFraming.gaussPlane, τ.map_tangentSpaceAt_prod_top hx hF]
  set N : V →ₗ[ℝ] Fin c → ℝ :=
    ((fderiv ℝ F (extChartAt I x x) : E →ₗ[ℝ] Fin c → ℝ) : TangentSpace I x →ₗ[ℝ] Fin c → ℝ) ∘ₗ
      LinearMap.fst ℝ (TangentSpace I x) W ∘ₗ
        (((τ.1 x).symm : V ≃ₗ[ℝ] TangentSpace I x × W) : V →ₗ[ℝ] TangentSpace I x × W) with hN
  have hsurj : Function.Surjective N := fun w => by
    obtain ⟨v, hv⟩ := hF.surjective_fderiv w
    refine ⟨τ.1 x (v, 0), ?_⟩
    have h1 : (τ.1 x).symm (τ.1 x (v, 0)) = (v, 0) := (τ.1 x).symm_apply_apply _
    show fderiv ℝ F (extChartAt I x x) ((τ.1 x).symm (τ.1 x (v, 0))).1 = w
    rw [h1]
    exact hv
  have h1 := LinearMap.finrank_range_add_finrank_ker N
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker N)
  omega

end Gauss

end HigherTangle
