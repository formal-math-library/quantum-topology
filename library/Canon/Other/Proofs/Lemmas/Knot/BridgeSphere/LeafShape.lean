import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Leaf
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The shape of a leaf

A leaf is open in the sphere, its boundary lies on the level of its saddle, its summit is its
greatest point, and near a critical point of the height the placed sphere has the sphere about
the origin as tangent plane.

## Main definitions

* `Canon.BridgeSphere.insideFun`: the function on space whose zero set is the placed sphere.

## Main results

* `Canon.BridgeSphere.IsLeaf.eventually_mem`, `Canon.BridgeSphere.IsLeaf.mem_closure_imp`,
  `Canon.BridgeSphere.IsLeaf.le_summit`;
* `Canon.BridgeSphere.fderiv_insideFun_perp_of_critical`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The part of the unit sphere at positive distance towards a direction is preconnected. -/
lemma isPreconnected_sphereCap (p : E) {k : ℝ} (hk : 0 ≤ k) :
    IsPreconnected {x : E | ‖x‖ = 1 ∧ k < ⟪p, x⟫} := by
  set C : Set E := {v | k * ‖v‖ - ⟪p, v⟫ < 0}
  have hconv : Convex ℝ C := by
    have h : ConvexOn ℝ univ fun v : E => k * ‖v‖ - ⟪p, v⟫ :=
      ((convexOn_univ_norm).smul hk).sub ((innerₛₗ ℝ p).concaveOn convex_univ)
    simpa [C] using h.convex_lt 0
  have h0 : ∀ v ∈ C, v ≠ 0 := fun v hv h => by simp [C, h] at hv
  have hcont : ContinuousOn (fun v : E => ‖v‖⁻¹ • v) C :=
    (continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 (h0 v hv)).smul
      continuousOn_id
  convert hconv.isPreconnected.image _ hcont
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨x, by simp [C, hx]; exact hp, by simp [hx]⟩
  · rintro ⟨v, hv, rfl⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.2 (h0 v hv)
    refine ⟨norm_smul_inv_norm (𝕜 := ℝ) (h0 v hv), ?_⟩
    have hv' : k * ‖v‖ < ⟪p, v⟫ := by simpa [C] using hv
    rw [real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ hn]
    exact hv'

/-- A direction orthogonal to a unit vector is the velocity of a path on the unit sphere. -/
lemma hasDerivAt_normalise {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫ = 0) :
    HasDerivAt (fun t : ℝ => ‖x + t • v‖⁻¹ • (x + t • v)) v 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasDerivAt (fun t : ℝ => ‖x + t • v‖) 0 0 := by
    have h := h1.norm_sq.sqrt (by simp [hx])
    simpa [Real.sqrt_sq (norm_nonneg _), hx, hv] using h
  simpa [hx] using (h2.inv (by simp [hx])).fun_smul h1

namespace IsLeaf

variable {g : E → ℝ} {σ m : E} {D : Set E} (h : IsLeaf g σ m D)

include h

/-- The summit lies on the leaf. -/
lemma summit_mem : m ∈ D :=
  ((Set.ext_iff.1 h.critical m).2 rfl).2

/-- The leaf lies on the sphere above the saddle. -/
lemma of_mem {x : E} (hx : x ∈ D) : ‖x‖ = 1 ∧ g σ < g x := by
  have hx' : x ∈ connectedComponentIn {z | ‖z‖ = 1 ∧ g σ < g z} m := h.component ▸ hx
  exact (connectedComponentIn_subset {z | ‖z‖ = 1 ∧ g σ < g z} m hx' :)

/-- The saddle is on the unit sphere. -/
lemma norm_saddle : ‖σ‖ = 1 := norm_of_mem_sphereCritical h.saddle

/-- The summit is higher than the saddle. -/
lemma lt_summit : g σ < g m := (h.of_mem h.summit_mem).2

/-- The leaf is connected. -/
lemma isPreconnected : IsPreconnected D := by
  rw [h.component]
  exact isPreconnected_connectedComponentIn

/-- The twin lies off the leaf with its whole part above the saddle. -/
lemma disjoint_of_notMem {y : E} (hy : y ∉ D) :
    Disjoint (connectedComponentIn {x | ‖x‖ = 1 ∧ g σ < g x} y) D := by
  rw [Set.disjoint_left]
  intro z hzy hzD
  rw [h.component] at hzD hy
  refine hy ?_
  rw [connectedComponentIn_eq hzD, ← connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hzy⟩)

/-- Near a point of the leaf the sphere consists of the leaf. -/
lemma eventually_mem (hg : Continuous g) {x : E} (hx : x ∈ D) :
    ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ D := by
  obtain ⟨h1, h2⟩ := h.of_mem hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.continuousAt.eventually (lt_mem_nhds h2))
  set k : ℝ := max 0 (1 - ε ^ 2 / 2)
  have hk : k < 1 := max_lt one_pos (by nlinarith [pow_pos hε 2])
  set O : Set E := {z | ‖z‖ = 1 ∧ k < ⟪x, z⟫}
  have hO : O ⊆ {z | ‖z‖ = 1 ∧ g σ < g z} := fun z ⟨hz, hp⟩ => by
    refine ⟨hz, hball z ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - x‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_sq_real, hz, h1, real_inner_comm]
      linarith [le_max_right (0 : ℝ) (1 - ε ^ 2 / 2)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hxO : x ∈ O := ⟨h1, by simp [h1, hk]⟩
  have hsub : O ⊆ D := by
    rw [h.component] at hx ⊢
    rw [connectedComponentIn_eq hx]
    exact (isPreconnected_sphereCap x (le_max_left _ _)).subset_connectedComponentIn hxO hO
  filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually
    (lt_mem_nhds (show k < ⟪x, x⟫ by simp [h1, hk]))] with z hz hn
  exact hsub ⟨hn, hz⟩

/-- A point of the closure of the leaf is on it or on the level of the saddle. -/
lemma mem_closure_imp (hg : Continuous g) {x : E} (hx : x ∈ closure D) :
    ‖x‖ = 1 ∧ (x ∈ D ∨ g x = g σ) := by
  have h1 : ‖x‖ = 1 :=
    closure_minimal (fun z hz => (h.of_mem hz).1) (isClosed_eq continuous_norm continuous_const) hx
  have h2 : g σ ≤ g x :=
    closure_minimal (fun z hz => (h.of_mem hz).2.le) (isClosed_le continuous_const hg) hx
  refine ⟨h1, (h2.eq_or_lt.symm.imp_left fun hlt => ?_).imp_right Eq.symm⟩
  have hins : IsPreconnected (insert x D) :=
    h.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  rw [h.component]
  refine hins.subset_connectedComponentIn (mem_insert_of_mem _ h.summit_mem) ?_ (mem_insert _ _)
  exact insert_subset ⟨h1, hlt⟩ fun z hz => h.of_mem hz

/-- The closure of the leaf is compact. -/
lemma isCompact_closure : IsCompact (closure D) :=
  (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => by simpa using (h.of_mem hz).1) Metric.isClosed_sphere)

/-- The summit is the greatest point of the leaf. -/
lemma le_summit (hg : ContDiff ℝ ∞ g) {x : E} (hx : x ∈ closure D) : g x ≤ g m := by
  obtain ⟨z, hz, hzm⟩ := h.isCompact_closure.exists_isMaxOn ⟨m, subset_closure h.summit_mem⟩
    hg.continuous.continuousOn
  refine (hzm hx).trans (le_of_eq ?_)
  have hzD : z ∈ D := by
    refine ((h.mem_closure_imp hg.continuous hz).2).resolve_right fun he => ?_
    have : g m ≤ g z := hzm (subset_closure h.summit_mem)
    linarith [h.lt_summit]
  have hn := (h.of_mem hzD).1
  have hzc : z ∈ sphereCritical g := by
    refine (mem_sphereCritical_iff (hg.differentiable (by simp))).2 ⟨hn, fun v hv => ?_⟩
    set γ : ℝ → E := fun t => ‖z + t • v‖⁻¹ • (z + t • v)
    have hγ := hasDerivAt_normalise hn hv
    have hγ0 : γ 0 = z := by simp [γ, hn]
    have hmax : IsLocalMax (g ∘ γ) 0 := by
      have hev := hγ.continuousAt.tendsto
      rw [show ‖z + (0 : ℝ) • v‖⁻¹ • (z + (0 : ℝ) • v) = z from hγ0] at hev
      have hne : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • v ≠ 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_ne
          (by simp; intro h; simp [h] at hn)
      filter_upwards [hev.eventually (h.eventually_mem hg.continuous hzD), hne] with t ht ht0
      simp only [comp_apply, hγ0]
      exact hzm (subset_closure (ht (norm_smul_inv_norm (𝕜 := ℝ) ht0)))
    have hd := ((hg.differentiable (by simp)) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [hγ0] at hd
    exact hmax.hasDerivAt_eq_zero hd
  rw [show z = m from (Set.ext_iff.1 h.critical z).1 ⟨hzc, hzD⟩]

/-- The only critical points on the closure are the saddle and the summit. -/
lemma critical_closure (hg : Continuous g) (hinj : InjOn g (sphereCritical g)) {x : E}
    (hx : x ∈ closure D) (hc : x ∈ sphereCritical g) : x = σ ∨ x = m := by
  rcases (h.mem_closure_imp hg hx).2 with hD | he
  · exact Or.inr ((Set.ext_iff.1 h.critical x).1 ⟨hc, hD⟩)
  · exact Or.inl (hinj hc h.saddle he)

end IsLeaf

/-- The function whose zero set is the placed sphere, negative inside it. -/
def insideFun (φ : AmbientIsotopy) (y : E) : ℝ := ‖φ.invFun 1 y‖ ^ 2 - 1

lemma contDiff_insideFun (φ : AmbientIsotopy) : ContDiff ℝ ∞ (insideFun φ) :=
  ((φ.smooth_inv_at 1).norm_sq ℝ).sub contDiff_const

/-- The zero set is the placed sphere. -/
lemma insideFun_eq_zero_iff (φ : AmbientIsotopy) {y : E} :
    insideFun φ y = 0 ↔ y ∈ φ.toFun 1 '' Metric.sphere 0 1 := by
  rw [insideFun, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  constructor
  · exact fun h => ⟨φ.invFun 1 y, by simpa using h, φ.right_inv 1 y⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [φ.left_inv] using hx

/-- The differential of the function at a placed point, read on the sphere. -/
lemma fderiv_insideFun_apply (φ : AmbientIsotopy) (x v : E) :
    fderiv ℝ (insideFun φ) (φ.toFun 1 x) (fderiv ℝ (φ.toFun 1) x v) = 2 * ⟪x, v⟫ := by
  have h := ((contDiff_insideFun φ).differentiable (by simp) _).hasFDerivAt.comp x
    ((φ.smooth_at 1).differentiable (by simp) x).hasFDerivAt
  have h' : HasFDerivAt (fun z : E => ‖z‖ ^ 2 - 1) (2 • innerSL ℝ x) x :=
    ((hasFDerivAt_id x).norm_sq).sub_const 1 |>.congr_fderiv (by ext; simp)
  have he : insideFun φ ∘ φ.toFun 1 = fun z => ‖z‖ ^ 2 - 1 :=
    funext fun z => by simp [insideFun, φ.left_inv]
  rw [he] at h
  simpa using DFunLike.congr_fun (h.unique h') v

/-- The differential of a position is onto. -/
lemma surjective_fderiv_toFun (φ : AmbientIsotopy) (x : E) :
    Surjective (fderiv ℝ (φ.toFun 1) x) := fun w => by
  have h := (((φ.smooth_at 1).differentiable (by simp)) x).hasFDerivAt
  have h' := (((φ.smooth_inv_at 1).differentiable (by simp)) (φ.toFun 1 x)).hasFDerivAt
  rw [← φ.left_inv 1 x] at h
  have hc := h.comp (φ.toFun 1 x) h'
  have he : φ.toFun 1 ∘ φ.invFun 1 = id := funext (φ.right_inv 1)
  rw [he] at hc
  refine ⟨fderiv ℝ (φ.invFun 1) (φ.toFun 1 x) w, ?_⟩
  have := DFunLike.congr_fun (hc.unique (hasFDerivAt_id _)) w
  simpa [φ.left_inv] using this

/-- The differential of the height of a position along the sphere. -/
lemma fderiv_radialHeight_apply (φ : AmbientIsotopy) (x v : E) :
    fderiv ℝ (radialHeight φ) x v =
      2 * ⟪φ.toFun 1 x, fderiv ℝ (φ.toFun 1) x v⟫ := by
  rw [show radialHeight φ = fun z => ‖φ.toFun 1 z‖ ^ 2 from rfl,
    (((φ.smooth_at 1).differentiable (by simp)) x).hasFDerivAt.norm_sq.fderiv]
  simp

/-- The directed height has the critical points of the height. -/
lemma sphereCritical_directedHeight (down : Bool) (φ : AmbientIsotopy) :
    sphereCritical (directedHeight down φ) = sphereCritical (radialHeight φ) := by
  have hd : Differentiable ℝ (radialHeight φ) :=
    (contDiff_radialHeight φ).differentiable (by simp)
  have hd' : Differentiable ℝ (directedHeight down φ) := hd.const_mul _
  ext x
  have hs : sign down ≠ 0 := by cases down <;> simp [sign]
  have e : fderiv ℝ (directedHeight down φ) x = sign down • fderiv ℝ (radialHeight φ) x :=
    fderiv_const_mul (hd x) (sign down)
  simp [mem_sphereCritical_iff hd, mem_sphereCritical_iff hd', e, hs]

/-- At a critical point of the height the placed sphere is tangent to the sphere about the
origin. -/
theorem fderiv_insideFun_perp_of_critical {φ : AmbientIsotopy} {x : E}
    (hne : φ.toFun 1 x ≠ 0) (hx : x ∈ sphereCritical (radialHeight φ)) {v : E}
    (hv : ⟪φ.toFun 1 x, v⟫ = 0) : fderiv ℝ (insideFun φ) (φ.toFun 1 x) v = 0 := by
  obtain ⟨hn, hc⟩ := (mem_sphereCritical_iff
    ((contDiff_radialHeight φ).differentiable (by simp))).1 hx
  obtain ⟨u, rfl⟩ := surjective_fderiv_toFun φ x v
  obtain ⟨z, hz⟩ := surjective_fderiv_toFun φ x (φ.toFun 1 x)
  set α := ⟪x, u⟫
  have hu : ⟪x, u - α • x⟫ = 0 := by simp [inner_sub_right, real_inner_smul_right, α, hn]
  have h1 := hc _ hu
  rw [fderiv_radialHeight_apply, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    hv] at h1
  have hz' : ⟪x, z - ⟪x, z⟫ • x⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hn]
  have h2 := hc _ hz'
  rw [fderiv_radialHeight_apply, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    hz, real_inner_self_eq_norm_sq] at h2
  have hne' : ⟪φ.toFun 1 x, fderiv ℝ (φ.toFun 1) x x⟫ ≠ 0 := fun h => by
    rw [h] at h2
    simp [hne] at h2
  rw [fderiv_insideFun_apply]
  have : α = 0 := by
    have : α * ⟪φ.toFun 1 x, fderiv ℝ (φ.toFun 1) x x⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hne'
  linarith

/-- At a regular point some vector orthogonal to the placed point crosses the placed sphere. -/
theorem exists_fderiv_insideFun_ne_zero {φ : AmbientIsotopy} {x : E} (hn : ‖x‖ = 1)
    (hx : x ∉ sphereCritical (radialHeight φ)) :
    ∃ v, ⟪φ.toFun 1 x, v⟫ = 0 ∧ fderiv ℝ (insideFun φ) (φ.toFun 1 x) v ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_ne_iff] at hall
  refine hx ((mem_sphereCritical_iff ((contDiff_radialHeight φ).differentiable (by simp))).2
    ⟨hn, fun u hu => ?_⟩)
  rw [fderiv_radialHeight_apply]
  set y := φ.toFun 1 x
  set v := fderiv ℝ (φ.toFun 1) x u
  by_cases hy : y = 0
  · simp [hy]
  have hyy : ‖y‖ ^ 2 ≠ 0 := by simp [hy]
  have hperp : ∀ z : E, ⟪y, ‖y‖ ^ 2 • z - ⟪y, z⟫ • y⟫ = 0 := fun z => by
    simp [inner_sub_right, real_inner_smul_right]; ring
  have h1 := hall _ (hperp v)
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fderiv_insideFun_apply, hu] at h1
  rcases mul_eq_zero.1 (show ⟪y, v⟫ * fderiv ℝ (insideFun φ) y y = 0 by linarith) with h | h
  · linarith
  · obtain ⟨z, hz⟩ := surjective_fderiv_toFun φ x (fderiv ℝ (φ.toFun 1) x x)
    have h2 := hall _ (hperp (fderiv ℝ (φ.toFun 1) x x))
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, fderiv_insideFun_apply, h,
      real_inner_self_eq_norm_sq, hn] at h2
    simp [hyy] at h2

end Canon.BridgeSphere
