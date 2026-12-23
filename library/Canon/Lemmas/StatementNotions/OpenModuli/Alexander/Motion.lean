/-
Motions of the boundary of a surface that move all paths to their images.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.StatementNotions.OpenModuli.SquareFill
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Motions of the boundary of a surface

A self-map of a surface ends a motion of the boundary if the paths between boundary points move to
their images, their ends along the motion. This is so for a map whose lift to the universal cover
commutes with the covering group and moves every lifted boundary circle along itself.

## Main definitions and results

* `StatementNotions.OpenModuli.HasMotion`: the property.
* `StatementNotions.OpenModuli.hasMotion_of_lift`: motions from lifts.
-/

open Set Filter Topology Function Manifold Real
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A motion of the boundary of `S` that fixes the points of `K` ends with `φ`, and the paths
between boundary points move along with their ends to their images under `φ`. -/
def HasMotion (K : Set S) (φ : S → S) : Prop :=
  ∃ h : I × (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S, Continuous h ∧ (∀ x, h (0, x) = x) ∧
    (∀ x, (h (1, x) : S) = φ x) ∧ (∀ t (x : (𝓡∂ 2).boundary S), (x : S) ∈ K → h (t, x) = x) ∧
    ∀ (x y : (𝓡∂ 2).boundary S) (p : Path (x : S) y), ∃ H : C(I × I, S),
      (∀ u, H (0, u) = p u) ∧ (∀ u, H (1, u) = φ (p u)) ∧ (∀ t, H (t, 0) = h (t, x)) ∧
        ∀ t, H (t, 1) = h (t, y)

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- **Motions from lifts.** Let `Ψ` lift `φ` to the universal cover and commute with its group. If
`Ψ` moves the lifts `l k` of the boundary circles along themselves, by continuous functions `u k`
which commute with the translation by `2π` and keep the points over `K`, then `φ` ends a motion of
the boundary. -/
theorem hasMotion_of_lift [T2Space S] [SimplyConnectedSpace X] {q : X → S}
    (hq : IsQuotientCoveringMap q G) {φ : S → S} {Ψ : X → X} (hΨc : Continuous Ψ)
    (hΨ : ∀ x, q (Ψ x) = φ (q x)) (hG : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) {κ : Type*} [Finite κ]
    {c : κ → Circle → (𝓡∂ 2).boundary S} (hc : ∀ k, Continuous (c k))
    (hinj : ∀ k k' y y', c k y = c k' y' → k = k' ∧ y = y') (hsurj : ∀ x, ∃ k y, c k y = x)
    {l : κ → ℝ → X} (hl : ∀ k, Continuous (l k)) (hlc : ∀ k θ, q (l k θ) = c k (Circle.exp θ))
    {u : κ → ℝ → ℝ} (hu : ∀ k, Continuous (u k)) (hper : ∀ k θ, u k (θ + 2 * π) = u k θ + 2 * π)
    (hul : ∀ k θ, l k (u k θ) = Ψ (l k θ)) {K : Set S}
    (hK : ∀ k θ, (c k (Circle.exp θ) : S) ∈ K → u k θ = θ) : HasMotion K φ := by
  have hv : ∀ k, ∃ v : C(Circle, ℝ), ∀ θ, v (Circle.exp θ) = u k θ - θ := fun k => by
    have hp : Periodic (fun θ => u k θ - θ) (2 * π) := fun θ => by
      show u k (θ + 2 * π) - (θ + 2 * π) = u k θ - θ
      rw [hper, add_sub_add_right_eq_sub]
    exact ⟨⟨circleDescent _, (contMDiff_circleDescent (n := 0) (J := 𝓘(ℝ))
      (contMDiff_zero_iff.2 ((hu k).sub continuous_id)) hp).continuous⟩, circleDescent_exp hp⟩
  choose v hv using hv
  let _ : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  let e : κ × Circle ≃ (𝓡∂ 2).boundary S := Equiv.ofBijective (fun w => c w.1 w.2)
    ⟨fun w w' h => Prod.ext (hinj _ _ _ _ h).1 (hinj _ _ _ _ h).2, fun x => by
      obtain ⟨k, y, h⟩ := hsurj x
      exact ⟨(k, y), h⟩⟩
  let e' : κ × Circle ≃ₜ (𝓡∂ 2).boundary S := Continuous.homeoOfEquivCompactToT2
    (f := e) (continuous_prod_of_discrete_left.2 hc)
  have he' : ∀ k y, e'.symm (c k y) = (k, y) := fun k y => e'.symm_apply_apply (k, y)
  let F : κ × Circle × I → (𝓡∂ 2).boundary S :=
    fun w => c w.1 (Circle.exp (w.2.2 * v w.1 w.2.1) * w.2.1)
  have hF : Continuous F := continuous_prod_of_discrete_left.2 fun k => (hc k).comp (by fun_prop)
  let h : I × (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S :=
    fun w => F ((e'.symm w.2).1, (e'.symm w.2).2, w.1)
  have hval : ∀ t k θ, h (t, c k (Circle.exp θ)) = c k (Circle.exp (θ + t * (u k θ - θ))) :=
    fun t k θ => by
      show F ((e'.symm (c k (Circle.exp θ))).1, (e'.symm (c k (Circle.exp θ))).2, t) = _
      rw [he']
      show c k (Circle.exp (t * v k (Circle.exp θ)) * Circle.exp θ) = _
      rw [hv, ← Circle.exp_add, add_comm]
  have hexp : ∀ x, ∃ k θ, x = c k (Circle.exp θ) := fun x => by
    obtain ⟨k, y, rfl⟩ := hsurj x
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
    exact ⟨k, θ, rfl⟩
  -- the tracks of the boundary points lift to paths that end at the images
  have hlift : ∀ (x : (𝓡∂ 2).boundary S) (z : X), q z = x → ∃ a : Path z (Ψ z),
      ∀ t, q (a t) = h (t, x) := fun x z hz => by
    obtain ⟨k, θ, rfl⟩ := hexp x
    obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 (hz.trans (hlc k θ).symm)
    refine ⟨⟨⟨fun t => g • l k (θ + t * (u k θ - θ)), ?_⟩, ?_, ?_⟩, fun t => ?_⟩
    · exact (hq.continuous_const_smul g).comp ((hl k).comp (by fun_prop))
    · show g • l k (θ + (0 : ℝ) * (u k θ - θ)) = _
      rw [zero_mul, add_zero]
    · show g • l k (θ + (1 : ℝ) * (u k θ - θ)) = _
      rw [one_mul, add_sub_cancel, hul, hG]
    · show q (g • l k (θ + t * (u k θ - θ))) = _
      rw [hq.map_smul, hlc, hval]
  refine ⟨h, ?_, fun x => ?_, fun x => ?_, fun t x hx => ?_, fun x y p => ?_⟩
  · exact hF.comp (by fun_prop)
  · obtain ⟨k, θ, rfl⟩ := hexp x
    rw [hval, Icc.coe_zero, zero_mul, add_zero]
  · obtain ⟨k, θ, rfl⟩ := hexp x
    rw [hval, Icc.coe_one, one_mul, add_sub_cancel, ← hlc, hul, hΨ, hlc]
  · obtain ⟨k, θ, rfl⟩ := hexp x
    rw [hval, hK k θ hx, sub_self, mul_zero, add_zero]
  · obtain ⟨z, hz⟩ := hq.surjective x
    obtain ⟨P, hP, -⟩ := hq.isCoveringMap.exists_path_lifts p.toContinuousMap z
      (p.source.trans hz.symm)
    have hP' : ∀ t, q (P t) = p t := congrFun hP
    obtain ⟨a, ha⟩ := hlift x (P 0) ((hP' 0).trans p.source)
    obtain ⟨b, hb⟩ := hlift y (P 1) ((hP' 1).trans p.target)
    obtain ⟨L, hL0, hLb, hLa, hL1⟩ := SimplyConnectedSpace.exists_square
      (⟨P, rfl, rfl⟩ : Path (P 0) (P 1)) b a ⟨⟨fun t => Ψ (P t), hΨc.comp P.continuous⟩, rfl, rfl⟩
    refine ⟨⟨fun w => q (L w), hq.continuous.comp L.continuous⟩, fun t => ?_, fun t => ?_,
      fun t => ?_, fun t => ?_⟩
    · exact (congrArg q (hL0 t)).trans (hP' t)
    · exact (congrArg q (hL1 t)).trans ((hΨ _).trans (congrArg φ (hP' t)))
    · exact (congrArg q (hLa t)).trans (ha t)
    · exact (congrArg q (hLb t)).trans (hb t)

end StatementNotions.OpenModuli
