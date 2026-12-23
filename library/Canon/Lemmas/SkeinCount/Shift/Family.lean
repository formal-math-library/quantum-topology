/-
Families of shifts of a surface along `Jν` leave the Lagrangian of a brane, and their boundaries
leave its four-chain.
-/
import Canon.Lemmas.Manifold.PoissonLieAlgebra
import Canon.Lemmas.SkeinCount.Shift.Map

/-!
# Families of shifts

Let the maps `Θ (l, t, ·)` of a surface be equal for `t = 0` and take its boundary to the Lagrangian
of a brane.  If they begin to move along `Jν`, with a unit normal `ν` of the plane spanned by the
boundary and the vector field `ξ`, then their boundaries leave the four-chain.  If moreover the
surface leaves the Lagrangian in a symplectic direction, it leaves it altogether.

## Main results

* `SkeinsOnBranes.BraneFamily.eventually_boundary_eq_zero`: the boundary and the chain.
* `SkeinsOnBranes.BraneFamily.eventually_eq_zero_of_mem_range`: the surface and the Lagrangian.
-/

open scoped Manifold Topology ContDiff
open Set Filter Function

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  {B : BraneFamily σ IM M} {s : P}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {Θ : ℝ × ℝ × S → X} {l₀ : ℝ} {p₀ : S} {m₀ : M} {ν : TangentSpace IM m₀}

/-- **The boundary leaves the chain** when a surface is shifted along `Jν`. -/
theorem eventually_boundary_eq_zero
    (hΘ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) 1 Θ (l₀, 0, p₀))
    (hΘL : ∀ l, ∀ p ∈ (𝓡∂ 2).boundary S, Θ (l, 0, p) ∈ range (B.map s))
    (hm : B.map s m₀ = Θ (l₀, 0, p₀)) (hξ : B.vectorField s m₀ ≠ 0)
    (hξν : (B.metric s).inner m₀ (B.vectorField s m₀) ν = 0) (hν : (B.metric s).inner m₀ ν ν = 1)
    (hV : ∀ w : TangentSpace IM m₀, (σ s).toFun (B.map s m₀) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m₀ w,
      (show ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) Θ (l₀, 0, p₀)) (0, 1, 0)] =
      (B.metric s).inner m₀ w ν) {w₀ : B.Chain} (hw₀ : w₀ ∈ range B.boundaryParam)
    (hpw : Θ (l₀, 0, p₀) = B.chainMap s w₀) :
    ∀ᶠ x : (ℝ × ℝ × S) × B.Chain in 𝓝 ((l₀, 0, p₀), w₀), x.1.2.2 ∈ (𝓡∂ 2).boundary S →
      Θ x.1 = B.chainMap s x.2 → x.1.2.1 = 0 := by
  obtain ⟨mm, rfl⟩ := hw₀
  obtain rfl : m₀ = Sum.elim id id mm :=
    B.injective_map s (hm.trans (hpw.trans (B.chainMap_boundaryParam s mm)))
  have hbd : range B.boundaryParam = (𝓡∂ 4).boundary B.Chain := B.isBoundary.2.2.1
  have hC : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
    B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := (B.isLagrangian s).1
  obtain ⟨ρ, hρ, hρ'⟩ := Manifold.exists_tendsto_boundary (hbd ▸ mem_range_self mm)
    (e := EuclideanSpace.single 0 1) (by simp)
  let l := 𝓝 ((l₀, (0 : ℝ), p₀), B.boundaryParam mm) ⊓
    𝓟 {x : (ℝ × ℝ × S) × B.Chain | x.1.2.2 ∈ (𝓡∂ 2).boundary S ∧ Θ x.1 = B.chainMap s x.2}
  have t₁ : Tendsto Prod.fst l (𝓝 (l₀, (0 : ℝ), p₀)) :=
    (continuous_fst.tendsto _).mono_left inf_le_left
  have t₂ : Tendsto Prod.snd l (𝓝 (B.boundaryParam mm)) :=
    (continuous_snd.tendsto _).mono_left inf_le_left
  have t₃ : Tendsto (fun x : (ℝ × ℝ × S) × B.Chain => (x.1.1, (0 : ℝ), x.1.2.2)) l
      (𝓝 (l₀, 0, p₀)) := (Continuous.tendsto (by fun_prop) _).mono_left inf_le_left
  have hl : ∀ᶠ x in l, x.1.2.2 ∈ (𝓡∂ 2).boundary S ∧ Θ x.1 = B.chainMap s x.2 :=
    mem_inf_of_right (mem_principal_self _)
  have h := Manifold.eventually_eq_zero_of_apply_eq (l := l) hΘ
    ((hC.of_le (by simp)) (B.boundaryParam mm)) hi.isEmbedding
    ((hi.contMDiff.of_le (by simp)) _) hm hpw
    t₁ t₃ t₂ (hρ.comp t₂) (hl.mono fun x hx => hΘL _ _ hx.1)
    ((t₂.eventually hρ').mono fun x hx => ?_) (hl.mono fun x hx => hx.2)
    (a := fun x => (x.1.2.1, extChartAt (𝓡∂ 4) (B.boundaryParam mm) x.2 0))
    (φ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, 1, 0))
    (ψ := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1))
    (.of_forall fun x => ?_) ((t₂.eventually hρ').mono fun x hx => hx.2) fun d v hv => ?_
  · filter_upwards [eventually_inf_principal.1 h] with x hx hp hpx
    exact congrArg Prod.fst (hx ⟨hp, hpx⟩)
  · obtain ⟨n, hn⟩ := hbd ▸ hx.1
    exact ⟨_, (B.chainMap_boundaryParam s n).symm.trans (congrArg (B.chainMap s) hn)⟩
  · rw [extChartAt_prod, extChartAt_prod]
    exact Prod.ext ((sub_self _).trans (smul_zero x.1.2.1).symm)
      (Prod.ext ((sub_zero x.1.2.1).trans (mul_one x.1.2.1).symm)
        ((sub_self _).trans (smul_zero x.1.2.1).symm))
  · let β : E →L[ℝ] E →L[ℝ] ℝ := Manifold.twoFormFlat ((σ s).toFun (B.map s (Sum.elim id id mm)))
    let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id mm)
    let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam mm)
    let DΘ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) Θ (l₀, 0, p₀)
    let g : F →L[ℝ] F →L[ℝ] ℝ := (B.metric s).inner (Sum.elim id id mm)
    let ξ : F := B.vectorField s (Sum.elim id id mm)
    obtain ⟨k, hk, hk'⟩ := B.exists_form_chainMap_eq s mm
    have hLL (w : F) : β (DL w) (DL d) = 0 :=
      (Manifold.twoFormFlat_apply _ _ _).trans ((B.isLagrangian s).2.2 _ w d)
    have hLV (w : F) : β (DL w) (DΘ (0, 1, 0)) = g w ν :=
      (Manifold.twoFormFlat_apply _ _ _).trans (hV w)
    have hLC (w : F) : β (DL w) (DC (EuclideanSpace.single 0 1)) = k * g ξ w :=
      (Manifold.twoFormFlat_apply _ _ _).trans (hk' w)
    have hv' : DL d + DΘ (v.1 • (0, 1, 0)) - DC (v.2 • EuclideanSpace.single 0 1) = 0 := hv
    have key (w : F) : v.1 * g w ν - v.2 * (k * g ξ w) = 0 := by
      have h1 := congrArg (β (DL w)) hv'
      rwa [map_zero, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, hLL, hLV, hLC,
        zero_add] at h1
    have h1 : v.1 = 0 := by
      have h1 := key ν
      rwa [show g ν ν = 1 from hν, show g ξ ν = 0 from hξν, mul_zero, mul_zero, sub_zero,
        mul_one] at h1
    have h2 : v.2 = 0 := by
      have h2 := key ξ
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hk ((B.metric s).pos _ ξ hξ).ne')
    rw [h1, h2, zero_smul, zero_smul, map_zero, map_zero, add_zero, sub_zero] at hv'
    exact Prod.ext (hi.injective_mfderiv _ (hv'.trans (map_zero DL).symm)) (Prod.ext h1 h2)

/-- **The surface leaves the Lagrangian** when it is shifted along `Jν`, if it is symplectic along
its boundary. -/
theorem eventually_eq_zero_of_mem_range [IsManifold (𝓡∂ 2) ∞ S]
    (hΘ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) 1 Θ (l₀, 0, p₀))
    (hΘL : ∀ l, ∀ p ∈ (𝓡∂ 2).boundary S, Θ (l, 0, p) ∈ range (B.map s))
    (hp₀ : p₀ ∈ (𝓡∂ 2).boundary S) (hm : B.map s m₀ = Θ (l₀, 0, p₀)) {τ : TangentSpace IM m₀}
    (hτν : (B.metric s).inner m₀ τ ν = 0) (hν : (B.metric s).inner m₀ ν ν = 1)
    (hV : ∀ w : TangentSpace IM m₀, (σ s).toFun (B.map s m₀) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m₀ w,
      (show ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) Θ (l₀, 0, p₀)) (0, 1, 0)] =
      (B.metric s).inner m₀ w ν)
    (hτ : (σ s).toFun (B.map s m₀) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m₀ τ,
      (show ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) Θ (l₀, 0, p₀))
          (0, 0, EuclideanSpace.single 0 1)] ≠ 0) :
    ∀ᶠ x in 𝓝 (l₀, 0, p₀), Θ x ∈ range (B.map s) → x.2.1 = 0 := by
  have hi := (B.isLagrangian s).1
  obtain ⟨π, hπ, hπ'⟩ := Manifold.exists_tendsto_boundary hp₀
    (e := EuclideanSpace.single 0 1) (by simp)
  let l := 𝓝 (l₀, (0 : ℝ), p₀) ⊓ 𝓟 {x : ℝ × ℝ × S | Θ x ∈ range (B.map s)}
  have t₁ : Tendsto id l (𝓝 (l₀, (0 : ℝ), p₀)) := inf_le_left
  have t₂ : Tendsto (fun x : ℝ × ℝ × S => x.2.2) l (𝓝 p₀) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left inf_le_left
  have t₃ : Tendsto (fun x : ℝ × ℝ × S => (x.1, (0 : ℝ), π x.2.2)) l (𝓝 (l₀, 0, p₀)) :=
    ((continuous_fst.tendsto _).mono_left inf_le_left).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (hπ.comp t₂))
  have hl : ∀ᶠ x in l, Θ x ∈ range (B.map s) := mem_inf_of_right (mem_principal_self _)
  obtain ⟨μ, hμ, hμ'⟩ := Manifold.exists_tendsto_lift hi.isEmbedding hl
    (hm ▸ hΘ.continuousAt.tendsto.comp t₁)
  have h := Manifold.eventually_eq_zero_of_apply_eq (l := l) (w := μ) (w' := μ) hΘ
    ((hi.contMDiff.of_le (by simp)) m₀) hi.isEmbedding ((hi.contMDiff.of_le (by simp)) _) hm hm.symm
    t₁ t₃ hμ hμ ((t₂.eventually hπ').mono fun x hx => hΘL _ _ hx.1)
    (.of_forall fun x => mem_range_self _) (hμ'.mono fun x hx => hx.symm)
    (a := fun x => (x.2.1, extChartAt (𝓡∂ 2) p₀ x.2.2 0))
    (φ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)))) (ψ := 0)
    ((t₂.eventually hπ').mono fun x hx => ?_) (.of_forall fun x => sub_self _) fun d v hv => ?_
  · filter_upwards [eventually_inf_principal.1 h] with x hx hx'
    exact congrArg Prod.fst (hx hx')
  · rw [extChartAt_prod, extChartAt_prod]
    exact Prod.ext (sub_self _) (Prod.ext (sub_zero x.2.1) hx.2)
  · let β : E →L[ℝ] E →L[ℝ] ℝ := Manifold.twoFormFlat ((σ s).toFun (B.map s m₀))
    let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) m₀
    let DΘ : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡∂ 2))) 𝓘(ℝ, E) Θ (l₀, 0, p₀)
    let g : F →L[ℝ] F →L[ℝ] ℝ := (B.metric s).inner m₀
    have hLL (w : F) : β (DL w) (DL d) = 0 :=
      (Manifold.twoFormFlat_apply _ _ _).trans ((B.isLagrangian s).2.2 _ w d)
    have hLV (w : F) : β (DL w) (DΘ (0, 1, 0)) = g w ν :=
      (Manifold.twoFormFlat_apply _ _ _).trans (hV w)
    have h0 : β (DL τ) (DΘ (0, 0, EuclideanSpace.single 0 1)) ≠ 0 := fun h0 =>
      hτ ((Manifold.twoFormFlat_apply (E := E) _ _ _).symm.trans h0)
    have hv' : DL d + (v.1 • DΘ (0, 1, 0) + v.2 • DΘ (0, 0, EuclideanSpace.single 0 1)) = 0 := by
      have h1 : (v.1 • (0, 1, 0) + v.2 • (0, 0, EuclideanSpace.single 0 1) :
          ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) = (0, v.1, v.2 • EuclideanSpace.single 0 1) := by simp
      rw [← map_smul, ← map_smul, ← map_add, h1]
      exact ((sub_zero _).symm.trans (congrArg (_ - ·) (map_zero DL).symm)).trans hv
    have key (w : F) :
        v.1 * g w ν + v.2 * β (DL w) (DΘ (0, 0, EuclideanSpace.single 0 1)) = 0 := by
      have h1 := congrArg (β (DL w)) hv'
      rwa [map_zero, map_add, map_add, map_smul, map_smul, hLL, hLV, zero_add] at h1
    have h2 : v.2 = 0 := by
      have h1 := key τ
      rw [show g τ ν = 0 from hτν, mul_zero, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_right h0
    have h1 : v.1 = 0 := by
      have h1 := key ν
      rwa [h2, zero_mul, add_zero, show g ν ν = 1 from hν, mul_one] at h1
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hv'
    exact Prod.ext (hi.injective_mfderiv _ (hv'.trans (map_zero DL).symm)) (Prod.ext h1 h2)

end SkeinsOnBranes.BraneFamily
