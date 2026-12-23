/-
Generic projections do not depend on the parametrisation of the surface.
-/
import Canon.Lemmas.SurfaceKnot.Invariance

/-!
# Generic projections under reparametrisation

If a surface-knot is another one composed with a diffeomorphism of the surfaces that keeps the
orientations, the one has a generic projection when the other has.

## Main results

* `SurfaceKnot.hasGenericProjection_of_comp`: genericity transfers.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace SurfaceKnot

/-- A Whitney umbrella stays one when the parameters are changed regularly. -/
theorem umbrella_of_comp {F F' : E2 → E3} {φ : E2 → E2} {x₀ : E2} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hF' : ContDiffAt ℝ 2 F' (φ x₀)) (heq : F =ᶠ[𝓝 x₀] F' ∘ φ)
    (hT : Function.Bijective (fderiv ℝ φ x₀)) {v w : E2} (hv : fderiv ℝ F x₀ v = 0)
    (hli : LinearIndependent ℝ ![fderiv ℝ F x₀ w, fderiv ℝ (fderiv ℝ F) x₀ v v,
      fderiv ℝ (fderiv ℝ F) x₀ v w]) :
    ∃ v' w', fderiv ℝ F' (φ x₀) v' = 0 ∧ LinearIndependent ℝ ![fderiv ℝ F' (φ x₀) w',
      fderiv ℝ (fderiv ℝ F') (φ x₀) v' v', fderiv ℝ (fderiv ℝ F') (φ x₀) v' w'] := by
  obtain ⟨φ1, φ2⟩ := GenericProjection.eventually_differentiableAt hφ
  obtain ⟨F1, F2⟩ := GenericProjection.eventually_differentiableAt hF'
  have hd : fderiv ℝ F =ᶠ[𝓝 x₀] fun x => (fderiv ℝ F' (φ x)).comp (fderiv ℝ φ x) := by
    filter_upwards [heq.fderiv (𝕜 := ℝ), hφ.continuousAt.eventually F1, φ1] with x hx hx1 hx2
    rw [hx]
    exact fderiv_comp x hx1 hx2
  set T := fderiv ℝ φ x₀
  set D := fderiv ℝ F' (φ x₀)
  have hD : ∀ u, fderiv ℝ F x₀ u = D (T u) := fun u => by rw [hd.eq_of_nhds]; rfl
  have hH : ∀ a b, fderiv ℝ (fderiv ℝ F) x₀ a b =
      fderiv ℝ (fderiv ℝ F') (φ x₀) (T a) (T b) + D (fderiv ℝ (fderiv ℝ φ) x₀ a b) := by
    intro a b
    have hl : HasFDerivAt (fun x => fderiv ℝ F' (φ x))
        ((fderiv ℝ (fderiv ℝ F') (φ x₀)).comp T) x₀ :=
      F2.hasFDerivAt.comp x₀ φ1.self_of_nhds.hasFDerivAt
    rw [hd.fderiv_eq, fderiv_clm_comp hl.differentiableAt φ2, hl.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    exact add_comm _ _
  rw [hD] at hv
  have hDw : D (T w) ≠ 0 := by simpa [hD] using hli.ne_zero 0
  have hTvw : LinearIndependent ℝ ![T v, T w] := by
    rw [LinearIndependent.pair_iff]
    intro p q hpq
    have h1 := congrArg D hpq
    simp only [map_add, map_smul, hv, smul_zero, zero_add, map_zero] at h1
    have hq : q = 0 := (smul_eq_zero.1 h1).resolve_right hDw
    subst hq
    rw [zero_smul, add_zero] at hpq
    refine ⟨(smul_eq_zero.1 hpq).resolve_right fun h0 => hli.ne_zero 1 ?_, rfl⟩
    have hv0 : v = 0 := hT.1 (h0.trans (map_zero T).symm)
    simp [hv0]
  have hrange : ∀ u, ∃ r : ℝ, D u = r • D (T w) := fun u => by
    set B := basisOfLinearIndependentOfCardEqFinrank hTvw (by simp) with hB
    refine ⟨B.repr u 1, ?_⟩
    conv_lhs => rw [← B.sum_repr u]
    simp [hB, Fin.sum_univ_two, hv]
  obtain ⟨r₁, hr₁⟩ := hrange (fderiv ℝ (fderiv ℝ φ) x₀ v v)
  obtain ⟨r₂, hr₂⟩ := hrange (fderiv ℝ (fderiv ℝ φ) x₀ v w)
  refine ⟨T v, T w, hv, Fintype.linearIndependent_iff.2 fun c hc => ?_⟩
  rw [Fin.sum_univ_three] at hc
  have h := Fintype.linearIndependent_iff.1 hli ![c 0 - c 1 * r₁ - c 2 * r₂, c 1, c 2] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val] at hc ⊢
    rw [hD, hH v v, hH v w, hr₁, hr₂, ← hc]
    module)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Matrix.cons_val] at h0 h1 h2
  intro i
  fin_cases i
  · rw [h1, h2] at h0
    simpa using h0
  · exact h1
  · exact h2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
  {K : SurfaceKnot M} {K' : SurfaceKnot N} {g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N}

/-- **Genericity does not depend on the parametrisation.** -/
theorem hasGenericProjection_of_comp (hg : K.orientation.Preserves K'.orientation g)
    (heq : K.toFun = K'.toFun ∘ g) (hK : K.HasGenericProjection) : K'.HasGenericProjection := by
  have hψ : ContDiff ℝ ∞ fun p : ℝ × E4 =>
      (fun _ : ℝ => Diffeomorph.refl (𝓡 4) E4 ∞) p.1 p.2 := contDiff_snd
  have hrep := isReparam_pushforward (K := K) (K' := K') (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) hψ hg
  have hpush : K.pushforward K'.orientation g = K' := by
    have : K.toFun ∘ ⇑g.symm = K'.toFun := by
      rw [heq]
      funext b
      simp
    cases K'
    simp only [pushforward]
    congr 1
  rw [hpush] at hrep
  have hnorm : ∀ a, ∃ c : ℝ, 0 < c ∧ K.normal a = c • K'.normal (g a) := fun a => by
    obtain ⟨c, hc, h⟩ := hrep.exists_normal_eq_smul 0 a
    rw [normal_movingFamily, normal_movingFamily] at h
    exact ⟨c, hc, h⟩
  have hsh : ∀ a, K'.shadow (g a) = K.shadow a := fun a => by simp [shadow, heq]
  set φ := fun a => writtenInExtChartAt (𝓡 2) (𝓡 2) a g with hφdef
  have hφ : ∀ a, ContDiffAt ℝ 2 (φ a) (extChartAt (𝓡 2) a a) ∧
      φ a (extChartAt (𝓡 2) a a) = extChartAt (𝓡 2) (g a) (g a) ∧
      Function.Bijective (fderiv ℝ (φ a) (extChartAt (𝓡 2) a a)) ∧
      K.localShadow a =ᶠ[𝓝 (extChartAt (𝓡 2) a a)] K'.localShadow (g a) ∘ φ a := fun a => by
    refine ⟨?_, by simp [φ, writtenInExtChartAt], ?_, ?_⟩
    · have h := (contMDiffAt_iff.1 (g.contMDiff a)).2
      exact ContDiffAt.of_le (by simpa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
        writtenInExtChartAt, φ] using h) (WithTop.coe_le_coe.2 le_top)
    · have h := (g.contMDiff.mdifferentiableAt (x := a) (by simp)).mfderiv
      simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
      have hb : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) g a) :=
        (g.mfderivToContinuousLinearEquiv (by simp) a).bijective
      rw [h] at hb
      exact hb
    · have hc : ContinuousAt (fun x => g ((extChartAt (𝓡 2) a).symm x)) (extChartAt (𝓡 2) a a) :=
        g.continuous.continuousAt.comp (continuousAt_extChartAt_symm a)
      have hsrc := hc.eventually (p := fun y => y ∈ (extChartAt (𝓡 2) (g a)).source) (by
        show ∀ᶠ y in 𝓝 (g ((extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a))), _
        rw [extChartAt_to_inv]
        exact extChartAt_source_mem_nhds (g a))
      filter_upwards [hsrc] with x hx
      simp only [localShadow, φ, writtenInExtChartAt, Function.comp_apply]
      rw [(extChartAt (𝓡 2) (g a)).left_inv hx, hsh]
  have hli : ∀ a, K'.shadowDeriv (g a) = fderiv ℝ (K'.localShadow (g a))
      (φ a (extChartAt (𝓡 2) a a)) := fun a => by rw [(hφ a).2.1]; rfl
  have hcd : ∀ a, ContDiffAt ℝ 2 (K'.localShadow (g a)) (φ a (extChartAt (𝓡 2) a a)) := fun a => by
    rw [(hφ a).2.1]
    exact (projection.contDiff.comp_contDiffOn (K'.contDiffOn_extChartAt_symm (g a))).contDiffAt
      ((isOpen_extChartAt_target (g a)).mem_nhds (mem_extChartAt_target (g a))) |>.of_le
        (WithTop.coe_le_coe.2 le_top)
  have hinj : ∀ a, Function.Injective (K.shadowDeriv a) ↔
      Function.Injective (K'.shadowDeriv (g a)) := fun a => by
    rw [shadowDeriv, (hφ a).2.2.2.fderiv_eq, fderiv_comp _ ((hcd a).differentiableAt (by norm_num))
      ((hφ a).1.differentiableAt (by norm_num)), hli]
    exact Function.Injective.of_comp_iff' _ (hφ a).2.2.1
  have hgs : Function.Surjective (g : M → N) := g.surjective
  intro x
  refine ⟨hgs.forall.2 fun a ha => ?_, hgs.forall.2 fun a =>
    hgs.forall.2 fun b ha hb hni => ?_, hgs.forall.2 fun a =>
    hgs.forall.2 fun b hab ha hb => ?_, hgs.forall.2 fun a =>
    hgs.forall.2 fun b => hgs.forall.2 fun c hab hbc hac ha hb hc => ?_,
    fun p hp hall => (hK x).no_quadruple (g.symm ∘ p) (g.symm.injective.comp hp) fun i => ?_⟩
  · rw [hsh] at ha
    rcases (hK x).immersed_or_umbrella a ha with hi | ⟨v, w, hv, hvw⟩
    · exact Or.inl ((hinj a).1 hi)
    · obtain ⟨v', w', hv', hli'⟩ := umbrella_of_comp (hφ a).1 (hcd a) (hφ a).2.2.2 (hφ a).2.2.1
        hv hvw
      rw [(hφ a).2.1] at hv' hli'
      exact Or.inr ⟨v', w', hv', hli'⟩
  · rw [hsh] at ha hb
    rw [(hK x).branch_alone a b ha hb fun h => hni ((hinj a).1 h)]
  · rw [hsh] at ha hb
    obtain ⟨c, hc, hna⟩ := hnorm a
    obtain ⟨c', hc', hnb⟩ := hnorm b
    have h := (hK x).double a b (fun h => hab (congrArg g h)) ha hb
    rw [← cross₃_ne_zero_iff_linearIndependent] at h ⊢
    intro h0
    refine h ?_
    rw [hna, hnb]
    have := cross₃_combination (K'.normal (g a)) (K'.normal (g b)) c 0 0 c'
    simp only [zero_smul, add_zero, zero_add, h0, smul_zero] at this
    exact this
  · rw [hsh] at ha hb hc
    obtain ⟨r, hr, hna⟩ := hnorm a
    obtain ⟨r', hr', hnb⟩ := hnorm b
    obtain ⟨r'', hr'', hnc⟩ := hnorm c
    have h := (hK x).triple a b c (fun h => hab (congrArg g h)) (fun h => hbc (congrArg g h))
      (fun h => hac (congrArg g h)) ha hb hc
    rw [← det₃_ne_zero_iff_linearIndependent] at h ⊢
    rw [hna, hnb, hnc, det₃_smul] at h
    exact (mul_ne_zero_iff.1 h).2
  · rw [Function.comp_apply, ← hsh, g.apply_symm_apply]
    exact hall i

end SurfaceKnot
