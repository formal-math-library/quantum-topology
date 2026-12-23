/-
Logarithms of maps to the circle on the interior of a surface with one boundary circle.
-/
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Topology.CircleLogOfLoops
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Maps to the circle on the interior of a bordered surface

Let a surface have genus `g` and one boundary circle, and let `2 g` loops off the boundary and
`2 g` maps of the interior to the circle have degrees with non-zero determinant.  A map of the interior to the
circle of degree zero along these loops has degree zero along every loop of the interior, so it
has a logarithm: pushed into the interior the surface carries it, and its classes have rank
`2 g`.

## Main results

* `Surface.exists_log_interior`
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Circle

/-- A map to the circle of degree zero along every loop of a locally path connected space has a
logarithm. -/
theorem exists_log_of_forall_degree {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (F : C(X, Circle))
    (h : ∀ δ : C(Circle, X), degree (F.comp δ) = 0) :
    ∃ L : C(X, ℝ), ∀ x, Circle.exp (L x) = F x := by
  refine exists_log_of_forall_loop F fun x γ e e' ⟨Γ, h0, h1, hΓ⟩ => ?_
  set f : ℝ → X := fun t => γ.extend (Int.fract (t / (2 * π)))
  have hf : Continuous f :=
    (ContinuousOn.comp_fract'' γ.continuous_extend.continuousOn (by simp)).comp
      (continuous_id.div_const _)
  have hfac : FactorsThrough f Circle.exp := fun a b hab => by
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.1 hab
    show γ.extend _ = γ.extend _
    rw [add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one, Int.fract_add_intCast]
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap Circle.exp.continuous
      Circle.exp_surjective
  set δ : C(Circle, X) := hq.lift ⟨f, hf⟩ hfac
  have hδ : ∀ t, δ (Circle.exp t) = f t := fun t =>
    congrArg (fun g : C(ℝ, X) => g t) (hq.lift_comp ⟨f, hf⟩ hfac)
  obtain ⟨G, hG⟩ := exists_lift (F.comp δ)
  have hper : G (2 * π) = G 0 := by
    have := lift_add_two_pi G.continuous hG 0
    rw [h δ, zero_add] at this
    simpa using this
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (A := unitInterval)
    (F := fun u => G (2 * π * u)) (G := fun u => Γ u) (by fun_prop) Γ.continuous fun u => by
      rw [hG, ContinuousMap.comp_apply, hδ, hΓ]
      refine congrArg F ?_
      show γ.extend _ = _
      rw [mul_comm, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one]
      rcases u.2.2.lt_or_eq with hu | hu
      · rw [Int.fract_eq_self.2 ⟨u.2.1, hu⟩, γ.extend_apply u.2]
      · rw [hu, Int.fract_one, show u = 1 from Subtype.ext hu, γ.extend_zero, γ.target]
  have e0 := hm 0
  have e1 := hm 1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at e0 e1
  linarith

end Circle

namespace Surface

open Bruschlinsky

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A logarithm on the interior.**  On a surface of genus `g` with one boundary circle a map of
the interior to the circle that has degree zero along `2 g` loops of the interior, on which `2 g`
maps of the interior have degrees with non-zero determinant, has a logarithm. -/
theorem exists_log_interior {g : ℕ} (hS : IsOfType S g 1 0) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : Fintype.card ι = 2 * g)
    (p : ι → C(Circle, (𝓡∂ 2).interior S)) (W : ι → C((𝓡∂ 2).interior S, Circle))
    (hdet : (Matrix.of fun i j => Circle.degree ((W i).comp (p j))).det ≠ 0)
    (F : C((𝓡∂ 2).interior S, Circle)) (hF : ∀ j, Circle.degree (F.comp (p j)) = 0) :
    ∃ L : C((𝓡∂ 2).interior S, ℝ), ∀ x, Circle.exp (L x) = F x := by
  obtain ⟨φ, hφ, hφ0, hφint, hφ1⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 2) (isCompact_univ (X := S))
  have hφc := hφ.continuous
  let inc : C((𝓡∂ 2).interior S, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let push : C(S, (𝓡∂ 2).interior S) :=
    ⟨fun x => ⟨φ 1 x, hφ1 1 one_pos x (mem_univ x)⟩,
      (hφc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  -- pushing does not change degrees
  have hpush : ∀ (F : C((𝓡∂ 2).interior S, Circle)) (δ : C(Circle, (𝓡∂ 2).interior S)),
      Circle.degree ((F.comp push).comp (inc.comp δ)) = Circle.degree (F.comp δ) := fun F δ => by
    refine (Circle.degree_eq_of_homotopic ?_).symm
    exact ⟨⟨⟨fun q => F ⟨φ (q.1 : ℝ) (δ q.2), (hφint _).2.2 _ (δ q.2).2⟩,
      F.continuous.comp ((hφc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (δ.continuous.comp continuous_snd)))).subtype_mk _)⟩,
      fun t => by simp [hφ0], fun t => by rfl⟩⟩
  have : Module.Finite ℤ (H1 S) := hS.finrank_H1.1
  have hrank : Module.finrank ℤ (H1 S) = 2 * g := by
    have := hS.finrank_H1.2.1 one_pos
    omega
  let v : Option ι → H1 S := fun o => o.elim (cls (F.comp push)) fun i => cls ((W i).comp push)
  have hdep : ¬ LinearIndependent ℤ v := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_option, hcard, hrank] at this
    omega
  obtain ⟨a, ha, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have heval : ∀ δ : C(Circle, (𝓡∂ 2).interior S),
      a none * Circle.degree (F.comp δ) +
        ∑ i, a (some i) * Circle.degree ((W i).comp δ) = 0 := fun δ => by
    have h := congrArg (Bruschlinsky.degree (inc.comp δ)) ha
    have h' := fun F' => hpush F' δ
    simp only [ContinuousMap.comp_assoc] at h'
    simpa [Fintype.sum_option, map_add, map_sum, map_zsmul, v, degree_cls, h'] using h
  have hsome : (fun i => a (some i)) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => ?_)
    have h := heval (p j)
    rw [hF, mul_zero, zero_add] at h
    exact h
  have hnone : a none ≠ 0 := by
    rcases i₀ with _ | i
    · exact hi₀
    · exact absurd (congrFun hsome i) hi₀
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : LocallyPathConnectedSpace ((𝓡∂ 2).interior S) :=
    ((𝓡∂ 2).isOpen_interior (n := ∞) (M := S) (by simp)).locallyPathConnectedSpace
  refine Circle.exists_log_of_forall_degree F fun δ => ?_
  have h := heval δ
  rw [Finset.sum_eq_zero fun i _ => by rw [show a (some i) = 0 from congrFun hsome i, zero_mul],
    add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left hnone

end Surface
