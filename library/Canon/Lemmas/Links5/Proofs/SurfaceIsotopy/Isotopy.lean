/-
Isotopies of compact manifolds with boundary that follow moving points.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.MovingPoints
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ProdHalfSpace

/-!
# Isotopies that follow moving points

Points of a compact manifold with boundary, such as a surface, move periodically in time.  If near
each time and each point of the manifold they are all moved by one smooth family of maps, then an
isotopy of the manifold moves them all.  The isotopy is the flow of a field on the product with a
circle, the circle of times.

## Main results

* `Links5.exists_isotopy_of_moving`: the isotopy.
-/

open Set Filter Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace Links5

variable {n : ℕ} [NeZero n] {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace n) F] [IsManifold (𝓡∂ n) ∞ F] {ι : Type*} {c : ι → ℝ → F}

/-- **Isotopies that follow moving points.**  If near each time and each point of a compact manifold
the points `c i`, which move periodically, are moved by one smooth family of maps, then an isotopy
of the manifold moves them. -/
theorem exists_isotopy_of_moving (hper : ∀ i, Function.Periodic (c i) (2 * π))
    (hloc : ∀ (s₀ : ℝ) (x₀ : F), ∃ g : ℝ → ℝ → F → F, ∀ᶠ q : ℝ × F in 𝓝 (s₀, x₀),
      ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) (𝓡∂ n) ∞
        (fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧
      g q.1 0 q.2 = q.2 ∧ ∀ i, c i q.1 = q.2 → ∀ᶠ v in 𝓝 0, c i (q.1 + v) = g q.1 v q.2) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ n), 𝓘(ℝ, ℝ).prod (𝓡∂ n)⟯ (ℝ × F),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧ ∀ i t, Φ (t, c i 0) = (t, c i t) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin n ≃ Fin (n + 1), e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin n)).trans finSumFinEquiv, Fin.ext rfl⟩
  let δ := EuclideanProdOverHalfSpace.diffeomorph e he (Circle × F) ∞
  have : T2Space (EuclideanProdOverHalfSpace e he (Circle × F)) := δ.toHomeomorph.t2Space
  have : CompactSpace (EuclideanProdOverHalfSpace e he (Circle × F)) := δ.toHomeomorph.compactSpace
  have hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℂ) ∞ fun y => ((δ.symm y).1 : ℂ) :=
    contMDiff_circle_coe.comp (contMDiff_fst.comp δ.symm.contMDiff)
  obtain ⟨Θ, hΘ, hΘ0, hΘa, hΘf, hΘc⟩ := exists_flow_of_followsNear
    (γ := fun i u => δ (Circle.exp u, c i u)) hf fun y₀ => by
      obtain ⟨⟨z₀, x₀⟩, rfl⟩ := δ.surjective y₀
      obtain ⟨g, hg⟩ := hloc (circleSection z₀ z₀) x₀
      have hσ : ∀ᶠ z in 𝓝 z₀, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleSection z₀) z :=
        ((contMDiffAt_iff_contMDiffAt_nhds (n := ω) (by simp)).1
          (contMDiffAt_circleSection z₀)).mono fun z hz => hz.of_le (by simp)
      have hδ : Tendsto δ.symm (𝓝 (δ (z₀, x₀))) (𝓝 (z₀, x₀)) :=
        (δ.symm.continuous.tendsto _).trans (by rw [δ.symm_apply_apply])
      have hq : Tendsto (fun y => (circleSection z₀ (δ.symm y).1, (δ.symm y).2))
          (𝓝 (δ (z₀, x₀))) (𝓝 (circleSection z₀ z₀, x₀)) :=
        ((contMDiffAt_circleSection (n := 0) z₀).continuousAt.tendsto.comp
          (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto (z₀, x₀)) |>.comp hδ
      refine ⟨fun v y => δ (Circle.exp v * (δ.symm y).1,
        g (circleSection z₀ (δ.symm y).1) v (δ.symm y).2), ?_⟩
      filter_upwards [hq.eventually hg, (continuous_fst.tendsto _).comp hδ |>.eventually hσ]
        with y ⟨hs, h0, hc⟩ hy
      refine ⟨?_, ?_, Eventually.of_forall fun v => ?_, fun i u hu => ?_⟩
      · have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ (n + 1))) (𝓡 1) ∞
            (fun p : ℝ × EuclideanProdOverHalfSpace e he (Circle × F) =>
              Circle.exp p.1 * (δ.symm p.2).1) (0, y) :=
          ((contMDiff_circleExp.comp contMDiff_fst).mul
            (contMDiff_fst.comp (δ.symm.contMDiff.comp contMDiff_snd))).contMDiffAt
        have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ (n + 1))) ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) ∞
            (fun p : ℝ × EuclideanProdOverHalfSpace e he (Circle × F) =>
              ((circleSection z₀ (δ.symm p.2).1, p.1), (δ.symm p.2).2)) (0, y) :=
          ((ContMDiffAt.comp (0, y) hy (contMDiff_fst.comp
            (δ.symm.contMDiff.comp contMDiff_snd)).contMDiffAt).prodMk contMDiffAt_fst).prodMk
            (contMDiff_snd.comp (δ.symm.contMDiff.comp contMDiff_snd)).contMDiffAt
        exact δ.contMDiff.contMDiffAt.comp (0, y) (h1.prodMk (hs.comp (0, y) h2))
      · simp only [Circle.exp_zero, one_mul, h0, Prod.mk.eta, δ.apply_symm_apply]
      · simp only [δ.symm_apply_apply, Circle.coe_mul, Circle.coe_exp]
      · obtain rfl := hu
        simp only [δ.symm_apply_apply] at hc ⊢
        have hcu : ∀ v, c i (circleSection z₀ (Circle.exp u) + v) = c i (u + v) := fun v =>
          eq_of_circleExp_eq (hper i) (by
            rw [Circle.exp_add, Circle.exp_add, circleExp_circleSection])
        filter_upwards [hc i (by simpa using hcu 0)] with v hv
        rw [← hv, hcu, Circle.exp_add, mul_comm]
  have hpt : ∀ s t x, δ.symm (Θ t (δ (Circle.exp s, x))) =
      (Circle.exp (s + t), (δ.symm (Θ t (δ (Circle.exp s, x)))).2) := fun s t x => by
    refine Prod.ext (Circle.ext ?_) rfl
    rw [hΘf, δ.symm_apply_apply, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hinv : ∀ s t x, (δ.symm (Θ (-t) (δ (Circle.exp (s + t),
      (δ.symm (Θ t (δ (Circle.exp s, x)))).2)))).2 = x := fun s t x => by
    rw [← hpt, δ.apply_symm_apply, ← hΘa, neg_add_cancel, hΘ0, δ.symm_apply_apply]
  let Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ n), 𝓘(ℝ, ℝ).prod (𝓡∂ n)⟯ (ℝ × F) :=
    { toFun := fun p => (p.1, (δ.symm (Θ p.1 (δ (Circle.exp 0, p.2)))).2)
      invFun := fun p => (p.1, (δ.symm (Θ (-p.1) (δ (Circle.exp p.1, p.2)))).2)
      left_inv := fun p => Prod.ext rfl (by simpa using hinv 0 p.1 p.2)
      right_inv := fun p => Prod.ext rfl (by simpa using hinv p.1 (-p.1) p.2)
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.comp (δ.symm.contMDiff.comp
        (hΘ.comp (contMDiff_fst.prodMk (δ.contMDiff.comp
          (contMDiff_const.prodMk contMDiff_snd))))))
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.comp (δ.symm.contMDiff.comp
        (hΘ.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk (δ.contMDiff.comp
          ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)))))) }
  refine ⟨Φ, fun _ => rfl, fun x => Prod.ext rfl ?_, fun i t => Prod.ext rfl ?_⟩
  · change (δ.symm (Θ 0 (δ (Circle.exp 0, x)))).2 = x
    rw [hΘ0, δ.symm_apply_apply]
  · change (δ.symm (Θ t (δ (Circle.exp 0, c i 0)))).2 = c i t
    rw [hΘc i 0 t, zero_add, δ.symm_apply_apply]

end Links5
