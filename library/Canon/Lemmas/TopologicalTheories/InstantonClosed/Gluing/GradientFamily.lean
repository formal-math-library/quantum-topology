/-
Continuous families of paths of gradients.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ContractionAnnihilator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathComponents

/-!
# Continuous families of paths of gradients

The paths of gradients which share an interval outside which they are the gradient of one
perturbation, are gauge covariant, Lipschitz in square mean and continuous in a parameter form a
family.  Along a solution of a member irreducibility spreads to all times.  The gradients of a
contraction, with the parameter and the extra coefficients in any space, are such a family.

## Main definitions

* `FarTopology.InstantonClosed.IsGradientFamily`: the families.

## Main results

* `FarTopology.InstantonClosed.IsGradientFamily.isIrreducible`: irreducibility spreads.
* `FarTopology.InstantonClosed.isGradientFamily_contraction`: contractions give families.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- The paths of gradients `G x` are those of the perturbation outside `[-R, R]`, covariant,
Lipschitz in square mean and continuous in `x` and in connections converging uniformly. -/
structure IsGradientFamily {X : Type*} [TopologicalSpace X] (P : PerturbationFamily e)
    (π : P.Element) (R : ℝ) (G : X → ℝ → Form M → Form M) : Prop where
  /-- Outside the interval they are the gradient of the perturbation. -/
  outside : ∀ x t, R < |t| → G x t = P.gradient π
  /-- They are gauge covariant. -/
  covariant : ∀ x, ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
    G x t (gaugeTransform e g B) = fun a y => star (g y) * G x t B a y * g y
  /-- They are continuous at connections. -/
  continuous : ∀ x t B, IsConnection B → ∀ a, Continuous (G x t B a)
  /-- They are Lipschitz in square mean. -/
  lipschitz : ∀ x, ∃ C : ℝ, ∀ t B B', IsConnection B → IsConnection B' →
    l2Inner e (G x t B - G x t B') (G x t B - G x t B') ≤ C * l2Inner e (B - B') (B - B')
  /-- They pass to limits. -/
  tendsto : ∀ (q : ℕ → X) x, Tendsto q atTop (𝓝 x) → ∀ t (B : ℕ → Form M) L,
    (∀ n, IsConnection (B n)) → IsConnection L →
    (∀ a, TendstoUniformly (fun n => B n a) (L a) atTop) → ∀ a y,
      Tendsto (fun n => G (q n) t (B n) a y) atTop (𝓝 (G x t L a y))

variable [CompactSpace M] [T2Space M] {X : Type*} [TopologicalSpace X] {R : ℝ}
  {G : X → ℝ → Form M → Form M} {F : ℝ → OrientedFrame o}

/-- **Irreducibility spreads along the solutions.** -/
theorem IsGradientFamily.isIrreducible (hG : IsGradientFamily P π R G) (hF : IsSmoothFramePath e F)
    (hFe : ∀ t, R ≤ |t| → F t = e) {x : X} {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) {A : ℝ → Form M} (hA : IsPathSolution e F (G x) α β A) {t₀ : ℝ}
    (hirr : IsIrreducible (F t₀) (A t₀)) (t : ℝ) : IsIrreducible (F t) (A t) := by
  intro k hk hfix
  refine hirr k hk ?_
  have hsol : ∀ {α β : Form M} {Z : ℝ → Form M}, IsPathSolution e F (G x) α β Z →
      IsMovingSolution e F (G x) Z := fun h =>
    isMovingSolution_of_pathField hF h.2.1 h.1
      fun s => funext fun a => funext fun y => h.2.2.1 s a y
  have hk' := isPathSolution_gaugeTransform hF.smooth hFe hk
    (fun s B hB => hG.covariant x k hk s B hB) hα hβ hA
  obtain ⟨C, hC⟩ := hG.lipschitz x
  exact congrFun (eq_of_movingSolution_of_eq hF (fun s B hB => hG.continuous x s B hB) hC
    (hsol hk') (hsol hA) hfix) t₀

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {T : ℝ} (hT : 0 ≤ T) (r : X → ℝ)
  (hr : Continuous r) (c : X → ℝ → ℝ → ℕ → ℝ) (ρ : X → ℝ → P.Element)
  (hc : ∀ x t, c x (r x) t = (ρ x t).1) (hρ : ∀ t, Continuous fun x => ρ x t)
  (hout : ∀ x t, T + 1 ≤ |t| → c x (r x) t = 0) (hN : ∀ x, ∃ N, ∀ t, P.norm (ρ x t) ≤ N)

include hT hr hc hρ hout hN in
omit [T2Space M] in
/-- **The gradients of a contraction form a family**, over any space giving the parameter and the
extra coefficients continuously. -/
theorem isGradientFamily_contraction :
    IsGradientFamily P π (T + 1) fun x => contractionGradient H K T (c x) (r x) where
  outside x t ht := by
    funext A a y
    simp only [contractionGradient, Pi.add_apply, Pi.smul_apply, hout x t ht.le,
      concatGradient_of_lt H K hT ht, Pi.zero_apply, zero_smul, tsum_zero, add_zero]
    rw [← add_smul, sub_add_cancel, one_smul]
  covariant x g hg t B hB := contractionGradient_gaugeTransform H K T (c x) hg (r x) t hB
  continuous x t B hB := continuous_contractionGradient H K (hc x) t hB
  lipschitz x := by
    obtain ⟨N, hN⟩ := hN x
    exact exists_l2_contractionGradient_sub_le H K (hc x) hN
  tendsto q x hq t B L hB hL h a y := by
    have hs : Tendsto (fun n => contractionStep (r (q n))) atTop (𝓝 (contractionStep (r x))) :=
      ((Real.smoothTransition.continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).tendsto (r x)).comp
          ((hr.tendsto x).comp hq)
    obtain ⟨D, hD⟩ := P.exists_norm_gradient_le
    have hρn : Tendsto (fun n => ‖ρ (q n) t - ρ x t‖) atTop (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]
      exact ((hρ t).tendsto x).comp hq
    have hextra : Tendsto (fun n => P.gradient (ρ (q n) t) (B n) a y) atTop
        (𝓝 (P.gradient (ρ x t) L a y)) := by
      refine Tendsto.congr_dist (tendsto_gradient P (ρ x t) hB hL h a y) ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hρn.const_mul D)
      rw [dist_comm, dist_eq_norm]
      refine le_of_eq_of_le (congrArg _ ?_) (hD (ρ (q n) t - ρ x t) (B n) (hB n) a y)
      simp only [PerturbationFamily.gradient]
      rw [← (P.summable_gradient _ (hB n) a y).tsum_sub (P.summable_gradient _ (hB n) a y)]
      exact tsum_congr fun i => (sub_smul _ _ _).symm
    have hsplit : ∀ z A, contractionGradient H K T (c z) (r z) t A a y =
        (1 - contractionStep (r z)) • concatGradient H K T t A a y +
          contractionStep (r z) • P.gradient π A a y + P.gradient (ρ z t) A a y := fun z A => by
      simp only [contractionGradient, Pi.add_apply, Pi.smul_apply, hc]
      rfl
    simp only [hsplit]
    exact ((((tendsto_const_nhds.sub hs).smul (tendsto_concatGradient H K t hB hL h a y))).add
      (hs.smul (tendsto_gradient P π hB hL h a y))).add hextra

end FarTopology.InstantonClosed

end
