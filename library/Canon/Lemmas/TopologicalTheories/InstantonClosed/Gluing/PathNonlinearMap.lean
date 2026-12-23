/-
The equation of a path of frames and gradients near a path of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NonlinearMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PathTemporalGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFamily

/-!
# The equation of a path of frames and gradients near a path

A path of connections `A + b` with a time component `γ` solves the time dependent equation of a
path of frames and a path of gradients in the gauge of `γ` exactly when the defect of `A`, the
linearised operator at `A` and a remainder of second order cancel.  A decaying such pair gives a
solution without time component.

* `FarTopology.InstantonClosed.pathRemainder`: the terms of second order.
* `FarTopology.InstantonClosed.deriv_add_eq_pathField_iff`: the equation in terms of the linearised
  operator.
* `FarTopology.InstantonClosed.exists_isPathSolution_of_section`: the solution of a section.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

variable (e) in
/-- The terms of second order at the connection `A` and the time `t` in the pair `(γ, b)` of the
equation of a path of frames and a path of gradients. -/
def pathRemainder (F : ℝ → OrientedFrame o) (G : ℝ → Form M → Form M) (t : ℝ) (A : Form M)
    (u : Pair M) : Pair M :=
  (0, fun a x => ⁅u.2 (a + 1) x, u.2 (a + 2) x⁆ + ⁅u.2 a x, u.1 x⁆ +
    (pathGradient e F G t (A + u.2) a x - pathGradient e F G t A a x -
      deriv (fun s : ℝ => pathGradient e F G t (A + s • u.2) a x) 0))

variable {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

/-- The field and the gauge direction at `A + b` are those at `A`, the linearisation and the terms
of second order. -/
theorem pathField_add_covDeriv {t : ℝ} {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) (a : Fin 3) (x : M) :
    pathField e F G t (A + u.2) a x + covDeriv (F t) (A + u.2) u.1 a x =
      pathField e F G t A a x + (pathOperatorAt e F G t A u).2 a x +
        (pathRemainder e F G t A u).2 a x := by
  have h := starCurvature_add_sub (e := F t) hA hu.2.2 a x
  simp only [pathField, pathOperatorAt, extendedHessian, pathRemainder, matForm_add,
    covDeriv, starCovCurl, Pi.add_apply, Prod.snd_add]
  rw [sub_eq_iff_eq_add.1 h]
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

/-- **The equation near a path**: at the time `t` the path `A + b` with the time component `γ`
solves it exactly when the defect of `A`, the linearised operator and the remainder cancel. -/
theorem deriv_add_eq_pathField_iff {A : ℝ → Form M} {u : PairPath M} {t : ℝ}
    (hA : IsConnection (A t)) (hu : IsSmoothPair (u t)) {a : Fin 3} {x : M}
    (hAd : DifferentiableAt ℝ (fun s => A s a x) t)
    (hud : DifferentiableAt ℝ (fun s => (u s).2 a x) t) :
    deriv (fun s => (A s + (u s).2) a x) t =
        pathField e F G t (A t + (u t).2) a x + covDeriv (F t) (A t + (u t).2) (u t).1 a x ↔
      deriv (fun s => A s a x) t - pathField e F G t (A t) a x +
        (pathLinearization e F G A u t).2 a x - (pathRemainder e F G t (A t) (u t)).2 a x = 0 := by
  have hl : (pathLinearization e F G A u t).2 a x =
      deriv (fun s => (u s).2 a x) t - (pathOperatorAt e F G t (A t) (u t)).2 a x := rfl
  rw [pathField_add_covDeriv hA hu, show (fun s => (A s + (u s).2) a x) =
    fun s => A s a x + (u s).2 a x from rfl, deriv_fun_add hAd hud, hl, ← sub_eq_zero]
  constructor <;> intro h <;> rw [← h] <;> abel

variable [CompactSpace M]

/-- **A decaying section that solves the equation near a path gives a solution** from the end of
the path at `-∞` to the transform, in the frame there, of its end at `+∞`. -/
theorem exists_isPathSolution_of_section [T2Space M] {R : ℝ}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hFl : ∀ t, t ≤ -R → F t = e) (hFr : ∀ t, R ≤ t → F t = e')
    (hG : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : ∀ t, IsConnection (A t)) (hAs : IsSmoothPath A)
    (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - β)) {v : PairPath M} (hv : v ∈ sections e)
    (heq : ∀ t a x, deriv (fun s => A s a x) t - pathField e F G t (A t) a x +
      (pathLinearization e F G A v t).2 a x - (pathRemainder e F G t (A t) (v t)).2 a x = 0) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsPathSolution e F G α (gaugeTransform e' g β)
        fun t => gaugeTransform (F t) (u t) (A t + (v t).2) := by
  have hc : ∀ {γ : Form M}, IsConnection γ → ∀ a, IsSmoothFamily fun (_ : ℝ) x => γ a x :=
    fun hγ a => (hγ a).1.comp contMDiff_snd
  have hγs : IsSmoothFamily fun t => (v t).1 := hv.1
  have hbs : ∀ a, IsSmoothFamily fun t => (v t).2 a := hv.2.1
  have hb : ∀ t, IsConnection (v t).2 := fun t a =>
    ⟨contMDiff_slice (F := fun s => (v s).2 a) (hbs a) t, fun x => (hv.2.2.1 t x).2 a⟩
  have hpair : ∀ t, IsSmoothPair (v t) := fun t =>
    ⟨contMDiff_slice (F := fun s => (v s).1) hγs t, fun x => (hv.2.2.1 t x).1, hb t⟩
  have h0 : IsSmoothFamily fun (_ : ℝ) (_ : M) => (0 : ℍ[ℝ]) := contMDiff_const
  obtain ⟨δ, hδ, hvb⟩ := (isExpSmall_iff_isFamilyBounded hγs hbs).1 hv.2.2.2
  -- the ends of the sum
  have hend : ∀ {S : Set ℝ} {γ : Form M}, IsConnection γ →
      IsExpSmall e S (fun t => (0, A t - γ)) →
      IsExpSmall e S fun t => (0, A t + (v t).2 - γ) := by
    intro S γ hγ h
    obtain ⟨δ', hδ', hA'⟩ :=
      (isExpSmall_iff_isFamilyBounded h0 fun a => (hAs a).sub (hc hγ a)).1 h
    refine (isExpSmall_iff_isFamilyBounded h0 fun a => ((hAs a).add (hbs a)).sub (hc hγ a)).2
      ⟨min δ δ', lt_min hδ hδ', fun n => ⟨isFamilyBounded_zero _ _ n, fun a => ?_⟩⟩
    have hmono : ∀ {q : ℝ}, min δ δ' ≤ q → ∀ t ∈ S,
        Real.exp (-q * |t|) ≤ Real.exp (-min δ δ' * |t|) := fun hq t _ =>
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
    refine ((((hA' n).2 a).mono subset_rfl (hmono (min_le_right _ _))).add
      ((hAs a).sub (hc hγ a)) (hbs a)
      (((hvb n).2 a).mono (subset_univ S) (hmono (min_le_left _ _)))).congr fun t x => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  refine exists_isPathSolution_of_gaugedFlow (γ := fun t => (v t).1)
    (B := fun t => A t + (v t).2) hF hFl hFr hG hα hβ (fun t => (hA t).add (hb t))
    (fun a => (hAs a).add (hbs a)) hγs (fun t x => (hv.2.2.1 t x).1) ?_ (fun t a x => ?_)
    (hend hα hAα) (hend hβ hAβ)
  · exact (isExpSmall_iff_isFamilyBounded (u := fun t => ((v t).1, (0 : Form M))) hγs fun _ => h0).2
      ⟨δ, hδ, fun n => ⟨(hvb n).1, fun _ => isFamilyBounded_zero _ _ n⟩⟩
  · exact (deriv_add_eq_pathField_iff (hA t) (hpair t)
      ((contDiff_time (hAs a) x).differentiable (by simp) t)
      ((contDiff_time (hbs a) x).differentiable (by simp) t)).2 (heq t a x)

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **A decaying section that solves the equation near a path gives a solution of interpolating
data** from the end of the path at `-∞` to the transform of its end at `+∞`. -/
theorem exists_homotopy_isFlowLine_of_section [T2Space M] (H : Homotopy P π P' π') {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hAs : IsSmoothPath A) (hAα : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hAβ : IsExpSmall e (Ici 0) fun t => (0, A t - β)) {v : PairPath M} (hv : v ∈ sections e)
    (heq : ∀ t a x, deriv (fun s => A s a x) t - pathField e H.frame H.baseGradient t (A t) a x +
      (H.linearizedOperator A v t).2 a x -
        (pathRemainder e H.frame H.baseGradient t (A t) (v t)).2 a x = 0) :
    ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
      g ∈ gaugeGroup M ∧ (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      H.IsFlowLine α (gaugeTransform e' g β)
        fun t => gaugeTransform (H.frame t) (u t) (A t + (v t).2) := by
  obtain ⟨u, g, h⟩ := exists_isPathSolution_of_section (R := 1) (G := H.baseGradient)
    H.smooth_frame (fun t ht => H.frame_left t (by linarith)) H.frame_right
    (fun g hg t B hB => baseGradient_gaugeTransform H hg t hB) hα hβ hA hAs hAα hAβ hv heq
  exact ⟨u, g, h⟩

end FarTopology.InstantonClosed

end
