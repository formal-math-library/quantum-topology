/-
The rate of trajectories in the boundary of the blow-up over one connection falls.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Limits.Rate
import Canon.Lemmas.MonopoleFloer.Reducible.DiracFlow

/-!
# The height of critical points on the blow-up

Along a trajectory the perturbed Chern-Simons-Dirac functional of the pair below falls, or this pair
does not move.  In the second case the trajectory is constant, or it lies in the boundary of the
blow-up.  There the unit spinors move against the gradient of the quadratic form of the Dirac
operator, whose value is the rate.  So the functional and the rate are a height, in lexicographic
order.

## Main results

* `MonopoleFloer.IsTrajectory.rate_lt_or_eq`: the rate falls over one connection.
* `MonopoleFloer.exists_classHeight`: **the height of the classes of critical points**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q)
include hu hu0 hq

/-- **The rate falls** along trajectories in the boundary over one connection, if they move. -/
theorem IsTrajectory.rate_lt_or_eq {a b : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a b γ) (hr : ∀ t, (γ t).radius = 0) {α : Y → Fin 3 → ℝ}
    (hf : ∀ t, (γ t).form = α) {c c' : BlownUp Y} (hc : a.IsRepresentedBy e.isFrame u q c)
    (hc' : b.IsRepresentedBy e.isFrame u q c') :
    rate e.isFrame u q c' < rate e.isFrame u q c ∨ ∀ t, γ t = γ 0 := by
  obtain ⟨c₀, hc₀, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c₁, hc₁, h₁⟩ := hγ.2.2.2.2
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ α := hf 0 ▸ (hγ.2.1 0).1.1
  have hF := hγ.isDiracFlow hr hf
  set R : ℝ → ℝ := fun t => rate e.isFrame u q (γ t)
  have hD : IsSmoothFamily fun t => ((0, reducibleDirac e.isFrame u q α (γ t).spinor) : Field Y) :=
    ⟨contMDiff_const, (contMDiff_spinorGradient_family hu hu0 hq (P := ℝ)
      (z := fun t => (α, (γ t).spinor)) ⟨hα.comp contMDiff_snd, hγ.1.1.2⟩ (r := fun _ => 0)
        contDiff_const).congr fun y => by rw [spinorGradient_reducible]⟩
  let zφ : smoothPaths Y := ⟨fun t => ((γ t).form, (γ t).spinor), hγ.1.1⟩
  let zD : smoothPaths Y := ⟨fun t => (0, reducibleDirac e.isFrame u q α (γ t).spinor), hD⟩
  let φ (t : ℝ) : FrameFields e.isFrame ℍ[ℝ] := spinorAt e.isFrame t zφ
  let D := reducibleOperator (he := e.isFrame) hu hu0 hq hα
  have hφ (t : ℝ) : ‖φ t‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      ((norm_spinorAt_sq e.isFrame t zφ).trans (hγ.2.1 t).2.2)
  have hRφ (t : ℝ) : ⟪φ t, D (φ t)⟫ = R t := by
    have h1 : γ t = ⟨α, 0, (γ t).spinor⟩ := BlownUp.ext (hf t) (hr t) rfl
    have h2 : R t = rate e.isFrame u q ⟨α, 0, (γ t).spinor⟩ :=
      congrArg (rate e.isFrame u q) h1
    rw [h2, rate, spinorGradient_reducible, FrameFields.inner_def]
    rfl
  have hd (t : ℝ) : HasDerivAt (fun s => (φ s : Completion (FrameFields e.isFrame ℍ[ℝ])))
      (⟪(φ t : Completion _), (D (φ t) : Completion (FrameFields e.isFrame ℍ[ℝ])) + 0⟫ •
        (φ t : Completion _) - ((D (φ t) : Completion _) + 0)) t := by
    refine (hasDerivAt_spinorAt zφ t).congr_deriv ?_
    rw [add_zero, Completion.inner_coe, hRφ, ← Completion.coe_smul, ← Completion.coe_sub]
    refine congrArg _ (FrameFields.ext' (funext fun y => ?_))
    have h1 : (pathVelocity zφ).1 t = timeDeriv 1 zφ.1 t := rfl
    change ((pathVelocity zφ).1 t).2 y = R t • (γ t).spinor y -
      reducibleDirac e.isFrame u q α (γ t).spinor y
    rw [h1, timeDeriv_one]
    exact (hF.flow t y).deriv
  obtain ⟨ι, b, lam, hb, -⟩ := exists_isDiagonal_reducibleOperator hu hu0 hq hα
  have h1 (t : ℝ) := SemilinearFlow.hasDerivAt_rayleigh (b := b) (lam := lam)
    (ψ := fun t => D (φ t))
    (continuous_iff_continuousAt.2 fun t => (hasDerivAt_spinorAt zD t).continuousAt)
    (fun t => hb (φ t)) (fun t => (Completion.norm_coe _).trans (hφ t)) (E := fun _ => 0) hd t
  simp only [Completion.inner_coe, hRφ, inner_zero_right, mul_zero, sub_zero] at h1
  have hR : Antitone R := antitone_of_deriv_nonpos (fun t => (h1 t).differentiableAt) fun t => by
    rw [(h1 t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have h2 {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {s : CriticalClass e.isFrame u q}
      {c₀ c : BlownUp Y} (hc₀ : s.IsRepresentedBy e.isFrame u q c₀)
      (hc : s.IsRepresentedBy e.isFrame u q c) (h : TendsToPoint e.toFun l γ c₀) :
      Tendsto R l (𝓝 (rate e.isFrame u q c)) := by
    have h3 := h.2.1
    simp only [hr] at h3
    rw [(hc₀.rate_eq hu hu0 hq hc).2]
    exact tendsto_rate hu hu0 hq (fun t => (hγ.2.1 t).1) (fun t => (hγ.2.1 t).2.1) hc₀.1.1.1
      (tendsto_nhds_unique h3 tendsto_const_nhds) h
  refine or_iff_not_imp_left.2 fun h3 t => ?_
  have h4 (t : ℝ) : R t = rate e.isFrame u q c := (hR.ge_of_tendsto (h2 hc₀ hc h₀) t).antisymm
    ((not_lt.1 h3).trans (hR.le_of_tendsto (h2 hc₁ hc' h₁) t))
  have h5 (t : ℝ) : D (φ t) = R t • φ t := by
    have h6 := (h1 t).unique ((hasDerivAt_const t (rate e.isFrame u q c)).congr_of_eventuallyEq
      (.of_forall h4))
    have h7 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left (by norm_num))
    rw [← Completion.coe_smul] at h7
    exact Completion.coe_injective _ (sub_eq_zero.1 (norm_eq_zero.1 h7))
  refine BlownUp.ext ((hf t).trans (hf 0).symm) ((hr t).trans (hr 0).symm) (funext fun y => ?_)
  have h6 (t : ℝ) : HasDerivAt (fun t => (γ t).spinor y) 0 t :=
    (hF.flow t y).congr_deriv (sub_eq_zero.2 (congrFun (congrArg DFunLike.coe (h5 t)) y).symm)
  exact is_const_of_deriv_eq_zero (fun t => (h6 t).differentiableAt) (fun t => (h6 t).deriv) t 0

/-- **The height of classes on the blow-up** falls along trajectories that move. -/
theorem exists_classHeight (hf : HasFlatConnection e.isFrame u) :
    ∃ H : CriticalClass e.isFrame u q → ℝ ×ₗ ℝ, ∀ a b γ, IsTrajectory e.isFrame u q a b γ →
      H b < H a ∨ ∀ t, γ t = γ 0 := by
  obtain ⟨L, -, hL⟩ := exists_height hu hu0 hf hq
  have h (a : CriticalClass e.isFrame u q) : ∃ c, a.IsRepresentedBy e.isFrame u q c :=
    let ⟨c, hc⟩ := Quot.exists_rep a
    ⟨c.1, c.2, hc⟩
  choose c hc using h
  refine ⟨fun a => toLex (L (c a).blowDown, rate e.isFrame u q (c a)), fun a b γ hγ => ?_⟩
  obtain ⟨h1, h2⟩ := hL a b γ hγ _ _ (hc a) (hc b)
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inl h1))
  by_cases h0 : ∃ t, 0 < (γ t).radius
  · obtain ⟨t₀, ht₀⟩ := h0
    have hr := hγ.radius_pos hu hu0 hq ht₀
    refine Or.inr fun t => ?_
    rw [← blowUp_blowDown (hγ.2.1 t) (hr t).ne', ← blowUp_blowDown (hγ.2.1 0) (hr 0).ne', h2 h1]
  · have hr (t : ℝ) : (γ t).radius = 0 := le_antisymm (not_lt.1 fun h => h0 ⟨t, h⟩) (hγ.2.1 t).2.1
    exact (hγ.rate_lt_or_eq hu hu0 hq hr (fun t => congrArg Prod.fst (h2 h1 t)) (hc a)
      (hc b)).imp_left fun h3 => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h1, h3⟩)

end MonopoleFloer
