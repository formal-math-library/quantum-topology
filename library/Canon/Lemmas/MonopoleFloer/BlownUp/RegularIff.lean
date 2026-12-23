/-
Trajectories on the blow-up are regular exactly if they have no obstructions.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts

/-!
# Regular trajectories are those without obstructions

Let the critical points be nondegenerate.  The linearised equation along a trajectory is onto if and
only if no path of variations that decays exponentially is orthogonal to its image.

## Main result

* `MonopoleFloer.isRegularWithin_iff_forall_isObstructionWithin`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction)
open SemilinearFlow (IsHyperbolicAt)
open FurtherProofs.InstantonKnot (IsDiagonal)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **A trajectory is regular exactly if it has no obstructions.** -/
theorem isRegularWithin_iff_forall_isObstructionWithin
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {a a' : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a a' γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) :
    IsRegularWithin he u q T γ ↔ ∀ κ, IsObstructionWithin he u q T γ κ → κ = 0 := by
  refine ⟨fun h κ hκ => hκ.eq_zero_of_isRegularWithin hu hu0 hγ (hT.imp_right And.right) h,
    fun hκ => ?_⟩
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hD := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 ∧ T = univ ∨
      s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations :=
    hT.elim (fun h => ⟨1, .inl ⟨rfl, h⟩⟩) fun h => ⟨0, .inr ⟨rfl, h⟩⟩
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  have hqQ (ε : Fin 0 → ℝ) : q + Q.map ε = q := by rw [hQ, LinearMap.zero_apply, add_zero]
  obtain ⟨ι, b, lam, J, N, h⟩ := exists_isCoulombFlow hu hu0 (hT := hD) hq Q s
  simp only [hqQ] at h
  obtain ⟨θ, v, c, c', x, x', hv, hac, hac', hx, hx', hy⟩ := h.exists_isFlowLine hu hu0
    (fun _ => hq) (ε := 0) hγ (hs.imp And.left fun h1 => h1.2.1)
  have hyp {l : Filter ℝ} [l.NeBot] {a : CriticalClass e.isFrame u q} {c : BlownUp Y}
      {x : FrameFields e.isFrame SpinorPair} (hac : a.IsRepresentedBy e.isFrame u q c)
      (hl : ∃ c, a.IsRepresentedBy e.isFrame u q c ∧ TendsToPoint e.toFun l γ c)
      (hx : ⇑x = extendedSection (0, c.toPair))
      (hd : ContinuousAt (N 0 0) (hD.embed 2 x) →
        IsDiagonal b lam (hD.embed 2 x) (-N 0 0 (hD.embed 2 x))) :
      IsHyperbolicAt b lam J (N 0 0) (hD.embed 2 x) := by
    obtain ⟨c₀, hc₀, hl⟩ := hl
    refine h.isHyperbolicAt hu hu0 (fun _ => hq) (hc c hac.1) (hs.imp And.left fun h1 => ⟨h1.1,
      (hc₀.rate_eq hu hu0 hq hac).1.trans (tendsto_nhds_unique hl.2.1 (by simp [h1.2.1]))⟩) hx
        (hd (h.contDiffAt 0 0 fun h0 => ?_).continuousAt)
    rw [h.apply_embed_eq_zero_iff hu0, hx, LinearEquiv.symm_apply_apply] at h0
    exact smul_ne_zero (by linarith [hac.1.1.2.1]) (spinor_ne_zero hac.1.1) h0
  have h1 := hyp hac hγ.2.2.2.1 hx hy.isDiagonal_left
  have h2 := hyp hac' hγ.2.2.2.2 hx' hy.isDiagonal_right
  have h3 := h.isRegularWithin hu hu0 (fun _ => hq) ⟨a, a', hγ⟩ hv hy h1 h2 fun f => by
    obtain ⟨p, w, hw⟩ := IsCoulombFlow.exists_isLinearSolution hu hu0 hq (Q := Q) (ε := 0)
      (by simpa only [hqQ] using h) (by rw [hqQ]; exact ⟨a, a', hγ⟩) hv hy h1 h2 (by
        rw [hqQ]
        rcases hs with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
        exacts [.inl ⟨h1, fun κ h3 _ => hκ κ h3⟩, .inr ⟨h1, h2, fun κ h3 _ => hκ κ h3⟩]) f
    exact ⟨w, by simpa only [Subsingleton.elim p 0, map_zero, sub_zero] using hw⟩
  rcases hs with ⟨h4, rfl⟩ | ⟨h4, h5, rfl⟩
  exacts [h3.1 h4, h3.2 h4 h5]

end MonopoleFloer
