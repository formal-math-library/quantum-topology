/-
Trajectories of perturbations whose equations replace one another.
-/
import Canon.Lemmas.MonopoleFloer.Push.CutTrajectories
import Canon.Lemmas.MonopoleFloer.Push.RigidLines

/-!
# Replaced equations

If perturbations tend to a given one, then their equations in Coulomb gauge replace the given one,
for trajectories whose radii have certain properties.  So a rigid trajectory persists, and so does
one in dimension two that is cut out by a section.

## Main definition

* `MonopoleFloer.IsReplacedAlong u s q T γ q' R`

## Main results

* `MonopoleFloer.IsReplacedAlong.exists_tendsToPath`: **existence**.
* `MonopoleFloer.IsReplacedAlong.eventually_mem_orbit`: **uniqueness**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine ReplacesTerm)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- Along the trajectory `γ`, with the variations `T`, the equation of the perturbation `q` in
Coulomb gauge is replaced by those of the perturbations `q' i`, for the solutions whose radii have
the property `R i`.  For `s = 1` these equations are those of the gradient, and for `s = 0` the
radii decay by themselves. -/
def IsReplacedAlong (s : ℝ) (q : Field Y → Field Y) (T : Set (ℝ → Tangent Y)) (γ : ℝ → BlownUp Y)
    (q' : ℕ → Field Y → Field Y) (R : ℕ → (ℝ → ℝ) → Prop) : Prop :=
  ∃ (o : Manifold.Orientation (𝓡 3) Y) (F : OrientedFrame o), F.toFun = e ∧
  ∃ (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction F.isFrame u))
    (hT : SolvableOperator (freeOperator (he := F.isFrame) hn)) (ι : Type)
    (b : HilbertBasis ι ℝ (Completion (FrameFields F.isFrame SpinorPair))) (lam : ι → ℝ) (J : _)
    (s₀ : ℝ) (N : ℕ → Completion (FrameFields F.isFrame SpinorPair) → _) (W : ℕ → ℕ → _)
    (θ : ℝ → Y → ℝ) (v : ℝ → FrameFields F.isFrame SpinorPair)
    (x x' : FrameFields F.isFrame SpinorPair) (y : ℕ → ℝ →ᵇ Completion _),
    IsCoulombFlow hT b lam J s₀ (fun _ : ℝ => q) (fun n _ => N n) ∧
    (s₀ = 1 ∧ T = univ ∨ s₀ = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) ∧
    (∀ i, IsCoulombFlow hT b lam J s (fun _ : ℝ => q' i) fun n _ => W n i) ∧
    IsCoulombGauge F.isFrame u γ θ ∧ IsCoulombPath u γ θ v ∧
    (extendedSection.symm ⇑x).2.2 ≠ 0 ∧ (extendedSection.symm ⇑x').2.2 ≠ 0 ∧
    (∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
      IsFlowLine b lam (N n) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n)) ∧
    ∀ n, ∃ r M, ReplacesTerm b lam J (N n) (y n) atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M

variable {e u} [T2Space Y] [ConnectedSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame he u q) {q' : ℕ → Field Y → Field Y} (hq' : ∀ i, IsTame he u (q' i))
  {a a' : CriticalClass he u q} (hc : ∀ c, a.IsRepresentedBy he u q c ∨
    a'.IsRepresentedBy he u q c → IsNondegenerate he u q c)
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a a' γ) {T : Set (ℝ → Tangent Y)}
  (hr : IsRegularWithin he u q T γ) {R : ℕ → (ℝ → ℝ) → Prop}

include hu hu0 hq hq' hc hγ hr

/-- **Trajectories persist**: a rigid one, and one in dimension two that is cut out by a section. -/
theorem IsReplacedAlong.exists_tendsToPath (h : IsReplacedAlong e u 1 q T γ q' R)
    (hc' : ∀ i c, IsCriticalPoint he u (q' i) c → IsNondegenerate he u (q' i) c)
    (hR : ∀ i ρ, R i ρ → ∀ t, 0 ≤ ρ t) :
    (HasDimensionWithin he u q T γ 1 → ¬ IsConstantModuloGauge (e := e) he u γ →
      ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath he u γ' γ ∧ ∀ᶠ i in atTop,
        (R i fun t => (γ' i t).radius) ∧
          ∃ a b : CriticalClass he u (q' i), IsTrajectory he u (q' i) a b (γ' i)) ∧
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : Y}
      {S : F → BlownUp Y → ℂ}, IsSectionFamily he u p S → S 0 (γ 0) = 0 →
      IsTransverseAt he u q (S 0) T γ → ∀ {κ : ℕ → F}, Tendsto κ atTop (𝓝 0) →
      HasDimensionWithin he u q T γ 2 →
        ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath he u γ' γ ∧ ∀ᶠ i in atTop,
          (R i fun t => (γ' i t).radius) ∧ S (κ i) (γ' i 0) = 0 ∧
            ∃ a b : CriticalClass he u (q' i),
              IsTrajectory he u (q' i) a b (γ' i) := by
  obtain ⟨o, e, rfl, hn, hT, ι, b, lam, J, s₀, N, W, θ, v, x, x', y, h, hs, hW, hθ, hv, hx, hx', hy,
    hM⟩ := h
  exact ⟨fun hd hne => exists_tendsToPath_of_rigid (ε := (0 : ℝ)) h hu hu0 (fun _ => hq) hq' hc hγ
    hs hr hv hθ hx hx' hy hd hne hW hc' hR hM, fun hS h0 ht _ hκ hd =>
      exists_tendsToPath_of_cut (ε := (0 : ℝ)) h hu hu0 (fun _ => hq) hq' hc hγ hs hr hv hθ hx hx'
        hy hd hS h0 ht hκ hW hc' hR hM⟩

/-- **Trajectories near a rigid one, or near one that is cut out, are unique.** -/
theorem IsReplacedAlong.eventually_mem_orbit {s : ℝ} (h : IsReplacedAlong e u s q T γ q' R)
    {γ' : Fin 2 → ℕ → ℝ → BlownUp Y} (hlim : ∀ j, TendsToPath he u (γ' j) γ)
    (hγ' : ∀ j, ∀ᶠ i in atTop, (∃ a b : CriticalClass he u (q' i),
      IsTrajectory he u (q' i) a b (γ' j i)) ∧ (s = 1 ∨ ∀ t, (γ' j i t).radius = 0))
    (hR : ∀ j, ∀ᶠ i in atTop, ∀ τ, R i fun t => (γ' j i (t + τ)).radius) :
    (HasDimensionWithin he u q T γ 1 → ¬ IsConstantModuloGauge (e := e) he u γ →
      ∀ᶠ i in atTop, γ' 1 i ∈ unparametrisedOrbit (e := e) he u (γ' 0 i)) ∧
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : Y}
      {S : F → BlownUp Y → ℂ}, IsSectionFamily he u p S → S 0 (γ 0) = 0 →
      IsTransverseAt he u q (S 0) T γ → ∀ {κ : ℕ → F}, Tendsto κ atTop (𝓝 0) →
      HasDimensionWithin he u q T γ 2 → (∀ j, ∀ᶠ i in atTop, S (κ i) (γ' j i 0) = 0) →
        ∀ᶠ i in atTop, γ' 1 i ∈ gaugeOrbit (e := e) he u (γ' 0 i) := by
  obtain ⟨o, e, rfl, hn, hT, ι, b, lam, J, s₀, N, W, θ, v, x, x', y, h, hs, hW, hθ, hv, hx, hx', hy,
    hM⟩ := h
  obtain ⟨r, M, hM0⟩ := hM 0
  exact ⟨fun hd hne => eventually_mem_unparametrisedOrbit_of_rigid (ε := (0 : ℝ)) h hu hu0
    (fun _ => hq) hq' hc hγ hs hr hv hθ hx hx' hy hd hne hW hM0 hlim hγ' hR, fun hS h0 ht _ hκ hd
      hz => eventually_mem_gaugeOrbit_of_cut (ε := (0 : ℝ)) h hu hu0 (fun _ => hq) hq' hc hγ hs hr
        hv hθ hx hx' hy hd hS h0 ht hκ hW hM hlim hγ' fun j => ((hR j).and (hz j)).mono
          fun i hi => ⟨by simpa only [add_zero] using hi.1 0, hi.2⟩⟩

end MonopoleFloer
