/-
The solutions to every horizon that the long-time argument takes.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.InitialStage
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.HornSupply
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.SolutionBase
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.Horizon
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# Solutions to every horizon with the manifold in them

Let `M` be a closed orientable irreducible three-manifold with infinite fundamental group.  A
multiple of a metric with `R ≥ -6` is run by Ricci flow with surgery.  A surgery leaves a component
diffeomorphic to `M`, so the flow never becomes extinct and reaches every horizon.

* `Geometrisation.exists_horizon_solutions`: the hypothesis on existence of
  `Geometrisation.supply_of_estimates`, from the input of
  `Riemannian.Surgery.canFlowTo_of_blowUp`.
-/

open Bundle Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

open Coord (Space)

/-- A manifold with infinite fundamental group embedded as an irreducible component embeds into
what surgeries leave of it. -/
private theorem exists_embedding_of_component {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    (hirr : Manifold3.IsIrreducible M) (x : M) (hinf : Infinite (FundamentalGroup M x))
    {A X : ClosedThree.{0}} {e : M → A.carrier} (he : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hinj : Injective e) (hd : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) e y))
    (hstep : ∀ U : TopologicalSpace.Opens A.carrier, IsClosed (U : Set A.carrier) →
      IsConnected (U : Set A.carrier) → Manifold3.IsIrreducible U →
      ∀ q : U, ¬Finite (FundamentalGroup U q) →
      ∃ W : TopologicalSpace.Opens X.carrier, IsClosed (W : Set X.carrier) ∧
        IsConnected (W : Set X.carrier) ∧ Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) :
    ∃ e' : M → X.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e' ∧ Injective e' ∧
      ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) e' y) := by
  have hbij : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) e y) := fun y => by
    let L : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) e y
    exact ⟨hd y, LinearMap.surjective_of_injective (f := L.toLinearMap) (hd y)⟩
  have hemb : Topology.IsOpenEmbedding e := .of_continuous_injective_isOpenMap he.continuous hinj
    (Manifold.isOpenMap_of_bijective_mfderiv (he.of_le (by simp)) hbij)
  let U : TopologicalSpace.Opens A.carrier := ⟨range e, hemb.isOpen_range⟩
  let h : M ≃ₜ U := hemb.isEmbedding.toHomeomorph
  have hq : ¬Finite (FundamentalGroup U (h x)) := fun _ =>
    hinf.not_finite (Finite.of_injective _ (FundamentalGroup.map_homeomorph_bijective h x).1)
  obtain ⟨W, -, -, ⟨Φ⟩⟩ := hstep U (isCompact_range he.continuous).isClosed
    (isConnected_range he.continuous) (hirr.transfer_homeomorph h) (h x) hq
  -- `e` read as a map onto the component
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (h : M → U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 he
  have hdiff : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) (h : M → U) y) := fun y => by
    have h1 := mfderiv_comp y (contMDiff_subtype_val.mdifferentiable (n := (∞ : ℕ∞ω)) (by simp) _)
      (hsm.mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    have := hd y
    rwa [show e = Subtype.val ∘ (h : M → U) from rfl, h1] at this
  have hΦh : ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ ∘ h) := Φ.contMDiff.comp hsm
  refine ⟨Subtype.val ∘ (Φ ∘ h), contMDiff_subtype_val.comp hΦh,
    Subtype.val_injective.comp (Φ.injective.comp h.injective), fun y => ?_⟩
  rw [mfderiv_comp y (contMDiff_subtype_val.mdifferentiable (n := (∞ : ℕ∞ω)) (by simp) _)
    (hΦh.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val,
    mfderiv_comp y (Φ.mdifferentiable (by simp) _) (hsm.mdifferentiableAt (by simp))]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) (h y)).injective.comp (hdiff y)

/-- **Solutions to every horizon.** Given canonical neighbourhoods at the points of blow-up
sequences (`hcore`), for every small `ε` there is `C₀` such that from a multiple of every metric
with `R ≥ -6` on a closed orientable irreducible three-manifold with infinite fundamental group
solutions on every horizon exist, of arbitrarily small quality and scale of surgery, with caps of
non-negative scalar curvature and with the manifold embedded at all times. -/
theorem exists_horizon_solutions
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ Q : BlowUpSequence.{0} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((Q.S k).metric (Q.S k).finish) (ε / 2) C' (Q.x k)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ C₀ : ℝ,
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M],
      Manifold.IsOrientableB (𝓡 3) M → Manifold3.IsIrreducible M →
      ∀ x : M, Infinite (FundamentalGroup M x) →
      ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x),
      (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∃ d > 0, ∀ _k : ℕ, ∀ T > 0, ∃ D : HorizonData, ∀ δ > 0, ∃ δ₁ ∈ Ioc 0 δ, ∃ E : ℝ, ∀ h > 0,
      ∃ (P : SurgeryParams) (S : Stage.{0}) (H : History S),
        P.δ = δ₁ ∧ 0 < P.h ∧ P.h ≤ h ∧ S.finish = T ∧ H.IsBubblingOff P ∧
        H.CapsNonneg ∧ H.first.HasScalBound d 0 ∧
        H.first.volume 0 * (4 * d) ^ (-(3 : ℝ) / 2) ≤
          (Riemannian.volumeMeasure g₀).real univ ∧
        IsHorizonSolution ε C₀ D E P S H ∧
        H.ForallTimes fun A _ => ∃ e : M → A.space.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          Injective e ∧ ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) e x) := by
  obtain ⟨ε₁, hε₁, hchoice⟩ :=
    exists_parameters hcore (Step := fun κ P =>
      ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → (∀ b, H.CanonicalBefore P b) →
        H.IsNoncollapsed κ 1 → S.finish < P.T → (∃ x, Global.scal (S.metric S.finish) x = P.Θ) →
        ∃ (X : ClosedThree.{0}) (gB : X.Metric),
          HamiltonIvey.IsPinched gB S.finish ∧ (∀ x, Global.scal gB x ≤ P.Θ / 2) ∧
          Extinct.SurgeryEffect (S.metric S.finish) gB ∧
          (∀ U : TopologicalSpace.Opens S.space.carrier, IsClosed (U : Set S.space.carrier) →
            IsConnected (U : Set S.space.carrier) → Manifold3.IsIrreducible U →
            ∀ q : U, ¬Finite (FundamentalGroup U q) →
            ∃ W : TopologicalSpace.Opens X.carrier, IsClosed (W : Set X.carrier) ∧
              IsConnected (W : Set X.carrier) ∧ Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) ∧
          (IsEmpty X.carrier ∨ ∃ old : OpenPartialHomeomorph X.carrier S.space.carrier,
            ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc S.finish f)),
              G S.finish = gB → IsSurgery P S ⟨X, S.finish, f, G, hG⟩ old))
      exists_surgeryStep_parameters
  obtain ⟨ε₂, hε₂, hhorn⟩ := exists_hasHornCoordinates.{0}
  obtain ⟨δc, hδc, c, hc, hcap⟩ := exists_le_scal_surgeryCap.{0} 1
  refine ⟨min ε₁ ε₂, lt_min hε₁.1 hε₂, fun ε hε => ?_⟩
  obtain ⟨hε0, hle⟩ := hε
  obtain ⟨Cg, hhorn⟩ := hhorn ε ⟨hε0, hle.trans (min_le_right _ _)⟩
  refine ⟨Cg, fun {M} => ?_⟩
  intro _ _ _ _ _ _ _ _ hor hirr x hinf g₀ h6
  obtain ⟨d, hd, -, A, g, e, he, heinj, hed, hg, hinit⟩ := exists_initial_stage hor g₀ h6 1
  refine ⟨d, hd, fun _ T hT => ?_⟩
  obtain ⟨μ, ν, κ, C, r, hκ, hC, hr0, hμ, hgcn, hparam⟩ :=
    hchoice ε ⟨hε0, hle.trans (min_le_left _ _)⟩ hg hT
  obtain ⟨Λ, ρ, R₀, δh, hh, hρ, hρ3, hR₀, hδh, hhh, hhorn⟩ := hhorn C r hr0
  refine ⟨⟨T, C, r, κ, 1, ν, Λ, ρ, R₀, hT, by linarith, hr0, hκ, one_pos, hρ, hρ3, hR₀⟩,
    fun δ hδ => ?_⟩
  obtain ⟨δ', ⟨hδ'0, hδ'le⟩, D, -, hparam⟩ := hparam (min δ (min δh δc)) (by positivity)
  obtain ⟨hδ'1, hδ'2, hδ'3⟩ : δ' ≤ δ ∧ δ' ≤ δh ∧ δ' ≤ δc := by
    simpa only [le_min_iff] using hδ'le
  refine ⟨δ', ⟨hδ'0, hδ'1⟩, D, fun hmax hhmax => ?_⟩
  obtain ⟨h, ⟨hh0, hhle⟩, _, rfl, hΘ, he4, hgΘ, hprop, hstart, hstep⟩ :=
    hparam (min hmax hh) (lt_min hhmax hhh)
  set P : SurgeryParams := ⟨ε, C, r, δ', h, D / h ^ 2, T⟩ with hP
  refine
    (exists_history_of_propagation_of_surgery (P := P)
      (fun X => ricciFlow_shortTime_proved 3 X.carrier) hT (hle.trans ((min_le_left _ _).trans
        hε₁.2)) (by simp only [hP]; linarith) hr0 hΘ
      (p := fun _ H => H.CapsNonneg ∧ H.first.HasScalBound d 0 ∧
        H.first.volume 0 * (4 * d) ^ (-(3 : ℝ) / 2) ≤ (Riemannian.volumeMeasure g₀).real univ ∧
        (∀ τ ∈ Ioc 0 (2 * T + 1), H.first.EntropyGe 0 τ μ) ∧
        H.ForallTimes fun A _ => ∃ e : M → A.space.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          Injective e ∧ ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) e x))
      (by linarith) (by linarith) (by linarith) (by simp only [hP]; linarith)
      (by simp only [hP]; linarith) (by simp only [hP]; linarith)
      (fun hH hp b hb hCN => (hprop hH hp.2.2.2.1 b hb hCN).2.2) hstart ?_ hg hgΘ hgcn
      fun f G hG h0 => ⟨trivial, (hinit f G hG h0).1, (hinit f G hG h0).2, hμ f G hG h0,
        fun _ _ => ⟨e, he, heinj, hed⟩⟩).elim
      fun S ⟨H, hfin, hH, hcan, hcaps, hscal, hvol, hμH, hemb⟩ => ?_
  rotate_left
  · obtain ⟨hnc, hent, -⟩ := hprop hH hμH S.finish ⟨S.start_lt_finish, le_rfl⟩ (hcan _)
    exact ⟨P, S, H, rfl, hh0, hhle.trans (min_le_left _ _), hfin, hH, hcaps, hscal, hvol,
      ⟨le_rfl, by simp only [hP]; linarith, le_rfl, le_rfl, le_rfl, he4, le_rfl,
        hhorn P rfl rfl rfl hδ'0 hδ'2 hh0 (hhle.trans (min_le_right _ _)) _, hcan, hnc, hent⟩,
      hemb⟩
  -- the surgery keeps the caps and the manifold
  intro S H hH hp hCN hlt hx
  obtain ⟨hcaps, hscal, hvol, hμH, hemb⟩ := hp
  obtain ⟨X, gB, hpin, hhalf, -, hkeep, hold⟩ :=
    hstep hH hCN (hprop hH hμH S.finish ⟨S.start_lt_finish, le_rfl⟩ (hCN _)).1 hlt hx
  obtain ⟨eS, heS, heSinj, heSd⟩ :=
    History.ForallTimes.last hemb (right_mem_Icc.2 S.start_lt_finish.le)
  obtain ⟨e', he', he'inj, he'd⟩ :=
    exists_embedding_of_component hirr x hinf heS heSinj heSd hkeep
  obtain hX | ⟨old, hold⟩ := hold
  · exact (hX.false (e' x)).elim
  refine ⟨X, gB, hpin, hhalf, old, fun f G hG hG0 => ?_⟩
  have hs := hold f G hG hG0
  refine ⟨hs, ⟨hcaps, fun y hy => ?_⟩, hscal, hvol, hμH, hemb, fun _ _ => ⟨e', he', he'inj, he'd⟩⟩
  obtain ⟨Q, ψ, φ, hQ, -, hψ, ⟨z, hz, rfl⟩, -, -, -⟩ := hs.exists_cap y hy
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  exact (mul_pos hc hQ0).le.trans (hcap _ hψ hδ'0 hδ'3 hQ0 z hz)

end Geometrisation

end
