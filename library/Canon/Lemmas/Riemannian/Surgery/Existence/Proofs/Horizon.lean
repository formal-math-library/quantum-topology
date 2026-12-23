/-
Ricci flows with surgery up to every horizon: the choice of the parameters.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.HornData
import Canon.Lemmas.Riemannian.Surgery.Entropy.Noncollapsing
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.Induction
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.SurgeryStep
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.OfSequences
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.SurgeryStart
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction
import Canon.Riemannian.RicciFlow.Proofs

/-!
# Ricci flows with surgery up to every horizon

From a normalised metric flows with surgery run up to each horizon `T`. The parameters are chosen
in this order: `ε` universal; the constant of non-collapsing `κ` from the entropy of the initial
metric at the scales up to `2 T + 1` and the gain of entropy on horns; `C` from `κ`; `r`; the
quality `δ` of the surgery necks; the factor `D` of the threshold; last the scale `h` of the
necks, with `Θ = D / h²`, so small that the entropy lost at all surgeries is less than `1`.

One analytic input is a hypothesis: canonical neighbourhoods at the points of blow-up sequences
(`hcore`).

* `Riemannian.Surgery.exists_parameters`: the choice, for any input at the threshold in the order
  `ε`; `κ`, `C`; `r`; `δ`; `D`, `h`.
* `Riemannian.Surgery.canFlowTo_of_blowUp`: flows with surgery up to `T`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

/-- **The choice of the parameters.** Let `Step κ P` be what is wanted at the threshold, with the
order of constants `ε`; `κ`, `C`; `r`; `δ`; `D`, `h`. Every small `ε` serves all normalised metrics
and horizons: for these there are `μ`, `ν`, `κ`, `C`, `r` such that for arbitrarily small `δ` and
then arbitrarily small `h` the hypotheses of
`Riemannian.Surgery.induction_of_propagation_of_surgery`
on canonical neighbourhoods hold for the solutions whose first stage has entropy at least `μ`,
these solutions are `κ`-noncollapsed below the radius `1` with entropy at least `ν` at all times
and the scales up to `T`, and `Step κ P` holds. -/
theorem exists_parameters
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ Q : BlowUpSequence.{0} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((Q.S k).metric (Q.S k).finish) (ε / 2) C' (Q.x k))
    {Step : ℝ → SurgeryParams → Prop}
    (hstep : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∃ D > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h ∈ Ioc 0 h₀, ∀ T : ℝ,
        Step κ ⟨ε, C, r, δ, h, D / h ^ 2, T⟩) :
    ∃ ε₀ ∈ Ioc (0 : ℝ) 2, ∀ ε ∈ Ioc 0 ε₀,
      ∀ {A : ClosedThree.{0}} {g : A.Metric}, (∀ x, curvatureNorm g x ≤ 1) → ∀ {T : ℝ}, 0 < T →
    ∃ μ ν κ C r : ℝ, 0 < κ ∧ 2 < C ∧ 0 < r ∧
      (∀ (f : ℝ) (G : ℝ → A.Metric) (hG : IsRicciFlowOn G (Icc 0 f)), G 0 = g →
        ∀ τ ∈ Ioc 0 (2 * T + 1), Stage.EntropyGe ⟨A, 0, f, G, hG⟩ 0 τ μ) ∧
      HasCanonicalNeighbourhoods g (3 / 4 * ε) (C - 1) (3 / 2 * r) ∧
      ∀ δmax > (0 : ℝ), ∃ δ ∈ Ioc 0 δmax, ∃ D > (0 : ℝ), ∀ hmax > (0 : ℝ), ∃ h ∈ Ioc 0 hmax,
      ∃ P : SurgeryParams, P = ⟨ε, C, r, δ, h, D / h ^ 2, T⟩ ∧
        2 * (P.r ^ 2)⁻¹ ≤ P.Θ ∧ Real.exp 4 ≤ P.Θ ∧ (∀ x, Global.scal g x ≤ P.Θ / 2) ∧
        (∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P →
          (∀ τ ∈ Ioc 0 (2 * T + 1), H.first.EntropyGe 0 τ μ) →
          ∀ b ∈ Ioc S.start S.finish, H.CanonicalBefore P b →
            H.IsNoncollapsed κ 1 ∧
            (H.ForallTimes fun A s => ∀ τ ∈ Ioc 0 T, A.EntropyGe s τ ν) ∧
            HasCanonicalNeighbourhoods (S.metric b) (ε / 2) (C - 2) (2 * r)) ∧
        (∀ {S B : Stage.{0}} {old : OpenPartialHomeomorph B.space.carrier S.space.carrier},
          IsSurgery P S B old → S.IsValid P → B.IsValid P →
          HasCanonicalNeighbourhoods (S.metric S.finish) (ε / 2) (C - 2) (2 * r) →
            HasCanonicalNeighbourhoods (B.metric B.start) (3 / 4 * ε) (C - 1) (3 / 2 * r)) ∧
        Step κ P := by
  obtain ⟨e₁, he₁, hhorn⟩ := exists_hornData.{0}
  obtain ⟨e₂, he₂, hprop⟩ := exists_hasCanonicalNeighbourhoods_of_sequences hcore
  obtain ⟨e₃, he₃, hstart⟩ := exists_canonicalNeighbourhoods_start
  obtain ⟨e₄, he₄, hstep⟩ := hstep
  refine ⟨min (min (min e₁ e₂) (min e₃ e₄)) 2, ⟨by positivity, min_le_right _ _⟩,
    fun ε hε A g hg T hT => ?_⟩
  -- `ε`, the gain on horns, the entropy of the metric and `κ`
  obtain ⟨hε0, hle₁, hle₂, hle₃, hle₄⟩ : 0 < ε ∧ ε ≤ e₁ ∧ ε ≤ e₂ ∧ ε ≤ e₃ ∧ ε ≤ e₄ := by
    have h := hε.2
    simp only [le_min_iff] at h
    exact ⟨hε.1, h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2⟩
  obtain ⟨Cg, hhorn⟩ := hhorn ε ⟨hε0, hle₁⟩
  obtain ⟨μ, -, hμ⟩ := Stage.exists_entropyGe A g (2 * T + 1)
  obtain ⟨κ, hκ, ν, hkappa⟩ := History.exists_isNoncollapsed_entropyGe.{0} μ Cg
  -- `C`
  obtain ⟨C₂, hC₂, hprop⟩ := hprop ε ⟨hε0, hle₂⟩ κ hκ T hT
  obtain ⟨Cc, hstart⟩ := hstart ε ⟨hε0, hle₃⟩
  obtain ⟨C, hC₂', hCc⟩ : ∃ C, C₂ ≤ C - 2 ∧ Cc ≤ C - 2 :=
    ⟨max C₂ Cc + 2, by simp, by simp⟩
  obtain ⟨r₂, hr₂, hprop⟩ := hprop C (by linarith)
  -- `r`
  obtain ⟨r₄, hr₄, hstep⟩ := hstep ε ⟨hε0, hle₄⟩ κ hκ C (by linarith)
  obtain ⟨r, hr0, hr₂', hr₄', hr6⟩ : ∃ r > (0 : ℝ), r ≤ r₂ ∧ r ≤ r₄ ∧ r ≤ 1 / 6 :=
    ⟨min (min r₂ r₄) (1 / 6), by positivity, by simp, by simp, by simp⟩
  have hscal : ∀ x, Global.scal g x ≤ 9 := fun x =>
    (le_abs_self _).trans ((Global.abs_scal_le g x).trans (by norm_num; linarith [hg x]))
  refine ⟨μ, ν, κ, C, r, hκ, by linarith, hr0, hμ, fun x hx => absurd hx ?_,
    fun δmax hδmax => ?_⟩
  · have h16 : 16 ≤ ((3 / 2 * r) ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]
      calc (3 / 2 * r) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = (16 : ℝ)⁻¹ := by norm_num
    linarith [hscal x]
  -- `δ`
  obtain ⟨Λ, ρ, R₀, δ₁, h₁, hρ, hρ3, hR₀, hδ₁, hh₁, hhorn⟩ := hhorn C (by linarith) r hr0
  obtain ⟨δ₂, hδ₂, h₂, hh₂, hprop⟩ := hprop r ⟨hr0, hr₂'⟩
  obtain ⟨δ₃, hδ₃, h₃, hh₃, hstart⟩ := hstart (C - 2) (C - 1) hCc (by linarith) r hr0
  obtain ⟨δ₄, hδ₄, hstep⟩ := hstep r ⟨hr0, hr₄'⟩
  obtain ⟨δ, hδ0, hd₀, hd₁, hd₂, hd₃, hd₄⟩ :
      ∃ δ > (0 : ℝ), δ ≤ δmax ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ :=
    ⟨min δmax (min (min δ₁ δ₂) (min δ₃ δ₄)), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  -- `D`, then `h`
  obtain ⟨D, hD, h₄, hh₄, hstep⟩ := hstep δ ⟨hδ0, hd₄⟩
  obtain ⟨h₅, hh₅, hkappa⟩ := hkappa (2 * T + 1) Λ ρ R₀ T D hρ hρ3 hR₀
  refine ⟨δ, ⟨hδ0, hd₀⟩, D, hD, fun hmax hhmax => ?_⟩
  set K := 2 * (r ^ 2)⁻¹ + 18 + Real.exp 4
  have hK : 0 < K := by positivity
  obtain ⟨h, hh0, hle0, hle1, hle2, hle3, hle4, hle5, hle6, hle7⟩ : ∃ h > (0 : ℝ), h ≤ hmax ∧
      h ≤ h₁ ∧ h ≤ h₂ ∧ h ≤ h₃ ∧ h ≤ h₄ ∧ h ≤ h₅ ∧ h ≤ 1 ∧ h ≤ D / K :=
    ⟨min hmax (min (min (min h₁ h₂) (min h₃ h₄)) (min h₅ (min 1 (D / K)))), by positivity,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hΘK : K ≤ D / h ^ 2 := by
    rw [le_div_iff₀ (pow_pos hh0 2), mul_comm, ← le_div_iff₀ hK]
    exact (pow_le_of_le_one hh0.le hle6 two_ne_zero).trans hle7
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have he4 := Real.exp_pos 4
  refine ⟨h, ⟨hh0, hle0⟩, _, rfl, by simp only; linarith, by simp only; linarith,
    fun x => by simp only; linarith [hscal x], fun {S H} hH hp b hb hCN => ?_,
    hstart _ hδ0 hd₃ hh0 hle3, hstep h ⟨hh0, hle4⟩ T⟩
  -- non-collapsing below the radius `1`, then propagation
  obtain ⟨hnc, hent⟩ := hkappa hh0 hle5 le_rfl (by simp only; linarith) le_rfl
    (fun A B old hs hA hB hCNA hCNB τ hτ =>
      hhorn _ rfl rfl rfl hδ0 hd₁ hh0 hle1 A B old hs hA hB hCNA hCNB τ hτ.1)
    hH hCN hb.1 hp
  have hnc := hnc 1 (by linarith)
  exact ⟨hnc, hent.imp fun A s hs τ hτ => hs τ ⟨hτ.1, by linarith [hτ.2]⟩,
    (hprop _ rfl rfl rfl le_rfl hδ0 hd₂ hh0 hle2 (hH.truncate hb)
    (History.ForallTimes.truncate hnc (fun _ _ _ h => h) hb)
    (History.ForallTimes.truncate hCN (fun _ _ _ h => h) hb)).mono
    le_rfl hC₂' (by linarith) le_rfl⟩

/-- **Flows with surgery up to every horizon.** -/
theorem canFlowTo_of_blowUp
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ Q : BlowUpSequence.{0} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((Q.S k).metric (Q.S k).finish) (ε / 2) C' (Q.x k))
    {A : ClosedThree.{0}} {g : A.Metric} (hg : ∀ x, curvatureNorm g x ≤ 1) {T : ℝ} (hT : 0 < T) :
    Extinct.CanFlowTo T A g 0 := by
  obtain ⟨ε, ⟨hε0, hε2⟩, hchoice⟩ :=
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
  obtain ⟨μ, ν, κ, C, r, -, hC, hr0, hμ, hgcn, hparam⟩ := hchoice ε ⟨hε0, le_rfl⟩ hg hT
  obtain ⟨δ, -, D, -, hparam⟩ := hparam 1 one_pos
  obtain ⟨h, -, _, rfl, hΘ, -, hgΘ, hprop, hstart', hstep⟩ := hparam 1 one_pos
  refine canFlowTo_of_propagation_of_surgery (P := ⟨ε, C, r, δ, h, D / h ^ 2, T⟩)
    (fun X => ricciFlow_shortTime_proved 3 X.carrier) hT hε2 (by simp only; linarith) hr0 hΘ
    (p := fun S => ∀ τ ∈ Ioc 0 (2 * T + 1), S.EntropyGe 0 τ μ)
    (by linarith) (by linarith) (by linarith) (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith) (fun hH hp b hb hCN => (hprop hH hp b hb hCN).2.2) hstart' ?_ hg hgΘ
    hgcn fun f G hG h0 => hμ f G hG h0
  intro S H hH hp hCN hlt hx
  obtain ⟨X, gB, hpin, hhalf, heff, -, hold⟩ :=
    hstep hH hCN (hprop hH hp S.finish ⟨S.start_lt_finish, le_rfl⟩ (hCN _)).1 hlt hx
  exact ⟨X, gB, hpin, hhalf, heff, hold⟩

end Riemannian.Surgery

end
