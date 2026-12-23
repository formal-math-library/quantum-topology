/-
One surgery of a bubbling-off solution.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornKappa
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.Discarded
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.StepTopology
import Canon.Lemmas.Riemannian.Surgery.Existence.Step

/-!
# The surgery at the threshold

When the scalar curvature of a bubbling-off solution reaches the threshold `Θ`, the manifold is
cut along necks at the scale `h`, the outer part is capped and the inner one is discarded.  The
discarded part has canonical neighbourhoods everywhere, so its components with finite fundamental
group, or irreducible, are spherical space forms: an irreducible component with infinite
fundamental group survives the surgery.

That the points of scalar curvature `h⁻²` between the two regions lie on good necks is
`Riemannian.Surgery.exists_necks_at_horns`.

* `Riemannian.Surgery.exists_surgeryStep`: the surgery, in the shape that
  `Riemannian.Surgery.canFlowTo_of_propagation_of_surgery` asks for.
* `Riemannian.Surgery.exists_surgeryStep_parameters`: the choice of its parameters in the order of
  `Riemannian.Surgery.canFlowTo_of_blowUp`.
-/

open Set Bundle
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

/-- Canonical neighbourhoods before every time give them at the end of the last stage. -/
private theorem hasCanonicalNeighbourhoods_finish {P : SurgeryParams} {S : Stage.{0}}
    {H : History S} (h : ∀ b, H.CanonicalBefore P b) :
    HasCanonicalNeighbourhoods (S.metric S.finish) P.ε P.C P.r := by
  have hle : S.start ≤ S.finish := by
    obtain ⟨t, ht, -⟩ := S.flow.nontrivial
    exact ht.1.trans ht.2
  have hlt : S.finish < S.finish + 1 := lt_add_one _
  cases H with
  | start S => exact h (S.finish + 1) S.finish (right_mem_Icc.2 hle) hlt
  | surgery H B old => exact (h (S.finish + 1)).2 S.finish (right_mem_Icc.2 hle) hlt

/-- **One surgery.**  For canonical neighbourhoods of good quality and surgery caps of any quality
`δ` there are a neck quality `δ₁` and a ratio `D` of threshold and scale with which the surgery at
the threshold exists, does not hurt the pinching, halves the largest scalar curvature and has the
effect asked by `Riemannian.Extinct.SurgeryEffect`; an irreducible component with infinite
fundamental group is diffeomorphic to a component afterwards. -/
theorem exists_surgeryStep :
    ∃ ε₀ > 0, ∀ ε C : ℝ, 0 < ε → ε ≤ ε₀ → ∀ δ > 0, ∃ δ₁ > 0, ∃ D > 0,
      ∀ {P : SurgeryParams}, P.ε = ε → P.C = C → P.δ = δ → 0 < P.r → 0 < P.h →
        4 * (P.r ^ 2)⁻¹ ≤ (P.h ^ 2)⁻¹ → 4 * (P.h ^ 2)⁻¹ ≤ P.Θ → D * (P.h ^ 2)⁻¹ ≤ P.Θ →
      ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff P → (∀ b, H.CanonicalBefore P b) →
        S.finish < P.T → (∃ x, scal (S.metric S.finish) x = P.Θ) →
        (∀ x z (Y : Set S.space.carrier), scal (S.metric S.finish) x = (P.h ^ 2)⁻¹ →
          scal (S.metric S.finish) z ≤ 2 * (P.r ^ 2)⁻¹ →
          x ∈ closure (connectedComponentIn
            {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z) → IsPreconnected Y →
          (∀ z', scal (S.metric S.finish) z' ≤ 2 * (P.r ^ 2)⁻¹ → Disjoint (closure
            (connectedComponentIn {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z')) Y) →
          (∃ y ∈ Y, P.Θ / 2 ≤ scal (S.metric S.finish) y) → x ∈ closure Y →
          ∃ Q φ, IsNeck (S.metric S.finish) δ₁ Q φ ∧ ∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x) →
        ∃ (X : ClosedThree.{0}) (gB : X.Metric),
          HamiltonIvey.IsPinched gB S.finish ∧ (∀ x, scal gB x ≤ P.Θ / 2) ∧
          Extinct.SurgeryEffect (S.metric S.finish) gB ∧
          (∀ U : TopologicalSpace.Opens S.space.carrier, IsClosed (U : Set S.space.carrier) →
            IsConnected (U : Set S.space.carrier) → Manifold3.IsIrreducible U →
            ∀ q : U, ¬Finite (FundamentalGroup U q) →
            ∃ W : TopologicalSpace.Opens X.carrier, IsClosed (W : Set X.carrier) ∧
              IsConnected (W : Set X.carrier) ∧ Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) ∧
          (IsEmpty X.carrier ∨ ∃ old : OpenPartialHomeomorph X.carrier S.space.carrier,
            ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc S.finish f)),
              G S.finish = gB → IsSurgery P S ⟨X, S.finish, f, G, hG⟩ old) := by
  obtain ⟨εd, hεd, hdisc⟩ := exists_isSphericalSpaceForm_of_discarded.{0}
  obtain ⟨a, b, D, ha, hab, hb, hstep⟩ := exists_surgery_step
  obtain ⟨δt, hδt, htop⟩ := exists_isSphericalSpaceForm_of_capMetric ha hab hb
  refine ⟨εd, hεd, fun ε C hε hεd' δ hδ => ?_⟩
  obtain ⟨δd, hδd, hdiscδ⟩ := hdisc ε C hε hεd'
  obtain ⟨δs, hδs, -, hstepδ⟩ := hstep δ hδ
  set δ' := min δd (min δt (min δs 1))
  have hδ' : 0 < δ' := lt_min hδd (lt_min hδt (lt_min hδs one_pos))
  obtain ⟨δ₁, hδ₁, hcut⟩ := exists_cutting.{0} hδ'
  refine ⟨δ₁, hδ₁, max D 1, lt_max_of_lt_right one_pos, ?_⟩
  intro P hPε hPC hPδ hr hh hrh hhΘ hDΘ S H hH hall hlt hmax hneck
  have hh2 : 0 < (P.h ^ 2)⁻¹ := by positivity
  have hr2 : 0 < (P.r ^ 2)⁻¹ := by positivity
  have hmax' : ∃ x, P.Θ / 2 ≤ scal (S.metric S.finish) x :=
    hmax.imp fun x hx => by linarith
  obtain ⟨N, Q, φ, K, E, hφ, hinj, hK, hE, hKE, hu, hside, hKR, hER, -, hlow⟩ :=
    hcut hδ₁ le_rfl (a := 2 * (P.r ^ 2)⁻¹) (b := P.Θ / 2) (c := (P.h ^ 2)⁻¹) (by linarith)
      (by linarith) (by linarith) hmax' hneck
  have hcn := hasCanonicalNeighbourhoods_finish hall
  have hle : S.start ≤ S.finish := by
    obtain ⟨t, ht, -⟩ := S.flow.nontrivial
    exact ht.1.trans ht.2
  have hpin := hH.isValid.pinched S.finish (right_mem_Icc.2 hle)
  obtain ⟨B, jB, ψ, gB, hB, ⟨C', jC, ψ', hC⟩, hiso, hcap, hpinB, hscalB, hhalf, hsurg⟩ :=
    hstepδ P S δ' Q φ K E hPδ hh (hH.isValid.start_nonneg.trans hle) hpin
      ((mul_le_mul_of_nonneg_right (le_max_left D 1) hh2.le).trans hDΘ) hδ'
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      hφ hinj hK hE hKE hu hside (fun x hx => (hKR x hx).le)
  have hgC := hdiscδ (S.metric S.finish) (min_le_left _ _) (fun i => (hφ i).1) hK hE hKE hu
    (fun i z hz => (hside i z hz).1)
    (fun x hx => hPε ▸ hPC ▸ hcn x (by linarith [hER x hx])) hC
  refine ⟨B, gB, hpinB, hhalf, ⟨hscalB, htop hδ' ((min_le_right _ _).trans (min_le_left _ _))
    (fun i => (hφ i).1) hinj hKE hu hB hC (fun W hW hW' q hq => hgC W hW hW' q (.inl hq))
    hiso hcap⟩, ?_, ?_⟩
  · intro U hU hU' hirr q hq
    have hR : 1 < Real.exp δ'⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hδ')
    have hsh : shell 3 δ'⁻¹ =
        {x : Space 3 | (Real.exp δ'⁻¹)⁻¹ < ‖x‖ ∧ ‖x‖ < Real.exp δ'⁻¹} := by
      ext x; simp [shell, Real.exp_neg]
    rcases exists_diffeomorph_component_of_isCapped hR (hsh ▸ hinj)
      (fun i => hsh ▸ (hφ i).1.contMDiffOn.continuousOn) hKE hu hB hC U hU hU' hirr with
      ⟨⟨e⟩⟩ | h | ⟨W, hW, hW', ⟨e⟩⟩
    · exact (hq (((isSphericalSpaceForm_sphere 3).of_diffeomorph e.symm).finite_fundamentalGroup
        (by norm_num) q)).elim
    · exact h
    · exact (hq (((hgC W hW hW' (e q) (.inr (hirr.transfer_homeomorph e.toHomeomorph))).of_diffeomorph
        e.symm).finite_fundamentalGroup (by norm_num) q)).elim
  rcases K.eq_empty_or_nonempty with hK0 | hK0
  · refine .inl ⟨fun y => ?_⟩
    by_cases hy : y ∈ ⋃ i, ψ i '' Metric.closedBall 0 1
    · obtain ⟨i, -⟩ := mem_iUnion.1 hy
      obtain ⟨z, hz⟩ := exists_norm_eq (Space 3)
        (le_of_lt (show (0 : ℝ) < (1 + Real.exp δ'⁻¹) / 2 by positivity))
      have hR : 1 < Real.exp δ'⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hδ')
      exact (hK0.subset (hB.image_eq.subset (mem_image_of_mem jB
        (hB.apply_notMem hR (a := i) (x := z) (by rw [hz]; linarith)
          (by rw [hz]; linarith))))).elim
    · exact (hK0.subset (hB.image_eq.subset (mem_image_of_mem jB hy))).elim
  · obtain ⟨old, -, -, hold⟩ := hsurg hK0 hmax hlow
    exact .inr ⟨old, hold⟩

/-- **The parameters of a surgery.**  `ε`, `C`, `r`, `δ`, `D = Θ h²` and `h` can be chosen in
this order so that the surgery at the threshold exists, once the solution is non-collapsed below
the radius `1`. -/
theorem exists_surgeryStep_parameters :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ D > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ h ∈ Ioc 0 h₀, ∀ T : ℝ,
      ∀ {S : Stage.{0}} {H : History S}, H.IsBubblingOff ⟨ε, C, r, δ, h, D / h ^ 2, T⟩ →
        (∀ b, H.CanonicalBefore ⟨ε, C, r, δ, h, D / h ^ 2, T⟩ b) → H.IsNoncollapsed κ 1 →
        S.finish < T →
        (∃ x, scal (S.metric S.finish) x = D / h ^ 2) →
        ∃ (X : ClosedThree.{0}) (gB : X.Metric),
          HamiltonIvey.IsPinched gB S.finish ∧ (∀ x, scal gB x ≤ D / h ^ 2 / 2) ∧
          Extinct.SurgeryEffect (S.metric S.finish) gB ∧
          (∀ U : TopologicalSpace.Opens S.space.carrier, IsClosed (U : Set S.space.carrier) →
            IsConnected (U : Set S.space.carrier) → Manifold3.IsIrreducible U →
            ∀ q : U, ¬Finite (FundamentalGroup U q) →
            ∃ W : TopologicalSpace.Opens X.carrier, IsClosed (W : Set X.carrier) ∧
              IsConnected (W : Set X.carrier) ∧ Nonempty (U ≃ₘ⟮𝓡 3, 𝓡 3⟯ W)) ∧
          (IsEmpty X.carrier ∨ ∃ old : OpenPartialHomeomorph X.carrier S.space.carrier,
            ∀ (f : ℝ) (G : ℝ → X.Metric) (hG : IsRicciFlowOn G (Icc S.finish f)),
              G S.finish = gB →
                IsSurgery ⟨ε, C, r, δ, h, D / h ^ 2, T⟩ S ⟨X, S.finish, f, G, hG⟩ old) := by
  obtain ⟨ε₁, hε₁, hneck⟩ := exists_necks_at_horns.{0}
  obtain ⟨ε₂, hε₂, hstep⟩ := exists_surgeryStep
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε κ hκ C hC => ?_⟩
  obtain ⟨r₀, hr₀, hneck⟩ := hneck ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ κ hκ C hC
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨δ₀, hδ₀, hneck⟩ := hneck r hr
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨δ₁, hδ₁, D₁, hD₁, hstep⟩ := hstep ε C hε.1 (hε.2.trans (min_le_right _ _)) δ hδ.1
  obtain ⟨D₂, hD₂, h₀, hh₀, hneck⟩ := hneck δ hδ δ₁ hδ₁
  refine ⟨max (max D₁ D₂) 4, lt_max_of_lt_right four_pos, min h₀ (r / 2),
    lt_min hh₀ (half_pos hr.1), fun h hh T S H hH hall hnc hlt hmax => ?_⟩
  have hh2 : 0 < (h ^ 2)⁻¹ := inv_pos.2 (pow_pos hh.1 2)
  have hD : ∀ D' ≤ max (max D₁ D₂) 4, D' * (h ^ 2)⁻¹ ≤ max (max D₁ D₂) 4 / h ^ 2 :=
    fun D' hD' => by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hD' hh2.le
  have hrh : 4 * (r ^ 2)⁻¹ ≤ (h ^ 2)⁻¹ := by
    have h1 := pow_le_pow_left₀ hh.1.le (hh.2.trans (min_le_right _ _)) 2
    have h2 : 4 * (r ^ 2)⁻¹ = ((r / 2) ^ 2)⁻¹ := by field_simp; ring
    rw [h2]
    exact inv_anti₀ (pow_pos hh.1 2) h1
  exact hstep (P := ⟨ε, C, r, δ, h, max (max D₁ D₂) 4 / h ^ 2, T⟩) rfl rfl rfl hr.1 hh.1 hrh
    (hD 4 (le_max_right _ _)) (hD D₁ ((le_max_left _ _).trans (le_max_left _ _))) hH hall hlt hmax
    (hneck ⟨ε, C, r, δ, h, max (max D₁ D₂) 4 / h ^ 2, T⟩ rfl rfl rfl rfl hh.1
      (hh.2.trans (min_le_left _ _)) (hD D₂ ((le_max_right _ _).trans (le_max_left _ _)))
      hH hall hnc hlt hmax)

end Riemannian.Surgery

end
