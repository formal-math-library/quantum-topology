/-
Pairs whose spinor has the phase of a section with the zeros of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle
import Canon.Lemmas.SeibergWitten.LargeField.NearbySections
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# The phase of a section with the zeros of a generator

A generator `[y, k]` of the Floer complex of a Heegaard diagram is seen from the phase of the spinor
off the lines of its points and the short orbit. So a pair whose spinor has there the phase of a
section with these zeros is near the generator.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_hasLabel`
-/

open Complex EmbeddedContact Filter HeegaardFloer Manifold MeasureTheory Metric Set
open SymmetricProductSpace Topology
open SeibergWitten.Cylinder (norm_spinorSMul_eq)
open SeibergWitten.LargeField (alphaPart alphaPath)
open SeibergWitten.VortexSurface (contDiff_spinorSMul imQ_mul_spinorSMul)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A section with one zero on a disc, at the centre and of order `m`, is the power `m` of the
coordinate times a section without zeros. -/
private theorem exists_eq_spinorSMul {v n : ℂ → Fin 3 → ℝ} {σ : ℂ → ℍ[ℝ]} {m : ℕ}
    (hv : ContinuousOn v (closedBall 0 1)) (hn : ContinuousOn n (closedBall 0 1))
    (hn1 : ∀ ζ, n ζ ⬝ᵥ n ζ = 1) (hσ : ContinuousOn σ (closedBall 0 1))
    (hσv : ∀ ζ ∈ closedBall (0 : ℂ) 1, imQ (v ζ) * σ ζ = σ ζ * imQ (n ζ))
    (hσ0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ζ ≠ 0 → σ ζ ≠ 0) {f₀ : ℂ → ℍ[ℝ]} (hf₀ : ContinuousAt f₀ 0)
    (h0 : f₀ 0 ≠ 0) (h : ∀ᶠ ζ in 𝓝 0, σ ζ = spinorSMul (n ζ) (ζ ^ m) (f₀ ζ)) :
    ∃ f : ℂ → ℍ[ℝ], ContinuousOn f (closedBall 0 1) ∧ ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0 ∧
      imQ (v ζ) * f ζ = f ζ * imQ (n ζ) ∧ σ ζ = spinorSMul (n ζ) (ζ ^ m) (f ζ) := by
  have hinv (ζ w z : ℂ) (hwz : w * z = 1) (φ : ℍ[ℝ]) :
      spinorSMul (n ζ) z (spinorSMul (n ζ) w φ) = φ := by
    rw [spinorSMul_spinorSMul (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 ζ), hwz]
    simp [spinorSMul]
  let f : ℂ → ℍ[ℝ] := Function.update (fun ζ => spinorSMul (n ζ) (ζ ^ m)⁻¹ (σ ζ)) 0 (f₀ 0)
  have hf1 (ζ : ℂ) (hζ : ζ ≠ 0) : f ζ = spinorSMul (n ζ) (ζ ^ m)⁻¹ (σ ζ) :=
    Function.update_of_ne hζ _ _
  have hf0 : ContinuousAt f 0 := hf₀.congr <| h.mono fun ζ hζ => by
    by_cases h1 : ζ = 0
    · simp [f, h1]
    · rw [hf1 ζ h1, hζ, hinv _ _ _ (mul_inv_cancel₀ (pow_ne_zero _ h1))]
  have hσf (ζ : ℂ) : σ ζ = spinorSMul (n ζ) (ζ ^ m) (f ζ) := by
    by_cases h1 : ζ = 0
    · simpa [f, h1] using h.self_of_nhds
    · rw [hf1 ζ h1, hinv _ _ _ (inv_mul_cancel₀ (pow_ne_zero _ h1))]
  have hfv (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) (h1 : ζ ≠ 0) :
      imQ (v ζ) * f ζ = f ζ * imQ (n ζ) := by
    rw [hf1 ζ h1]
    exact imQ_mul_spinorSMul (hσv ζ hζ) _
  have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 0 := closedBall_mem_nhds _ one_pos
  refine ⟨f, fun ζ hζ => ?_, fun ζ hζ => ⟨fun h2 => ?_, ?_, hσf ζ⟩⟩
  · by_cases h1 : ζ = 0
    · subst h1
      exact hf0.continuousWithinAt
    · refine (continuousWithinAt_update_of_ne h1).2 ?_
      exact contDiff_spinorSMul.continuous.continuousAt.comp_continuousWithinAt
        ((hn ζ hζ).prodMk (((continuous_pow m).continuousAt.inv₀
          (pow_ne_zero _ h1)).continuousWithinAt.prodMk (hσ ζ hζ)))
  · by_cases h1 : ζ = 0
    · exact h0 (by simpa [f, h1] using h2)
    · exact hσ0 ζ hζ h1 (by simp [hσf ζ, h2, spinorSMul])
  · by_cases h1 : ζ = 0
    · subst h1
      have h3 : Continuous imQ := imQCLM.continuous
      exact tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0)
        (((h3.continuousAt.comp (hv.continuousAt hball)).mul hf0).mono_left nhdsWithin_le_nhds)
        ((hf0.mul (h3.continuousAt.comp (hn.continuousAt hball))).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [mem_nhdsWithin_of_mem_nhds hball, self_mem_nhdsWithin] using hfv)
    · exact hfv ζ hζ h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {y : SymmetricProductSpace S g} {k : ℕ}
  {σ : M → ℍ[ℝ]} {n : M → Fin 3 → ℝ}

/-- **Stationary pairs with the phase of a section** are near its generator. -/
theorem PlugField.IsVariant.exists_hasLabel (hD : IsPlugDiagram a b c T)
    (h : F.IsVariant A G E μ) (hε : F.IsFine ε)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : F.IsLabelSection G n y k σ) : ∃ δ > 0, ∀ x, ∀ q ∈ MonopoleFloer.gaugeGroup M,
      MonopoleFloer.IsSmoothField x → (∀ z ∈ F.screen, δ ≤ ‖σ z‖ →
        ‖spinorSMul (n z) (q z) (x.2 z) - ‖σ z‖⁻¹ • σ z‖ ≤ 1 / 32) → F.HasLabel n ε y k x := by
  have hyX (p : S) (hp : p ∈ points y) := mem_circleSet_of_mem_points hy hp
  have hscreen (z : M) (hz : z ∈ F.screen) := h.eventually_eq (F.screen_subset_middle hD.lt hz)
  have hσc (z : M) (hz : z ∈ F.screen) : ContinuousAt σ z :=
    hσ.continuousAt z fun h1 => by simpa [h1] using (hscreen z hz).self_of_nhds.2.2.2
  have hσ0 (z : M) (hz : z ∈ F.screen) (h0 : F.winding z ≠ 0)
      (hz' : ∀ p ∈ points y, ∀ t ∈ Ioo 1 2, z ≠ F.page (p, t)) : σ z ≠ 0 := fun h1 => by
    obtain h2 | ⟨p, hp, t, ht, h2⟩ := hσ.winding_eq_zero_or z hz h1
    exacts [h0 h2, hz' p hp t ht h2]
  obtain ⟨δ, hδ, hK⟩ := (hε.isCompact_screen_inter hyX).exists_forall_le' (f := fun z => ‖σ z‖)
    (fun z hz => (hσc z hz.1).norm.continuousWithinAt) (a := 0) fun z hz =>
      norm_pos_iff.2 (hσ0 z hz.1 (fun h1 => hε.pos.not_ge (by simpa [h1] using hz.2.1))
        fun p hp t ht => hz.2.2 p hp p ⟨_, mem_ball_self hε.pos,
          (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩ t ht)
  refine ⟨δ, hδ, fun x q hq _ hx P m s hPF hPn hP hPx => ?_⟩
  have hn1 (z : M) : n z ⬝ᵥ n z = 1 := hPn ▸ P.direction_self z
  have hn1' (z : M) : n z 0 ^ 2 + n z 1 ^ 2 + n z 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 z
  -- the part `α` of the path off the lines
  have key (t : ℝ) (ht : |t - s| ≤ 1) (z : M) (hz : z ∈ F.screen) (hzδ : δ ≤ ‖σ z‖) :
      let α := alphaPath (P.field m).isFrame (fun z => (P.field m).vector (P.direction z) z)
        (P.field m).field (P.path m) t z
      29 / 32 ≤ ‖α‖ ∧ ‖α - spinorSMul (n z) (q z)⁻¹ (‖σ z‖⁻¹ • σ z)‖ ≤ 3 / 32 := by
    intro α
    obtain ⟨-, -, hGF, hG1⟩ := (hscreen z hz).self_of_nhds
    rw [hGF] at hG1
    have hq1 := hq.2 z
    have hq0 : q z ≠ 0 := norm_ne_zero_iff.1 (hq1 ▸ one_ne_zero)
    set τ := spinorSMul (n z) (q z)⁻¹ (‖σ z‖⁻¹ • σ z) with hτdef
    have hτ : imQ (F.field z) * τ = τ * imQ (n z) := imQ_mul_spinorSMul (by
      rw [mul_smul_comm, ← hGF, hσ.imQ_mul z hz, smul_mul_assoc]) _
    have hτ1 : ‖τ‖ = 1 := by
      rw [hτdef, norm_spinorSMul_eq (hn1' z), norm_inv, hq1, inv_one, one_mul, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ (hδ.trans_le hzδ).ne']
    have hα : α - τ = alphaPart (F.field z) (n z) ((P.path m t).2 z - τ) := by
      have h1 : alphaPart (F.field z) (n z) τ = τ := by
        rw [alphaPart, hτ, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 z), mul_neg_one]
        module
      have h2 : α = alphaPart (F.field z) (n z) ((P.path m t).2 z) := by
        simp only [α, alphaPath]
        rw [P.direction_eq, hPF, hPn]
      rw [h2]
      nth_rw 1 [← h1]
      simp only [alphaPart, mul_sub, sub_mul]
      module
    have h1 : ‖x.2 z - τ‖ ≤ 1 / 32 := by
      have h2 := hx z hz hzδ
      have h3 : spinorSMul (n z) (q z) τ = ‖σ z‖⁻¹ • σ z := by
        rw [hτdef, spinorSMul_spinorSMul (hn1' z), inv_mul_cancel₀ hq0]
        simp [spinorSMul]
      rwa [← h3, spinorSMul, spinorSMul, ← sub_mul, ← spinorSMul, norm_spinorSMul_eq (hn1' z), hq1,
        one_mul] at h2
    have h2 : ‖α - τ‖ ≤ 3 / 32 := by
      rw [hα]
      refine (LargeField.norm_alphaPart_le hG1 (hn1 z) _).trans ?_
      linarith [norm_sub_le_norm_sub_add_norm_sub ((P.path m t).2 z) (x.2 z) τ, hPx t ht z]
    exact ⟨by linarith [norm_sub_norm_le τ α, norm_sub_rev τ α], h2⟩
  -- the numbers of zeros on discs
  have hdisc {B : ℂ → M} {r : ℝ} (hr : r ≠ 0) (hE : F.IsLabelDisc ε y fun ζ => B (r * ζ)) {k : ℕ}
      {f₀ : ℂ → ℍ[ℝ]} (hf₀ : ContinuousAt f₀ 0) (h0 : f₀ 0 ≠ 0)
      (hf : ∀ᶠ w in 𝓝 0, σ (B w) = spinorSMul (n (B w)) (w ^ k) (f₀ w)) :
      ∫ ζ in ball 0 1, discDensity (P.form m) (fun ζ => (s, B (r * ζ))) ζ = k := by
    set D : ℂ → M := fun ζ => B (r * ζ)
    have hr0 : Tendsto (fun ζ : ℂ => r * ζ) (𝓝 0) (𝓝 0) :=
      (continuous_const_mul (r : ℂ)).tendsto' 0 0 (mul_zero _)
    have hf₀r : ContinuousAt (fun ζ : ℂ => f₀ (r * ζ)) 0 := ContinuousAt.comp (g := f₀)
      (f := fun ζ : ℂ => r * ζ) (by simpa using hf₀) (by fun_prop)
    have hDF (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) : D ζ ∈ F.screen :=
      hE.mem_screen ζ (mem_closedBall_zero_iff.1 hζ)
    have hb : closedBall (0 : ℂ) 1 ⊆ ball 0 (3 / 2) := closedBall_subset_ball (by norm_num)
    have hDc : ContinuousOn D (closedBall 0 1) := hE.contMDiffOn.continuousOn.mono hb
    have hnc : Continuous n := hPn ▸ P.contMDiff_direction.continuous
    obtain ⟨f, hfc, hf1⟩ := exists_eq_spinorSMul (v := fun ζ => F.field (D ζ))
      (n := fun ζ => n (D ζ)) (σ := fun ζ => σ (D ζ))
      (F.contMDiff.continuous.comp_continuousOn hDc) (hnc.comp_continuousOn hDc) (fun ζ => hn1 _)
      (fun ζ hζ => (hσc _ (hDF ζ hζ)).comp_continuousWithinAt (hDc ζ hζ)) (fun ζ hζ => by
        rw [← (hscreen _ (hDF ζ hζ)).self_of_nhds.2.2.1, hσ.imQ_mul _ (hDF ζ hζ)]) (fun ζ hζ h1 =>
          hσ0 _ (hDF ζ hζ) (hE.winding_ne_zero ζ (mem_closedBall_zero_iff.1 hζ) h1)
            (hE.ne_page ζ (mem_closedBall_zero_iff.1 hζ) h1))
      (f₀ := fun ζ => r ^ k • f₀ (r * ζ)) (hf₀r.fun_const_smul _)
      (smul_ne_zero (pow_ne_zero _ hr) (by simpa using h0)) ((hr0.eventually hf).mono fun ζ hζ => by
        have h1 (φ : ℍ[ℝ]) : r ^ k • φ = spinorSMul (n (D ζ)) ((r ^ k : ℝ) : ℂ) φ := by
          simp only [spinorSMul, ofReal_re, ofReal_im, zero_smul, sub_zero,
            Quaternion.mul_coe_eq_smul]
        rw [hζ, h1, spinorSMul_spinorSMul (hn1' _), ofReal_pow, mul_pow])
    obtain ⟨U, hU, hFU, hU1⟩ := eventually_nhdsSet_iff_exists.1
      (eventually_nhdsSet_iff_forall.2 hscreen)
    have hq0 (z : M) : q z ≠ 0 := norm_ne_zero_iff.1 (hq.2 z ▸ one_ne_zero)
    refine (P.isWindingForm m).integral_discDensity_eq_natCast (P.contMDiff_direction_field m)
      (P.direction_field_self m) (P.field m).contMDiff hP
      (hE.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball hU)
      (fun ζ hζ => ⟨hb hζ, hFU (hDF ζ hζ)⟩) (hE.contMDiffOn.mono inter_subset_left)
      (fun ζ hζ => ?_) (f := fun ζ => ‖f ζ‖⁻¹ • spinorSMul (n (D ζ)) (q (D ζ))⁻¹ (f ζ)) ?_
      (fun ζ hζ => ⟨?_, ?_⟩) fun ζ hζ => ?_
    · obtain ⟨-, -, h1, h2⟩ := hU1 _ hζ.2
      rw [hPF, ← h1, h2]
    · exact (hfc.norm.inv₀ fun ζ hζ => norm_ne_zero_iff.2 (hf1 ζ hζ).1).smul
        (contDiff_spinorSMul.continuous.comp_continuousOn
          ((hnc.comp_continuousOn hDc).prodMk (((hq.1.continuous.comp_continuousOn hDc).inv₀
            fun ζ _ => hq0 _).prodMk hfc)))
    · refine smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hf1 ζ hζ).1)) (norm_ne_zero_iff.1 ?_)
      rw [norm_spinorSMul_eq (hn1' _)]
      exact mul_ne_zero (norm_ne_zero_iff.2 (inv_ne_zero (hq0 _))) (norm_ne_zero_iff.2 (hf1 ζ hζ).1)
    · rw [P.direction_eq, hPF, hPn, mul_smul_comm, smul_mul_assoc,
        imQ_mul_spinorSMul (hf1 ζ hζ).2.1]
    · have hζ' : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
      have h1 := (hf1 ζ hζ').2.2
      obtain ⟨h2, h3⟩ := key s (by simp) (D ζ) (hDF ζ hζ') (hK _ ⟨hDF ζ hζ',
        hE.le_norm_winding ζ hζ, hE.ne_page_of_mem ζ hζ⟩)
      have h4 : ‖σ (D ζ)‖ = ‖f ζ‖ := by
        rw [h1, norm_spinorSMul_eq (hn1' _), norm_pow, hζ, one_pow, one_mul]
      have h5 : spinorSMul (n (D ζ)) (ζ ^ k) (‖f ζ‖⁻¹ • spinorSMul (n (D ζ)) (q (D ζ))⁻¹ (f ζ)) =
          spinorSMul (n (D ζ)) (q (D ζ))⁻¹ (‖σ (D ζ)‖⁻¹ • σ (D ζ)) := by
        rw [spinorSMul_smul, spinorSMul_smul, h4, h1, spinorSMul_spinorSMul (hn1' _),
          spinorSMul_spinorSMul (hn1' _), mul_comm]
      rw [P.direction_eq, congrFun hPn (D ζ), h5]
      exact ⟨by nlinarith, by linarith⟩
  refine ⟨fun t ht z hz h0 hzp => ?_, fun p hp => ?_, ?_⟩
  · have h1 := pow_le_pow_left₀ (by norm_num) (key t ht z hz (hK z ⟨hz, h0, hzp⟩)).1 2
    exact not_lt.2 (le_trans (by norm_num) h1)
  · obtain ⟨f, hf, hf0, h1⟩ := hσ.exists_page p hp
    have h2 := hdisc (r := 2 * ε) (k := 1)
      (B := fun w => F.page ((chartAt ℂ p).symm (chartAt ℂ p p + w), 3 / 2))
      (mul_ne_zero two_ne_zero hε.pos.ne') (by simpa using hε.isLabelDisc_page hyX hp) hf hf0
      (by simpa using h1)
    simpa using h2
  · obtain ⟨f, hf, hf0, h1⟩ := hσ.exists_short
    have h2 := hdisc (r := F.short.radius / 2) (B := fun w => F.short (0, w))
      (half_pos F.short.radius_pos).ne' (by simpa using hε.isLabelDisc_short hyX hD) hf hf0 h1
    simpa using h2

end SeibergWitten.HeegaardPlug
