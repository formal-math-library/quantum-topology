/-
Subsequences of curves that converge off finitely many points of concentration.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Removal
import Canon.Lemmas.Symplectic.GromovCompactness.Local.ConcentrationPoints
import Canon.Lemmas.Symplectic.GromovCompactness.EnergyMeasure

/-!
# Limits off points of concentration

Curves of converging structures with bounded energy, on open sets exhausting an open set `D`, have
a subsequence that converges with all derivatives off finitely many points of `D` on the side, to
a curve of the limit structure whose energy obeys the same bound; at each of these points a
definite amount of energy concentrates.

## Main results

* `IsHolomorphicOn.of_locally`: being a curve is local.
* `IsCurveSetting.exists_subseq_piece`: a square of small energy.
* `IsCurveSetting.exists_subseq_puncturedLimit`: the subsequence, the points and their masses.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {S D : Set (ℝ × ℝ)}

section Local

variable {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A map that is a curve near every point of the domain on the side is a curve. -/
theorem IsHolomorphicOn.of_locally {v : ℝ × ℝ → X} (hD : IsOpen D)
    (h : ∀ z ∈ D ∩ S, ∃ U, z ∈ U ∧ IsHolomorphicOn L J₀ S U v) :
    IsHolomorphicOn L J₀ S D v where
  isOpen := hD
  contMDiffOn z hz := by
    obtain ⟨U, hzU, hU⟩ := h z hz
    exact ((hU.contMDiffOn z ⟨hzU, hz.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨U, hU.isOpen, hzU, fun x hx => ⟨hx.1, hx.2.2⟩⟩))
  equation z hz := by
    obtain ⟨U, hzU, hU⟩ := h z ⟨hz.1, interior_subset hz.2⟩
    exact hU.equation z ⟨hzU, hz.2⟩
  edge z hz hzi := by
    obtain ⟨U, hzU, hU⟩ := h z hz
    exact hU.edge z ⟨hzU, hz.2⟩ hzi

end Local

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ W]
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **A square of small energy.**  If the energies on a square stay below the quantum, a
subsequence converges with all derivatives on its quarter. -/
theorem IsCurveSetting.exists_subseq_piece (h : IsCurveSetting L e Ω J) :
    ∃ ħ > 0, ∀ (S : Set (ℝ × ℝ)), IsCurveSide S → ∀ (κ : ℕ → ℕ), Tendsto κ atTop atTop →
      ∀ (D' : ℕ → Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X),
      (∀ n, IsHolomorphicOn L (J (some (κ n))) S (D' n) (v n)) → ∀ (z : ℝ × ℝ) (r : ℝ), 0 < r →
      (∀ᶠ n in atTop, closedBall z r ⊆ D' n ∧
        energyOn Ω e S (v n) (closedBall z r) < ENNReal.ofReal ħ) →
      ∃ (σ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono σ ∧
        IsHolomorphicOn L (J none) S (ball z (r / 4)) w ∧
        TendstoSmoothlyOn e S (ball z (r / 4)) (fun n => v (σ n)) w := by
  obtain ⟨ħ, hħ, hbd⟩ := h.exists_quantum
  refine ⟨ħ, hħ, fun S hS κ hκ D' v hv z r hr hev => ?_⟩
  choose C hC using hbd
  obtain ⟨z₀, c, U, hU, hzU, hz₀, hUS⟩ := hS.exists_strip_reading z hr
  have h4 : (0 : ℝ) < 4 * r := by positivity
  have h4i : (4 * r)⁻¹ ≠ 0 := inv_ne_zero h4.ne'
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  set Dn : ℕ → Set (ℝ × ℝ) := fun n => U ∩ affineMap c (4 * r) ⁻¹' D' n with hDn
  have hDno : ∀ n, IsOpen (Dn n) := fun n =>
    hU.inter ((hv n).isOpen.preimage (contDiff_affineMap (n := 0)).continuous)
  have hiff : ∀ n, ∀ ζ ∈ Dn n, affineMap c (4 * r) ζ ∈ S ↔ ζ ∈ T := fun n ζ hζ => (hUS ζ hζ.1).2
  have hsol : ∀ n, IsStripSolution L (∅ : Set X) (fun _ => J (some (κ n))) (Dn n)
      (v n ∘ affineMap c (4 * r)) := fun n =>
    ((hv n).comp_affine (S' := T) h4.ne' (hDno n) (fun ζ hζ => hζ.2) (hiff n)).isStripSolution
      fun t ht => lt_irrefl _ (hUS _ ht.1).1
  have hball : ∀ n, closedBall z r ⊆ D' n → closedBall z₀ (1 / 4) ⊆ Dn n := fun n hn ζ hζ => by
    refine ⟨hzU hζ, hn ?_⟩
    have := (affineMap_mem_closedBall (c := c) h4).2 hζ
    rwa [hz₀, show 4 * r * (1 / 4 : ℝ) = r by ring] at this
  have hloc : ∀ p ∈ ball z₀ (1 / 16) ∩ T, ∃ r' > 0, (∀ᶠ n in atTop, ball p r' ⊆ Dn n) ∧
      ∀ k : ℕ, ∃ C', ∀ᶠ n in atTop, ∀ q ∈ T ∩ ball p r',
        ‖iteratedFDerivWithin ℝ k (fun x => e ((v n ∘ affineMap c (4 * r)) x)) T q‖ ≤ C' := by
    intro p hp
    refine ⟨1 / 16 - dist p z₀, by linarith [mem_ball.1 hp.1], hev.mono fun n hn q hq =>
      hball n hn.1 ?_, fun k => ⟨(4 * r) ^ k * (C k / r ^ k), hev.mono fun n hn q hq => ?_⟩⟩
    · rw [mem_closedBall]
      linarith [dist_triangle q p z₀, mem_ball.1 hq, mem_ball.1 hp.1]
    · have hq16 : q ∈ closedBall z₀ (1 / 16) := by
        rw [mem_closedBall]
        linarith [dist_triangle q p z₀, mem_ball.1 hq.2]
      have hqD : q ∈ Dn n := hball n hn.1 (closedBall_subset_closedBall (by norm_num) hq16)
      have haq : affineMap c (4 * r) q ∈ S ∩ closedBall z (r / 4) := by
        refine ⟨(hiff n q hqD).2 hq.1, ?_⟩
        have := (affineMap_mem_closedBall (c := c) h4).2 hq16
        rwa [hz₀, show 4 * r * (1 / 16 : ℝ) = r / 4 by ring] at this
      show ‖iteratedFDerivWithin ℝ k ((e ∘ v n) ∘ affineMap c (4 * r)) T q‖ ≤ _
      rw [iteratedFDerivWithin_comp_affine h4.ne' (hDno n) (hiff n) hS.isSideSet.uniqueDiffOn
        (e ∘ v n) hqD hq.1 k, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos h4]
      exact mul_le_mul_of_nonneg_left (hC k _ S _ _ hS (hv n) z r hr hn.1 hn.2 _ haq) (by positivity)
  obtain ⟨σ, ws, hσ, hws, -, hders⟩ := h.target.exists_subseq_isStripSolution
    (J := fun n _ => J (some (κ n))) (J' := fun _ => J none)
    (fun x p _ y hy => (h.tendsto x y hy).comp
      ((hκ.comp tendsto_fst).prodMk tendsto_snd))
    (v := fun n => v n ∘ affineMap c (4 * r)) hsol (D := ball z₀ (1 / 16)) isOpen_ball
    (convex_ball _ _) hloc
  -- back to the side
  set b : ℝ × ℝ := -((4 * r)⁻¹ • c) with hb
  have hinv : ∀ p, affineMap c (4 * r) (affineMap b (4 * r)⁻¹ p) = p := fun p => by
    simp only [affineMap_apply, hb, smul_add, smul_neg, smul_inv_smul₀ h4.ne']
    abel
  have hto : MapsTo (affineMap b (4 * r)⁻¹) (ball z (r / 4)) (ball z₀ (1 / 16)) := fun p hp => by
    rw [mem_ball] at hp ⊢
    have h' := dist_affineMap (c := c) h4.le (affineMap b (4 * r)⁻¹ p) z₀
    rw [hinv, hz₀] at h'
    nlinarith [dist_nonneg (x := affineMap b (4 * r)⁻¹ p) (y := z₀)]
  have hiff' : ∀ p ∈ ball z (r / 4), affineMap b (4 * r)⁻¹ p ∈ T ↔ p ∈ S := fun p hp => by
    have h1 := hUS _ (hzU (closedBall_subset_closedBall (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4)
      (ball_subset_closedBall (hto hp))))
    rw [hinv] at h1
    exact h1.2.symm
  refine ⟨σ, ws ∘ affineMap b (4 * r)⁻¹, hσ,
    (IsHolomorphicOn.of_isStripSolution hws).comp_affine h4i isOpen_ball hto hiff', fun k => ?_⟩
  have hsu : UniqueDiffOn ℝ T := isSideSet_strip.uniqueDiffOn
  have hmaps : MapsTo (affineMap b (4 * r)⁻¹) (ball z (r / 4) ∩ S) (ball z₀ (1 / 16) ∩ T) :=
    fun p hp => ⟨hto hp.1, (hiff' p hp.1).2 hp.2⟩
  have hlim := ((hders k).comp (affineMap b (4 * r)⁻¹) hmaps
    (contDiff_affineMap (n := 0)).continuous.continuousOn)
  have hsmul : UniformContinuous fun x : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) W =>
      ((4 * r)⁻¹) ^ k • x := uniformContinuous_const_smul _
  refine ((hsmul.comp_tendstoLocallyUniformlyOn hlim).congr fun n p hp => ?_).congr_right
    fun p hp => ?_
  · have hfun : e ∘ v (σ n) =
        (fun q => e ((v (σ n) ∘ affineMap c (4 * r)) q)) ∘ affineMap b (4 * r)⁻¹ := by
      funext q; simp only [Function.comp_apply, hinv]
    simp only [Function.comp_apply]
    rw [hfun, iteratedFDerivWithin_comp_affine h4i isOpen_ball hiff' hsu _ hp.1 hp.2 k]
    rfl
  · simp only [Function.comp_apply]
    rw [← Function.comp_assoc, iteratedFDerivWithin_comp_affine h4i isOpen_ball hiff' hsu
      (e ∘ ws) hp.1 hp.2 k]
    rfl

/-- **Limits off points of concentration.**  Curves on open sets exhausting `D`, of converging
structures and of energy at most `A`, have a subsequence that converges with all derivatives off
finitely many points of `D`, at each of which a mass of at least the quantum concentrates. -/
theorem IsCurveSetting.exists_subseq_puncturedLimit (h : IsCurveSetting L e Ω J) :
    ∃ ħ > 0, ∀ (S : Set (ℝ × ℝ)), IsCurveSide S → ∀ (κ : ℕ → ℕ), Tendsto κ atTop atTop →
      ∀ (D : Set (ℝ × ℝ)), IsOpen D → ∀ (D' : ℕ → Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X),
      (∀ n, IsHolomorphicOn L (J (some (κ n))) S (D' n) (v n)) →
      (∀ z ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, closedBall z r ⊆ D' n) →
      ∀ A : ℝ, (∀ n, energyOn Ω e S (v n) (D' n) ≤ ENNReal.ofReal A) →
      ∃ (ψ : ℕ → ℕ) (B : Finset (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧ ↑B ⊆ D ∩ S ∧
        IsHolomorphicOn L (J none) S (D \ B) w ∧
        TendstoSmoothlyOn e S (D \ B) (fun n => v (ψ n)) w ∧
        energyOn Ω e S w D ≤ ENNReal.ofReal A ∧
        ∀ z ∈ B, ∃ m ≥ ħ, HasMassAt Ω e S (fun n => v (ψ n)) z m := by
  classical
  obtain ⟨ħ, hħ, hpiece⟩ := h.exists_subseq_piece
  refine ⟨ħ, hħ, fun S hS κ hκ D hD D' v hv hexh A hA => ?_⟩
  set μ : ℕ → Measure (ℝ × ℝ) := fun n => energyMeasure Ω e S (D' n) (v n) with hμdef
  have hμ : ∀ n, μ n univ ≤ ENNReal.ofReal A := fun n => by
    rw [hμdef, energyMeasure_apply _ MeasurableSet.univ, inter_univ]
    exact hA n
  obtain ⟨φ, B, hφ, hBP, hBc, hgood⟩ := exists_subseq_concentrationPoints μ (D ∩ S) hħ hμ
  have hBo : IsOpen (D \ (B : Set (ℝ × ℝ))) := hD.sdiff B.finite_toSet.isClosed
  -- squares of small energy
  have hsq : ∀ z ∈ (D \ ↑B) ∩ S, ∃ r > 0, closedBall z r ⊆ D \ ↑B ∧
      ∀ᶠ n in atTop, closedBall z r ⊆ D' (φ n) ∧
        energyOn Ω e S (v (φ n)) (closedBall z r) < ENNReal.ofReal ħ := by
    intro z hz
    obtain ⟨r₁, hr₁, hev⟩ := hgood z ⟨hz.1.1, hz.2⟩ (fun hzB => hz.1.2 hzB)
    obtain ⟨r₂, hr₂, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hBo.mem_nhds hz.1)
    obtain ⟨r₃, hr₃, hev₃⟩ := hexh z ⟨hz.1.1, hz.2⟩
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃),
      (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))).trans hsub,
      ((hφ.tendsto_atTop.eventually hev₃).and hev).mono fun n hn => ?_⟩
    have hsub' : closedBall z (min r₁ (min r₂ r₃)) ⊆ D' (φ n) :=
      (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))).trans hn.1
    refine ⟨hsub', ?_⟩
    rw [← energyMeasure_apply_of_subset _ measurableSet_closedBall hsub']
    exact (measure_mono (closedBall_subset_closedBall (min_le_left _ _))).trans_lt hn.2
  choose! r hr hrB hrev using hsq
  obtain ⟨cc, hcsub, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := (D \ ↑B) ∩ S) (f := fun z => ball z (r z / 4))
    fun z hz => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (by linarith [hr z hz]))
  have : Countable cc := hcc.to_subtype
  -- one subsequence for all squares
  obtain ⟨χ, hχ, hlim⟩ : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ p : cc, ∃ w : ℝ × ℝ → X,
      IsHolomorphicOn L (J none) S (ball (p : ℝ × ℝ) (r p / 4)) w ∧
      TendstoSmoothlyOn e S (ball (p : ℝ × ℝ) (r p / 4)) (fun n => v (φ (χ n))) w := by
    rcases isEmpty_or_nonempty cc with hcc0 | hne
    · exact ⟨id, strictMono_id, fun p => isEmptyElim p⟩
    obtain ⟨enum, henum⟩ := exists_surjective_nat cc
    suffices ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i, ∃ w : ℝ × ℝ → X,
        IsHolomorphicOn L (J none) S (ball (enum i : ℝ × ℝ) (r (enum i) / 4)) w ∧
        TendstoSmoothlyOn e S (ball (enum i : ℝ × ℝ) (r (enum i) / 4)) (fun n => v (φ (χ n))) w by
      obtain ⟨χ, hχ, hi⟩ := this
      exact ⟨χ, hχ, fun p => by obtain ⟨i, rfl⟩ := henum p; exact hi i⟩
    refine exists_subseq_forall (fun i χ hχ => ?_) fun i χ χ' τ hQ hτ hev => ?_
    · have hmem := hcsub (enum i).2
      obtain ⟨σ, w, hσ, hw, hconv⟩ := hpiece S hS (fun n => κ (φ (χ n)))
        (hκ.comp (hφ.comp hχ).tendsto_atTop) (fun n => D' (φ (χ n))) (fun n => v (φ (χ n)))
        (fun n => hv _) (enum i) (r (enum i)) (hr _ hmem)
        (hχ.tendsto_atTop.eventually (hrev _ hmem))
      exact ⟨σ, hσ, w, hw, hconv⟩
    · obtain ⟨w, hw, hconv⟩ := hQ
      refine ⟨w, hw, fun k U hU p hp => ?_⟩
      obtain ⟨t, ht, hn⟩ := hconv k U hU p hp
      exact ⟨t, ht, ((hτ.eventually hn).and hev).mono fun n hn => by
        beta_reduce; rw [hn.2]; exact hn.1⟩
  choose wp hwp hconvp using hlim
  -- the pieces glue
  have : Nonempty X := ⟨v 0 0⟩
  let G : ℝ × ℝ → W := fun p => limUnder atTop fun n => e (v (φ (χ n)) p)
  let w : ℝ × ℝ → X := fun p => Function.invFun e (G p)
  have hwEq : ∀ p : cc, EqOn w (wp p) (ball (p : ℝ × ℝ) (r p / 4) ∩ S) := fun p x hx => by
    have h0 := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((hconvp p 0).tendsto_at hx)
    have h1 : Tendsto (fun n => e (v (φ (χ n)) x)) atTop (𝓝 (e (wp p x))) := by
      simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h0
    show Function.invFun e (G x) = _
    rw [show G x = e (wp p x) from h1.limUnder_eq]
    exact Function.leftInverse_invFun h.target.isClosedEmbedding.injective _
  have hcover : ∀ x ∈ (D \ ↑B) ∩ S, ∃ p : cc, x ∈ ball (p : ℝ × ℝ) (r p / 4) := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨⟨p, hp⟩, hxp⟩
  have hwhol : IsHolomorphicOn L (J none) S (D \ ↑B) w := IsHolomorphicOn.of_locally hBo
    fun x hx => by
      obtain ⟨p, hp⟩ := hcover x hx
      exact ⟨_, hp, (hwp p).congr (hwEq p)⟩
  have hwconv : TendstoSmoothlyOn e S (D \ ↑B) (fun n => v (φ (χ n))) w := fun k U hU x hx => by
    obtain ⟨p, hp⟩ := hcover x hx
    obtain ⟨t, ht, hev⟩ := hconvp p k U hU x ⟨hp, hx.2⟩
    have hball : ball (p : ℝ × ℝ) (r p / 4) ∩ S ∈ 𝓝[(D \ ↑B) ∩ S] x :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hp))
        (mem_of_superset self_mem_nhdsWithin inter_subset_right)
    refine ⟨t ∩ (ball (p : ℝ × ℝ) (r p / 4) ∩ S),
      inter_mem (nhdsWithin_le_of_mem hball ht) hball, hev.mono fun n hn y hy => ?_⟩
    have heq : iteratedFDerivWithin ℝ k (e ∘ w) S y = iteratedFDerivWithin ℝ k (e ∘ wp p) S y := by
      rw [← iteratedFDerivWithin_inter_open (f := e ∘ w) (isOpen_ball (x := (p : ℝ × ℝ))
          (ε := r p / 4)) hy.2.1, ← iteratedFDerivWithin_inter_open (f := e ∘ wp p)
          (isOpen_ball (x := (p : ℝ × ℝ)) (ε := r p / 4)) hy.2.1]
      have heqon : EqOn (e ∘ w) (e ∘ wp p) (S ∩ ball (p : ℝ × ℝ) (r p / 4)) := fun q hq =>
        congrArg e (hwEq p ⟨hq.2, hq.1⟩)
      exact iteratedFDerivWithin_congr heqon ⟨hy.2.2, hy.2.1⟩ k
    rw [heq]
    exact hn y hy.1
  -- the energy of the limit
  have hwE : energyOn Ω e S w D ≤ ENNReal.ofReal A := by
    have hSm : MeasurableSet S := hS.isSideSet.isClosed.measurableSet
    have hBnull : (volume : Measure (ℝ × ℝ)) (B : Set (ℝ × ℝ)) = 0 := B.finite_toSet.measure_zero _
    have hae : energyOn Ω e S w D =
        ∫⁻ z in S ∩ (D \ ↑B), ENNReal.ofReal (energyDensity Ω e S w z) := by
      refine setLIntegral_congr ?_
      refine ae_eq_set_inter (EventuallyEq.refl _ S) ?_
      exact (sdiff_null_ae_eq_self hBnull).symm
    set g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n => (S ∩ D' (φ (χ n))).indicator
      fun z => ENNReal.ofReal (energyDensity Ω e S (v (φ (χ n))) z)
    have hgm : ∀ n, AEMeasurable (g n) (volume.restrict (S ∩ (D \ ↑B))) := fun n => by
      refine ((aemeasurable_indicator_iff (hSm.inter (hv _).isOpen.measurableSet)).2 ?_).restrict
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      exact (((hv _).continuousOn_energyDensity h.target.contMDiff h.continuous_form
        hS.isSideSet.uniqueDiffOn).mono fun z hz => ⟨hz.2, hz.1⟩).aemeasurable
          (hSm.inter (hv _).isOpen.measurableSet)
    calc energyOn Ω e S w D
        = ∫⁻ z in S ∩ (D \ ↑B), liminf (fun n => g n z) atTop := by
          rw [hae]
          refine setLIntegral_congr_fun (hSm.inter hBo.measurableSet) fun z hz => ?_
          refine (Tendsto.liminf_eq ?_).symm
          obtain ⟨ρ, hρ, hev⟩ := hexh z ⟨hz.2.1, hz.1⟩
          refine ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_energyDensity
            h.target.isClosedEmbedding h.continuous_form hS.isSideSet.uniqueDiffOn hwconv
            ⟨hz.2, hz.1⟩)).congr' ?_
          filter_upwards [(hφ.comp hχ).tendsto_atTop.eventually hev] with n hn
          simp only [g, Function.comp_apply]
          rw [indicator_of_mem (show z ∈ S ∩ D' (φ (χ n)) from
            ⟨hz.1, hn (mem_closedBall_self hρ.le)⟩)]
      _ ≤ liminf (fun n => ∫⁻ z in S ∩ (D \ ↑B), g n z) atTop := lintegral_liminf_le' hgm
      _ ≤ ENNReal.ofReal A := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_indicator (hSm.inter (hv _).isOpen.measurableSet)]
          exact hA _
  -- the masses
  have hrad : ∀ z : B, ∃ ρ > 0, closedBall (z : ℝ × ℝ) ρ ⊆ D ∧
      ∀ᶠ n in atTop, closedBall (z : ℝ × ℝ) ρ ⊆ D' (φ (χ n)) := fun z => by
    have hz := hBP z.2
    obtain ⟨r₁, hr₁, hev⟩ := hexh z hz
    obtain ⟨r₂, hr₂, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hz.1)
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
      (closedBall_subset_closedBall (min_le_right _ _)).trans hsub,
      ((hφ.comp hχ).tendsto_atTop.eventually hev).mono fun n hn =>
        (closedBall_subset_closedBall (min_le_left _ _)).trans hn⟩
  choose ρ hρ hρD hρD' using hrad
  obtain ⟨τ, l, hτ, hl⟩ := exists_subseq_tendsto_mass (fun n => μ (φ (χ n)))
    (fun p : B × ℕ => closedBall (p.1 : ℝ × ℝ) (ρ p.1 / (p.2 + 1))) fun n => hμ _
  refine ⟨φ ∘ χ ∘ τ, B, w, hφ.comp (hχ.comp hτ), hBP, hwhol, fun k U hU x hx => ?_, hwE,
    fun z hz => ?_⟩
  · exact (hwconv k U hU x hx).imp fun t ht => ⟨ht.1, hτ.tendsto_atTop.eventually ht.2⟩
  have hfin : ∀ n (s : Set (ℝ × ℝ)), μ n s ≠ ⊤ := fun n s =>
    ((measure_mono (subset_univ s)).trans_lt ((hμ n).trans_lt ENNReal.ofReal_lt_top)).ne
  have hpos : ∀ k : ℕ, 0 < ρ ⟨z, hz⟩ / ((k : ℝ) + 1) := fun k => div_pos (hρ _) (by positivity)
  have hleρ : ∀ k : ℕ, ρ ⟨z, hz⟩ / ((k : ℝ) + 1) ≤ ρ ⟨z, hz⟩ := fun k =>
    div_le_self (hρ _).le (le_add_of_nonneg_left k.cast_nonneg)
  have hlħ : ∀ k, ħ ≤ l (⟨z, hz⟩, k) := fun k => by
    refine ge_of_tendsto (hl (⟨z, hz⟩, k)) ?_
    filter_upwards [(hχ.comp hτ).tendsto_atTop.eventually (hBc z hz _ (hpos k))] with n hn
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin _ _)).1 hn
  have hbdd : BddBelow (range fun k => l (⟨z, hz⟩, k)) := ⟨ħ, forall_mem_range.2 hlħ⟩
  refine ⟨⨅ k, l (⟨z, hz⟩, k), le_ciInf hlħ, fun ε hε => ?_⟩
  set m := ⨅ k, l (⟨z, hz⟩, k)
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (show m < m + ε / 2 by linarith)
  refine ⟨ρ ⟨z, hz⟩ / ((k : ℝ) + 1), hpos k, fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (ρ ⟨z, hz⟩ / s)
  have hjs : ρ ⟨z, hz⟩ / ((j : ℝ) + 1) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hs.1] at hj
    linarith [mul_comm s (j : ℝ), hs.1]
  filter_upwards [(hl (⟨z, hz⟩, k)).eventually_lt_const
      (show l (⟨z, hz⟩, k) < m + ε by linarith),
    (hl (⟨z, hz⟩, j)).eventually_const_lt
      (show m - ε < l (⟨z, hz⟩, j) by linarith [ciInf_le hbdd j]),
    hτ.tendsto_atTop.eventually (hρD' ⟨z, hz⟩)] with n hnk hnj hnD
  have hsD : closedBall z s ⊆ D' (φ (χ (τ n))) :=
    (closedBall_subset_closedBall (hs.2.trans (hleρ k))).trans hnD
  have heq : (energyOn Ω e S (v (φ (χ (τ n)))) (closedBall z s)).toReal =
      (μ (φ (χ (τ n)))).real (closedBall z s) := by
    rw [measureReal_def, hμdef, energyMeasure_apply_of_subset _ measurableSet_closedBall hsD]
  simp only [Function.comp_apply]
  rw [heq, abs_le]
  constructor
  · have := measureReal_mono (μ := μ (φ (χ (τ n)))) (closedBall_subset_closedBall (x := z) hjs)
      (hfin _ _)
    linarith
  · have := measureReal_mono (μ := μ (φ (χ (τ n)))) (closedBall_subset_closedBall (x := z) hs.2)
      (hfin _ _)
    linarith

end Symplectic.GromovCompactness
