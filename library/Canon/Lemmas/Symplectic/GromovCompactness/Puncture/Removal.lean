/-
Removal of isolated singularities of holomorphic curves on the plane and the half plane.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.Extension
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Quantum
import Canon.Lemmas.Symplectic.GromovCompactness.NeckStrip

/-!
# Removal of singularities

A curve on a punctured open subset of the plane or of the half plane whose energy near the
puncture is finite extends over it.  A small square about the puncture is read in the strip, where
the removal is known.

## Main results

* `IsHolomorphicOn.congr`, `IsHolomorphicOn.union`: holomorphy is local.
* `IsCurveSetting.exists_isHolomorphicOn_update`: the extension.
-/

open Set Filter Metric MeasureTheory FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {S D D' : Set (ℝ × ℝ)} {v w : ℝ × ℝ → X}

section One

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A map that agrees with a curve on its open domain is one. -/
theorem IsHolomorphicOn.congr (hv : IsHolomorphicOn L J S D v) (heq : EqOn w v (D ∩ S)) :
    IsHolomorphicOn L J S D w where
  isOpen := hv.isOpen
  contMDiffOn := hv.contMDiffOn.congr heq
  equation z hz := by
    have hev : w =ᶠ[𝓝 z] v := eventually_of_mem
      ((hv.isOpen.inter isOpen_interior).mem_nhds hz) fun y hy =>
        heq ⟨hy.1, interior_subset hy.2⟩
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact hv.equation z hz
  edge z hz hzi := by
    rw [heq hz]
    exact hv.edge z hz hzi

/-- A map that is a curve on two open sets is one on their union. -/
theorem IsHolomorphicOn.union (h₁ : IsHolomorphicOn L J S D v)
    (h₂ : IsHolomorphicOn L J S D' v) : IsHolomorphicOn L J S (D ∪ D') v where
  isOpen := h₁.isOpen.union h₂.isOpen
  contMDiffOn z hz := by
    rcases hz.1 with h | h
    · exact (h₁.contMDiffOn z ⟨h, hz.2⟩).mono_of_mem_nhdsWithin
        (inter_mem (nhdsWithin_le_nhds (h₁.isOpen.mem_nhds h))
          (mem_of_superset self_mem_nhdsWithin inter_subset_right))
    · exact (h₂.contMDiffOn z ⟨h, hz.2⟩).mono_of_mem_nhdsWithin
        (inter_mem (nhdsWithin_le_nhds (h₂.isOpen.mem_nhds h))
          (mem_of_superset self_mem_nhdsWithin inter_subset_right))
  equation z hz := hz.1.elim (fun h => h₁.equation z ⟨h, hz.2⟩) fun h => h₂.equation z ⟨h, hz.2⟩
  edge z hz hzi := hz.1.elim (fun h => h₁.edge z ⟨h, hz.2⟩ hzi) fun h => h₂.edge z ⟨h, hz.2⟩ hzi

end One

variable [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Removal of a singularity.**  A curve on a punctured open set whose energy near the puncture
is finite extends over it. -/
theorem IsCurveSetting.exists_isHolomorphicOn_update [FiniteDimensional ℝ E]
    (h : IsCurveSetting L e Ω J) (hS : IsCurveSide S) {i : Option ℕ} (hD : IsOpen D)
    {z₀ : ℝ × ℝ} (hz : z₀ ∈ D ∩ S) (hv : IsHolomorphicOn L (J i) S (D \ {z₀}) v) {r : ℝ}
    (hr : 0 < r) (hE : energyOn Ω e S v (closedBall z₀ r) ≠ ⊤) :
    ∃ q, IsHolomorphicOn L (J i) S D (Function.update v z₀ q) := by
  classical
  have : CompactSpace X := isCompact_univ_iff.1 h.compact
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD z₀ hz.1
  have hs : 0 < min ρ r := lt_min hρ hr
  obtain ⟨p, c, U₀, -, hpU, hcp, hU₀⟩ := hS.exists_strip_reading z₀ hs
  set l := 4 * min ρ r with hldef
  have hl : 0 < l := by positivity
  have hball : ∀ x ∈ ball p (1 / 4), affineMap c l x ∈ ball z₀ (min ρ r) ∧
      (affineMap c l x ∈ S ↔ x ∈ Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx => by
    refine ⟨?_, (hU₀ x (hpU (ball_subset_closedBall hx))).2⟩
    rw [← hcp, mem_ball, dist_affineMap hl.le]
    have := mul_lt_mul_of_pos_left (mem_ball.1 hx) hl
    linarith
  have hone : ∀ t : ℝ, ((1 : ℝ), t) ∉ ball p (1 / 4) := fun t ht =>
    lt_irrefl _ (hU₀ _ (hpU (ball_subset_closedBall ht))).1
  have hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    rw [← (hball p (mem_ball_self (by norm_num))).2, hcp]
    exact hz.2
  set f := affineMap c l with hf
  set Q := ball p (1 / 4 : ℝ) with hQ
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  have hfinj : Function.Injective f :=
    (affineHomeomorph c hl.ne').injective
  have hne : ∀ x, x ≠ p → f x ≠ z₀ := fun x hx he => hx (hfinj (he.trans hcp.symm))
  have hfQ : MapsTo f (Q \ {p}) (D \ {z₀}) := fun x hx =>
    ⟨hρD (ball_subset_ball (min_le_left _ _) (hball x hx.1).1), hne x hx.2⟩
  have hQo : IsOpen (Q \ {p}) := isOpen_ball.sdiff isClosed_singleton
  have hsides : ∀ x ∈ Q, f x ∈ S ↔ x ∈ T := fun x hx => (hball x hx).2
  have hv' : IsHolomorphicOn L (J i) T (Q \ {p}) (v ∘ f) :=
    hv.comp_affine hl.ne' hQo hfQ fun x hx => hsides x hx.1
  -- the Dirichlet integral near the puncture is finite
  set A := closedBall p (1 / 8 : ℝ) \ {p} with hA
  have hAQ : A ⊆ Q \ {p} :=
    sdiff_subset_sdiff_left (closedBall_subset_ball (by norm_num))
  have hAm : MeasurableSet A := measurableSet_closedBall.diff (measurableSet_singleton p)
  have hfin : ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall p (1 / 8),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ (v ∘ f)) w‖ ^ 2) ≠ ⊤ := by
    obtain ⟨C, -, hC⟩ := h.exists_energy_bounds
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hnull : ((Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall p (1 / 8) : Set (ℝ × ℝ))) =ᵐ[volume]
        ((Ioo (0 : ℝ) 1 ×ˢ univ ∩ A : Set (ℝ × ℝ))) :=
      ae_eq_set_inter (EventuallyEq.refl _ _)
        (sdiff_null_ae_eq_self (measure_singleton p)).symm
    rw [setLIntegral_congr hnull]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
      (hC i _ _ hv' A hAQ hAm).1
    rw [energyOn_comp_affine hl hQo (fun x hx => hsides x hx.1) hS.isSideSet.uniqueDiffOn
      isSideSet_strip.uniqueDiffOn isSideSet_strip.isClosed.measurableSet hAm hAQ]
    refine ne_top_of_le_ne_top hE (energyOn_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ball_subset_closedBall (ball_subset_ball (min_le_right _ _) (hball x (hAQ hx).1).1)
  obtain ⟨q, hq⟩ := (hv'.isStripSolution fun t ht => hone t ht.1).exists_isStripSolution_update
    h.target (J := fun i _ => J i) (i := i) h.family isOpen_ball
    ⟨mem_ball_self (by norm_num), hp⟩ isCompact_univ (fun _ _ => mem_univ _) (by norm_num) hfin
  refine ⟨q, ?_⟩
  have hq' : IsHolomorphicOn L (J i) T Q (Function.update v z₀ q ∘ f) := by
    have h1 := IsHolomorphicOn.of_isStripSolution hq
    rwa [← hcp, Function.update_comp_eq_of_injective v hfinj]
  -- back to the side
  set g := affineMap (-(l⁻¹ • c)) l⁻¹ with hg
  have hgf : ∀ z, f (g z) = z := fun z => by
    simp [hf, hg, smul_add, smul_smul, mul_inv_cancel₀ hl.ne']
  set U := g ⁻¹' Q
  have hUo : IsOpen U := isOpen_ball.preimage (contDiff_affineMap (n := 0)).continuous
  have hU : IsHolomorphicOn L (J i) S U (Function.update v z₀ q) := by
    refine (hq'.comp_affine (inv_ne_zero hl.ne') hUo (mapsTo_preimage g Q) fun z hzU => ?_).congr
      fun z _ => ?_
    · conv_rhs => rw [← hgf z]
      exact (hsides _ hzU).symm
    · show _ = Function.update v z₀ q (f (g z))
      rw [hgf]
  have hD' : IsHolomorphicOn L (J i) S (D \ {z₀}) (Function.update v z₀ q) :=
    hv.congr fun z hzD => Function.update_of_ne hzD.1.2 _ _
  refine (hU.union hD').mono hD fun z hzD => ?_
  rcases eq_or_ne z z₀ with rfl | hne'
  · refine Or.inl ?_
    have : g (f p) = p := hfinj (hgf _)
    show g z ∈ Q
    rw [← hcp, this]
    exact mem_ball_self (by norm_num)
  · exact Or.inr ⟨hzD, hne'⟩

end Symplectic.GromovCompactness
