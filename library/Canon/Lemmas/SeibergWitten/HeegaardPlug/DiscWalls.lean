/-
The walls behind the edges of a holomorphic disc, as walls of a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge

/-!
# The walls of a disc

Behind each edge of its pages the surface of a holomorphic disc is a sheet with a wall and a
barrier. The walls behind all edges are walls of one wide strip.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.exists_isSlowWall`
-/

open Complex FloerAnalysis HeegaardFloer MeasureTheory FurtherProofs.InstantonKnot Set
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {C : ℝ}

/-- The wall behind one edge. -/
private theorem DiscSetting.IsEdgeSheet.exists_edgeWall {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
    {x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
    {B : Set ℝ} {m c' : ℂ → ℝ} (hS : D.IsEdgeSheet A j C x₀ x₁ F₁ E k n n' S₀ B m c') (hC : 0 ≤ C)
    (hμ : 4 * D.μ ≤ 1) (hℓ : ℓ ∈ Ioc 0 1) (hx₀ : x₀ < 0) :
    ∃ (B' : Set ℝ) (G G' N N' : ℝ × ℝ →ᵇ ℝ), IsEdgeWall C C (4 * D.μ) x₀ x₁ B' G G' N N' ∧
      (∀ z : ℂ, z.re ∈ Ioo (x₁ - 4 * D.μ) (ℓ / 4) →
        G (z.re, z.im) = m (edgeCoord (zeroSign j) z) ∧
          N (z.re, z.im) = c' (edgeCoord (zeroSign j) z)) ∧
      ∀ h : ℝ, 0 ≤ h → 2 * h ≤ ∫ x in a₁..b₁, D.handle.rate x →
        h ≤ ∫ x in x₁..x₀, G (x, 0) ∧ ∀ t, Real.log (4 * D.μ)⁻¹ ≤ ∫ x in x₁..0, G (x, t) := by
  have hμ0 := D.pos
  set σ := zeroSign j with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := zeroSign_eq j
  have he (z : ℂ) : edgeCoord σ (edgeCoord σ z) = z :=
    edgeCoord_edgeCoord (by rcases hσ1 with h | h <;> simp [h]) z
  have hre (z : ℂ) : (edgeCoord σ z).re ∈ Icc 0 1 ↔ z.re ∈ Icc 0 1 := by
    rcases hσ1 with h | h <;> simp only [edgeCoord, h, mem_Icc] <;> constructor <;> intro h1 <;>
      constructor <;> linarith [h1.1, h1.2]
  have hB' (z : ℂ) : (edgeCoord σ (z.re : ℂ)).re = (edgeCoord σ z).re := rfl
  have h0 : 0 ≤ ∫ x in a₁..b₁, D.handle.rate x :=
    (inv_nonneg.2 (hμ0.trans_le D.le).le).trans D.inv_le_integral
  have hb := hS.isBarrier 0 le_rfl (by simpa using h0)
  set U : Set ℂ := {z | z.re ∈ Ioo (x₁ - 2 * (4 * D.μ)) (ℓ / 4)}
  have hU {z : ℂ} (hz : z ∈ U) : edgeCoord σ z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) := by
    change (edgeCoord σ (edgeCoord σ z)).re ∈ Ioo (x₁ - 8 * D.μ) (ℓ / 4)
    rw [he]
    exact ⟨by linarith [hz.1], hz.2⟩
  have hV : IsOpen (edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :=
    isOpen_Ioo.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous)
  have hf {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f (edgePart j (x₁ - 8 * D.μ) (ℓ / 4))) :
      ContDiffOn ℝ ∞ (fun z => f (edgeCoord σ z)) U ∧ ∀ z ∈ U,
        fderiv ℝ (fun z => f (edgeCoord σ z)) z I = fderiv ℝ f (edgeCoord σ z) I := by
    refine ⟨hf.comp (contDiff_edgeCoord σ).contDiffOn fun z hz => hU hz, fun z hz => ?_⟩
    have h1 := ((hf.contDiffAt (hV.mem_nhds (hU hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_edgeCoord σ z)
    have h2 : reSign (-σ) I = I := by
      apply Complex.ext <;> simp [reSign_apply]
    exact (DFunLike.congr_fun h1.fderiv I).trans (congrArg (fderiv ℝ f (edgeCoord σ z)) h2)
  obtain ⟨hm, hm'⟩ := hf hS.isWalled.contDiffOn_mass
  obtain ⟨hc, hc'⟩ := hf hS.isWalled.contDiffOn_shear
  obtain ⟨M₀, hM⟩ := hS.exists_bound
  have hBm : MeasurableSet {x : ℝ | (edgeCoord σ x).re ∈ B} :=
    hS.isWalled.measurableSet.preimage (by
      change Measurable fun x : ℝ => 1 / 2 + σ * (1 / 2 - x)
      fun_prop)
  have hBv : volume {x : ℝ | (edgeCoord σ x).re ∈ B} ≤ ENNReal.ofReal (C * (4 * D.μ)) := by
    refine le_trans (le_of_eq ?_) hS.isWalled.volume_le
    rcases hσ1 with h | h
    · have h1 : {x : ℝ | (edgeCoord σ x).re ∈ B} = (fun x => 1 - x) ⁻¹' B := by
        ext x
        have h2 : (edgeCoord σ x).re = 1 - x := by
          simp only [edgeCoord, h, ofReal_re]
          ring
        simp only [mem_ofPred_eq, mem_preimage, h2]
      rw [h1]
      exact (volume.measurePreserving_sub_left (1 : ℝ)).measure_preimage
        hS.isWalled.measurableSet.nullMeasurableSet
    · congr 1
      ext x
      have h2 : (edgeCoord σ x).re = x := by
        simp only [edgeCoord, h, ofReal_re]
        ring
      simp only [mem_ofPred_eq, h2]
  obtain ⟨G, G', N, N', h1, h2⟩ := exists_isEdgeWall hC hC ⟨by positivity, hμ⟩
    (by linarith [hℓ.1] : 0 < ℓ / 4) hb.le hx₀ hBm hBv hb.disjoint hm hc fun z hz => by
      have h3 (h : 0 ≤ z.re) : (edgeCoord σ z).re ∈ Icc 0 1 :=
        (hre z).2 ⟨h, by linarith [hz.2, hℓ.2]⟩
      have h4 (z : ℂ) (hz : z ∈ U) (hx : z.re ≤ x₀) := (hS.axis (edgeCoord σ z) (by
        rw [← hσ, he]
        exact ⟨by linarith [hz.1], hx.trans hS.lt_axis.le⟩)).2.1
      refine ⟨(hM _ (hU hz)).1, (hM _ (hU hz)).2, fun h => ?_, fun h => ?_, fun h h' => ?_,
        fun h h' => ?_⟩
      · obtain ⟨h5, h6, -⟩ := hS.isWalled.page _ (hU hz) (h3 h)
        exact ⟨h5, h6⟩
      · refine (h4 z hz h).trans (Eq.trans ?_ (h4 z.re (by exact hz) (by exact h)).symm)
        rw [← hσ, he, he, ofReal_re]
      · rw [hm' z hz, hc' z hz]
        exact hS.isWalled.layer _ (hU hz) h
      · rw [hm' z hz, hc' z hz]
        exact hS.isWalled.mass _ (hU hz) h fun h5 => h'.not_ge ((hre z).1 h5).1
  have h3 (t x : ℝ) (hx : x ∈ Icc x₁ 0) : m (edgeCoord σ (x + t * I)) = G (x, t) := by
    have h4 := (h2 (x + t * I) (by
      simpa using ⟨by linarith [hx.1], by linarith [hx.2, hℓ.1]⟩)).1
    simpa using h4.symm
  refine ⟨_, G, G', N, N', h1, h2, fun h hh hint => ?_⟩
  have hb := hS.isBarrier h hh hint
  refine ⟨(hb.le_integral 0 trivial).trans_eq (intervalIntegral.integral_congr fun x hx => ?_),
    fun t => (hb.log_le_integral (t * I) trivial).trans_eq
      (intervalIntegral.integral_congr fun x hx => ?_)⟩
  · rw [uIcc_of_le hb.le] at hx
    exact h3 0 x ⟨hx.1, hx.2.trans hx₀.le⟩
  · rw [uIcc_of_le (hb.le.trans hx₀.le)] at hx
    simpa using h3 t x hx

variable {l : ℝ} {A : Fin g ⊕ Fin g → EdgeAxis w d} {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
  {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {B : Fin g ⊕ Fin g → Set ℝ} {m c' : Fin g ⊕ Fin g → ℂ → ℝ}

/-- **The walls behind all edges** of a holomorphic disc are walls of a wide strip. They have
barriers, and behind these they are constant. -/
theorem DiscSetting.exists_isSlowWall [RiemannSurface S] [Nonempty S]
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hμ : 4 * D.μ ≤ 1) (hC : 1 ≤ C)
    (hS : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E j) (k j) (n j) (n' j) (S₀ j) (B j)
      (m j) (c' j)) :
    ∃ (B' : Fin g → Set ℝ) (W W' V V' : Fin g → ℝ × ℝ →ᵇ ℝ),
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (x₁ (.inr i) - 4 * D.μ) 0 →
        W i (z.re, z.im) = m (.inr i) z ∧ V i (z.re, z.im) = c' (.inr i) z) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x₁ (.inl i) + 4 * D.μ) →
        W i (z.re, z.im) = -m (.inl i) z ∧ V i (z.re, z.im) = c' (.inl i) z) ∧
      (∀ i s t, let s' := max (x₁ (.inr i) - 4 * D.μ) (min s (1 - x₁ (.inl i) + 4 * D.μ))
        W i (s, t) = W i (s', t) ∧ V i (s, t) = V i (s', t)) ∧
      ∀ α β : ℝ, (∀ j, α ≤ x₁ j - 4 * D.μ ∧ 1 - x₁ j + 4 * D.μ ≤ β) →
        (∀ i, IsSlowWall (2 * C) (3 * C) (4 * D.μ) α β (B' i) (W i) (W' i) (V i) (V' i)) ∧
        ∀ h : ℝ, 0 ≤ h → 2 * h ≤ ∫ x in a₁..b₁, D.handle.rate x →
          HasBarriers (4 * D.μ) α β h W V (edgePlaces fun j => -D.field.delay j / (1 - 2 * ε))
            (edgePlaces x₀) (edgePlaces x₁) ∧
          ∀ i, IsHighWall (4 * D.μ) α β (B' i) (W i) (edgePlaces x₀ i) (edgePlaces x₁ i) := by
  have hμ0 := D.pos
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hℓ := hP.edge_mem_Ioc
  have hp (j : Fin g ⊕ Fin g) : -D.field.delay j / (1 - 2 * ε) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (D.field.delay_pos hμ0 (by linarith [hP.two_lt]) j))
      (by linarith [hP.mem_Ioc.2])
  choose B' G G' N N' hG h1 h2 using fun j => (hS j).exists_edgeWall hC0 hμ hℓ
    ((hS j).lt_axis.trans (hp j))
  have hl (i : Fin g) (z : ℂ) : edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) z = z := by
    apply Complex.ext
    · change 1 / 2 + -1 * (1 / 2 - z.re) = _
      ring
    · rfl
  have hr (i : Fin g) (z : ℂ) :
      edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z = ⟨1 - z.re, z.im⟩ := by
    apply Complex.ext
    · change 1 / 2 + 1 * (1 / 2 - z.re) = 1 - z.re
      ring
    · rfl
  have hG' (i : Fin g) : IsEdgeWall C C (4 * D.μ) (1 - edgePlaces x₀ i true)
      (1 - edgePlaces x₁ i true) (B' (.inl i)) (G (.inl i)) (G' (.inl i)) (N (.inl i))
      (N' (.inl i)) := by
    simpa [edgePlaces] using hG (.inl i)
  refine ⟨_, fun i => G (.inr i) - fromRight (G (.inl i)),
    fun i => G' (.inr i) - fromRight (G' (.inl i)), fun i => N (.inr i) + fromRight (N (.inl i)),
    fun i => N' (.inr i) + fromRight (N' (.inl i)), fun i z hz => ?_, fun i z hz => ?_,
    fun i s t => (hG (.inr i)).apply_eq (by positivity) (hG (.inl i)) s t, fun α β hαβ =>
      ⟨fun i => (hG (.inr i)).isSlowWall hC0 hC0 (by positivity) (hG (.inl i)),
        fun h hh hint => ⟨hasBarriers_of_isEdgeWall (fun i => hG (.inr i)) hG' (fun i => ?_)
          (fun i => ?_) (fun i => (h2 (.inr i) h hh hint).1) fun i => ?_, fun i =>
            (hG (.inr i)).isHighWall (q := edgePlaces x₀ i) (q' := edgePlaces x₁ i) (hG' i)
              (h2 (.inr i) h hh hint).2 ?_⟩⟩⟩
  · obtain ⟨h3, h4⟩ := h1 (.inr i) z ⟨hz.1, by linarith [hz.2, hℓ.1]⟩
    obtain ⟨h5, -, h6, -⟩ := (hG (.inl i)).page (x := 1 - z.re) (by linarith [hz.2]) z.im
    rw [hl] at h3 h4
    exact ⟨(congrArg₂ (· - ·) h3 h5).trans (sub_zero _),
      (congrArg₂ (· + ·) h4 h6).trans (add_zero _)⟩
  · obtain ⟨h3, h4⟩ := h1 (.inl i) ⟨1 - z.re, z.im⟩
      ⟨by linarith [hz.2], by linarith [hz.1, hℓ.1]⟩
    obtain ⟨h5, -, h6, -⟩ := (hG (.inr i)).page (x := z.re) (by linarith [hz.1]) z.im
    rw [hr, sub_sub_cancel] at h3 h4
    exact ⟨(congrArg₂ (· - ·) h5 h3).trans (zero_sub _),
      (congrArg₂ (· + ·) h6 h4).trans (zero_add _)⟩
  · have h3 := hp (.inl i)
    have h4 := hp (.inr i)
    have h5 := (hS (.inl i)).lt_axis
    have h6 := (hS (.inr i)).lt_axis
    simp only [edgePlaces, Bool.false_eq_true, if_false, if_true]
    exact ⟨h6, h4.le, by linarith, by linarith⟩
  · exact ⟨(hαβ (.inr i)).1, (hαβ (.inl i)).2⟩
  · simpa [edgePlaces] using (h2 (.inl i) h hh hint).1
  · simpa [edgePlaces] using (h2 (.inl i) h hh hint).2

end SeibergWitten.HeegaardPlug
