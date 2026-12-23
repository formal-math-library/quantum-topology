/-
The walls behind the edges of the surface of a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge

/-!
# The walls behind the edges of a disc

Behind each edge of its pages the surface of a holomorphic disc is a sheet, and the linearised
equation has a wall there. The walls of both sides are walls of one wide strip. They have barriers
and are high.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.exists_isSlowWall`: the walls of the wide strip.
-/

open Complex FloerAnalysis HeegaardFloer Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t}

private theorem zeroSign_sq (j : Fin g ⊕ Fin g) : zeroSign j ^ 2 = 1 := by
  cases j <;> simp [zeroSign]

/-- **The wall behind one edge**, as a function of the distance from this edge. -/
private theorem DiscSetting.IsEdgeSheet.exists_wall {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
    {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
    {B : Set ℝ} {m c' : ℂ → ℝ} (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hd : 0 < d) (hε : ε < 1 / 2) (hℓ : ℓ ∈ Ioc 0 1) (hμ : 4 * D.μ ≤ 1) (hC : 0 ≤ C) :
    ∃ (B' : Set ℝ) (G G' N N' : ℝ × ℝ →ᵇ ℝ), IsEdgeWall C C (4 * D.μ) x₀ x₁ B' G G' N N' ∧
      (∀ z : ℂ, (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ - 4 * D.μ) (ℓ / 4) →
        G ((edgeCoord (zeroSign j) z).re, z.im) = m z ∧
          N ((edgeCoord (zeroSign j) z).re, z.im) = c' z) ∧
      ∀ α : ℝ, 0 ≤ α → 2 * α ≤ ∫ x in a₁..b₁, D.handle.rate x → α ≤ ∫ x in x₁..x₀, G (x, 0) ∧
        ∀ t, Real.log (4 * D.μ)⁻¹ ≤ ∫ x in x₁..0, G (x, t) := by
  have hμ0 := D.pos
  have hσ := zeroSign_sq j
  set e := edgeCoord (zeroSign j) with he
  have hee (z : ℂ) : e (e z) = z := edgeCoord_edgeCoord hσ z
  have her (z : ℂ) : (e z.re).re = (e z).re := by simp [he, edgeCoord]
  have hbar := h.isBarrier 0 le_rfl (by
    rw [mul_zero]
    exact (inv_nonneg.2 (hμ0.le.trans D.le)).trans D.inv_le_integral)
  have hx₀ : x₀ < 0 := h.lt_axis.trans (div_neg_of_neg_of_pos
    (neg_neg_of_pos (D.field.delay_pos hμ0 hd.le j)) (by linarith))
  obtain ⟨M₀, hM₀⟩ := h.exists_bound
  have hW := h.isWalled
  have hU : IsOpen (edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) :=
    isOpen_Ioo.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous)
  have hmem {z : ℂ} (hz : z.re ∈ Ioo (x₁ - 2 * (4 * D.μ)) (ℓ / 4)) :
      e z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) := by
    change (e (e z)).re ∈ Ioo _ _
    rw [hee]
    exact ⟨by linarith [hz.1], hz.2⟩
  have hfd {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f (edgePart j (x₁ - 8 * D.μ) (ℓ / 4))) {z : ℂ}
      (hz : z.re ∈ Ioo (x₁ - 2 * (4 * D.μ)) (ℓ / 4)) :
      fderiv ℝ (fun z => f (e z)) z I = fderiv ℝ f (e z) I := by
    have h1 := ((hf.contDiffAt (hU.mem_nhds (hmem hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_edgeCoord (zeroSign j) z)
    exact (DFunLike.congr_fun h1.fderiv I).trans (congrArg (fderiv ℝ f (e z))
      ((reSign_apply _ I).trans (by apply Complex.ext <;> simp)))
  have hvol : MeasurePreserving fun x : ℝ => (e x).re := by
    rcases zeroSign_eq j with h1 | h1
    · have h2 : (fun x : ℝ => (e x).re) = fun x => 1 - x := funext fun x => by
        simp only [he, h1, edgeCoord, ofReal_re]
        ring
      exact h2 ▸ Measure.measurePreserving_sub_left volume 1
    · have h2 : (fun x : ℝ => (e x).re) = id := funext fun x => by
        simp [he, h1, edgeCoord]
      exact h2 ▸ .id _
  have hpage {z : ℂ} (h1 : (e z).re ∈ Icc 0 1 ∨ z.re ∈ Icc 0 1) :
      (e z).re ∈ Icc 0 1 ∧ z.re ∈ Icc 0 1 := by
    rcases zeroSign_eq j with h2 | h2 <;> simp only [he, h2, edgeCoord, mem_Icc] at h1 ⊢ <;>
      rcases h1 with h1 | h1 <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
  obtain ⟨G, G', N, N', h1, h2⟩ := exists_isEdgeWall (M := M₀) hC hC ⟨by positivity, hμ⟩
    (by linarith [hℓ.1] : 0 < ℓ / 4) hbar.le hx₀ (hvol.measurable hW.measurableSet)
    ((hvol.measure_preimage hW.measurableSet.nullMeasurableSet).trans_le hW.volume_le)
    hbar.disjoint (m := fun z => m (e z)) (c := fun z => c' (e z))
    (hW.contDiffOn_mass.comp (contDiff_edgeCoord _).contDiffOn fun z hz => hmem hz)
    (hW.contDiffOn_shear.comp (contDiff_edgeCoord _).contDiffOn fun z hz => hmem hz)
    fun z hz => by
      rw [hfd hW.contDiffOn_mass hz, hfd hW.contDiffOn_shear hz]
      refine ⟨(hM₀ _ (hmem hz)).1, (hM₀ _ (hmem hz)).2, fun h0 => ?_, fun h0 => ?_, fun h1 _ => ?_,
        fun h1 h2 => ?_⟩
      · obtain ⟨h3, h4, -⟩ := hW.page _ (hmem hz)
          (hpage (.inr ⟨h0, by linarith [hz.2, hℓ.2]⟩)).1
        exact ⟨h3, h4⟩
      · have h3 := h0.trans h.lt_axis.le
        have h4 (z : ℂ) (hz : z.re ∈ Ioc (x₁ - 8 * D.μ) (-D.field.delay j / (1 - 2 * ε))) :=
          (h.axis (e z) (by
            change (e (e z)).re ∈ Ioc _ _
            rwa [hee])).2.1
        have h5 : x₁ - 8 * D.μ < z.re := by linarith [hz.1]
        refine (h4 z ⟨h5, h3⟩).trans (Eq.trans ?_ (h4 z.re ⟨h5, h3⟩).symm)
        simp only [← he, hee, ofReal_re]
      · exact hW.layer _ (hmem hz) (her z ▸ h1)
      · exact hW.mass _ (hmem hz) (fun h3 => h1 (by
          change (e z.re).re ∈ B
          rwa [her])) fun h3 => (hpage (.inl h3)).2.1.not_gt h2
  have h3 (t x : ℝ) (hx : x ∈ Icc x₁ 0) : m (e (x + t * I)) = G (x, t) := by
    have h4 := (h2 (x + t * I) (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact ⟨by linarith [hx.1], by linarith [hx.2, hℓ.1]⟩)).1
    simpa using h4.symm
  refine ⟨_, G, G', N, N', h1, fun z hz => ?_, fun α h0 hα => ?_⟩
  · have h4 := h2 (e z) hz
    rwa [hee] at h4
  · have hb := h.isBarrier α h0 hα
    refine ⟨(hb.le_integral 0 trivial).trans_eq (intervalIntegral.integral_congr fun x hx => ?_),
      fun t => (hb.log_le_integral (t * I) trivial).trans_eq
        (intervalIntegral.integral_congr fun x hx => ?_)⟩
    · rw [uIcc_of_le hb.le] at hx
      exact h3 0 x ⟨hx.1, hx.2.trans hb.nonpos⟩
    · rw [uIcc_of_le (hb.le.trans hb.nonpos)] at hx
      simpa using h3 t x hx

/-- **The walls of the wide strip of a disc**: those behind both edges of the pages, for all
handles. They have barriers and are high. -/
theorem DiscSetting.exists_isSlowWall [RiemannSurface S] [Nonempty S]
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hμ : 4 * D.μ ≤ 1)
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ} (hC : 1 ≤ C) {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
    {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E k' : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {n n' : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ} {B : Fin g ⊕ Fin g → Set ℝ}
    {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (hS : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E j) (k' j) (n j) (n' j) (S₀ j) (B j)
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
          HasBarriers (4 * D.μ) α β h W V
            (edgePlaces fun j => -D.field.delay j / (1 - 2 * ε)) (edgePlaces x₀) (edgePlaces x₁) ∧
          ∀ i, IsHighWall (4 * D.μ) α β (B' i) (W i) (edgePlaces x₀ i) (edgePlaces x₁ i) := by
  have hμ0 := D.pos
  have hr : 0 < 4 * D.μ := by positivity
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hd : 0 < d := two_pos.trans hP.two_lt
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  choose B' G G' N N' hG hv hα using fun j => (hS j).exists_wall hd (by linarith [hε.2]) hℓ hμ
    hC0
  have hl (i : Fin g) (z : ℂ) : (edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) z).re = z.re := by
    simp [edgeCoord, zeroSign]
  have hr' (i : Fin g) (z : ℂ) :
      (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 1 - z.re := by
    simp only [edgeCoord, zeroSign, Sum.elim_inl]
    ring
  have hx (j : Fin g ⊕ Fin g) : x₀ j < -D.field.delay j / (1 - 2 * ε) ∧
      -D.field.delay j / (1 - 2 * ε) ≤ 0 :=
    ⟨(hS j).lt_axis, div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (D.field.delay_pos hμ0 hd.le j).le) (by linarith [hε.2])⟩
  have hR (i : Fin g) : IsEdgeWall C C (4 * D.μ) (1 - edgePlaces x₀ i true)
      (1 - edgePlaces x₁ i true) (B' (.inl i)) (G (.inl i)) (G' (.inl i)) (N (.inl i))
      (N' (.inl i)) := by
    simpa [edgePlaces] using hG (.inl i)
  refine ⟨fun i => B' (.inr i) ∪ (fun x => 1 - x) ⁻¹' B' (.inl i),
    fun i => G (.inr i) - fromRight (G (.inl i)), fun i => G' (.inr i) - fromRight (G' (.inl i)),
    fun i => N (.inr i) + fromRight (N (.inl i)), fun i => N' (.inr i) + fromRight (N' (.inl i)),
    fun i z hz => ?_, fun i z hz => ?_, fun i s t => (hG (.inr i)).apply_eq hr (hG (.inl i)) s t,
    fun α β hαβ => ⟨fun i => (hG (.inr i)).isSlowWall hC0 hC0 hr (hG (.inl i)),
      fun h h0 hh => ⟨?_, fun i => ?_⟩⟩⟩
  · obtain ⟨h1, h2⟩ := hv (.inr i) z (by
      rw [hl]
      exact ⟨hz.1, by linarith [hz.2, hℓ.1]⟩)
    rw [hl] at h1 h2
    obtain ⟨h3, -, h4, -⟩ := (hG (.inl i)).page (x := 1 - z.re) (by linarith [hz.2]) z.im
    exact ⟨(congrArg₂ (· - ·) h1 h3).trans (sub_zero _),
      (congrArg₂ (· + ·) h2 h4).trans (add_zero _)⟩
  · obtain ⟨h1, h2⟩ := hv (.inl i) z (by
      rw [hr']
      exact ⟨by linarith [hz.2], by linarith [hz.1, hℓ.1]⟩)
    rw [hr'] at h1 h2
    obtain ⟨h3, -, h4, -⟩ := (hG (.inr i)).page (x := z.re) (by linarith [hz.1]) z.im
    exact ⟨(congrArg₂ (· - ·) h3 h1).trans (zero_sub _),
      (congrArg₂ (· + ·) h4 h2).trans (zero_add _)⟩
  · refine hasBarriers_of_isEdgeWall (fun i => hG (.inr i)) hR
      (fun i => ⟨(hx (.inr i)).1, (hx (.inr i)).2, ?_, ?_⟩)
      (fun i => ⟨(hαβ (.inr i)).1, (hαβ (.inl i)).2⟩) (fun i => (hα (.inr i) h h0 hh).1) fun i => ?_
    · simpa [edgePlaces] using (hx (.inl i)).2
    · simpa [edgePlaces] using (hx (.inl i)).1
    · simpa [edgePlaces] using (hα (.inl i) h h0 hh).1
  · refine IsEdgeWall.isHighWall (hG (.inr i)) (hR i) (hα (.inr i) h h0 hh).2 ?_
    simpa [edgePlaces] using (hα (.inl i) h h0 hh).2

end SeibergWitten.HeegaardPlug
