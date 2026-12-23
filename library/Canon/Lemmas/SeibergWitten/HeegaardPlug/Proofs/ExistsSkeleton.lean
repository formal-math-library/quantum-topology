/-
Every Heegaard diagram has a function with saddles at its circles.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LowerLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SkeletonField

/-!
# The skeleton of a Heegaard diagram

A Heegaard diagram with one basepoint is the diagram of a flow with one source and one sink. A
function that increases along the flow is the time of a skeleton, and the orbits are its lines. So
the field of the flow, which is compatible with the diagram, runs along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.exists_skeleton`: the skeleton.
-/

open FloerAnalysis Filter Function HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- **The skeleton of a Heegaard diagram.** -/
theorem exists_skeleton [T2Space M] [CompactSpace M] [ConnectedSpace M] [RiemannSurface S]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {a b : Fin (g + 1 - 1) → Circle → S} {z : S}
    {ι : S → M} (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι) {K : Set S} (hK : IsClosed K) (hKa : ∀ i, Disjoint (range (a i)) K)
    (hKb : ∀ i, Disjoint (range (b i)) K) : ∃ L : Skeleton o ι a b,
      (∀ i, Disjoint (L.lower.annulus i).target K) ∧
      (∀ i, Disjoint (L.upper.annulus i).target K) ∧ ∃ w, L.IsField w ∧
        IsGeneratorSpinClass.IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w := by
  obtain ⟨N, H, m, Φ, φ, e, e', hΦ, hΦ₁, hΦ₂, ha, hb⟩ :=
    FloerAnalysis.SpinClass.exists_heegaardFlow hD
  have hC := hD.complexStructure
  have := SmoothEmbedding.isManifold_real S
  have : Nonempty S := ⟨z⟩
  have : CompactSpace S := φ.toHomeomorph.symm.compactSpace
  obtain ⟨f, hf⟩ := exists_isHeight m
  have hz : H.reverse.zeros 1 = H.zeros 2 := H.toLinearZeroFlow.reverse_zeros (i := 1) (by norm_num)
  have hc : ∀ c : Circle → S, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (ι ∘ c) → IsCompact (range c) :=
    fun c h => isCompact_range (hC.isEmbedding.continuous_iff.2 h.contMDiff.continuous)
  obtain ⟨κ, hκ₁, hκ₂, hκ0, hκ1⟩ := ((hf.exists_lowerSide Φ φ e ha hK
    (fun i => hc _ (hD.lower_isSmoothEmbedding i)) hKa).and ((hf.reverse.exists_lowerSide Φ φ
      (e'.trans (Equiv.subtypeEquivRight fun x => by rw [hz])) hb hK
      (fun i => hc _ (hD.upper_isSmoothEmbedding i)) hKb).and (Ioc_mem_nhdsGT one_pos))).exists
  obtain ⟨ρ, hρ⟩ := exists_isClock hκ0 hκ1
  obtain ⟨l, hl, hls, hlm, hlt⟩ := hf.exists_line hρ Φ φ e e' ha hb
  obtain ⟨L, hLK⟩ := hκ₁ ρ hρ l hlm
  have hr : (fun x => ρ (3 - f (Φ.symm x))) = fun x => 3 - ρ (f (Φ.symm x)) :=
    funext fun x => hρ.apply_sub _
  have hU := hκ₂ ρ hρ (reverseTime.trans l) fun p s => by
    have h := hlm p (-s)
    have h1 : ρ (3 - f (m.collar (φ p, -s))) = 3 - ρ (f (m.collar (φ p, -s))) := hρ.apply_sub _
    change (p, ρ (3 - f (m.collar (φ p, -s)))) ∈ (reverseTime.trans l).source ∧
      l (p, 3 - ρ (3 - f (m.collar (φ p, -s)))) = Φ (m.collar (φ p, -s))
    rw [h1, sub_sub_cancel]
    refine ⟨⟨trivial, ?_⟩, h.2⟩
    change (p, 3 - (3 - ρ (f (m.collar (φ p, -s))))) ∈ l.source
    rw [sub_sub_cancel]
    exact h.1
  rw [hr] at hU
  obtain ⟨U, hUK⟩ := hU
  have h0 : ∀ p, (p, 3 / 2) ∈ l.source ∧ l (p, 3 / 2) = ι p := fun p => by
    have h := hlm p 0
    rwa [hf.apply_collar, hρ.apply_middle, hΦ] at h
  refine ⟨{
    time := fun x => ρ (f (Φ.symm x))
    line := l
    contMDiff_time := hρ.contDiff.contMDiff.comp (hf.contMDiff.comp Φ.symm.contMDiff)
    isSmoothChart_line := hl
    line_source := hls
    line_apply := fun p => (h0 p).2
    time_line := fun q hq => ?_
    isPositiveLine := isPositiveLine_of_isSurfaceComplexStructure hC hl (fun p => ?_)
      (fun p => (h0 p).1) (fun p => (h0 p).2) fun p => ?_
    lower := L
    upper := U }, hLK, hUK, pushField (𝓡 3) (𝓡 3) Φ H.field, ⟨fun x hx => ?_, fun p => ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := hlt q hq
    have h := (hlm q.1 s).2
    rw [← hs] at h
    rw [h, Φ.symm_apply_apply, hs]
  · rw [hls]
    refine ⟨fun x hx y hy t ht => ⟨hx.1, ⟨hx.2.1.1.trans_le ht.1, ht.2.trans_lt hy.2.1.2⟩,
      fun h => hx.2.2.1 (ht.1.trans h), fun h => hy.2.2.2 (h.trans ht.2)⟩⟩
  · have h1 : ∀ᶠ t in 𝓝 (3 / 2 : ℝ), (p, t) ∈ l.source :=
      (l.open_source.preimage (Continuous.prodMk_right p)).mem_nhds (h0 p).1
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht'
    obtain ⟨s, hs⟩ := hlt _ ht
    have h := (hlm p s).2
    rw [← hs] at h
    rw [h, ← hΦ₂]
    refine mem_image_of_mem _ ?_
    have hs0 : 0 ≤ s := not_lt.1 fun hs0 => by
      have h2 := hf.strictMono (field_collar_ne_zero (m := m) (φ p, 0)) hs0
      simp only [← m.collar_eq_flow, hf.apply_collar] at h2
      have h3 := hρ.strictMono h2
      rw [← hs, hρ.apply_middle] at h3
      exact h3.not_gt ht'
    rw [show m.collar (φ p, s) = m.reverse.collar (φ p, -s) by rw [m.reverse_collar, neg_neg]]
    exact m.reverse.collar_mem_sideBelow_iff.2 (neg_nonpos.2 hs0)
  · obtain ⟨y, rfl⟩ := Φ.surjective x
    have hy : H.field y ≠ 0 := fun h => hx ((pushField_diffeomorph_eq_zero_iff Φ H.field y).2 h)
    have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => ρ (f (Φ.symm x))) (Φ y) :=
      (hρ.contDiff.contMDiff.comp (hf.contMDiff.comp Φ.symm.contMDiff)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp y hF (Φ.mdifferentiable (by simp) y)
    have h2 : (fun x => ρ (f (Φ.symm x))) ∘ Φ = ρ ∘ f :=
      funext fun x => congrArg (fun x => ρ (f x)) (Φ.symm_apply_apply x)
    have h3 := mfderiv_comp y (hρ.contDiff.contMDiff.mdifferentiableAt (by simp) (x := f y))
      (hf.contMDiff.mdifferentiableAt (by simp))
    rw [h2, h3] at h1
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => ρ (f (Φ.symm x))) (Φ y)
    let r : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (H.field y)
    have h4 : A (pushField (𝓡 3) (𝓡 3) Φ H.field (Φ y)) = fderiv ℝ ρ (f y) r :=
      (congrArg A (pushField_diffeomorph_apply Φ H.field y)).trans
        ((congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => B (H.field y)) h1.symm).trans
          (congrArg (fun B : ℝ →L[ℝ] ℝ => B r) mfderiv_eq_fderiv))
    have h5 : fderiv ℝ ρ (f y) r = r * deriv ρ (f y) := by
      rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact (mul_pos (hf.pos y hy) (hρ.deriv_pos (f y))).trans_eq (h4.trans h5).symm
  · refine ⟨fun s => Φ (H.flow s (m.collar (φ p, 0))),
      isMIntegralCurve_pushField Φ (H.isFlow.isIntegralCurve _), ?_, ?_⟩
    · exact (congrArg Φ (H.isFlow.map_zero _)).trans (hΦ p)
    · have h1 (s : ℝ) : H.flow s (m.collar (φ p, 0)) = m.collar (φ p, s) :=
        (m.collar_eq_flow _ s).symm
      simp only [h1]
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨(hlm p s).1, rfl⟩, (hlm p s).2⟩
      · rintro ⟨q, ⟨hq, rfl⟩, rfl⟩
        obtain ⟨s, hs⟩ := hlt q hq
        have h := (hlm q.1 s).2
        rw [← hs] at h
        exact ⟨s, h.symm⟩
  · have key := FloerAnalysis.SpinClass.isCompatibleField_middleSurface m
      (α := fun i z => m.collar (φ (a i z), 0)) (β := fun i z => m.collar (φ (b i z), 0)) e e'
      (fun i => by rw [← ha, ← range_comp, ← range_comp]; rfl)
      (fun i => by rw [← hb, ← range_comp, ← range_comp]; rfl)
    have h' := isCompatibleField_pushField Φ key
    have hc : ∀ γ : Fin (g + 1 - 1) → Circle → S,
        (fun i => Φ ∘ fun z => m.collar (φ (γ i z), 0)) = fun i => ι ∘ γ i := fun γ =>
      funext fun i => funext fun z => hΦ _
    simpa only [hΦ₁, hΦ₂, hc] using h'

end SeibergWitten.HeegaardPlug
