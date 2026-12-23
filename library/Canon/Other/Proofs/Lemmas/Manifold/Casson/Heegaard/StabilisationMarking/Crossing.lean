import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SideOrientation

/-!
# A positive crossing in the surface gives a crossing chart

Two loops of the splitting surface that leave and return along the axes of a positive plane in
the surface do so along the first two axes of a side chart, in any neighbourhood of the crossing.

## Main results

* `Canon.CassonHeegaard.exists_isSideChart_crossing`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M} {h : IsHeegaardSplitting g U V}

/-- Loops along the axes of a positive plane run along those of a side chart inside a given open
set. -/
theorem exists_isSideChart_crossing {y : ↥(U ∩ V)} (p q : Path y y) {f : ℂ → ↥(U ∩ V)}
    (hf : IsOpenEmbedding f) (hpos : (sideOrientation o h).IsPositiveAt f 0) (hf0 : f 0 = y)
    (hax : ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s : ℝ, 0 < s ∧ p t = f s) ∧ (∃ s : ℝ, s < 0 ∧ p (σ t) = f s) ∧
      (∃ s : ℝ, 0 < s ∧ q t = f (s * Complex.I)) ∧
      ∃ s : ℝ, s < 0 ∧ q (σ t) = f (s * Complex.I))
    {N : Set M} (hN : IsOpen N) (hy : (y : M) ∈ N) :
    ∃ ψ, IsSideChart o U V ψ ∧ range ψ ⊆ N ∧ ψ 0 = y ∧
      ∀ᶠ t : I in 𝓝[≠] 0,
        (∃ s > 0, (p t : M) = ψ (EuclideanSpace.single 0 s)) ∧
        (∃ s < 0, (p (σ t) : M) = ψ (EuclideanSpace.single 0 s)) ∧
        (∃ s > 0, (q t : M) = ψ (EuclideanSpace.single 1 s)) ∧
        (∃ s < 0, (q (σ t) : M) = ψ (EuclideanSpace.single 1 s)) := by
  obtain ⟨ψ, hψ, hψN, hψ0, δ, hδ, hψax⟩ :=
    exists_isSideChart_of_isPositiveAt hf hpos hN (hf0.symm ▸ hy)
  refine ⟨ψ, hψ, hψN, hψ0.trans (congrArg Subtype.val hf0), ?_⟩
  -- near their ends the loops stay where the axes are short
  have hO : f '' ball 0 δ ∈ 𝓝 y :=
    hf0 ▸ (hf.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem f (mem_ball_self hδ))
  have hnear : ∀ c : C(I, ↥(U ∩ V)), c 0 = y → ∀ᶠ t in 𝓝[≠] (0 : I), c t ∈ f '' ball 0 δ :=
    fun c hc => nhdsWithin_le_nhds (c.continuous.continuousAt.preimage_mem_nhds (hc.symm ▸ hO))
  have hshort : ∀ {z : ℂ} {x : ↥(U ∩ V)}, x ∈ f '' ball 0 δ → x = f z → ‖z‖ < δ := by
    rintro z _ ⟨w, hw, rfl⟩ e
    exact hf.injective e ▸ mem_ball_zero_iff.1 hw
  filter_upwards [hax, hnear p.toContinuousMap p.source,
    hnear (p.toContinuousMap.comp ⟨σ, unitInterval.continuous_symm⟩) (by simp),
    hnear q.toContinuousMap q.source,
    hnear (q.toContinuousMap.comp ⟨σ, unitInterval.continuous_symm⟩) (by simp)]
    with t ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩, ⟨c, hc, hqc⟩, ⟨d, hd, hqd⟩⟩ h1 h2 h3 h4
  have hs : ∀ s : ℝ, ∀ x : ↥(U ∩ V), x ∈ f '' ball 0 δ →
      (x = f s ∨ x = f (s * Complex.I)) → |s| < δ := fun s x hx e => by
    rcases e with e | e <;> simpa using hshort hx e
  obtain ⟨r, hr, -, hra⟩ := (hψax a (hs a _ h1 (.inl hpa))).1
  obtain ⟨r', -, hr', hrb⟩ := (hψax b (hs b _ h2 (.inl hpb))).1
  obtain ⟨r'', hr'', -, hrc⟩ := (hψax c (hs c _ h3 (.inr hqc))).2
  obtain ⟨r''', -, hr''', hrd⟩ := (hψax d (hs d _ h4 (.inr hqd))).2
  exact ⟨⟨r, hr ha, (congrArg Subtype.val hpa).trans hra.symm⟩,
    ⟨r', hr' hb, (congrArg Subtype.val hpb).trans hrb.symm⟩,
    ⟨r'', hr'' hc, (congrArg Subtype.val hqc).trans hrc.symm⟩,
    r''', hr''' hd, (congrArg Subtype.val hqd).trans hrd.symm⟩

end Canon.CassonHeegaard

end
