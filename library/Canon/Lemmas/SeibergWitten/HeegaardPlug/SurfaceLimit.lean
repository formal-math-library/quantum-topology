/-
The surfaces of the ends of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuided

/-!
# Limits of the surface of a disc

At its ends a holomorphic disc tends to constant discs. So the surface of the disc, moved in time,
tends to those of the ends.

## Main results

* `SymmetricProductSpace.exists_tendsto_of_mem_points`: points of tuples that tend to a tuple.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_tendsto_surface`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

/-- Tuples that tend to a tuple have points that tend to each of its points. -/
theorem SymmetricProductSpace.exists_tendsto_of_mem_points {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {d : ℕ}
    {v : ℕ → SymmetricProductSpace S d} {z : SymmetricProductSpace S d}
    (hv : Tendsto v atTop (𝓝 z)) {p : S} (hp : p ∈ points z) :
    ∃ q : ℕ → S, Tendsto q atTop (𝓝 p) ∧ ∀ i, q i ∈ points (v i) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let := TopologicalSpace.metrizableSpaceMetric S
  choose f hf using fun i => mk_surjective (v i)
  obtain ⟨f₀, rfl⟩ := mk_surjective z
  obtain ⟨k₀, rfl⟩ := mem_points_mk.1 hp
  have : Nonempty (Fin d) := ⟨k₀⟩
  choose k hk using fun i => Finite.exists_min fun k => dist (f i k) (f₀ k₀)
  refine ⟨fun i => f i (k i), Metric.tendsto_nhds.2 fun δ hδ => ?_,
    fun i => hf i ▸ mem_points_mk.2 ⟨k i, rfl⟩⟩
  have h₁ := isOpenMap_mk.image_mem_nhds (x := f₀)
    ((continuous_apply k₀).continuousAt.preimage_mem_nhds (ball_mem_nhds (f₀ k₀) hδ))
  filter_upwards [hv h₁] with i ⟨f', hf', hfi⟩
  obtain ⟨k', hk'⟩ := mem_points_mk.1 (show f' k₀ ∈ points (mk (f i)) from
    hf i ▸ hfi ▸ mem_points_mk.2 ⟨k₀, rfl⟩)
  exact (hk i k').trans_lt (hk' ▸ hf')

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The surfaces of the ends** of a disc are the limits of the surface of the disc. -/
theorem AlignedField.exists_tendsto_surface [RiemannSurface S] [CompactSpace S]
    (N : AlignedField F A H P ν ε δ μ B) {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) {κ ℓ : ℝ} {C : ℕ → ℝ}
    {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j))
    (hμ : μ ∈ Ioo 0 ℓ) (hε : ε ∈ Ioo 0 (1 / 2)) (hδ : 0 < δ) (hκ : 0 < κ) {l : Filter ℝ}
    {z : SymmetricProductSpace S g} (hz : l = atBot ∧ z = x ∨ l = atTop ∧ z = y)
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, Tendsto (fun s => f j (s, 0)) l (𝓝 (x' j : ℂ)))
    {s : ℕ → ℝ} (hs : Tendsto s atTop l) {p : ℝ × M}
    (hp : p ∈ N.surface (fun _ => z) fun j => (N.guide j fun _ => x' j).curve) :
    ∃ p' : ℕ → ℝ × M, Tendsto p' atTop (𝓝 p) ∧ ∀ᶠ i in atTop, ((p' i).1 + s i, (p' i).2) ∈
      N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) fun j => (N.guide j (f j)).curve := by
  have hsl (t : ℝ) : Tendsto (fun i => t + s i) atTop l := by
    rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [tendsto_atBot_add_const_left _ t hs, tendsto_atTop_add_const_left _ t hs]
  rcases hp with (⟨ζ, hζ, p₀, hp₀, hpc, rfl⟩ | ⟨j, t, ht, hjt⟩) | hp
  · -- the pages
    have h₁ : Tendsto (fun i => narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im))
        ⟨ζ.re, ζ.im + s i⟩) atTop (𝓝 z) := by
      have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
      have h₁ : Tendsto (fun i => (ζ.im + s i) / (1 - 2 * ε + 2 * μ)) atTop l := by
        rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [(hsl _).atBot_div_const hl, (hsl _).atTop_div_const hl]
      have h₂ : Tendsto (fun i => let ζ' := ((⟨ζ.re, ζ.im + s i⟩ : ℂ) - (ε - μ : ℝ)) /
          (1 - 2 * ε + 2 * μ : ℝ); (ζ'.re, ζ'.im)) atTop
            (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) := by
        refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (h₁.congr fun i => ?_),
          tendsto_principal.2 (.of_forall fun i => ⟨?_, trivial⟩)⟩
        · simp only [Function.comp_apply, div_ofReal_im, sub_im, ofReal_im, sub_zero]
        · simp only [div_ofReal_re, sub_re, ofReal_re]
          exact ⟨div_nonneg (by linarith [hζ.1, hμ.1]) hl.le,
            (div_le_one hl).2 (by linarith [hζ.2, hμ.1])⟩
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(GLUB.tendsto_stripForm_atBot hu).comp h₂, (GLUB.tendsto_stripForm_atTop hu).comp h₂]
    obtain ⟨q, hq, hqi⟩ := exists_tendsto_of_mem_points h₁ hp₀
    have h₂ : (p₀, 2 - ζ.re) ∈ F.page.source := by
      rw [F.page_source]
      exact ⟨hpc, ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩,
        fun h => absurd h (by linarith [hζ.2, hε.1]), fun h => absurd h (by linarith [hζ.1, hε.1])⟩
    refine ⟨fun i => discMap F.height F.page (ζ, q i), ?_, ?_⟩
    · have hT : 0 < T := F.long_period ▸ F.long.period_pos
      exact (((F.continuousAt_height hT hpc).tendsto.comp hq).const_sub _).prodMk_nhds
        ((F.page.continuousAt h₂).tendsto.comp (hq.prodMk_nhds tendsto_const_nhds))
    · filter_upwards [hq.eventually_ne hpc] with i hi
      exact .inl (.inl ⟨⟨ζ.re, ζ.im + s i⟩, hζ, q i, hqi i, hi,
        Prod.ext (add_sub_right_comm _ _ _) rfl⟩)
  · -- the lines
    have h₁ (s : ℝ) : (N.guide j fun _ => x' j).curve (s, t) =
        (N.guide j fun _ => x' j).curve (0, t) := by
      simp [guide, edgeGuide, edgeCurve]
    have h₂ : ((N.guide j fun _ => x' j).curve (0, t), t) ∈ lineDomain δ μ (-δ) (N.delay j) := by
      refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_⟩
      have h₂ : ((N.guide j fun _ => x' j).curve (0, t)).im = 0 := by
        simp [guide, edgeGuide, edgeCurve]
      simpa [h₂] using mul_pos hδ (Real.exp_pos _)
    have h₃ := ((N.isLineStrip j).contMDiffAt _ h₂).continuousAt.tendsto.comp
      (((N.tendsto_guide hμ.1 hμ.2 hκ hδ hδ₀ (hν j) (hf j) (hz.imp And.left And.left) (hx' j)
        ht).comp (hsl p.1)).prodMk_nhds (tendsto_const_nhds (x := t)))
    rw [← h₁ p.1, hjt] at h₃
    exact ⟨fun i => (p.1, N.line j ((N.guide j (f j)).curve (p.1 + s i, t), t)),
      tendsto_const_nhds.prodMk_nhds h₃, .of_forall fun i => .inl (.inr ⟨j, t, ht, rfl⟩)⟩
  · exact ⟨fun _ => p, tendsto_const_nhds, .of_forall fun _ => .inr hp⟩

end SeibergWitten.HeegaardPlug
