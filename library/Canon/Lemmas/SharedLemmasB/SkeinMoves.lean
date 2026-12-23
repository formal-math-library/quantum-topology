import Canon.Lemmas.SharedLemmasB.SkeinStrips
import Canon.Lemmas.SharedLemmasB.SkeinTubes

/-!
# Moved tubes
-/

open Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- A homeomorphism isotopic to the identity carries a family of bands to the annuli of a framed
link given by tubes, which is isotopic to every framed link whose annuli are the bands; the
cross-sections of the bands are carried to cross-sections of the annuli. -/
theorem exists_movedLink [T2Space M] (o : Manifold.Orientation J M)
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily J b)
    {h : C(M, M)}
    (hh : (ContinuousMap.id M).HomotopicWith h fun f => ∃ e : M ≃ₜ M, ⇑e = ⇑f) :
    ∃ T : FramedLink M, T.ribbon = h '' Skein.bandSet b ∧
      (∀ T' : FramedLink M, T'.ribbon = Skein.bandSet b → T'.Isotopic T) ∧
      ∀ i s, ∃ k α, T.ribbonMap '' T.arcFibre k α = h '' ((fun t => b i (s, t)) '' Icc (-1) 1) := by
  obtain ⟨f, hf, hfb⟩ := exists_tubes o hE hb
  have hinj : Function.Injective h := by
    obtain ⟨K⟩ := hh
    obtain ⟨e, he⟩ := K.prop 1
    have : ⇑e = ⇑h := by
      rw [he]
      exact funext fun x => K.apply_one x
    rw [← this]
    exact e.injective
  have hset : {x | ∃ k θ s, h (f k (θ, FramedLink.band s,
      ⟨1 / 2, by norm_num, by norm_num⟩)) = x} = h '' Skein.bandSet b := by
    ext x
    constructor
    · rintro ⟨i, θ, t, rfl⟩
      obtain ⟨s, rfl⟩ := exists_circleExp_eq θ
      exact ⟨_, ⟨i, s, 2 * t - 1, abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩,
        (hfb i s t).symm⟩, rfl⟩
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      refine ⟨i, Circle.exp (2 * Real.pi * s), ⟨(t + 1) / 2, by linarith [(abs_le.1 ht).1],
        by linarith [(abs_le.1 ht).2]⟩, ?_⟩
      rw [hfb]
      congr 3
      ring
  refine ⟨⟨Fin n, fun i => h.comp (f i), fun p q hpq => hf (hinj hpq)⟩, hset,
    fun T' hT' => ⟨h, hh, ?_⟩, fun i s => ⟨i, 2 * Real.pi * s, ?_⟩⟩
  · rw [hT']
    exact hset.symm
  · ext x
    constructor
    · rintro ⟨⟨k, θ, t⟩, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨_, ⟨2 * t - 1, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩,
        congrArg h (hfb k s t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨(i, Circle.exp (2 * Real.pi * s), ⟨(t + 1) / 2, by linarith [ht.1],
        by linarith [ht.2]⟩), ⟨rfl, rfl⟩, ?_⟩
      refine (congrArg h (hfb i s _)).trans ?_
      show h (b i (s, 2 * ((t + 1) / 2) - 1)) = h (b i (s, t))
      congr 3
      ring

end SharedLemmasB
