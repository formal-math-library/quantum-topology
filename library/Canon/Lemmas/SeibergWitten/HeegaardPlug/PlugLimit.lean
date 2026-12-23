/-
Limits of sequences of solutions on a manifold with a plug exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Limits exist

A sequence of solutions on a manifold with a plug, whose masses are bounded at all visible points,
has a subsequence whose zeros tend to holomorphic curves over the pages, outside the plug, and near
the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.IsPlugSequence.exists_hasLimit`: limits exist.
-/

open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}

/-- **Limits exist**, for subsequences, if the masses are bounded. -/
theorem IsPlugSequence.exists_hasLimit (h : IsPlugSequence F A D P)
    (hb : ∀ y ∈ (F 0).visible, P.IsBoundedAt y) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞),
      HasLimit (P.comp hφ) (F 0) N B E := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have h₁ (q : ℂ × S) (hq : (q.2, 2 - q.1.re) ∈ (F 0).page.source) :
      ((F 0).pageMap q).2 ∈ (F 0).visible := .inl (.inl ((F 0).page.map_source hq))
  have h₂ (q : ℂ × ℂ) (hq : (q.2, 2 - q.1.re) ∈ (F 0).back.source) :
      ((F 0).backMap q).2 ∈ (F 0).visible := .inl (.inr ((F 0).back.map_source hq))
  have h₃ (q : ℂ × ℂ) (hq : ‖q.2‖ < (F 0).short.radius) :
      ((F 0).tubeMap q).2 ∈ (F 0).visible :=
    .inr ⟨_, by simpa [Complex.norm_exp] using hq, rfl⟩
  obtain ⟨φ₁, hφ₁, N, hN⟩ := PathSequence.exists_forall_tendstoAt
    ((F 0).page.open_source.preimage (f := fun q : ℂ × S => (q.2, 2 - q.1.re)) (by fun_prop))
    (fun q hq => h.isBoxAt_pageMap hq) (fun q hq => h.isSteadyAt (h₁ q hq))
    fun q hq => hb _ (h₁ q hq)
  obtain ⟨φ₂, hφ₂, B, hB⟩ := PathSequence.exists_forall_tendstoAt (P := P.comp hφ₁)
    ((F 0).back.open_source.preimage (f := fun q : ℂ × ℂ => (q.2, 2 - q.1.re)) (by fun_prop))
    (fun q hq => (h.isBoxAt_backMap hq).comp hφ₁) (fun q hq => (h.isSteadyAt (h₂ q hq)).comp hφ₁)
    fun q hq => (hb _ (h₂ q hq)).comp hφ₁
  obtain ⟨φ₃, hφ₃, E, hE⟩ := PathSequence.exists_forall_tendstoAt (P := (P.comp hφ₁).comp hφ₂)
    (isOpen_lt (f := fun q : ℂ × ℂ => ‖q.2‖) (by fun_prop) continuous_const)
    (fun q hq => ((h.isBoxAt_tubeMap hq).comp hφ₁).comp hφ₂)
    (fun q hq => ((h.isSteadyAt (h₃ q hq)).comp hφ₁).comp hφ₂)
    fun q hq => ((hb _ (h₃ q hq)).comp hφ₁).comp hφ₂
  have h₄ := hφ₂.comp hφ₃
  exact ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp h₄, N, B, E, fun q hq => (hN q hq).comp (hφ₁.comp h₄) h₄ .rfl,
    fun q hq => (hB q hq).comp h₄ hφ₃ .rfl, hE⟩

end SeibergWitten.HeegaardPlug
