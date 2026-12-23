/-
Charts in which the curves of two crossing families lie on the axes.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening

/-!
# Charts at the points of two families of curves

* `SeibergWitten.HeegaardPlug.exists_axes`: a chart at a point of the curves in which every curve
  lies on one of the axes.
-/

open Filter Set Topology HeegaardFloer FloerAnalysis HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {α β : Fin d → Circle → S}

/-- A chart at a point of two crossing families of curves in which every curve lies on an axis. -/
theorem exists_axes (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hαs : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α k (Circle.exp θ))
    (hβs : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β k (Circle.exp θ)) {p : S}
    (hp : p ∈ circleSet α ∪ circleSet β) {U : Set S} (hU : U ∈ 𝓝 p) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening ⊤ p Ψ ∧ Ψ.source ⊆ U ∧
      (∀ γ ∈ range α ∪ range β, (∀ x ∈ Ψ.source, x ∈ range γ → (Ψ x).im = 0) ∨
        ∀ x ∈ Ψ.source, x ∈ range γ → (Ψ x).re = 0) ∧
      (p ∈ circleSet α ∩ circleSet β → ∀ x ∈ Ψ.source, (x ∈ circleSet α ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet β ↔ (Ψ x).re = 0)) := by
  have key : ∀ {α β : Fin d → Circle → S}, IsCurveFamily α → IsCurveFamily β →
      (∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α k (Circle.exp θ)) → p ∈ circleSet α →
      p ∉ circleSet β → ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening ⊤ p Ψ ∧ Ψ.source ⊆ U ∧
        ∀ γ ∈ range α ∪ range β, ∀ x ∈ Ψ.source, x ∈ range γ → (Ψ x).im = 0 := by
    intro α β hα hβ hαs hp hp'
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have hB : IsClosed (circleSet β) := isClosed_iUnion_of_finite hβ.isClosed_range
    obtain ⟨r, Ψ, -, -, hΨ, hsub, -, hax⟩ := exists_straightening_arc (n := ⊤) (by simp) hα hαs i θ
      (inter_mem hU (hB.isOpen_compl.mem_nhds hp'))
    refine ⟨Ψ, hΨ, fun x hx => (hsub hx).1, ?_⟩
    rintro γ (⟨k, rfl⟩ | ⟨k, rfl⟩) x hx hxk
    · exact (hax x hx).1 (mem_iUnion.2 ⟨k, hxk⟩)
    · exact absurd (mem_iUnion.2 ⟨k, hxk⟩) (hsub hx).2
  by_cases hpα : p ∈ circleSet α
  · by_cases hpβ : p ∈ circleSet β
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpα
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 hpβ
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
      obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hsub, -, -, hax⟩ := exists_straightening_crossing (n := ⊤)
        (by simp) hα hβ hαβ hαs hβs ht.symm hU
      refine ⟨Ψ, hΨ, hsub, ?_, fun _ => hax⟩
      rintro γ (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact .inl fun x hx hxk => (hax x hx).1.1 (mem_iUnion.2 ⟨k, hxk⟩)
      · exact .inr fun x hx hxk => (hax x hx).2.1 (mem_iUnion.2 ⟨k, hxk⟩)
    · obtain ⟨Ψ, hΨ, hsub, hax⟩ := key hα hβ hαs hpα hpβ
      exact ⟨Ψ, hΨ, hsub, fun γ hγ => .inl (hax γ hγ), fun h => absurd h.2 hpβ⟩
  · obtain ⟨Ψ, hΨ, hsub, hax⟩ := key hβ hα hβs (hp.resolve_left hpα) hpα
    exact ⟨Ψ, hΨ, hsub, fun γ hγ => .inl (hax γ hγ.symm), fun h => absurd h.1 hpα⟩

end SeibergWitten.HeegaardPlug
