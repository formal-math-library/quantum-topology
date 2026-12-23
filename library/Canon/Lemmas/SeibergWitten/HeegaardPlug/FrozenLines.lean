/-
Strips of a moving surface at one time, continued to all times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis

/-!
# Frozen strips

While the clock of a slide stands still, its strips do not move. So the strips at one such time are
the strips of a surface at rest: they are continued to all times.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.FollowLines.freeze`: the strips of a slide.
* `SeibergWitten.HeegaardPlug.AlignedField.FollowsAxis.freeze`: their parts on the axes.
-/

open Complex Filter HeegaardFloer Manifold Set SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The wall behind an edge of a line at rest depends on the place alone. -/
private theorem edgeMass_eq {c₁ D : ℝ} {ν : ℂ × ℝ → ℂ} {ξ f : ℝ → ℝ} {z z' : ℂ} (h : z.re = z'.re) :
    edgeMass c₁ d μ D ν (fun q => ξ q.2) (fun q => (0, f q.2.2)) z =
      edgeMass c₁ d μ D ν (fun q => ξ q.2) (fun q => (0, f q.2.2)) z' := by
  have h1 : fderiv ℝ (fun z : ℂ => f (-c₁ * z.re)) z =
      fderiv ℝ (fun z : ℂ => f (-c₁ * z.re)) z' := by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z : ℂ => f (-c₁ * z.re)) (x := z) (z' - z)
    simpa [h] using h1
  simp only [edgeMass, edgeTime, guideField, h, h1]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a map to the product with the line does not see the time. -/
private theorem mfderiv_add_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : W → ℝ × M} {r : ℝ} (h : ∀ x, g x = ((f x).1 + r, (f x).2)) (x a : W) :
    (mfderiv 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) g x a : ℝ × EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x a := by
  have h1 {f g : W → ℝ × M} {r : ℝ} (h : ∀ x, g x = ((f x).1 + r, (f x).2)) {f' : _}
      (hf : HasMFDerivAt 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x f') :
      HasMFDerivAt 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) g x
        (((ContinuousLinearMap.id ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ ℝ _).comp f')).prod
          ((ContinuousLinearMap.snd ℝ ℝ _).comp f')) := by
    rw [funext h]
    exact (((hasFDerivAt_id (f x).1).add_const r).hasMFDerivAt.comp x
      ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (f x)).comp x hf)).prodMk
        ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (f x)).comp x hf)
  by_cases hf : MDifferentiableAt 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x
  · exact congrArg (· a) (h1 h hf.hasMFDerivAt).mfderiv
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt fun hg =>
      hf (h1 (r := -r) (fun x => by simp [h]) hg.hasMFDerivAt).mdifferentiableAt]
    rfl

namespace AlignedField

section OneStrip

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {k : Fin g ⊕ Fin g} {u : ℂ} {ξ f : ℝ → ℝ}
  {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c' : ℂ → ℝ}

/-- A line at one time of rest. -/
theorem FollowsLine.freeze {z : ℂ} {r : ℝ} (h : N.FollowsLine e k u ξ f F₁ E m c' ⟨z.re, r⟩) :
    N.FollowsLine e k u ξ f (fun z => ((1 - 2 * ε) * z.im, (F₁ ⟨z.re, r⟩).2)) (fun z => E ⟨z.re, r⟩)
      (fun z => m ⟨z.re, r⟩) (fun z => c' ⟨z.re, r⟩) z :=
  ⟨Prod.ext rfl (congrArg Prod.snd h.eq :), h.mass.trans (edgeMass_eq rfl), h.shear, h.frame⟩

/-- **A strip on the axis** of a handle at one time, continued to all times. -/
theorem FollowsAxis.freeze {Γ : EdgeAxis w d} {x : ℝ} (h : N.FollowsAxis Γ k u x F₁ E m c')
    (r : ℝ) : N.FollowsAxis Γ k u x (fun z => ((1 - 2 * ε) * z.im, (F₁ ⟨z.re, r⟩).2))
      (fun z => E ⟨z.re, r⟩) (fun z => m ⟨z.re, r⟩) fun z => c' ⟨z.re, r⟩ := by
  intro z hz hz'
  obtain ⟨h1, h2, h3, h4⟩ := h ⟨z.re, r⟩ hz hz'
  exact ⟨Prod.ext rfl (congrArg Prod.snd h1 :), h2, h3, h4⟩

end OneStrip

variable {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {τ : Fin g ≃ Fin g} {v : Fin g → ℂ}
  {x y₁ : Fin g ⊕ Fin g → ℝ} {ξ f : Fin g ⊕ Fin g → ℝ → ℝ} {F₁ : Fin g → ℂ → ℝ × M}
  {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c' : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ}
  {J : Set ℝ} {r : ℝ}

/-- **The strips at one time of rest**, continued to all times. -/
theorem FollowLines.freeze (h : N.FollowLines e τ v x y₁ ξ f F₁ E m c' A₁ A₁' Q J)
    (hr : (1 - 2 * ε) * r ∈ J) (hy : ∀ j, y₁ j < 8 * μ) :
    N.FollowLines e τ v x y₁ ξ f (fun i z => ((1 - 2 * ε) * z.im, (F₁ i ⟨z.re, r⟩).2))
      (fun i z => E i ⟨z.re, r⟩) (fun i z => m i ⟨z.re, r⟩) (fun i z => c' i ⟨z.re, r⟩)
      (fun i z => A₁ i ⟨z.re, r⟩) (fun i z => A₁' i ⟨z.re, r⟩) (fun i z => Q i ⟨z.re, r⟩) univ := by
  -- the pages at two times
  have h1 (z : ℂ) (p : S) : F.pageMap (ε + (1 - 2 * ε : ℝ) * z, p) =
      ((F.pageMap (ε + (1 - 2 * ε : ℝ) * (⟨z.re, r⟩ : ℂ), p)).1 + (1 - 2 * ε) * (z.im - r),
        (F.pageMap (ε + (1 - 2 * ε : ℝ) * (⟨z.re, r⟩ : ℂ), p)).2) := by
    refine Prod.ext ?_ ?_
    · simp [PlugField.pageMap, discMap]
      ring
    · simp [PlugField.pageMap, discMap]
  exact
    { contDiff := h.contDiff
      pos := h.pos
      exists_eq_add := h.exists_eq_add
      eventually_eq_zero := h.eventually_eq_zero
      add_eq := fun i z s _ _ _ => by simp
      page := fun i z hz _ => by
        obtain ⟨h2, -⟩ := h.add_eq i ⟨z.re, r⟩ 0 ⟨by linarith [hy (.inr (τ i)), hz.1],
          by linarith [hy (.inl i), hz.2]⟩ hr (by simpa using hr)
        have h3 : (F₁ i ⟨z.re, r⟩).1 = (1 - 2 * ε) * r := by simpa using congrArg Prod.fst h2
        rw [h1, ← h.page i ⟨z.re, r⟩ hz hr, h3]
        exact Prod.ext (by ring) rfl
      frame := fun i z hz _ b =>
        (h.frame i ⟨z.re, r⟩ hz hr b).trans (mfderiv_add_time (fun y => h1 z _) _ _).symm
      line := fun i k hk z hz _ => (h.line i k hk ⟨z.re, r⟩ hz hr).freeze }

end AlignedField

end SeibergWitten.HeegaardPlug
