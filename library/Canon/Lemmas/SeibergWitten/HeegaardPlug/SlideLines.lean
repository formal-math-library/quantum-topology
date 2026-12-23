/-
The lines of the fields of a slide.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Slide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantCopy

/-!
# The lines of a slide

The isotopy of a slide carries the lines of its fields to each other, with other speeds. So the
trajectories through the points of a generator stay on the moved lines.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsTrajectory.exists_orderIso_symm`: diffeomorphisms carry
  trajectories back.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.mem_of_isTrajectory`: the trajectories through
  the points of a generator stay on the moved lines.
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Isotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {F G : ExactField o}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΘ : IsCompactlySupportedIsotopy (𝓡 3) Θ) {s : ℝ}
  (h : pullback (𝓡 3) (𝓡 3) (Θ s) G.form = F.form)

include hΘ h

/-- An isotopy carries an exact field to one with a given one-form, if it carries the one-forms to
each other. -/
private theorem ExactField.exists_isCopy :
    ∃ C : ExactField o, F.IsCopy C (Θ s) ∧ C.form = G.form := by
  obtain ⟨C, -, -, hC, -⟩ := F.exists_copies hΘ
  refine ⟨C s, hC s, ?_⟩
  rw [← pullback_symm_pullback (Θ s) G.form, h, ← pullback_symm_pullback (Θ s) (C s).form]
  congr 1
  funext x
  ext v
  rw [show v = fun _ => v 0 from funext fun i => congrArg v (Fin.eq_zero i)]
  exact (hC s).form_apply x (v 0)

/-- **Diffeomorphisms carry trajectories back**, up to a change of time. -/
theorem ExactField.IsTrajectory.exists_orderIso_symm [CompactSpace M] {γ : ℝ → M}
    (hγ : G.IsTrajectory γ) :
    ∃ σ : ℝ ≃o ℝ, σ 0 = 0 ∧ F.IsTrajectory ((Θ s).symm ∘ γ ∘ σ) := by
  obtain ⟨C, hC, h1⟩ := ExactField.exists_isCopy hΘ h
  obtain ⟨σ, h0, hσ, -⟩ := hγ.exists_orderIso (F := C) h1.symm
  exact ⟨σ, h0, hC.isTrajectory_symm hσ⟩

/-- **Diffeomorphisms carry zeros** of exact fields to zeros. -/
theorem ExactField.field_apply_eq_zero_iff (y : M) :
    G.field (Θ s y) = 0 ↔ F.field y = 0 := by
  obtain ⟨C, hC, h1⟩ := ExactField.exists_isCopy hΘ h
  exact (ExactField.field_eq_zero_iff (by rw [h1])).trans (hC.field_eq_zero_iff y)

end Isotopy

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {j : Fin g ⊕ Fin g} {E : Slide} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

variable [RiemannSurface S] [CompactSpace S] [Nonempty S]

/-- **Trajectories through the points of a generator** stay on the moved lines. -/
theorem AlignedField.IsSlide.mem_of_isTrajectory (hK : N.IsSlide j E Θ K)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} {K₁ κ ℓ η : ℝ} (hℓ : 0 < ℓ) {G : ExactField o}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hG : N.IsGuided K₁ κ ℓ η (fun _ => x) (fun _ => G)
      (fun j => (N.guide j fun _ => x' j).curve) V) {s₁ : ℝ} (hKG : N.IsStillAt j E K x x' G s₁)
    {s : ℝ} {γ : ℝ → M} (hγ : (K s).IsTrajectory γ) {t : ℝ}
    (ht : γ t ∈ (fun y => Θ s ((Θ s₁).symm y)) '' N.stillLines x x') (t' : ℝ) :
    γ t' ∈ (fun y => Θ s ((Θ s₁).symm y)) '' N.stillLines x x' := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hS := hG.isMovingCurve_const hD hA hF hx hℓ hμ ⟨hε.1, by linarith [hε.2]⟩ hd hB
  -- the lines of the field that has the lines of the generator
  have key {β : ℝ → M} (hβ : (K s₁).IsTrajectory β) {t : ℝ} (ht : β t ∈ N.stillLines x x')
      (t' : ℝ) : β t' ∈ N.stillLines x x' := by
    have hL : IsClopen {r | β r ∈ N.stillLines x x'} := by
      refine ⟨(hG.isClosed_slice hD hF hμ hε hd hB hx hℓ).preimage hβ.continuous,
        isOpen_iff_mem_nhds.2 fun r hr => ?_⟩
      have h1 : ∀ᶠ z in 𝓝 (β r), (K s₁).field z = G.field z ∧
          (K s₁).vector ((K s₁).field z) z = G.vector (G.field z) z := by
        filter_upwards [nhds_le_nhdsSet (.inl (.inl hr)) hKG.eventually_eq] with z hz
        refine ⟨hz.1, ?_⟩
        simp only [ExactField.vector, hK.frame_eq s₁, hG.frame_eq 0, hz.1, hz.2]
      by_cases h0 : (K s₁).field (β r) = 0
      · have h2 (t : ℝ) : β t = β r := by
          simpa using hβ.eq_of_eq (s := r) (s' := 0) (isMIntegralCurve_const (x := β r)
            (by simp [ExactField.vector, h0])) rfl (t - r)
        exact univ_mem' fun t => by rwa [mem_ofPred_eq, h2]
      obtain ⟨α, hα, hα0⟩ := G.exists_isTrajectory (β r)
      have h2 (t : ℝ) : α t ∈ N.stillLines x x' :=
        hG.mem_surface_of_isTrajectory hD hF hμ hε hd hB hx hℓ (fun j s t _ => by
          simp [guide, edgeGuide, edgeCurve]) hS hα (t := 0) (by rwa [hα0, ← h1.self_of_nhds.1])
            (by rwa [hα0]) t
      have h3 := hβ.comp_add r
      have h4 : Tendsto (β ∘ (· + r)) (𝓝 0) (𝓝 (β r)) := by
        simpa using h3.continuous.tendsto 0
      have h5 : β ∘ (· + r) =ᶠ[𝓝 0] α := by
        refine isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (I := 𝓡 3)
          ((G.contMDiff_vector.of_le (by norm_num)) _) ?_ (hα.isMIntegralCurveAt 0) (by simp [hα0])
        filter_upwards [h4.eventually h1] with t ht
        exact ht.2 ▸ h3 t
      have h6 : Tendsto (· - r) (𝓝 r) (𝓝 0) := by
        simpa using (continuous_sub_right r).tendsto r
      filter_upwards [h6.eventually h5] with t ht
      have h7 : β t = α (t - r) := by simpa using ht
      exact h7 ▸ h2 _
    exact (hL.eq_univ ⟨t, ht⟩ ▸ mem_univ t' : t' ∈ {r | β r ∈ N.stillLines x x'})
  obtain ⟨z, hz, hzt⟩ := ht
  obtain ⟨β, hβ, rfl⟩ := (K s₁).exists_isTrajectory z
  obtain ⟨σ, -, hσ⟩ := ExactField.IsTrajectory.exists_orderIso_symm hK.isIsotopy
    (hK.pullback_form s) hγ
  obtain ⟨τ, hτ0, hτ⟩ := ExactField.IsTrajectory.exists_orderIso_symm hK.isIsotopy
    (hK.pullback_form s₁) hβ
  have h1 := hσ.eq_of_eq hτ (s := σ.symm t) (s' := 0) (by simp [hτ0, ← hzt])
    (σ.symm t' - σ.symm t)
  refine ⟨_, key hβ hz (τ (σ.symm t' - σ.symm t)), ?_⟩
  simpa using (congrArg (Θ s) h1).symm

end SeibergWitten.HeegaardPlug
