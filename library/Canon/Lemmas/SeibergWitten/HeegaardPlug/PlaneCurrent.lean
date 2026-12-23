/-
The zeros of solutions that tend to a plane outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesOfCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates

/-!
# Currents of planes

Let the zeros of a sequence of solutions for one field of the plug tend to a plane outside the plug.
Then their limit current is the integral over this plane.

## Main results

* `SeibergWitten.HeegaardPlug.IsFieldSequence.tendsto_planeIntegral`: the two-forms of the zeros.
* `SeibergWitten.HeegaardPlug.IsFieldSequence.apply_eq_planeIntegral`: the limit current.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {ε D : ℝ} {Q : PathSequence o} {σ₀ : ℂ}
  (h : IsFieldSequence F A ε D Q) (hT : 6 < T) (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))
  (hQ : ∀ x : ℂ × ℂ, (σ₀ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
    Q.TendstoAt (F.planeMap σ₀) (fun _ z => if z = 0 then 1 else 0) x)
  {θ : PathForm M} (hθ : θ.IsTest)
  (hs : θ.closedSupport ⊆ F.planeMap σ₀ '' {x | (σ₀ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)})
include h hT hσ₀ hQ hθ hs

/-- **The two-forms of the zeros** tend to the integral over the plane. -/
theorem IsFieldSequence.tendsto_planeIntegral :
    Tendsto (fun n => ∫ p : ℝ × M, θ.wedge (.ofForm F.frame (Q.form n)) p.1 p.2
      ∂(volume.prod (frameVolume F.frame))) atTop (𝓝 (F.planeIntegral F.isFrame θ σ₀)) := by
  set Ω : Set (ℂ × ℂ) := {x | (σ₀ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)}
  have hW (x : ℂ × ℂ) (hx : x ∈ Ω) := F.mem_back_source_of_mem hx hT x.1
  have hA (x : ℂ × ℂ) (hx : x ∈ Ω) : (F.planeMap σ₀ x).2 ∉ A :=
    h.backMap_notMem (q := (2 + I * (σ₀ + x.2), x.1)) (by simpa using (hW x hx).1)
  have hG := F.isComplexChart_planeMap (σ₀ := σ₀)
  have h1 := PathSequence.tendsto_wedge (k := Unit) (P := Q) (Φ := F.planeMap σ₀) (Ω := Ω)
    (N := fun _ z => if z = 0 then 1 else 0) (y := fun _ _ => (0 : ℂ)) (D := D)
    (isOpen_Ioo.preimage (by fun_prop)) (F.isBox_planeMap.injOn.mono hW)
    (fun x hx => (h.isSteadyAt (hA x hx)).isBoxAt (κ := .refl ℂ)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x.2) trivial
      (.of_forall fun n => ⟨_, hG.isOpen, hW x hx, h.field_eq n ▸ F.isBox_planeMap⟩))
    (fun x hx => h.isSteadyAt (hA x hx)) (fun x hx => h.isBoundedAt _ (hA x hx)) hQ
    (fun _ _ _ => mdifferentiableAt_const) (fun _ _ _ _ _ => rfl)
    (fun x hx => ⟨fun ⟨_, h1⟩ => if_pos h1.symm, fun h1 => if_neg fun h2 => h1 () h2.symm⟩)
    h.field_eq hθ hs
  have h2 : {ζ : ℂ | (ζ, (0 : ℂ)) ∈ Ω} = univ := eq_univ_of_forall fun ζ => by
    simpa [Ω] using hσ₀
  simp only [h2, Finset.univ_unique, Finset.sum_singleton, Measure.restrict_univ] at h1
  have h3 (γ : ℂ → ℝ × M) (hγ : (fun w => F.planeMap σ₀ (w, 0)) = γ) :
      Tendsto (fun n => ∫ p : ℝ × M, θ.wedge (.ofForm F.frame (Q.form n)) p.1 p.2
        ∂(volume.prod (frameVolume F.frame))) atTop (𝓝 (∫ w, θ.apply F.isFrame (γ w)
          (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ w (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ w I))) := by
    subst hγ
    exact h1
  exact h3 _ (funext F.planeMap_zero)

/-- **The limit current** is the integral over the plane. -/
theorem IsFieldSequence.apply_eq_planeIntegral {A' : Set M} (hA' : IsClosed A') (hAA : A' ⊆ A)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (heF : ∀ x ∉ A', ∀ k, e k x = F.frame k x) {G : ℝ → M → Fin 3 → ℝ} {l : Filter ℕ} [l.NeBot]
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hτ : ∀ᶠ n in l, ∀ p : ℝ × M, p.2 ∉ A' → τ n p = Q.form n p) (hl : l ≤ atTop)
    (hG : ∀ t, ∀ x ∉ A', G t x ⬝ᵥ G t x = 1) (hΛ : TendsToCurrent e G l τ Λ) :
    Λ θ = F.planeIntegral he θ σ₀ := by
  have h1 : θ.closedSupport ⊆ univ ×ˢ A'ᶜ := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := hs hp
    exact ⟨trivial, fun h1 => h.backMap_notMem (q := (2 + I * (σ₀ + x.2), x.1))
      (by simpa using (F.mem_back_source_of_mem hx hT x.1).1) (hAA h1)⟩
  refine tendsto_nhds_unique (hΛ θ hθ ⟨1, one_pos, fun t y hy =>
    PathForm.eq_zero_of_notMem_closedSupport (p := (t, y)) fun h2 =>
      hy.ne (hG t y (h1 h2).2)⟩) ?_
  have h2 : F.planeIntegral he θ σ₀ = F.planeIntegral F.isFrame θ σ₀ :=
    integral_congr_ae (.of_forall fun w => θ.apply_congr he F.isFrame (fun k => heF _ (fun h2 =>
      h.backMap_notMem (q := (2 + I * σ₀, w))
        (by simpa using (F.mem_back_source_of_mem hσ₀ hT w).1) (hAA h2)) k) _ _)
  rw [h2]
  refine ((h.tendsto_planeIntegral hT hσ₀ hQ hθ hs).mono_left hl).congr' ?_
  filter_upwards [hτ] with n hn
  exact (PathForm.integral_wedge_congr he F.isFrame hA'.isOpen_compl heF hn h1).symm

end SeibergWitten.HeegaardPlug
