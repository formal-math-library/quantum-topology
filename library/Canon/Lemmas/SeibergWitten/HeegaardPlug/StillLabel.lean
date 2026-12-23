/-
The labels of the stationary pairs for fields with thin handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinTrajectories

/-!
# Labels of stationary pairs

A stationary pair near a pair with a label has this label itself.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_hasLabel_of_isPathAt`: solutions off the handles.
* `SeibergWitten.HeegaardPlug.exists_forall_hasLabel_of_isStationary`: stationary pairs.
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (IsStationary isSmoothField_slice timeDeriv_one)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **Solutions that do not move, near a pair with a label,** have this label. We need the equations
of the plug off the handles only. -/
theorem exists_forall_hasLabel_of_isPathAt (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ x,
      MonopoleFloer.IsSmoothField x → (∀ t, ∀ z ∉ A n, LargeField.IsPathAt (F n).isFrame
        (fun z => (F n).vector (d z) z) (F n).field 0 r (fun _ => x) t z ∧ ‖x.2 z‖ ≤ 2) →
          ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
            ∀ x', MonopoleFloer.IsSmoothField x' → (F n).HasLabel d ε y k x' →
              (∀ z, ‖x.2 z - x'.2 z‖ ≤ 1 / 16) → (F n).HasLabel d ε y k x := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel hD hF hA hd hd1
  obtain ⟨R, hR⟩ := h1 0
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  by_contra h
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  choose r h2 hr using fun n => ((not_eventually.1 (h n)).and_eventually
    (eventually_ge_atTop (max (R (φ n)) n))).exists
  push Not at h2
  choose x hxs hx y hy k hk x' hx' hl hxx' hn using h2
  obtain ⟨P, hPd, rfl, hPx, hP⟩ := exists_isPlugSequence (D := 0) hF hA hφ hd hd1
    (tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hr n)) tendsto_natCast_atTop_atTop)
    (z := fun n _ => x n) (fun n => ⟨(hxs n).1.comp contMDiff_snd, (hxs n).2.comp contMDiff_snd⟩)
    hx fun n S => by simp [show imQ (fun _ => 0) = 0 from map_zero imQCLM]
  -- one label belongs to infinitely many members of the sequence
  obtain ⟨q₀, ⟨hq₀, hq₀T⟩, h3⟩ := ((finite_labels hD).frequently_exists
    (l := atTop) (p := fun q₀ n => (y n, k n) = q₀)).1
      (Frequently.of_forall fun n => ⟨(y n, k n), ⟨hy n, hk n⟩, rfl⟩)
  obtain ⟨ψ, hψ, h3⟩ := extraction_of_frequently_atTop (h3.and_eventually
    (hφ.tendsto_atTop.eventually (hF.eventually_isThin hD.lt)))
  have h4 := hR ε hε hfine _ (P.comp hψ) (hφ.comp hψ) hPd
    (fun n => (le_max_left _ _).trans (hr (ψ n))) (hP.comp hψ) 0 q₀.1 hq₀ q₀.2 hq₀T
    fun C => .of_forall fun n t _ => by
      rw [isNearLabel_comp_iff, ← hF.isNearLabel_iff (φ (ψ n)), ← (h3 n).1]
      refine (h3 n).2.isNearLabel_of_hasLabel hD ((hF.isFine_iff _).2 hfine) (hy _)
        (hP.field_eq _) ?_ fun t' _ => ⟨x' (ψ n), hx' _, hPd ▸ hl _, fun w => ?_⟩
      · rw [hPx]
        exact ⟨(hxs _).1.comp contMDiff_snd, (hxs _).2.comp contMDiff_snd⟩
      · rw [hPx]
        exact hxx' _ w
  obtain ⟨n, h4⟩ := h4.exists
  refine hn (ψ n) ?_
  have h5 : (P.comp hψ).path n 0 = x (ψ n) := congrFun₂ hPx (ψ n) 0
  rw [Pi.zero_apply, h5, ← (h3 n).1] at h4
  exact h4

/-- **Stationary pairs near a pair with a label** have this label. -/
theorem exists_forall_hasLabel_of_isStationary (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsShrinking F A) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) :
    ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ᶠ n in atTop,
      ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ᶠ r in atTop,
        ∀ v : M → Fin 3 → ℝ, (F n).IsMotion (A n) f κ (fun _ => v) → ∀ x,
          IsStationary hf (fun x => ∑ k, d x k • f k x) (fun _ => (r • v, 0)) x →
            ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ k : ℕ, k < T →
              ∀ x', MonopoleFloer.IsSmoothField x' → (F n).HasLabel d ε y k x' →
                (∀ z, ‖(√r)⁻¹ • x.2 z - x'.2 z‖ ≤ 1 / 16) →
                  (F n).HasLabel d ε y k (x.1, (√r)⁻¹ • x.2) := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasLabel_of_isPathAt hD hF hA hd hd1
  refine ⟨ε₁, hε₁, fun ε hε hfine => ?_⟩
  filter_upwards [h1 ε hε hfine] with n h1 f hf κ
  filter_upwards [h1, (F n).eventually_isPathAt (hA.isClosed n)
    ((hA.handles_subset n).trans interior_subset) hd hd1 hf κ 0] with r h1 h2 v hv x hx y hy k hk
    x' hx' hl hxx'
  have h0 (t : ℝ) : MonopoleFloer.timeDeriv 1 (fun _ => x) t = 0 := by
    rw [timeDeriv_one]
    simp only [deriv_const]
    rfl
  obtain ⟨h3, h4, -⟩ := h2 _ hv (fun _ => x) ⟨⟨hx.smooth.1.comp contMDiff_snd,
    hx.smooth.2.comp contMDiff_snd⟩, fun t _ => by rw [hx.gradient_eq_zero, neg_zero, h0]⟩
      fun a b _ => by simp [h0, MonopoleFloer.fieldNorm_zero_sq]
  exact h1 (-x.1, (√r)⁻¹ • x.2) (isSmoothField_slice h3 0) h4 y hy k hk x' hx' hl hxx'

end SeibergWitten.HeegaardPlug
