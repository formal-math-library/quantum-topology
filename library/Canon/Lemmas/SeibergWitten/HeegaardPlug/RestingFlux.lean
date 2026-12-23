/-
The flux of the curvature of lines from a label to itself.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ForwardMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# The flux of lines from a label to itself

We consider solutions for a large multiple of a field that moves in a small set, where it runs
forward. If a solution has the same label at early and late times, and follows the constant disc at
its generator, then the flux of its curvature through one-forms that live for a unit of time is at
most a multiple of their size.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_abs_curvatureFlux_le_of_gradedSet`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric
open FurtherProofs.MonopoleKnot Set SymmetricProductSpace Uniformity
open SeibergWitten.VortexSurface (curvatureFlux curvatureFlux_reverseField isFlowOn_reverseField
  integral_timeDeriv_reverseField reverseField)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

variable {J : Type*} {q : J → SymmetricProductSpace S g}
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Lines from a label to itself** have a flux of at most a multiple of the size of the one-forms,
if the field runs forward and the one-forms live for a unit of time where it moves. -/
theorem exists_forall_abs_curvatureFlux_le_of_gradedSet (hD : IsPlugDiagram a b c T)
    (hF : IsThinning F) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
    (hqT : ∀ j, q j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) (x : J)
    (C₀ : PageFunction c → ℝ) :
    ∃ ε₁ > 0, ∀ ε₀ < ε₁, (F 0).IsFine ε₀ → ∀ c₀ D₀ : ℝ,
      (∀ j, ∀ k : ℕ, (F 0).action (q j) + k ≤ c₀ → k < T) →
    ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N =>
        ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {Z : Set M} {G : ℝ → ExactField o},
          N.RunsForward e Z G →
          ∀ hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun k y => -e k y) univ,
          let u y := ∑ k, d y k • -e k y
          ∀ (D : ℝ) (k : ℕ), ∃ C : ℝ, ∀ᶠ r in atTop, ∀ E (v : ℝ → M → Fin 3 → ℝ),
          IsMeanField e D G (fun t => v (-t)) → (∃ S, ∀ t, v t = v (max (-S) (min S t))) →
          ∀ z, IsFlowOn hf u (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b →
            ∫ t in a..b, fieldNorm (fun k y => -e k y) 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
          ∀ l, l.label = (x, k) → (∀ᶠ t in atBot, z t ∈ (F n).gradedSet d ε₀ r c₀ E q l) →
          (∀ᶠ t in atTop, z t ∈ (F n).gradedSet d ε₀ r c₀ E q l) →
          (∃ σ, ∀ τ, (discMeans C₀ (.const _ (q x)) τ,
            (F n).pageMeans hf u fun t => z (t + (σ + τ))) ∈ V) →
          ∀ (W : ℝ → M → Fin 3 → ℝ) (t₀ ρ : ℝ), (∀ t y, ‖W t y‖ ≤ ρ) →
            (∀ t y, W t y ≠ 0 → t ∈ Icc t₀ (t₀ + 1) ∧ y ∈ Z) →
              |curvatureFlux hf u W z| ≤ C * ρ := by
  have : Nonempty M := ⟨ι (Classical.arbitrary S)⟩
  obtain ⟨ε₁, hε₁, hflux⟩ := exists_forall_abs_curvatureFlux_le hD hF hw hA hd hd1 hqT ht hpos
    hshort x C₀
  refine ⟨ε₁, hε₁, fun ε₀ h0 hfine c₀ D₀ hc => ?_⟩
  obtain ⟨V, hV, hflux⟩ := hflux ε₀ h0 hfine c₀ D₀ hc
  have hB : HoldsForFineFields F w A P ν ε δ fun {_ _ H _ B} _ _ => H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => .of_forall fun _ _ _ => hB⟩
  refine ⟨V, hV, (hflux.and hB).mono ?_⟩
  intro n d' H μ B η N _ ⟨hflux, hB⟩ e Z G hrun hf u D k
  obtain rfl := hrun.frame_eq 0
  have hopp : AreOpposite (fun k y => -(G 0).frame k y) (G 0).frame u
      (fun y => (G 0).vector (d y) y) 0 0 :=
    ⟨by simp, funext fun x => by simp [ExactField.vector, u], fun _ =>
      Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  obtain ⟨Z', c₁, hZ', hZZ', hc₁, hle⟩ :=
    hrun.exists_forall_le_dotProduct ((H.le_radius 0 le_rfl).trans_lt hB)
  by_contra hcon
  simp only [not_exists, not_eventually, not_forall, not_le, exists_prop] at hcon
  have h1 (j : ℕ) := ((hcon j).and_eventually (eventually_ge_atTop (j : ℝ))).exists
  choose r hbad hr using h1
  choose E v hv hvS z hz hzE l hl hl0 hl1 hσ W t₀ ρ hWρ hW hbad using hbad
  choose σ hσ using hσ
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, hrφ⟩ := strictMono_subseq_of_tendsto_atTop hr'
  obtain ⟨E', P', hP', hPr, hPz⟩ := PlugField.exists_followDisc hd hd1 hf
    (fun j => hrun.isMotion (hA.isClosed n) hB (hv (φ j)) (hvS (φ j))) hrφ
    (hr'.comp hφ.tendsto_atTop) (fun j => hz (φ j)) (fun j => hzE (φ j)) (x := (x, k)) (y := (x, k))
    (fun j => ⟨l (φ j), l (φ j), hl _, hl _, (lt_add_one _).le, hl0 _, hl1 _⟩) (σ := σ ∘ φ)
    fun j τ => hσ (φ j) τ
  obtain ⟨C, hC⟩ := hflux (G 0).isFrame hrun (ExactField.direction_eq hd1) k E' P' hP'
    (fun j => reverseField (z (φ j))) (fun j => -σ (φ j)) (fun j t => v (φ j) (-t)) D
    (fun j => hv (φ j)) (fun j => by simp only [hPz, hPr, sub_eq_add_neg, Function.comp_apply])
    (fun j => hPr ▸ isFlowOn_reverseField hopp (hz (φ j)))
    (fun j a b hab => by
      rw [integral_timeDeriv_reverseField (he := hf) hopp, hPr]
      exact hzE (φ j) _ _ (neg_le_neg hab)) hrun.isClosed.isCompact hZ' hZZ' hc₁
    (fun j => hle D _ (hv (φ j)))
  obtain ⟨j, hj, hjC⟩ := (hC.and (eventually_ge_atTop ⌈C⌉₊)).exists
  have h2 := hj (fun t => W (φ j) (-t)) (-t₀ (φ j) - 1) (ρ (φ j)) (fun t => hWρ _ _) fun t y h => by
    obtain ⟨h3, h4⟩ := hW (φ j) (-t) y h
    exact ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, h4⟩
  rw [curvatureFlux_reverseField (he := hf) hopp] at h2
  have h3 : C ≤ φ j := (Nat.le_ceil C).trans (Nat.cast_le.2 (hjC.trans (hφ.le_apply)))
  have h4 : 0 ≤ ρ (φ j) := (norm_nonneg _).trans (hWρ (φ j) 0 (Classical.arbitrary M))
  exact (hbad (φ j)).not_ge (h2.trans (mul_le_mul_of_nonneg_right h3 h4))

end SeibergWitten.HeegaardPlug
