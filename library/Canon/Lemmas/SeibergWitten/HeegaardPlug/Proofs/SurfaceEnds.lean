/-
The ends of the surfaces of fine fields have the zeros of generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscIndex
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceEnd

/-!
# The ends of the surfaces of fine fields

The moving field of a holomorphic disc of a Heegaard diagram runs from one still field to another.
For all fine fields the section of its surface tends to sections with the zeros of the generators.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_hasEnds`
-/

open Filter FloerAnalysis HeegaardFloer Manifold Metric Set SymmetricProductSpace
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The ends of the surfaces** of fine fields. -/
theorem IsAligning.holds_hasEnds (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    {x y : SymmetricProductSpace S g} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    {x' y' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x)
    (hy' : ∀ j, P j (y' j) ∈ points y) {m : M → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    HoldsForFineFields F w A P ν ε δ fun η N =>
      ∀ {K : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k l n : ℕ}
        {δ₁ η₁ : ℝ} {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η
          (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k l n δ₁ η₁ σ₀),
        direction N.isFrame u = m → N.IsStill η x' G₁ → N.IsStill η y' G₂ → R.HasEnds y := by
  have hx (i : Fin 2) : ![x, y] i ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
    fin_cases i
    exacts [(endpoints_mem hf).1, (endpoints_mem hf).2]
  have hx'' (i : Fin 2) (j) : P j (![x', y'] i j) ∈ points (![x, y] i) := by
    fin_cases i
    exacts [hx' j, hy' j]
  refine ((hA.holds_exists_function hF hD ht hv hw hx hx'' one_pos).and
    (HoldsForFineFields.finite_forall fun i => hA.holds_exists_page_eq hF hD hw (hx i)
      (hx'' i))).mono ?_
  rintro n d H μ B η N - ⟨⟨_, -, h1⟩, h2⟩ K C u G₁ G₂ k l j δ₁ η₁ σ₀ R rfl hG₁ hG₂ i
  have hG : N.IsStill η (![x', y'] i) (![G₁, G₂] i) := by
    fin_cases i
    exacts [hG₁, hG₂]
  obtain ⟨G', -, hGf, hG1, -, hvar, -⟩ := h1 i _ hG
  obtain ⟨hd, hμ, hB, hε, hFA, -, hline⟩ := h2 i
  have hv1 := hvar 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨G' 1, hGf 1, hG1, ⟨_, _, hv1⟩, R.exists_isLabelSection hD hm hm1 hκ hℓ hμ hd hε hB
    (fun q hq hq' => (hFA q hq hq').1) hf hfe ?_ hv1 (hGf 1) fun γ hγ hγp h0 => ?_⟩
  · fin_cases i
    exacts [.inr ⟨rfl, hG1, rfl, rfl⟩, .inl ⟨rfl, hG1, rfl, rfl⟩]
  · obtain ⟨p, hp, h3⟩ := hγp
    refine hline _ hG γ ?_ p hp h3 ?_ h0
    · simpa only [ExactField.IsTrajectory, ExactField.vector, hGf, hG.frame_eq, hG1] using hγ
    · rw [← hG1]
      exact hv1.field_ne_zero ((F n).page_mem_middle
        (PlugField.mem_page_source_of_mem_Ioo (hD.ne_basepoint (hx i).1 hp) (by norm_num))
        (by norm_num))

end SeibergWitten.HeegaardPlug
