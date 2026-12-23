/-
Exact solutions near rigid surfaces, with explicit pairs that are fit for an exchange.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugStarts

/-!
# Lines near rigid surfaces in a plug

Near a rigid surface in the plug there are exact solutions of the Seiberg-Witten equations whose
explicit pairs can be exchanged with the ends of other lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_isPlugStart`
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Exact solutions near a rigid surface** whose explicit pairs are fit for an exchange. The sizes
of these pairs have the property `p`, if all sizes have it that are large or small enough. -/
theorem AlignedField.RigidSurface.exists_isPlugStart (hD : IsPlugDiagram a b c T) (hg : 0 < g)
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ δ₀ > 0, ∃ η₀ > 0, ∀ {thin : Set (S × ℝ)} {w d : ℝ} {F : PlugField o ι a b c thin T L}
      {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
      {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
      {G₁ G₂ G₁' G₂' : ExactField o} {q : ℂ → SymmetricProductSpace S g}
      {x y : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}
      (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀), δ₁ ≤ δ₀ → η₁ ≤ η₀ →
      R.toSolvable.HasRoom s → s.handle.IsRaised H s.left s.right → 156 ≤ s.room →
      1 / 4 < s.handle.tubeWidth → H.radius 0 < B → 0 < w → 0 < μ → 0 < ε →
      Disjoint A (F.short.image F.short.radius) → N.IsFitting (direction N.isFrame u) →
      (∀ y, u y ≠ 0) → ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      G₁'.frame = N.frame ∧ G₁'.field = G₁.field → G₂'.frame = N.frame ∧ G₂'.field = G₂.field →
      (∀ p ∈ ({(-1, G₁', x, k), (1, G₂', y, m)} :
          Set (ℝ × ExactField o × SymmetricProductSpace S g × ℕ)),
        (∃ E μ', F.IsVariant A p.2.1 E μ') ∧
        p.2.2.1 ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) ∧
        ∃ s, F.IsLabelSection p.2.1 (direction N.isFrame u) p.2.2.1 p.2.2.2 s ∧
          R.still.IsEndSection R.unit R.length R.σ p.1 p.2.1.field s) →
      ∀ {p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}, (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop,
        ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0, p l ε' S r K τ) →
      ∃ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z ∧
        ∃ Λ : R.toSolvable.LineStart f (pairBound M g f) x₁ x₂ z,
          (∃ r, R.toSolvable.IsPlugStart s r (Λ.mono (pairBound_le_lineBound M g f))) ∧
            p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ ∧ p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' := by
  obtain ⟨δ₀, hδ₀, η₀, hη₀, h⟩ :=
    AlignedField.SolvableSurface.exists_isPlugStart (M := M) (o := o) (ι := ι) (L := L) hD hf
  refine ⟨δ₀, hδ₀, η₀, hη₀, ?_⟩
  intro thin w d F A H P ν ε δ μ B N s K κ ℓ η δ₁ η₁ ε₀ C u G₁ G₂ G₁' G₂' q x y k m n σ₀ R hδ₁ hη₁
    hR hH hs hd hB hw hμ hε hA hu hu0 hus hε₀ hG₁ hG₂ hend p hp
  have h1 := s.hasLongRay.add_le_tubeLength
  rw [← hH.tubeLength_eq] at h1
  have h2 := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
  -- the surface is not empty
  have hne : (R.still.surface R.ends (N.surfaceWith q R.curve σ₀)).Nonempty := by
    obtain ⟨l, hl, h⟩ := R.exists_isRayChart
    let j : Fin g ⊕ Fin g := .inl ⟨0, hg⟩
    obtain ⟨t, h1, h2, -⟩ := (h j).exists_toFun_eq (zeroSign_eq j) hμ (by norm_num)
      (r := l / 2) ⟨(half_pos hl.1).le, half_lt_self hl.1⟩
    exact ⟨(0, _), .inr ⟨j, t, h1, h2 ▸ H.isRayProfile.pos _ (half_pos hl.1), rfl⟩⟩
  obtain ⟨x₁, x₂, z, h, hΛ⟩ := h R.toSolvable hδ₁ hη₁ hR hH hs hd (by linarith) hB hw hμ hε hA hu
    (fun _ _ _ _ => rfl) hne (R.surface_subset hμ) hu0 hus hε₀ hG₁ hG₂ hend hp
  exact ⟨x₁, x₂, z, ⟨h.toAreLines, h.eventually_hasLabel, h.exists_integral_le⟩, hΛ⟩

end SeibergWitten.HeegaardPlug
