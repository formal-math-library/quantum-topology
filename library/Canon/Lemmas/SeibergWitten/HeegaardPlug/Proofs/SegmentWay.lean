/-
The square between a segment of static fields and the way through the field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillFamilies

/-!
# Segments and ways through the field of the plug

Two static fields of a plug are joined by a segment, and by a way through the field of the plug.
Both ways are sides of a square of variants, whose other two sides rest at the static fields.

## Main results

In the namespace `SeibergWitten.HeegaardPlug`:

* `IsAligning.holds_hasVariants`: fields with turned handles are variants of the plug, without any
  condition on their one-forms.
* `AlignedField.HasVariants.exists_isStraightWay_segment`: **the square exists.**
-/

open Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {l C : ℝ}

/-- **The segment** from `G₁` to `G₀` and the way through the field `G` of the plug are sides of a
square of variants. -/
theorem AlignedField.HasVariants.exists_isStraightWay_segment {E μ' : ℝ}
    (hN : N.HasVariants l C E μ') {G G₀ G₁ : ExactField o} (hG : N.HasTurnedHandles l C 0 G)
    (hG₀ : N.HasTurnedHandles l C 1 G₀) (hG₁ : N.HasTurnedHandles l C 1 G₁) :
    ∃ K K' : ℝ × ℝ → ExactField o, F.IsVariantFamily A E μ' K' ∧ IsStraightWay G G₀ G₁ univ K K' ∧
      ∀ p, (K p).field =
        (1 - p.1.smoothTransition) • G₁.field + p.1.smoothTransition • G₀.field := by
  have hconst {G : ExactField o} : IsSmoothFunctionFamily
      fun (_ : ℝ) x k => G.form x fun _ => N.frame k x :=
    contMDiff_pi_space.2 fun k =>
      (VortexSurface.contMDiff_apply_frame N.isFrame G.isSmoothForm k).comp contMDiff_snd
  obtain ⟨K, h1, h1s, h1f⟩ := HasTurnedHandles.exists_combination (fun _ : ℝ => hG₁) (fun _ => hG₀)
    hconst hconst Real.smoothTransition.contDiff fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have h2 {u : ℝ} (hu : 1 ≤ u) : (K u).field = G₀.field := by
    simp [(h1f u).2, Real.smoothTransition.one_of_one_le hu]
  have h3 : ∀ᶠ z in 𝓝ˢ univ, (K 6).field z = G₀.field z :=
    .of_forall fun z => congrFun (h2 (by norm_num)) z
  obtain ⟨K', hK', h4⟩ := hN.exists_isStraightWay hG hG₀ hG₁ contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (fun u => by simpa using h1 u) h1s
    (by rw [(h1f 0).2]; simp) (fun u hu => (h2 (by linarith)).trans (h2 (by norm_num)).symm)
    (K := fun p => K p.1) (fun _ _ => rfl) h3
  exact ⟨fun p => K p.1, K', hK', h4, fun p => (h1f p.1).2⟩

end

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **Fields with turned handles** are variants of the plug. The field of the plug and all static
fields have turned handles. -/
theorem IsAligning.holds_hasVariants (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    {J : Type*} [Finite J] {x : J → SymmetricProductSpace S g}
    (hx : ∀ j, x j ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : J → Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j i, P i (x' j i) ∈ points (x j)) {μ' : ℝ} (hμ' : 0 < μ') :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∃ l C, N.HasVariants l C L μ' ∧
      (∀ G : ExactField o, G.frame = N.frame → G.form = (F n).form → N.HasTurnedHandles l C 0 G) ∧
      ∀ j (G : ExactField o), N.IsStill η (x' j) G → N.HasTurnedHandles l C 1 G := by
  refine ((HoldsForFineFields.finite_forall fun j =>
    hA.holds_hasBentNecks hD hw (hx j) (hx' j)).and
      (hA.holds_exists_functions hF hD ht hv hw hμ')).mono ?_
  rintro n d H μ B η N - ⟨hN, l, C, u, u', -, -, h1, h2, h3⟩
  refine ⟨l, C, fun t K₀ ht hK₀ h => ?_, h2, fun j G hG => h3 G (hN j G hG)⟩
  obtain ⟨K, hK, h4⟩ := h1 t K₀ ht hK₀ h
  exact ⟨K, hK, fun p => ⟨(h4 p).1, (h4 p).2.2⟩⟩

end SeibergWitten.HeegaardPlug
