/-
Smooth families of fields with turned handles.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SegmentVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantFamily

/-!
# Families of fields with turned handles

Fields with turned handles are variants of the field of the plug, after we add differentials to
their one-forms. We do this for all fields of a smooth family at once.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_isVariantFamily`
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}

/-- **Families with turned handles** are families of variants, after we add differentials to their
one-forms. The functions `u` and `u'` are the same for all families. -/
theorem IsThinning.exists_isVariantFamily [T2Space M] [CompactSpace M] [RiemannSurface S]
    {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime) {E : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E 0) {A : ℕ → Set M}
    (hA : IsShrinking F A) : ∀ᶠ n in atTop, ∀ {d : ℝ} (H : Handle w d) (l C : ℝ), H.core < l →
    ∃ B₀, ∀ B ≥ B₀, ∀ μ' > 0, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ (P : Fin g ⊕ Fin g → ℂ → S)
      (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℝ) (N : AlignedField (F n) (A n) H P ν ε δ μ B),
      N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) →
      ∃ u u' : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u' ∧
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : V → ℝ) (K₀ : V → ExactField o),
          ContDiff ℝ ∞ t →
          (IsSmoothFunctionFamily fun p x k => (K₀ p).form x fun _ => N.frame k x) →
          (∀ p, t p ∈ Icc (0 : ℝ) 1 ∧ N.HasTurnedHandles l C (t p) (K₀ p)) →
          ∃ K, (F n).IsVariantFamily (A n) E μ' K ∧ ∀ p, (K p).frame = N.frame ∧
            (K p).form = (K₀ p).form + differential (𝓡 3) u + t p • differential (𝓡 3) u' ∧
              (K p).field = (K₀ p).field := by
  filter_upwards [hF.exists_isVariant_of_hasTurnedHandles hD ht hv hA] with n h d H l C hl
  obtain ⟨B₀, h⟩ := h H l C hl
  refine ⟨B₀, fun B hB μ' hμ' => (h B hB μ' hμ').mono fun μ h P ν ε δ N hN => ?_⟩
  obtain ⟨u, u', hu, hu', -, h1, h2⟩ := h P ν ε δ N hN
  refine ⟨u, u', hu, hu', fun {V} _ _ t K₀ ht hK₀ hT => ?_⟩
  have hdu := isSmoothForm_differential hu
  have hdu' := isSmoothForm_differential hu'
  choose K hK hKf using fun p => exists_exactField N.isPositiveFrame
    (((K₀ p).isSmoothForm.add hdu).add (hdu'.const_smul (t p)))
  have hd {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 3) η)
      (k : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
        fun p : V × M => η p.2 fun _ => N.frame k p.2 := by
    have h3 := hη.contMDiff_apply_vectorField (contMDiffOn_univ.1 (N.isFrame.contMDiffOn k))
    simp only [Matrix.cons_fin_one] at h3
    exact h3.comp contMDiff_snd
  have h0 {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u) :
      extDeriv (𝓡 3) (differential (𝓡 3) u) = 0 := extDeriv_extDeriv (isSmoothForm_functionForm hu)
  refine ⟨K, ⟨fun p => h1 (t p) (hT p).1 (K₀ p) (hT p).2 (K p) (hK p) (hKf p), fun i j => ?_,
    fun i => ?_, fun {γ} hγ => h2 (t ∘ γ) (K₀ ∘ γ) (K ∘ γ) (ht.comp hγ)
      (hK₀.comp ((hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (fun s _ => hT (γ s))
        fun s => ⟨hK (γ s), hKf (γ s)⟩⟩, fun p => ⟨hK p, hKf p, funext₂ fun x k => ?_⟩⟩
  · simp only [hK]
    exact (contMDiff_frameMatrix (F n).isFrame N.isFrame i j).comp contMDiff_snd
  · refine (contMDiff_finsetSum (t := Finset.univ) fun k _ =>
      ((contMDiff_frameMatrix N.isFrame (F n).isFrame i k).comp contMDiff_snd).mul
        (((contMDiff_pi_space.1 hK₀ k).add (hd hdu k)).add
          ((ht.contMDiff.comp contMDiff_fst).mul (hd hdu' k)))).congr fun p => ?_
    conv_lhs => rw [← sum_frameMatrix_smul N.isFrame (F n).frame i p.2]
    exact (form_sum (E := EuclideanSpace ℝ (Fin 3)) _ _ _).trans (by rw [hKf]; rfl)
  · rw [ExactField.field_apply, ExactField.field_apply, hK, (hT p).2.frame_eq, hKf,
      extDeriv_add ((K₀ p).isSmoothForm.add hdu) (hdu'.const_smul _),
      extDeriv_add (K₀ p).isSmoothForm hdu, Manifold.extDeriv_smul, h0 hu, h0 hu', smul_zero,
      add_zero, add_zero]

end SeibergWitten.HeegaardPlug
