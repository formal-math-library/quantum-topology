/-
Clusters of monopoles along the segments to still fields.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FineNets
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FamilyClusters

/-!
# Segments to still fields

A segment of fields leads from the field of the plug to each still field of a generator. All fields
of this segment are variants of the plug, so their monopoles lie in clusters with the same labels.
Hence late data near the ends of the segment are joined by normal maps.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildSegment.isVariantFamily`: segments as families of variants.
* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasClusters_segment`: the clusters.
* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasSegment`: normal maps along the segments.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a κ γ η E i : ℝ} {b : V → ℝ}
  {P : DataPath Y V}

/-- **The image of a set**: the data at the points `σ t` have clusters. -/
theorem HasClusters.of_comp {σ : W → V} {hσ : ContDiff ℝ ∞ σ} {C : Set W}
    (h : (P.comp hσ).HasClusters C lab a κ (b ∘ σ) γ η E i) (hb : ContinuousOn b (σ '' C)) :
    P.HasClusters (σ '' C) lab a κ b γ η E i where
  __ := h
  continuousOn := hb
  isClusterLabelling := by
    rintro _ ⟨q, hq, rfl⟩
    exact h.isClusterLabelling hq
  transfer_mem_iff := by
    rintro _ _ ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩ x hx m
    exact h.transfer_mem_iff hq hq' hx m
  value := by
    rintro _ ⟨q, hq, rfl⟩
    exact h.value hq

end FurtherProofs.MonopoleKnot.DataPath

namespace SeibergWitten.HeegaardPlug

section Family

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {J : ℝ → ExactField o}

/-- Mild paths at other times. -/
theorem IsMildPath.comp (hJ : IsMildPath J) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (h : MapsTo σ (Icc 0 1) (Icc 0 1)) : IsMildPath (J ∘ σ) where
  isFrameFamily := by
    obtain ⟨e, he, h1⟩ := hJ.isFrameFamily
    exact ⟨e, he, fun i j => (h1 i j).comp (hσ.contMDiff.prodMap contMDiff_id)⟩
  isSmoothFunctionFamily_form :=
    hJ.isSmoothFunctionFamily_form.comp (hσ.contMDiff.prodMap contMDiff_id)
  isSmoothFunctionFamily_field :=
    hJ.isSmoothFunctionFamily_field.comp (hσ.contMDiff.prodMap contMDiff_id)
  hasMildZeros s hs := hJ.hasMildZeros _ (h hs)
  exists_volume_le := by
    obtain ⟨C, p, hp, h1⟩ := hJ.exists_volume_le
    exact ⟨C, p, hp, fun s hs => h1 _ (h hs)⟩
  exists_energy := by
    obtain ⟨K, k, hk, h1⟩ := hJ.exists_energy
    exact ⟨K, k, hk, fun s hs => h1 _ (h hs)⟩

/-- **The variants of a segment** are a family of variants, with another speed. -/
theorem IsMildSegment.isVariantFamily (hJ : IsMildSegment J)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, F.IsVariant A (J t) E μ) :
    F.IsVariantFamily A E μ (J ∘ Real.smoothTransition) := by
  have hI (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => p.1.smoothTransition :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  refine ⟨fun p => h _ (hI p), fun i j => ?_, fun i => ?_, fun hγ => hJ.toIsMildPath.comp
    (Real.smoothTransition.contDiff.comp hγ) fun s _ => hI _⟩
  · simp only [Function.comp_apply, hJ.frame_eq]
    exact (contMDiff_frameMatrix F.isFrame (J 0).isFrame i j).comp contMDiff_snd
  · have h2 (t : ℝ) := (VortexSurface.contMDiff_apply_frame F.isFrame (J t).isSmoothForm i).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    refine ((((contMDiff_const (c := (1 : ℝ))).sub h1).mul (h2 0)).add
      (h1.mul (h2 1))).congr fun p => ?_
    exact congrArg (fun w => w fun _ => F.frame i p.2) (hJ.form_eq _ p.2)

end Family

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint)
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ}
  (hw : 0 < w) {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx ha hm hm1

/-- **The data along the segment** from the field of the plug to a still field have clusters. -/
theorem exists_holdsForStars_hasClusters_segment {y : E.spinGenerators s}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) :
    HoldsForStars F w A P ν ε δ a x' m (fun _ : Unit => y')
      fun {n _ _ _ _} _ _ _ Q r G₀ _ G' lab =>
        ∃ (hw : Q.opposite.AreForms r fun t : ℝ =>
            r • G₀.field + t • (r • (G' ()).field - r • G₀.field)) (b : ℝ → ℝ) (γ η C : ℝ),
          hw.toPath.HasClusters (Icc 0 1) lab a (Real.pi * r)⁻¹ b γ η C
            ((F n).reducibleValue (A n) / 4 * r ^ 2) := by
  have : Nonempty (E.spinGenerators s) := ⟨y⟩
  have : Nonempty E.Surface := ⟨E.basepoint⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨γ, η, C, hη, ε₀, hε₀, hclust⟩ := exists_holds_hasClusters (s := s) hE hD hz hF ht hcl
    hshort hwind hv hw hA hx' hLT haL hx ha hm hm1
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hKlog => ?_⟩
  obtain ⟨μ, hμ, hμη⟩ : ∃ μ > 0, (E.genus + 1 - 1 : ℕ) * μ < η := by
    obtain ⟨μ, hμ, h1⟩ := exists_pos_mul_lt hη (E.genus + 1 - 1 : ℕ)
    exact ⟨μ, hμ, h1⟩
  refine ((hclust ε₁ hε₁ hfine K hK hK1 hK2 hKlog μ hμη).and
    (hA.holds_exists_isMildSegment hF hD ht hv hw (x := y.1.1) ⟨y.1.2.2, y.1.2.1⟩ hy'
      hμ)).holdsWithScale.mono fun {n _ _ _ _} _ ξ N h G G₀ Q hG hQm hmild hs G' hG' => ?_
  obtain ⟨hclust, hseg⟩ := h
  obtain ⟨J, hJ, hJf, hvar, -⟩ := hseg (G' ()) G₀ (hG' ()) hG.frame_eq hG.form_eq
  obtain ⟨β, hβ, hβ0⟩ := hJ.exists_isZeroEnergy hm hm1
  have hJ0 : (J 0).field = G₀.field := by rw [(hJf 0).2, zero_smul, add_zero]
  have hQ : IsFieldPath Q (J 0) :=
    ⟨fun t => (hG.isFieldPath.frame_eq t).trans (hG.frame_eq.trans (hJf 0).1.symm),
      fun t y => hJ0 ▸ hG.isFieldPath.form_eq t y⟩
  have hI (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have himg : Real.smoothTransition '' Icc 0 1 = Icc 0 1 := by
    refine (mapsTo_iff_image_subset.1 fun t _ => hI t).antisymm ?_
    have h1 := intermediate_value_Icc zero_le_one Real.smoothTransition.continuous.continuousOn
    rwa [Real.smoothTransition.zero, Real.smoothTransition.one] at h1
  filter_upwards [hclust G G₀ Q hG hQm hmild hs (hJ.isVariantFamily hvar) isCompact_Icc
    (X := Icc (0 : ℝ) 1) (b := β ∘ Real.smoothTransition) fun p _ => hβ0 _ (hI p)] with r h1 D hD
  have hf (t : ℝ) : r • (J t).field =
      r • G₀.field + t • (r • (G' ()).field - r • G₀.field) := by
    rw [(hJf t).2]
    module
  have hw : Q.opposite.AreForms r fun t : ℝ =>
      r • G₀.field + t • (r • (G' ()).field - r • G₀.field) := by
    simp only [← hf]
    exact ⟨(contDiff_const_smul r).contMDiff.comp hJ.isSmoothFunctionFamily_field, fun t => by
      borelize Y
      exact ExactField.isTame_opposite (Q.opposite.isLocalFrameOn r) (hJ.frame_opposite hQ r t) _ r⟩
  refine ⟨hw, β, γ, η, C * r, ?_⟩
  rw [← himg]
  exact (h1 D hD (hw.toPath.comp Real.smoothTransition.contDiff) hQm fun t _ =>
    ⟨hJ.frame_opposite hQ r _, (hf _).symm⟩).of_comp (himg.symm ▸ hβ)

/-- **Normal maps along the segment** from the field of the plug to a still field. -/
theorem exists_holdsForStars_hasSegment {y : E.spinGenerators s}
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) :
    HoldsForStars F w A P ν ε δ a x' m (fun _ : Unit => y')
      fun {n _ _ _ _} _ _ _ Q r G₀ _ G' lab => Q.opposite.HasSegment r
        ((F n).reducibleValue (A n) / 4 * r ^ 2) (r • G₀.field) (r • (G' ()).field) lab a :=
  (exists_holdsForStars_hasClusters_segment hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT haL hx
    ha hm hm1 hy').mono fun ⟨hw, _, _, _, _, h⟩ => ⟨hw, h.hasWays isCompact_Icc (convex_Icc 0 1)⟩

end SeibergWitten.HeegaardPlug
