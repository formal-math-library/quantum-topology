/-
A skein triple inside an open subset is a skein triple of that subset.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces
import Canon.Lemmas.Skein.FramedLinkOpens

/-!
# Skein triples inside an open subset

* `Skein.CoreComplement.exists_isSkeinTriple_opens`: if the standard ball of a skein triple and
  its three links lie in an open subset, the links are those of a skein triple of this subset.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.CoreComplement

open KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}

/-- **A skein triple inside an open subset is a skein triple of it.**  If the standard ball of a
skein triple with named data and its three links lie in the open subset `U`, the three links are
the images of the links of a skein triple of `U`. -/
theorem exists_isSkeinTriple_opens (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {U : TopologicalSpace.Opens M} (hball : φ '' standardBall ⊆ U) (hp : (Lp : Set M) ⊆ U)
    (h0 : (L0 : Set M) ⊆ U) (hi : (Li : Set M) ⊆ U) :
    ∃ Kp K0 Ki : FramedLink I U, IsSkeinTriple (o.restrictOpens U) Kp K0 Ki ∧
      Subtype.val '' (Kp : Set U) = (Lp : Set M) ∧ Subtype.val '' (K0 : Set U) = (L0 : Set M) ∧
      Subtype.val '' (Ki : Set U) = (Li : Set M) := by
  have := Lp.t2Space
  obtain ⟨φ', hφ', hφeq⟩ := h.ball.exists_opens (U := U) hball
  obtain ⟨b', hb', hbeq⟩ := h.bands.exists_opens (U := U) fun i s t ht =>
    hp (h.coe_eq ▸ ⟨i, s, t, ht, rfl⟩)
  obtain ⟨K0, hK0⟩ := L0.exists_opens h0
  obtain ⟨Ki, hKi⟩ := Li.exists_opens hi
  obtain ⟨Kp, hKpb⟩ : ∃ Kp : FramedLink I U, (Kp : Set U) = bandSet b' :=
    ⟨⟨bandSet b', n, b', hb', rfl⟩, rfl⟩
  have hKp : Subtype.val '' (Kp : Set U) = (Lp : Set M) := by
    rw [hKpb]
    exact (image_val_bandSet hbeq).trans h.coe_eq.symm
  have hinj := Set.image_injective.2 (Subtype.val_injective (p := fun x : M => x ∈ U))
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
      Subtype.val '' (φ' '' S) = φ '' S := fun S hS => image_val_image_of_eqOn hφeq hS
  have hes : ∀ {e s : ℝ}, |e| = 1 → s ∈ Icc (-1 : ℝ) 1 → |e * s| ≤ 1 := fun he hs => by
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  refine ⟨Kp, K0, Ki, ⟨φ', hφ', ⟨n, b', hb', hKpb,
    ⟨i₁, t₁, c₁, e₁, h.speed_over, h.side_over, fun t ht s hs => Subtype.ext ?_⟩,
    ⟨i₂, t₂, c₂, e₂, h.speed_under, h.side_under, fun t ht s hs => Subtype.ext ?_⟩⟩,
    ?_, ?_, ?_, ?_, ?_⟩, hKp, hK0, hKi⟩
  · rw [hbeq i₁ _ _ (hes h.side_over hs), h.over t ht s hs,
      hφeq _ (overStrip_mem_standardBall ⟨ht, hs⟩)]
  · rw [hbeq i₂ _ _ (hes h.side_under hs), h.under t ht s hs,
      hφeq _ (underStrip_mem_standardBall ⟨ht, hs⟩)]
  · apply hinj
    rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right, hKp]
    exact h.inter_crossing
  · apply hinj
    rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right, hK0]
    exact h.inter_zero
  · apply hinj
    rw [image_inter Subtype.val_injective, himg _ subset_rfl, himg _ inter_subset_right, hKi]
    exact h.inter_infty
  · apply hinj
    rw [image_sdiff Subtype.val_injective, image_sdiff Subtype.val_injective,
      himg _ subset_rfl, hKp, hK0]
    exact h.diff_zero
  · apply hinj
    rw [image_sdiff Subtype.val_injective, image_sdiff Subtype.val_injective,
      himg _ subset_rfl, hKp, hKi]
    exact h.diff_infty

end Skein.CoreComplement
