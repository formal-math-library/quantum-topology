/-
The one-form of the field of a plug, in the frames of fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentField

/-!
# The field of a plug in the frame of a fine field

The one-form of the field of a plug, together with the frame of a fine field, is an exact field with
the same lines. So it is a variant of the field of the plug.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_isVariant_of_form_eq`
-/

open Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The one-form of a plug in the frame of a fine field** belongs to a variant of the plug. -/
theorem IsAligning.holds_isVariant_of_form_eq (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {μ' : ℝ}
    (hμ' : 0 ≤ μ') : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ N => ∀ G₀ : ExactField o,
      G₀.frame = N.frame → G₀.form = (F n).form → G₀.HasMildZeros →
        (F n).IsVariant (A n) G₀ L μ' := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
  filter_upwards [hv, hA.toIsShrinking.eventually_disjoint_middle hF hD.lt] with n hn hm
  refine .of_forall fun α H' _ _ => ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  refine .of_forall fun η => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N hN G₀ hG hG' hG₀
  obtain ⟨k, -, f, hf0, hf⟩ := N.exists_isCubicZero hB
  have h1 (j : Fin g ⊕ Fin g) :
      G₀.IsSimpleZero (SignType.sign (-zeroSign j)) (N.handle j 0) := by
    rw [← hf0]
    refine (hf G₀ 0 j hG fun p hp => ?_).isSimpleZero ?_ hμ (by norm_num) (by norm_num)
      (by simp) (by norm_num)
    · refine N.field_handle hμ (hF.form_eq n).symm (F 0).isFlatZero hN hG hp ?_
      rw [hG', sub_zero, one_smul, zero_smul, add_zero]
    · obtain i | i := j <;> simp [zeroSign]
  have h2 := hn.of_form_eq (hA.isClosed n) ((hA.handles_subset n).trans interior_subset) hm
    (fun x hx k => by rw [hG, N.frame_eq x hx]) (fun _ _ => rfl) hG' hG₀
    (fun i => by simpa [zeroSign, N.handle_zero] using h1 (.inl i))
    fun i => by simpa [zeroSign, N.handle_zero] using h1 (.inr i)
  refine { h2 with exists_mem_range := fun γ hγ h0 ho hs => ?_ }
  obtain ⟨i, j, p, hp, h3, h4, h5, h6, h7⟩ := h2.exists_mem_range γ hγ h0 ho hs
  exact ⟨i, j, p, hp, h3, h4, h5, h6, h7.trans hμ'⟩

end SeibergWitten.HeegaardPlug
