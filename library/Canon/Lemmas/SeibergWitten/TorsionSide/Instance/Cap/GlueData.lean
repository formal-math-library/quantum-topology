/-
Matched data on the two factors of a gluing.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamCoord
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.Ends
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.RegularForm
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# Data on the factors of a gluing

A class of a linearly glued manifold which is non-zero on all end tori of the two factors has adapted
coordinates on their ends, which correspond under the identifications of the seams, so the
factors have regular data of its pull-backs of one strength, matched at the seams.

## Main results

* `SeibergWitten.TorsionSide.TorusGluing.numSeams_pos`: a connected gluing has a seam.
* `SeibergWitten.TorsionSide.TorusGluing.exists_matched_data`: the data.
-/

open scoped Manifold ContDiff
open Set Function Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- A connected gluing of two non-empty factors has a seam. -/
theorem numSeams_pos [ConnectedSpace M.carrier] [Nonempty E₁.carrier] [Nonempty E₂.carrier] :
    0 < f.numSeams := by
  by_contra h
  have : IsEmpty (Fin f.numSeams) := by
    rw [show f.numSeams = 0 by omega]
    infer_instance
  obtain ⟨x, -, hx⟩ := isPreconnected_univ (α := M.carrier) (range f.incl₁) (range f.incl₂)
    f.isOpenEmbedding_incl₁.isOpen_range f.isOpenEmbedding_incl₂.isOpen_range f.range_union.ge
    ⟨f.incl₁ (Classical.arbitrary _), mem_univ _, mem_range_self _⟩
    ⟨f.incl₂ (Classical.arbitrary _), mem_univ _, mem_range_self _⟩
  rw [f.range_inter, iUnion_of_empty] at hx
  exact hx

/-- **Matched data on the factors**: data of the pull-backs of a class, of one strength, whose
coordinates at every seam correspond under its identification of tori. -/
theorem exists_matched_data [ConnectedSpace M.carrier] [ConnectedSpace E₁.carrier]
    [ConnectedSpace E₂.carrier]
    (hf : f.IsLinear) (α : M.H →+ ℤ) (h₁ : E₁.IsAdmissible (α.comp f.inclH₁))
    (h₂ : E₂.IsAdmissible (α.comp f.inclH₂))
    {e₁ : Fin 3 → E₁.Field} (he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ)
    (ho₁ : ∀ x, ((he₁.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E₁.orientation.toFun x)
    {e₂ : Fin 3 → E₂.Field} (he₂ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₂ univ)
    (ho₂ : ∀ x, ((he₂.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = E₂.orientation.toFun x)
    {n₁ n₂ : ℕ} (b₁ : Basis (Fin n₁) ℤ E₁.H) (b₂ : Basis (Fin n₂) ℤ E₂.H)
    {r : ℝ} (hr : 0 < r) :
    ∃ (d₁ : E₁.Data b₁) (d₂ : E₂.Data b₂),
      d₁.periods = intClass b₁ (α.comp f.inclH₁) ∧ d₂.periods = intClass b₂ (α.comp f.inclH₂) ∧
      d₁.strength = r ∧ d₂.strength = r ∧
      ∀ (k : Fin f.numSeams) (y : Fin 3 → ℝ),
        f.seamMap k (torusCover (d₁.endCoord (f.slot₁ k) y)).1 =
          (torusCover (d₂.endCoord (f.slot₂ k) (seamFlip y))).1 := by
  classical
  have hk := f.numSeams_pos
  have hne₁ : E₁.numEnds ≠ 0 := (f.slot₁ ⟨0, hk⟩).pos.ne'
  have hne₂ : E₂.numEnds ≠ 0 := (f.slot₂ ⟨0, hk⟩).pos.ne'
  choose C₁ hC₁ using fun i => E₁.exists_isPeriodCoord he₁ b₁ (intClass b₁ (α.comp f.inclH₁)) i <| by
    obtain ⟨c, hc⟩ := h₁.2 i
    exact ⟨c, by rw [constr_intClass]; exact_mod_cast hc⟩
  choose C' hC' hflip using fun k => (hC₁ (f.slot₁ k)).exists_seam
    f.isLocalDiffeomorph_incl₁ f.preserves_incl₁ f.isLocalDiffeomorph_incl₂ f.preserves_incl₂
    (hf k) (f.incl_seam k) ho₁ he₂ ho₂ ((Int.castAddHom ℝ).comp α)
    (constr_intClass b₁ (α.comp f.inclH₁)) (constr_intClass b₂ (α.comp f.inclH₂))
  have hex : ∀ j, ∃ C, E₂.IsPeriodCoord he₂ b₂ (intClass b₂ (α.comp f.inclH₂)) j C ∧
      ∀ k, f.slot₂ k = j → C = C' k := fun j => by
    by_cases hj : j ∈ range f.slot₂
    · obtain ⟨k, rfl⟩ := hj
      exact ⟨C' k, hC' k, fun l hl => by rw [f.slot₂.injective hl]⟩
    · obtain ⟨C, hC⟩ := E₂.exists_isPeriodCoord he₂ b₂ (intClass b₂ (α.comp f.inclH₂)) j <| by
        obtain ⟨c, hc⟩ := h₂.2 j
        exact ⟨c, by rw [constr_intClass]; exact_mod_cast hc⟩
      exact ⟨C, hC, fun k hk => absurd ⟨k, hk⟩ hj⟩
  choose C₂ hC₂ hC₂' using hex
  obtain ⟨p₁, hp₁, hs₁, hc₁⟩ := E₁.exists_preData_of_endCoord hne₁ he₁ ho₁ hC₁ hr
  obtain ⟨p₂, hp₂, hs₂, hc₂⟩ := E₂.exists_preData_of_endCoord hne₂ he₂ ho₂ hC₂ hr
  obtain ⟨d₁, hd₁, he₁', hr₁⟩ := p₁.exists_data
  obtain ⟨d₂, hd₂, he₂', hr₂⟩ := p₂.exists_data
  refine ⟨d₁, d₂, hd₁.trans hp₁, hd₂.trans hp₂, hr₁.trans hs₁, hr₂.trans hs₂, fun k y => ?_⟩
  rw [he₁', hc₁, he₂', hc₂, hC₂' _ k rfl, hflip]

end SeibergWitten.TorsionSide.TorusGluing

end
