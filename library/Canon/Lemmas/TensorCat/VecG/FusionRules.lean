/-
Graded vector spaces in the matrix model: the fusion rules.
-/
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.FusionRules

/-!
# The fusion rules of `Vec_G^ω`

The one-dimensional objects `δ_g` of `TensorCat.VecG k ω` realise the fusion rules of the group
`G`: the multiplicity of `δ_l` in `δ_g ⊗ δ_h` is `1` when `g h = l` and `0` otherwise, for every
cocycle `ω`.

* `TensorCat.VecG.hasFusionRules_single`: the statement for labels in bijection with `G`.
-/

universe u v t

open CategoryTheory MonoidalCategory Module

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The multiplicity of `δ_l` in `δ_g ⊗ δ_h` is `1` when `g h = l` and `0` otherwise. -/
theorem fusionCoeff_single [DecidableEq G] (g h l : G) :
    fusionCoeff k (single k ω g) (single k ω h) (single k ω l) = if g * h = l then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl (single k ω l)) e).finrank_eq,
    finrank_single_hom_single]
  by_cases hl : g * h = l
  · rw [if_pos hl, if_pos hl.symm]
  · rw [if_neg hl, if_neg fun h' => hl h'.symm]

/-- The one-dimensional objects of `Vec_G^ω` realise the fusion rules of the group `G`, for
labels in bijection with `G` whose distinguished label goes to the unit element. -/
theorem hasFusionRules_single {ι : Type t} [Zero ι] [DecidableEq G] (σ : ι ≃ G)
    (h0 : σ 0 = 1) :
    RealisesFusionRules k (fun i j l => if σ i * σ j = σ l then 1 else 0)
      fun i => single k ω (σ i) := by
  refine ⟨?_, fun i => inferInstance, fun i j hij => σ.injective (single_iso_iff.1 hij),
    fun X hX => ?_, fun i j l => fusionCoeff_single _ _ _⟩
  · show Nonempty (single k ω (σ 0) ≅ 𝟙_ (VecG k ω))
    rw [h0]
    exact ⟨Iso.refl _⟩
  · obtain ⟨a, ha⟩ := exists_iso_single_of_simple X
    refine ⟨σ.symm (X.deg a), ?_⟩
    show Nonempty (X ≅ single k ω (σ (σ.symm (X.deg a))))
    rw [Equiv.apply_symm_apply]
    exact ⟨(asIso (incl X a)).symm⟩

end VecG

end TensorCat
