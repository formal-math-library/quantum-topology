import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Reindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone

/-!
# Families of bordisms in finitely many coordinates

A family with heights in the first `N` coordinates is studied in `ℝ^N × ℝ^n`: the vertical tangent
spaces are the images of the tangent spaces there. The union of the parts of a labelled family is
a family of bordisms, so one `N` serves for all parts.

## Main definitions

* `Canon.Bordism.inclLinear`, `Canon.Bordism.projLinear`: the inclusion of the first `N`
  coordinates and its left inverse.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n l m N : ℕ} {k : Fin n → ℕ}

/-- The inclusion of the first `N` height coordinates and the times, linear. -/
noncomputable def inclLinear (n N : ℕ) : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] Ambient n :=
  (ContinuousLinearMap.pi fun j ↦ if h : j < N then
    (ContinuousLinearMap.proj ⟨j, h⟩).comp (ContinuousLinearMap.fst ℝ _ _) else 0).prod
      (ContinuousLinearMap.snd ℝ _ _)

/-- The first `N` height coordinates and the times. -/
noncomputable def projLinear (n N : ℕ) : Ambient n →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun j : Fin N ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) (j : ℕ)).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))).prod (ContinuousLinearMap.snd ℝ _ _)

theorem inclPoint_eq (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    inclPoint N q = (inclLinear n N q.1, q.2) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
  by_cases h : j < N <;> simp [inclPoint, inclLinear, h]

theorem projLinear_inclLinear (v : (Fin N → ℝ) × (Fin n → ℝ)) :
    projLinear n N (inclLinear n N v) = v := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp [projLinear, inclLinear]

theorem inclPoint_injective :
    Function.Injective (inclPoint (n := n) (l := l) N) := fun q q' h ↦ by
  rw [inclPoint_eq, inclPoint_eq, Prod.ext_iff] at h
  exact Prod.ext ((Function.LeftInverse.injective projLinear_inclLinear) h.1) h.2

/-- Points with heights in the first `N` coordinates are included from there. -/
theorem inclPoint_projLinear {p : Point n l} (h : ∀ j, N ≤ j → p.1.1 j = 0) :
    inclPoint N (projLinear n N p.1, p.2) = p := by
  obtain ⟨q, rfl⟩ := exists_inclPoint h
  rw [inclPoint_eq, inclPoint_eq, projLinear_inclLinear]

/-- The vertical tangent spaces of a set with heights in the first `N` coordinates are the images
of its tangent spaces there. -/
theorem verticalTangent_inclPoint {M : Set (Point n l)}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :
    verticalTangent M (inclPoint N q) = (Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' M} q.1)).map
        (inclLinear n N).toLinearMap := by
  have hfib : fibre M (inclPoint N q).2 =
      inclLinear n N '' {v | (v, q.2) ∈ inclPoint N ⁻¹' M} := by
    refine subset_antisymm (fun e he ↦ ?_) (image_subset_iff.2 fun v hv ↦ ?_)
    · have he' : (e, q.2) ∈ M := by simpa [inclPoint_eq, fibre] using he
      refine ⟨projLinear n N e, ?_, ?_⟩
      · show inclPoint N (projLinear n N e, q.2) ∈ M
        rwa [inclPoint_projLinear (hN _ he')]
      · have := congrArg Prod.fst (inclPoint_projLinear (N := N) (hN _ he'))
        rwa [inclPoint_eq] at this
    · have hv' : inclPoint N (v, q.2) ∈ M := hv
      simpa [inclPoint_eq, fibre] using hv'
  rw [verticalTangent, hfib, show (inclPoint N q).1 = inclLinear n N q.1 by rw [inclPoint_eq],
    tangentConeAt_image _ _ projLinear_inclLinear, Submodule.map_span]
  rfl

namespace BordismFamily

variable {a : SimplexCategory}

/-- The union of the parts of a labelled family is a family of bordisms. -/
theorem isBordismFamily_total (σ : BordismFamily n m k a.len) :
    IsBordismFamily σ.intervals σ.total := by
  have h := (σ.reindex (fun _ ↦ some (0 : Fin 1)) (fun _ ↦ OrderHom.id) (𝟙 a)).isBordismFamily 0
  have hI : (σ.reindex (fun _ ↦ some (0 : Fin 1)) (fun _ ↦ OrderHom.id) (𝟙 a)).intervals =
      σ.intervals := σ.intervals.reindex_id
  have hM : (σ.reindex (fun _ ↦ some (0 : Fin 1)) (fun _ ↦ OrderHom.id) (𝟙 a)).part 0 =
      σ.total := by
    ext p
    show timeParam p ∈ (σ.intervals.reindex (fun _ ↦ OrderHom.id) (𝟙 a)).box ∧
      (∃ β, some (0 : Fin 1) = some 0 ∧ (p.1, TopologicalSimplex.map (𝟙 a) p.2) ∈ σ.part β) ↔
        p ∈ σ.total
    simp only [IntervalGrid.reindex_id, TopologicalSimplex.map_id, true_and, total, mem_iUnion]
    exact and_iff_right_of_imp fun ⟨β, hβ⟩ ↦ (σ.isBordismFamily β).mem_box p hβ
  rwa [hI, hM] at h

end BordismFamily

end Canon.Bordism
