import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Half-space charts of subsets

An ambient chart which shows a set as a half-space restricts to a half-space chart of the set.

## Main results

* `exists_subtype_halfSpace_chart`.
-/

noncomputable section

open Set Topology

namespace Canon

/-- An ambient chart in which a set is the half-space where the first coordinate is non-negative
gives a half-space chart of the set. -/
theorem exists_subtype_halfSpace_chart {n : ℕ} [NeZero n] {Y : Type*} [TopologicalSpace Y]
    {S : Set Y} (φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ y ∈ φ.source, y ∈ S ↔ 0 ≤ φ y 0) {x : S} (hx : (x : Y) ∈ φ.source) :
    ∃ e : OpenPartialHomeomorph S (EuclideanHalfSpace n),
      x ∈ e.source ∧ (e x).val = φ x := by
  classical
  let f : S → EuclideanHalfSpace n := fun y =>
    if h : 0 ≤ φ y 0 then ⟨φ y, h⟩ else ⟨0, le_rfl⟩
  let g : EuclideanHalfSpace n → S := fun z =>
    if h : φ.symm z.val ∈ S then ⟨φ.symm z.val, h⟩ else x
  have hf : ∀ y : S, (y : Y) ∈ φ.source → (f y).val = φ y := fun y hy => by
    simp [f, (hS y hy).1 y.2]
  have hg : ∀ z : EuclideanHalfSpace n, z.val ∈ φ.target → (g z : Y) = φ.symm z.val := by
    intro z hz
    have h := (hS _ (φ.map_target hz)).2 (by rw [φ.right_inv hz]; exact z.2)
    simp [g, h]
  refine ⟨
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' φ.source
      target := Subtype.val ⁻¹' φ.target
      map_source' := fun y hy => by
        change (f y).val ∈ φ.target
        rw [hf y hy]
        exact φ.map_source hy
      map_target' := fun z hz => by
        change (g z : Y) ∈ φ.source
        rw [hg z hz]
        exact φ.map_target hz
      left_inv' := fun y hy => Subtype.ext <| by
        rw [hg _ (by rw [hf y hy]; exact φ.map_source hy), hf y hy, φ.left_inv hy]
      right_inv' := fun z hz => Subtype.ext <| by
        rw [hf _ (by rw [hg z hz]; exact φ.map_target hz), hg z hz, φ.right_inv hz]
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage continuous_subtype_val
      continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
        (φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h).congr hf
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
        (φ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ h => h).congr hg },
    hx, hf x hx⟩

end Canon
