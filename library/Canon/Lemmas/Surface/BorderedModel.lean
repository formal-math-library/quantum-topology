/-
Surfaces with boundary circles as polygon models with holes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardModel

/-!
# Polygon models of surfaces with boundary

A compact surface of genus `g` with `k` boundary circles is a closed surface without `k` open discs.
The closed surface is the polygon model of genus `g`, so the surface is that model with `k` holes.

## Main results

* `Surface.BorderedModel.exists_borderedSurface`: the surface is a polygon model with holes.
* `Surface.BorderedModel.homeomorphOfHoles`: without holes the model is the closed surface.
* `Surface.BorderedModel.isEmpty_homeomorph_closedSurface`: a surface with boundary circles is not
  closed.
-/

noncomputable section

namespace Surface.BorderedModel

open Canon.Skein

/-- A polygon model without holes is the closed surface. -/
def homeomorphOfHoles (B : BorderedSurface) (h : B.holes = 0) :
    B.Carrier ≃ₜ ClosedSurface B.genus where
  toFun x := x.1
  invFun x := ⟨x, fun i => (Fin.cast h i).elim0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- **A surface of genus `g` with `k` boundary circles is a polygon model** of genus `g` with `k`
holes. -/
theorem exists_borderedSurface {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) :
    ∃ B : BorderedSurface, B.genus = g ∧ B.holes = k ∧ Nonempty (M ≃ₜ B.Carrier) := by
  obtain ⟨D, P, hD, hdisj, -, hP, ⟨φ⟩⟩ := h
  obtain ⟨D₀, P₀, -, -, -, hP₀, ⟨ψ⟩⟩ :=
    StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface g
  rw [Finset.card_eq_zero] at hP hP₀
  subst hP hP₀
  let e : ClosedSurface g ≃ₜ standard g :=
    ψ.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  let r := Complex.orthonormalBasisOneI.repr
  let B : BorderedSurface :=
    { genus := g
      holes := k
      hole := fun j z => e.symm (D j (r (z : ℂ)))
      isEmbedding_hole := fun j => e.symm.isEmbedding.comp <| (hD j).isEmbedding.comp <|
        r.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      pairwise_disjoint_hole := fun i j hij => by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
        have hball (z : Disc) : r (z : ℂ) ∈ Metric.closedBall 0 1 := by
          simpa [r] using mem_closedBall_zero_iff.1 z.2
        exact Set.disjoint_left.1 (hdisj hij) ⟨_, hball z, rfl⟩
          ⟨_, hball w, e.symm.injective hw⟩ }
  refine ⟨B, rfl, rfl, ⟨φ.trans (e.symm.subtype fun x => ?_)⟩⟩
  simp only [Finset.coe_empty, Set.union_empty, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
    Set.mem_image, Metric.mem_ball, dist_zero_right, not_and]
  constructor
  · intro hx j z hz hzx
    exact hx j (r (z : ℂ)) (by simpa [r] using hz) (e.symm.injective hzx)
  · intro hx j v hv hvx
    refine hx j ⟨r.symm v, ?_⟩ (by simpa using hv) ?_
    · simpa [mem_closedBall_zero_iff] using hv.le
    · simp [B, hvx]

/-- **A surface with boundary circles is not closed**: its boundary points have no planar
neighbourhood. -/
theorem isEmpty_homeomorph_closedSurface {M : Type*} [TopologicalSpace M] {g k : ℕ}
    (h : Surface.IsOfType M g k 0) (hk : k ≠ 0) (g' : ℕ) : IsEmpty (M ≃ₜ ClosedSurface g') := by
  have planar_iff {S : Type} [TopologicalSpace S] {g k : ℕ} (h : Surface.IsOfType S g k 0) :
      (∀ s : S, IsPlanarAt s) ↔ k = 0 := by
    obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
    exact forall_isPlanarAt_iff_of_homeomorph D P (StandardModel.exists_chart g)
      (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e
  exact ⟨fun e => hk ((planar_iff (h.of_homeomorph e)).1
    ((planar_iff (StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface g')).2 rfl))⟩

end Surface.BorderedModel

end
