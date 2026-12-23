/-
Submanifold charts of the product of a set with the real line.
-/
import Canon.Lemmas.TopManifold.FullDimensionClopen

/-!
# Flat charts of curtains

The product of a locally flat set with the real line, the vertical curtain over the set, is
locally flat.
-/

open Set Topology

namespace TopManifold

/-- The vertical curtain over a set that is locally flat at `x` is locally flat at each point
above `x`. -/
theorem HasFlatChartAt.prod_univ {M : Type*} [TopologicalSpace M] {n k : ℕ} {S : Set M} {x : M}
    (h : HasFlatChartAt n k S x) (t : ℝ) :
    HasFlatChartAt (n + 1) (k + 1) (S ×ˢ (univ : Set ℝ)) (x, t) := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  let g : EuclideanSpace ℝ (Fin n) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    (Homeomorph.prodComm _ _).trans
      (((Homeomorph.refl ℝ).prodCongr (PiLp.homeomorph 2 _)).trans
        ((Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).toHomeomorph.trans (PiLp.homeomorph 2 _).symm))
  have hg : ∀ y s, g (y, s) ∈ coordPlane (n + 1) (k + 1) ↔ y ∈ coordPlane n k := fun y s => by
    have hgi : ∀ i, g (y, s) i = Fin.cons (α := fun _ => ℝ) s y.ofLp i := fun i => rfl
    refine ⟨fun h i hi => ?_, fun h i => ?_⟩
    · have := h i.succ (by simpa using hi)
      rwa [hgi, Fin.cons_succ] at this
    · refine Fin.cases (fun hi => ?_) (fun j hj => ?_) i
      · simp at hi
      · rw [hgi, Fin.cons_succ]
        exact h j (by simpa using hj)
  refine ⟨(Φ.prod (OpenPartialHomeomorph.refl ℝ)).trans g.toOpenPartialHomeomorph, ?_,
    image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
  · simpa using hx
  · have hy' : y.1 ∈ Φ.source := by simpa using hy
    show y ∈ S ×ˢ (univ : Set ℝ) ↔ g (Φ y.1, y.2) ∈ coordPlane (n + 1) (k + 1)
    rw [hg, ← mem_iff_of_image_source_inter_eq Φ hΦ hy']
    simp

end TopManifold
