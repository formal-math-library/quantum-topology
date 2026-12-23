import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy
import Canon.Other.Proofs.Lemmas.Manifold.Relative.PathValue
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Values on paths that run in an embedded interval

If a class is zero on a segment between two points of the subset, it is zero on every path that
runs in the segment from one of its ends to one of them.

## Main results

* `Canon.RelativeCohomologyOne.pathValue_eq_zero_of_segment`.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace Canon.RelativeCohomologyOne

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X}
  {c : RelativeCohomologyOne X A s}

/-- The value on a constant path is zero. -/
lemma pathValue_const {p : X} (hp : p ∈ s) : pathValue (Path.refl p) hp hp c = 0 := by
  have h := pathValue_trans (Path.refl p) (Path.refl p) hp hp hp c
  rw [Path.refl_trans_refl] at h
  simpa using h

/-- A class that is zero on a segment is zero on paths in it between its ends. -/
theorem pathValue_eq_zero_of_segment {x y : X} {seg : Path x y} (hx : x ∈ s) (hy : y ∈ s)
    (hseg : pathValue seg hx hy c = 0) {p q : X} {γ : Path p q} (hp : p ∈ s) (hq : q ∈ s)
    (τ : C(I, I))
    (hτ : ∀ t, γ t = seg (τ t)) (h0 : τ 0 = 0 ∨ τ 0 = 1) (h1 : τ 1 = 0 ∨ τ 1 = 1) :
    pathValue γ hp hq c = 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have key : ∀ (a b : I) (δ : Path a b), (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
      f.1 (Hurewicz.pathSimplex (δ.map seg.continuous)) = 0 := by
    let idPath : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
    have hid : f.1 (Hurewicz.pathSimplex (idPath.map seg.continuous)) = 0 := by
      rw [← hseg, pathValue_mk]
      exact congrArg f.1 (ContinuousMap.ext fun _ ↦ rfl)
    have hmem : ∀ a : I, a = 0 ∨ a = 1 → seg a ∈ s := by
      rintro a (rfl | rfl)
      exacts [by rw [seg.source]; exact hx, by rw [seg.target]; exact hy]
    have hrefl : ∀ a : I, a = 0 ∨ a = 1 →
        f.1 (Hurewicz.pathSimplex ((Path.refl a).map seg.continuous)) = 0 := fun a ha ↦ by
      rw [show (Path.refl a).map seg.continuous = Path.refl (seg a) from rfl, ← pathValue_mk _
        (hmem a ha) (hmem a ha), pathValue_const]
    intro a b δ ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [apply_pathSimplex_homotopic f ((SimplyConnectedSpace.paths_homotopic δ
        (Path.refl _)).map ⟨seg, seg.continuous⟩)]
      exact hrefl 0 (Or.inl rfl)
    · rw [apply_pathSimplex_homotopic f ((SimplyConnectedSpace.paths_homotopic δ
        idPath).map ⟨seg, seg.continuous⟩)]
      exact hid
    · have h := apply_pathSimplex_homotopic f ((SimplyConnectedSpace.paths_homotopic
        (idPath.trans δ) (Path.refl (0 : I))).map ⟨seg, seg.continuous⟩)
      rw [Path.map_trans, apply_pathSimplex_trans] at h
      have h' := h.trans (hrefl 0 (Or.inl rfl))
      rwa [show f.1 (Hurewicz.pathSimplex (idPath.map
        (ContinuousMap.continuous ⟨seg, seg.continuous⟩))) = 0 from hid, zero_add] at h'
    · rw [apply_pathSimplex_homotopic f ((SimplyConnectedSpace.paths_homotopic δ
        (Path.refl _)).map ⟨seg, seg.continuous⟩)]
      exact hrefl 1 (Or.inr rfl)
  rw [pathValue_mk]
  exact (congrArg f.1 (ContinuousMap.ext fun _ ↦ hτ _)).trans
    (key _ _ ⟨τ, rfl, rfl⟩ h0 h1)

end Canon.RelativeCohomologyOne

end
