/-
Maps to a vector space that carry positive frames to positive frames.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Positive frames

## Main statement

* `Manifold.Orientation.preservesAt_ofModel_iff_det_pos`: preserving the orientation of a frame.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map to a vector space preserves orientation at a point exactly when it carries a positive
basis to a positive family. -/
theorem Orientation.preservesAt_ofModel_iff_det_pos {o : Orientation I M} {f : M → V} {x : M}
    {n : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ V = n)
    (b : Basis (Fin n) ℝ E)
    (hb : (b.reindex (finCongr hn.symm)).orientation = o.toFun x) (c : Basis (Fin n) ℝ V) :
    o.PreservesAt (Orientation.ofModel 𝓘(ℝ, V) (c.reindex (finCongr hn'.symm)).orientation) f x ↔
      0 < c.det fun i => mfderiv I 𝓘(ℝ, V) f x (b i) := by
  let D : E →ₗ[ℝ] V := (mfderiv I 𝓘(ℝ, V) f x).toLinearMap
  have hb' : (b.reindex (finCongr hn.symm)).orientation =
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x) := hb
  change (∃ A : E ≃ₗ[ℝ] V, (∀ v, A v = D v) ∧
    _root_.Orientation.reindex ℝ V (finCongr A.finrank_eq)
      (_root_.Orientation.map _ A
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x)) =
      (c.reindex (finCongr hn'.symm)).orientation) ↔ 0 < c.det fun i => D (b i)
  rw [← hb']
  have key : ∀ A : E ≃ₗ[ℝ] V, (∀ v, A v = D v) →
      (_root_.Orientation.reindex ℝ V (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A (b.reindex (finCongr hn.symm)).orientation) =
        (c.reindex (finCongr hn'.symm)).orientation ↔ 0 < c.det fun i => D (b i)) := fun A hA => by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex, eq_comm,
      Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    refine iff_of_eq (congrArg (fun v => 0 < c.det v) (funext fun i => ?_))
    simp [Basis.reindex_apply, hA]
  refine ⟨fun ⟨A, hA, h⟩ => (key A hA).1 h, fun h => ?_⟩
  obtain ⟨hli, hsp⟩ := c.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 h.ne')
  let A : E ≃ₗ[ℝ] V := b.equiv (Basis.mk hli hsp.ge) (Equiv.refl _)
  have hA : ∀ v, A v = D v := LinearMap.congr_fun (b.ext (f₁ := A.toLinearMap) fun i => by
    simp [A, Basis.equiv_apply])
  exact ⟨A, hA, (key A hA).2 h⟩

end Manifold
