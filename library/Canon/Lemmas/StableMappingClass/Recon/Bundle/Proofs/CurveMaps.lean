/-
The moving point of a surface as a mark, off the marks or into them.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.ModuliMap
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# The moving point as a mark

The moving point gives the curves with one mark, fixed marks off the bordered surface give curves
with these marks, and with the moving point the curves with one mark more, where it may run into
a mark.

## Main results

* `StableMappingClass.Recon.isModulus_onePoint`,
  `StableMappingClass.Recon.isModulus_fixedMarks`, `StableMappingClass.Recon.isModulus_pointClass`:
  the moduli.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : QuantumRep.Capping S X n) [ConnectedSpace X]
  {o' : Manifold.Orientation (𝓡 2) X} {k m : ℕ} {Z : Type} [TopologicalSpace Z]

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The moving point of the closed surface as the one mark. -/
theorem isModulus_onePoint (hgen : Surface.genus X = k) (hst : 3 ≤ 2 * k + 1)
    {W : Set (StableNodalCurve.Moduli k 1)}
    (hW : ∀ C : StableNodalCurve k 1, C.nodes = 0 → StableNodalCurve.Moduli.mk C ∈ W)
    (j : C(W, Z)) :
    IsModulus κ o' id fun _ hg (y : X) => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen ![y] (injective_of_subsingleton _) hst), hW _ rfl⟩ :=
  isModulus_mk_structCurve κ (by fun_prop) (fun _ => injective_of_subsingleton _)
    (fun _ _ _ _ h i => by fin_cases i; exact h) hgen hst hW j

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Fixed marks off the bordered surface. -/
theorem isModulus_fixedMarks {Y : Type} [TopologicalSpace Y] (ι : Y → X)
    {marks : Fin m → X} (hm : Injective marks) (hoff : ∀ i, marks i ∉ range κ.map)
    (hgen : Surface.genus X = k) (hst : 3 ≤ 2 * k + m) {W : Set (StableNodalCurve.Moduli k m)}
    (hW : ∀ C : StableNodalCurve k m, C.nodes = 0 → StableNodalCurve.Moduli.mk C ∈ W)
    (j : C(W, Z)) :
    IsModulus κ o' ι fun _ hg (_ : Y) => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen marks hm hst), hW _ rfl⟩ :=
  isModulus_mk_structCurve κ (marks := fun _ => marks) continuous_const (fun _ => hm)
    (fun _ hfix _ _ _ i => hfix _ (hoff i)) hgen hst hW j

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The moving point of the closed surface as one more mark**, running into fixed marks. -/
theorem isModulus_pointClass {marks : Fin (m + 1) → X} (hm : Injective marks)
    (hoff : ∀ i, marks i ∉ range κ.map) (hgen : Surface.genus X = k)
    (hst : 3 ≤ 2 * k + (m + 1)) (pt : StableNodalCurve.Moduli 0 3)
    {W : Set (StableNodalCurve.Moduli k (m + 2))}
    (hW : ∀ g (hg : IsMetric g) y, pointClass o' hg hgen hm hst pt y ∈ W) (j : C(W, Z)) :
    IsModulus κ o' id fun g hg (y : X) =>
      j ⟨pointClass o' hg hgen hm hst pt y, hW g hg y⟩ where
  continuous _ _ hg hc σ := j.continuous.comp ((continuous_pointClass o' hc hg hgen
    (m := fun _ => marks) continuous_const (fun _ => hm) hst pt σ.continuous).subtype_mk _)
  invariant {g g'} hg hg' f hf hfix y y' h := by
    refine congrArg j (Subtype.ext ?_)
    show pointClass o' hg hgen hm hst pt y = pointClass o' hg' hgen hm hst pt y'
    have hfm : ∀ i, f (marks i) = marks i := fun i => hfix _ (hoff i)
    change f y = y' at h
    by_cases hy : y ∈ range marks
    · obtain ⟨i, hi⟩ := hy
      obtain rfl : y = y' := (hi.symm.trans (hfm i).symm).trans ((congrArg f hi).trans h)
      rw [pointClass_of_eq hi, pointClass_of_eq hi, hf.mk_structCurve_eq hfm]
    · have hy' : y' ∉ range marks := fun ⟨i, hi⟩ =>
        hy ⟨i, f.injective ((hfm i).trans (hi.trans h.symm))⟩
      rw [pointClass_of_notMem hy, pointClass_of_notMem hy']
      exact hf.mk_structCurve_eq fun i => by
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, Fin.snoc_last, h]
        | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hfm]

end StableMappingClass.Recon
