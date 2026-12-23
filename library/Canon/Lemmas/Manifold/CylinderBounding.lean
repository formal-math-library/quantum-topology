/-
The cylinder as a bounding manifold of its two ends.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.SumCollar

/-!
# The cylinder as a bounding manifold

For a closed oriented manifold `X` the cylinder `[0, 1] × X` is a bounding manifold of the
disjoint union of `X` reversed and `X`.

## Main definition

* `BordismB.Bounding.cylinder o`: the cylinder over `(X, o)`, with its two standard collars.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [BoundarylessManifold I X]

/-- The cylinder `[0, 1] × X`, as a bounding manifold of the disjoint union of `(X, -o)`, at `0`,
and `(X, o)`, at `1`. -/
def Bounding.cylinder (o : Manifold.Orientation I X) : Bounding I (X ⊕ X) ((-o).sum o) where
  carrier := Icc (0 : ℝ) 1 × X
  orientation := (Manifold.Orientation.icc 0 1).prod o
  collar p := Sum.elim (fun x => cylinderInCollar X (p.1, x))
    (fun x => cylinderOutCollar X (p.1, x)) p.2
  isLocalDiffeomorph_collar := by
    rintro ⟨t, x | x⟩
    · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl
        (isLocalDiffeomorph_cylinderInCollar (t, x))
    · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr
        (isLocalDiffeomorph_cylinderOutCollar (t, x))
  injective_collar := by
    rintro ⟨t, x | x⟩ ⟨t', x' | x'⟩ h
    · have h' := injective_cylinderInCollar (X := X) h
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, h'.2]
    · exact absurd h (Set.disjoint_iff_forall_ne.1 disjoint_range_cylinderCollars
        (mem_range_self (t, x)) (mem_range_self (t', x')))
    · exact absurd h.symm (Set.disjoint_iff_forall_ne.1 disjoint_range_cylinderCollars
        (mem_range_self (t', x')) (mem_range_self (t, x)))
    · have h' := injective_cylinderOutCollar (X := X) h
      simp only [Prod.mk.injEq] at h'
      rw [h'.1, h'.2]
  reverses_collar := by
    refine (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2 ⟨?_, ?_⟩
    · have h := preserves_cylinderInCollar (-o)
      rw [Manifold.Orientation.prod_neg (Manifold.Orientation.icc 0 1) o] at h
      exact h
    · exact reverses_cylinderOutCollar o
  boundary_eq := by
    rw [boundary_cylinder]
    ext q
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨(p.1, Sum.inl p.2), hp, rfl⟩
      · exact ⟨(p.1, Sum.inr p.2), hp, rfl⟩
    · rintro ⟨⟨t, x | x⟩, hp, rfl⟩
      · exact Or.inl ⟨(t, x), hp, rfl⟩
      · exact Or.inr ⟨(t, x), hp, rfl⟩

end BordismB

end
