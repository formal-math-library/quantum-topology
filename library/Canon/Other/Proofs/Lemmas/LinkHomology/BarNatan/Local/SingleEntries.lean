import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Products of matrices with one entry in a row or a column

An entry of a product of matrices is one product of entries when the left factor has one entry in
its row, or the right factor one entry in its column.
-/

namespace Canon.BarNatan

open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] {M M' N' N : Mat_ C}

/-- An entry of a product of matrices whose left factor has one entry in the row. -/
theorem entry_comp (u : M ⟶ M') (v : M' ⟶ N) (a : M.ι) (x : M'.ι) (b : N.ι)
    (hu : ∀ z, z ≠ x → u a z = 0) : (u ≫ v) a b = u a x ≫ v x b :=
  (Mat_.comp_apply u v a b).trans (Finset.sum_eq_single x
    (fun z _ hz => by rw [hu z hz, Limits.zero_comp]) fun h => absurd (Finset.mem_univ _) h)

/-- An entry of a product of matrices whose right factor has one entry in the column. -/
theorem comp_entry (u : M ⟶ M') (v : M' ⟶ N) (a : M.ι) (x : M'.ι) (b : N.ι)
    (hv : ∀ z, z ≠ x → v z b = 0) : (u ≫ v) a b = u a x ≫ v x b :=
  (Mat_.comp_apply u v a b).trans (Finset.sum_eq_single x
    (fun z _ hz => by rw [hv z hz, Limits.comp_zero]) fun h => absurd (Finset.mem_univ _) h)

/-- An entry of a composite of three matrices whose outer factors have one entry in the row and
the column. -/
theorem entry_comp_comp (u : M ⟶ M') (v : M' ⟶ N') (w : N' ⟶ N) (a : M.ι) (x : M'.ι) (y : N'.ι)
    (b : N.ι) (hu : ∀ z, z ≠ x → u a z = 0) (hw : ∀ z, z ≠ y → w z b = 0) :
    (u ≫ v ≫ w) a b = u a x ≫ v x y ≫ w y b := by
  rw [entry_comp u (v ≫ w) a x b hu, comp_entry v w x y b hw]

end Canon.BarNatan
