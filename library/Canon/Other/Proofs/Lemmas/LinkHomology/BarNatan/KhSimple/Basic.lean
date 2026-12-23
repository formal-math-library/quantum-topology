import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Scalars
import Canon.Other.Proofs.LinkHomology.BarNatan.Kob

/-!
# Homogeneous chain maps

In the bracket of a diagram each column carries the shift `r + n₊ - n₋`, so between brackets of
one diagram a chain map has degree zero when all its entries have cobordism degree zero; a chain
map is here homogeneous of degree `d` when all its entries lie in cobordism degree `d`.
-/

namespace Canon.BarNatan

open CategoryTheory UndottedCob

variable {n : ℕ} {k : Type*} [CommRing k]
  {K L M : CochainComplex (Mat_ (UndottedCob k n)) ℤ}

/-- All entries of a chain map have cobordism degree `d`. -/
def IsHomogeneousMap (d : ℤ) (f : K ⟶ L) : Prop :=
  ∀ r i j, f.f r i j ∈ homDegree k d ((K.X r).X i) ((L.X r).X j)

/-- The identity is homogeneous of degree zero. -/
theorem isHomogeneousMap_id (K : CochainComplex (Mat_ (UndottedCob k n)) ℤ) :
    IsHomogeneousMap 0 (𝟙 K) := by
  intro r i j
  rw [HomologicalComplex.id_f]
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self]
    exact id_mem_homDegree _
  · rw [Mat_.id_apply_of_ne _ _ _ h]
    exact Submodule.zero_mem _

/-- The degrees of homogeneous chain maps add up. -/
theorem IsHomogeneousMap.comp {d e : ℤ} {f : K ⟶ L} {g : L ⟶ M} (hf : IsHomogeneousMap d f)
    (hg : IsHomogeneousMap e g) : IsHomogeneousMap (d + e) (f ≫ g) := by
  intro r i j
  rw [HomologicalComplex.comp_f, Mat_.comp_apply]
  exact Submodule.sum_mem _ fun a _ => comp_mem_homDegree (hf r i a) (hg r a j)

end Canon.BarNatan
