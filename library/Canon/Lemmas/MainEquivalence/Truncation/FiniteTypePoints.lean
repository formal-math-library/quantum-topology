import Canon.MainEquivalence.ContractingChart

/-!
# Points of open parts over algebras of finite type

A point of an open part of a prestack in groupoids comes from a point of this part over an algebra
of finite type if it comes from such a point of the prestack.

## Main result

* `DerivedGeometry.ClassicalPrestack.IsOpenPart.exists_finiteType`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

/-- **Points of an open part come from points of this part over algebras of finite type** if they
come from such points of the prestack. -/
theorem IsOpenPart.exists_finiteType {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {W : ObjectProperty X.obj} (hW : X.IsOpenPart W) {x a : X.obj} (f : x ⟶ a)
    [hx : Algebra.FiniteType k (X.p.obj x)] (ha : W a) :
    ∃ y : X.obj, W y ∧ Algebra.FiniteType k (X.p.obj y) ∧ Nonempty (y ⟶ a) := by
  obtain ⟨I, hI⟩ := hW.exists_ideal x
  let _ : Algebra (X.p.obj x) (X.p.obj a) := (X.p.map f).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj x) (X.p.obj a) :=
    .of_algebraMap_eq fun r => ((X.p.map f).hom.commutes r).symm
  obtain ⟨n, c, g, h⟩ := Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 ((hI a f).1 ha))
  choose r hr hrg using fun i => (g i).2
  let S := Algebra.adjoin (X.p.obj x) (Set.range c)
  have hS : Algebra.FiniteType (X.p.obj x) S :=
    S.fg_iff_finiteType.1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range c, rfl⟩)
  have hc (i : Fin n) : c i ∈ S := Algebra.subset_adjoin ⟨i, rfl⟩
  have h₁ : ∑ i, (⟨c i, hc i⟩ : S) * algebraMap _ S (r i) = 1 := Subtype.ext
    ((map_sum S.val _ _).trans
      ((Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hrg i)).trans h))
  have : Algebra.FiniteType k S := hx.trans hS
  obtain ⟨y, m, e, hm⟩ := X.exists_lift_iso x
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj x) S))
  obtain ⟨χ, -, -⟩ := X.exists_factor m f (e.inv ≫ CommAlgCat.ofHom (S.val.restrictScalars k)) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    rfl)
  refine ⟨y, (hI y m).2 ((Ideal.eq_top_iff_one _).2 ?_),
    .equiv this (CommAlgCat.algEquivOfIso e), ⟨χ⟩⟩
  rw [← map_one e.hom.hom, ← h₁, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul]
  refine Ideal.mul_mem_left _ _ ?_
  exact (congrArg (fun f => f.hom (r i)) hm) ▸ Ideal.mem_map_of_mem (X.p.map m).hom (hr i)

end DerivedGeometry.ClassicalPrestack
