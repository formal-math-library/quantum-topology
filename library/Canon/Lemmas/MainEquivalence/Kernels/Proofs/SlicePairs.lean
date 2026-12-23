import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts

/-!
# The points of an affine scheme times a slice

A point of `Spec A` times the slice of a point `b` is a pair of maps of algebras, from `A` and from
the algebra of `b`.  So there is a universal one, over the tensor product.

## Main definitions and results

* `SatakeTheory.MainEquivalence.slicePair`: the point of a pair.
* `SatakeTheory.MainEquivalence.exists_slicePair_hom`: the maps out of it.
* `SatakeTheory.MainEquivalence.nonempty_slicePair_hom`: the universal point.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry TensorProduct
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open LanglandsSpectral (sliceBase)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Z : ClassicalPrestack k} (b : Z.obj) {A S : CommAlgCat.{u} k}

/-- The point of `Spec A` times the slice of `b` with given maps of algebras. -/
def slicePair (f : A ⟶ S) (g : Z.p.obj b ⟶ S) :
    ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).obj where
  fst := ⟨S, f⟩
  snd := (exists_slicePoint g).choose
  iso := eqToIso (exists_slicePoint g).choose_spec.choose.symm
  isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl (exists_slicePoint g).choose_spec.choose
    ((Category.id_comp _).trans (Category.id_comp _)).symm

theorem map_slicePair (f : A ⟶ S) (g : Z.p.obj b ⟶ S) :
    Z.p.map (slicePair b f g).snd.2 ≫ eqToHom (slicePair b f g).base_eq = g :=
  (exists_slicePoint g).choose_spec.choose_spec

/-- A map of algebras that respects the pairs comes from a map of points. -/
theorem exists_slicePair_hom {f : A ⟶ S} {g : Z.p.obj b ⟶ S}
    (x : ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).obj) (φ : S ⟶ x.fst.1)
    (hf : f ≫ φ = x.fst.2) (hg : g ≫ φ = Z.p.map x.snd.2 ≫ eqToHom x.base_eq) :
    ∃ m : slicePair b f g ⟶ x, m.fst.1 = φ := by
  let a := slicePair b f g
  have h : Z.p.map a.snd.2 ≫ eqToHom a.base_eq ≫ φ ≫ eqToHom x.base_eq.symm =
      Z.p.map x.snd.2 := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ ≫ eqToHom _)
      (map_slicePair b f g)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ eqToHom x.base_eq.symm) hg).trans ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := ClassicalPrestack.existsUnique_factor Z a.snd.2 x.snd.2 _ h
  obtain ⟨m, hm, -⟩ := exists_prod_hom_of_isHomLift (P := a) (Q := x) φ ⟨φ, hf⟩ ⟨χ, hχ'⟩
    (IsHomLift.map (CategoryOfElements.π _) (⟨φ, hf⟩ : a.fst ⟶ x.fst))
    (IsHomLift.of_fac' _ _ _ a.base_eq x.base_eq hχ)
  exact ⟨m, congrArg Subtype.val hm⟩

/-- **The universal point** of an affine scheme times a slice. -/
theorem nonempty_slicePair_hom (x : ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).obj) :
    Nonempty (slicePair b (S := CommAlgCat.of k (A ⊗[k] Z.p.obj b))
      (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
      (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) ⟶ x) := by
  let g : Z.p.obj b ⟶ x.fst.1 := Z.p.map x.snd.2 ≫ eqToHom x.base_eq
  obtain ⟨m, -⟩ := exists_slicePair_hom b x
    (CommAlgCat.ofHom (Algebra.TensorProduct.productMap x.fst.2.hom g.hom))
    (CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _))
    (CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _))
  exact ⟨m⟩

end SatakeTheory.MainEquivalence

end
