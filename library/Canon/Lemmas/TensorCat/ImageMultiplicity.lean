import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem

/-!
# Multiplicities in the images of semisimple objects

The image of a decomposition into simple objects under an additive functor is a decomposition,
so morphisms out of it are counted on the images of the simple summands, and in a multifusion
category morphisms are as many in either direction.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module CategoryTheory.Semisimple

universe w v u v' u' v'' u''

namespace TensorCat

/-- The images of the members of a decomposition under an additive functor form a
decomposition of the image. -/
def decompositionMap {D : Type u''} [Category.{v''} D] [Preadditive D] {M : Type u'}
    [Category.{v'} M] [Preadditive M] (G : D ⥤ M) [G.Additive] {I : Type*} {X : I → D} {Z : D}
    (E : Decomposition X Z) : Decomposition (fun i => G.obj (X i)) (G.obj Z) where
  n := E.n
  idx := E.idx
  ι j := G.map (E.ι j)
  π j := G.map (E.π j)
  ι_π j := by rw [← G.map_comp, E.ι_π, G.map_id]
  ι_π_ne j j' h := by rw [← G.map_comp, E.ι_π_ne j j' h, G.map_zero]
  total := E.sum_map_π_comp_map_ι G

section

variable (k : Type w) [Field k] [IsAlgClosed k]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [IsMultifusion k M]

/-- Morphisms out of the image of an object under an additive functor are counted on the
images of its simple summands. -/
theorem finrank_map_hom_eq_sum {D : Type u''} [Category.{v''} D] [Preadditive D] [Linear k D]
    [IsLocallyFinite k D] [IsSemisimple D] [Fintype (SimpleClass D)]
    (G : D ⥤ M) [G.Additive] (Z : D) (B : M) :
    finrank k (G.obj Z ⟶ B) =
      ∑ z : SimpleClass D, finrank k (z.out ⟶ Z) * finrank k (G.obj z.out ⟶ B) := by
  let := IsLocallyFinite.toAbelian k D
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨E⟩ := nonempty_decomposition_out k Z
  rw [(decompositionMap G E).finrank_hom_eq_sum]
  exact (E.sum_idx SimpleClass.homOrthogonal_out
    (fun a => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance)
    SimpleClass.id_out_ne_zero fun z => finrank k (G.obj z.out ⟶ B)).trans
      (Finset.sum_congr rfl fun z _ => smul_eq_mul _ _)

/-- The morphisms between two objects of a semisimple category are as many in either
direction. -/
theorem finrank_hom_comm_multifusion (P Q : M) : finrank k (P ⟶ Q) = finrank k (Q ⟶ P) :=
  finrank_hom_symm_of_split k (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)) P Q

end

end TensorCat
