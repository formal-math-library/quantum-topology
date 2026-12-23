import Canon.Lemmas.Links5.Connection.Compactness
import Canon.Lemmas.Links5.Connection.Fusion
import Canon.Lemmas.Links5.Connection.InducedStructure
import Canon.Published5.ConnectionCategory

/-!
# The monoidal category of connections in terms of flat fields

The morphisms of the category of connections are flat fields. Their composites, their tensor
products with identities, the associator and the unitors are given by the operations of flat fields.

## Main definitions

* `Links5.ofFlat`: the morphism of a flat field.

## Main results

* `Links5.bijective_ofFlat`: every morphism is that of exactly one flat field.
* `Links5.ofFlat_comp`, `Links5.whiskerLeft_ofFlat`, `Links5.ofFlat_whiskerRight`
* `Links5.associator_hom`, `Links5.leftUnitor_hom`, `Links5.rightUnitor_hom`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Links5

open Published5

variable {K : PointedGraph} {α β γ : ConnectionCategory K}

/-- The morphism of a flat field. -/
def ofFlat (u : FlatField (K := K) (L := K) α β) : α ⟶ β := InducedCategory.homMk u.toHom

/-- **Every morphism is the morphism of exactly one flat field.** -/
theorem bijective_ofFlat (α β : ConnectionCategory K) :
    Function.Bijective (ofFlat (α := α) (β := β)) :=
  ⟨fun _ _ h => bijective_toHom.1 (congrArg InducedCategory.Hom.hom h), fun f =>
    (bijective_toHom.2 f.hom).imp fun _ h => InducedCategory.hom_ext h⟩

theorem ofFlat_idFlat (α : ConnectionCategory K) : ofFlat (idFlat (K := K) (L := K) α) = 𝟙 α :=
  InducedCategory.hom_ext (toHom_idFlat (K := K) (L := K) α)

theorem ofFlat_comp (u : FlatField (K := K) (L := K) α β) (v : FlatField (K := K) (L := K) β γ) :
    ofFlat u ≫ ofFlat v = ofFlat (compFlat u v) :=
  InducedCategory.hom_ext (toHom_compFlat u v).symm

theorem whiskerLeft_ofFlat (α : ConnectionCategory K) (u : FlatField (K := K) (L := K) β γ) :
    α ◁ ofFlat u = ofFlat (besideLeft (K := K) (L := K) α u) :=
  InducedCategory.hom_ext <| (Iso.inv_comp_eq (ConnectionCategory.tensorIso α β)).2
    (whiskerLeft_prodIso (K := K) (L := K) (M := K) α u)

theorem ofFlat_whiskerRight (u : FlatField (K := K) (L := K) α β) (γ : ConnectionCategory K) :
    ofFlat u ▷ γ = ofFlat (besideRight (M := K) u γ) :=
  InducedCategory.hom_ext <| (Iso.inv_comp_eq (ConnectionCategory.tensorIso α γ)).2
    (whiskerRight_prodIso (K := K) (L := K) (M := K) u γ)

theorem associator_hom (α β γ : ConnectionCategory K) :
    (α_ α β γ).hom = ofFlat (assocFlat (K := K) (L := K) (M := K) (N := K) α β γ) :=
  InducedCategory.hom_ext <| associator_eq_of
    (D := EndMonoidal (BimoduleBicategory.of K.standardForm)) (ConnectionCategory.tensorIso α β)
    (ConnectionCategory.tensorIso β γ) (ConnectionCategory.tensorIso _ γ)
    (ConnectionCategory.tensorIso α _)
    (associator_prodIso (K := K) (L := K) (M := K) (N := K) α β γ)

theorem leftUnitor_hom (α : ConnectionCategory K) :
    (λ_ α).hom = ofFlat (unitLeftFlat (K := K) (L := K) α) :=
  InducedCategory.hom_ext <| leftUnitor_eq_of
    (D := EndMonoidal (BimoduleBicategory.of K.standardForm)) (ConnectionCategory.unitIso K)
    (ConnectionCategory.tensorIso _ α) (leftUnitor_prodIso (K := K) (L := K) α)

theorem rightUnitor_hom (α : ConnectionCategory K) :
    (ρ_ α).hom = ofFlat (unitRightFlat (K := K) (L := K) α) :=
  InducedCategory.hom_ext <| rightUnitor_eq_of
    (D := EndMonoidal (BimoduleBicategory.of K.standardForm)) (ConnectionCategory.unitIso K)
    (ConnectionCategory.tensorIso α _) (rightUnitor_prodIso (K := K) (L := K) α)

/-- Isomorphic connections have vertical edges between the same vertices. -/
theorem nonempty_edge_of_iso (i : α ≅ β) {x z : K.Vertex}
    (m : Connection.Edge (K := K) (L := K) α x z) :
    Nonempty (Connection.Edge (K := K) (L := K) β x z) := by
  obtain ⟨u, hu⟩ := (bijective_ofFlat α β).2 i.hom
  obtain ⟨v, hv⟩ := (bijective_ofFlat β α).2 i.inv
  have h1 : compFlat u v = idFlat (K := K) (L := K) α := (bijective_ofFlat α α).1
    ((ofFlat_comp u v).symm.trans ((congrArg₂ (· ≫ ·) hu hv).trans
      (i.hom_inv_id.trans (ofFlat_idFlat α).symm)))
  have h2 := congrFun (congrFun (congrFun (congrFun (congrArg FlatField.val h1) x) z) m) m
  by_contra h
  rw [not_nonempty_iff] at h
  exact zero_ne_one ((Finset.sum_of_isEmpty _).symm.trans
    ((Matrix.mul_apply (M := v.val x z) (N := u.val x z)).symm.trans
      (h2.trans (Matrix.one_apply_eq m))))

end Links5
