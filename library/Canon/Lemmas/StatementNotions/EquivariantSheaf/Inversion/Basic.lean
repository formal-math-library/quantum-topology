/-
Turning the action of the torus round.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit

/-!
# Turning the action of the torus round

An isomorphism of the rings of functions of two diagrams that reverses the signs of the weights
gives an isomorphism of the categories of opens and weights, and restriction along it carries the
modules and complexes on the target to the source, their parts of weight `k` becoming parts of
weight `-k`.

## Main definitions

* `StatementNotions.EquivariantSheaf.Inversion`: such isomorphisms, with their products.
* `StatementNotions.EquivariantSheaf.Inversion.transport`: the transport on derived categories.
-/

open CategoryTheory CategoryTheory.Linear TensorProduct AlgebraicGeometry GradedRingDiagram
  LaurentCoaction

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- An isomorphism of the rings of functions on the same opens that turns the torus round. -/
structure Inversion (X Y : GradedRingDiagram P) where
  /-- The isomorphism on an open. -/
  app : ∀ U, X.ring U ≃ₐ[ℂ] Y.ring U
  app_res : ∀ {U V : P} (h : U ≤ V) (f : X.ring U), app V (X.res h f) = Y.res h (app U f)
  app_mem_piece : ∀ {U : P} {d : ℤ} {f : X.ring U}, f ∈ X.piece U d → app U f ∈ Y.piece U (-d)
  symm_mem_piece : ∀ {U : P} {d : ℤ} {f : Y.ring U},
    f ∈ Y.piece U d → (app U).symm f ∈ X.piece U (-d)

namespace Inversion

variable {X X' : GradedRingDiagram P} {Y Y' : GradedRingDiagram Q} (e : Inversion X' X)
  (f : Inversion Y' Y)

/-- The inverse isomorphisms. -/
@[simps]
def symm : Inversion X X' where
  app U := (e.app U).symm
  app_res h f := (e.app _).symm_apply_eq.2
    ((e.app_res h _).trans (congrArg (X.res h) ((e.app _).apply_symm_apply f))).symm
  app_mem_piece := e.symm_mem_piece
  symm_mem_piece := e.app_mem_piece

/-- The isomorphisms of products. -/
def prod : Inversion (X'.prod Y') (X.prod Y) where
  app U := Algebra.TensorProduct.congr (e.app U.1) (f.app U.2)
  app_res {U V} h g := by
    induction g using TensorProduct.induction_on with
    | zero => erw [map_zero]
    | add g g' hg hg' => erw [map_add, map_add, map_add, map_add, hg, hg']
    | tmul a b =>
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (e.app_res h.1 a) (f.app_res h.2 b)
  app_mem_piece {U d g} hg := apply_mem_of_mem_prodPiece
    (Algebra.TensorProduct.congr (e.app U.1) (f.app U.2)).toLinearMap _ (fun i j h a ha b hb => by
      rw [← h, neg_add]
      exact (mem_piece (prodCoaction X Y U)).2
        (prodCoaction_tmul (e.app_mem_piece ha) (f.app_mem_piece hb))) hg
  symm_mem_piece {U d g} hg := apply_mem_of_mem_prodPiece
    (Algebra.TensorProduct.congr (e.app U.1) (f.app U.2)).symm.toLinearMap _
    (fun i j h a ha b hb => by
      rw [← h, neg_add]
      exact (mem_piece (prodCoaction X' Y' U)).2
        (prodCoaction_tmul (e.symm_mem_piece ha) (f.symm_mem_piece hb))) hg

theorem app_mem_homSubmodule {A B : X'.Site} (g : A ⟶ B) :
    e.app B.pos g.1 ∈ Site.homSubmodule (X := X) ⟨A.pos, -A.wt⟩ ⟨B.pos, -B.wt⟩ := by
  refine ⟨?_, fun h => ?_⟩
  · rw [show -B.wt - -A.wt = -(B.wt - A.wt) by ring]
    exact e.app_mem_piece g.2.1
  · rw [g.2.2 h, map_zero]

/-- The functor of opens and weights, which changes the sign of a weight. -/
def site : X'.Site ⥤ X.Site where
  obj A := ⟨A.pos, -A.wt⟩
  map {A B} g := ⟨e.app B.pos g.1, e.app_mem_homSubmodule g⟩
  map_id A := Subtype.ext (map_one (e.app A.pos))
  map_comp {A B D} g h := Subtype.ext <| by
    show e.app D.pos (Site.compVal A g.1 h.1) =
      Site.compVal (X := X) ⟨A.pos, -A.wt⟩ (B := ⟨B.pos, -B.wt⟩) (D := ⟨D.pos, -D.wt⟩)
        (e.app B.pos g.1) (e.app D.pos h.1)
    unfold Site.compVal
    split_ifs <;> simp [e.app_res]

theorem site_map_coe {A B : X'.Site} (g : A ⟶ B) : (e.site.map g).1 = e.app B.pos g.1 :=
  rfl

instance : e.site.Additive where
  map_add := Subtype.ext (map_add _ _ _)

instance : e.site.Linear ℂ where
  map_smul _ _ := Subtype.ext (map_smul _ _ _)

instance : e.site.Faithful where
  map_injective h := Subtype.ext ((e.app _).injective (congrArg Subtype.val h :))

instance : e.site.Full where
  map_surjective {A B} g := by
    refine ⟨⟨(e.app B.pos).symm g.1, ?_, fun h => ?_⟩,
      Subtype.ext ((e.app B.pos).apply_symm_apply g.1)⟩
    · have h := e.symm_mem_piece g.2.1
      rwa [show -((e.site.obj B).wt - (e.site.obj A).wt) = B.wt - A.wt from
        (neg_sub _ _).trans (neg_sub_neg _ _)] at h
    · exact (congrArg (e.app B.pos).symm (g.2.2 h)).trans (map_zero _)

theorem bijective_site_obj : Function.Bijective e.site.obj :=
  have h (A : X.Site) : (⟨A.pos, - -A.wt⟩ : X.Site) = A := congrArg (Site.mk A.pos) (neg_neg A.wt)
  have h' (A : X'.Site) : (⟨A.pos, - -A.wt⟩ : X'.Site) = A :=
    congrArg (Site.mk A.pos) (neg_neg A.wt)
  Function.bijective_iff_has_inverse.2 ⟨fun A => ⟨A.pos, -A.wt⟩, h', h⟩

/-- Restriction of modules along the functor of opens and weights. -/
abbrev restriction : X.Modules ⥤ X'.Modules :=
  RightModule.restrict (k := ℂ) e.site

/-- **The transport of complexes to the source.** -/
abbrev transport : DerivedCategory X.Modules ⥤ DerivedCategory X'.Modules :=
  e.restriction.mapDerivedCategory

end Inversion

end StatementNotions.EquivariantSheaf

end
