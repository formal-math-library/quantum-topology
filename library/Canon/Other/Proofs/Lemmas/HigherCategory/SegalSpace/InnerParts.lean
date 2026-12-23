import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.HigherCategory.SegalSpace.OuterInner

/-!
# Multi-simplicial spaces as diagrams of their inner parts

The inner parts of a `(k + n)`-uple simplicial space are functorial in the first `k` indices, and
every diagram of `n`-uple simplicial spaces over `k` indices comes from a `(k + n)`-uple one. So a
functorial construction on `n`-uple simplicial spaces can be carried out on the inner parts.

## Main definitions

* `Canon.MultiSimplicialSpace.innerParts`, `Canon.MultiSimplicialSpace.ofInnerParts`
* `Canon.MultiSimplicialSpace.ofInnerPartsIso`, `Canon.MultiSimplicialSpace.innerPartIso`
* `Canon.MultiSimplicialSpace.directionIsoEval`: the first `k` directions
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {k n : ℕ}

namespace MultiSimplex

section

variable (o : MultiSimplex k)

@[simp]
theorem innerIncl_obj_castAdd (b : MultiSimplex n) (i : Fin k) :
    (innerIncl o).obj b (Fin.castAdd n i) = o i := by
  simp [innerIncl, Functor.pi']

@[simp]
theorem innerIncl_obj_natAdd (b : MultiSimplex n) (i : Fin n) :
    (innerIncl o).obj b (Fin.natAdd k i) = b i := by
  simp [innerIncl, Functor.pi']

theorem innerIncl_map_castAdd {b b' : MultiSimplex n} (u : b' ⟶ b) (i : Fin k) :
    (innerIncl o).map u (Fin.castAdd n i) = eqToHom (by simp) := by
  have h := Functor.congr_hom
    (Fin.addCases_left (motive := fun _ ↦ MultiSimplex n ⥤ SimplexCategory)
      (left := fun i ↦ (Functor.const (MultiSimplex n)).obj (o i))
      (right := fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) i) u
  refine h.trans ?_
  show eqToHom _ ≫ 𝟙 (o i) ≫ eqToHom _ = _
  erw [Category.id_comp, eqToHom_trans]
  rfl

theorem innerIncl_map_natAdd {b b' : MultiSimplex n} (u : b' ⟶ b) (i : Fin n) :
    (innerIncl o).map u (Fin.natAdd k i) = eqToHom (by simp) ≫ u i ≫ eqToHom (by simp) :=
  Functor.congr_hom
    (Fin.addCases_right (motive := fun _ ↦ MultiSimplex n ⥤ SimplexCategory)
      (left := fun i ↦ (Functor.const (MultiSimplex n)).obj (o i))
      (right := fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) i) u

end

variable (k n) in
/-- Fixing first indices, functorially in these. -/
def innerIncls : MultiSimplex k ⥤ MultiSimplex n ⥤ MultiSimplex (k + n) where
  obj := innerIncl
  map {o o'} θ :=
    { app := fun b j ↦ Fin.addCases
        (motive := fun j ↦ (innerIncl o).obj b j ⟶ (innerIncl o').obj b j)
        (fun i ↦ eqToHom (innerIncl_obj_castAdd o b i) ≫ θ i ≫
          eqToHom (innerIncl_obj_castAdd o' b i).symm)
        (fun i ↦ eqToHom ((innerIncl_obj_natAdd o b i).trans
          (innerIncl_obj_natAdd o' b i).symm)) j
      naturality := fun b b' f ↦ funext fun j ↦ by
        induction j using Fin.addCases <;>
          simp [innerIncl_map_castAdd, innerIncl_map_natAdd] }
  map_id o := by
    refine NatTrans.ext (funext fun b ↦ funext fun j ↦ ?_)
    induction j using Fin.addCases <;> simp
  map_comp {o o' o''} θ φ := by
    refine NatTrans.ext (funext fun b ↦ funext fun j ↦ ?_)
    induction j using Fin.addCases <;> simp

private theorem comp_eqToHom_conj {a b c d : SimplexCategory} (p : a = b) (g : b ⟶ c) (q : c = d)
    (r : d = c) : eqToHom p ≫ g ≫ eqToHom q ≫ eqToHom r = eqToHom p ≫ g := by
  subst p q
  simp

/-- A multi-index is given by its first and its last indices. -/
def joinIso : Functor.prod' (outerProj k n) (innerProj k n) ⋙ Functor.uncurry.obj (innerIncls k n) ≅
    𝟭 (MultiSimplex (k + n)) :=
  NatIso.ofComponents
    (fun l ↦ Pi.isoMk fun j ↦ Fin.addCases
      (motive := fun j ↦ (innerIncl _).obj ((innerProj k n).obj l) j ≅ l j)
      (fun i ↦ eqToIso (innerIncl_obj_castAdd _ _ i))
      (fun i ↦ eqToIso (innerIncl_obj_natAdd _ _ i)) j)
    fun {l l'} f ↦ funext fun j ↦ by
      induction j using Fin.addCases <;>
        simp [innerIncls, innerIncl_map_castAdd, innerIncl_map_natAdd] <;>
        exact comp_eqToHom_conj _ _ _ (by simp; rfl)

/-- The first indices after fixing first indices are the fixed ones. -/
def innerInclOuterIso (o : MultiSimplex k) :
    innerIncl o ⋙ outerProj k n ≅ (Functor.const (MultiSimplex n)).obj o :=
  NatIso.pi' fun i ↦ eqToIso (show _ = _ from
    Fin.addCases_left (motive := fun _ ↦ MultiSimplex n ⥤ SimplexCategory)
      (left := fun i ↦ (Functor.const (MultiSimplex n)).obj (o i))
      (right := fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) i)

/-- The last indices after fixing first indices are the varying ones. -/
def innerInclInnerIso (o : MultiSimplex k) : innerIncl o ⋙ innerProj k n ≅ 𝟭 (MultiSimplex n) :=
  NatIso.pi' fun i ↦ eqToIso (show _ = _ from
    Fin.addCases_right (motive := fun _ ↦ MultiSimplex n ⥤ SimplexCategory)
      (left := fun i ↦ (Functor.const (MultiSimplex n)).obj (o i))
      (right := fun i ↦ Pi.eval (fun _ : Fin n ↦ SimplexCategory) i) i)

end MultiSimplex

namespace MultiSimplicialSpace

open MultiSimplex

/-- The inner parts of a `(k + n)`-uple simplicial space, functorially in the first indices. -/
def innerParts (X : MultiSimplicialSpace.{u} (k + n)) :
    (MultiSimplex k)ᵒᵖ ⥤ MultiSimplicialSpace.{u} n :=
  (innerIncls k n).op ⋙ Functor.opHom _ _ ⋙ (Functor.whiskeringRight _ _ _).obj X

@[simp]
theorem innerParts_obj (X : MultiSimplicialSpace.{u} (k + n)) (o : (MultiSimplex k)ᵒᵖ) :
    X.innerParts.obj o = X.innerPart o.unop :=
  rfl

/-- The `(k + n)`-uple simplicial space with given inner parts. -/
def ofInnerParts (Q : (MultiSimplex k)ᵒᵖ ⥤ MultiSimplicialSpace.{u} n) :
    MultiSimplicialSpace.{u} (k + n) :=
  MultiSimplicialSpace.outerInnerEquiv.functor.obj Q

/-- A multi-simplicial space is given by its inner parts. -/
def ofInnerPartsIso (X : MultiSimplicialSpace.{u} (k + n)) : ofInnerParts X.innerParts ≅ X :=
  NatIso.ofComponents (fun l ↦ X.mapIso ((joinIso.app l.unop).op).symm) fun {l l'} f ↦ by
    change (X.map _ ≫ X.map _) ≫ X.map _ = X.map _ ≫ X.map f
    simp only [← X.map_comp]
    refine congrArg X.map (Quiver.Hom.unop_inj ?_)
    have h := joinIso.hom.naturality f.unop
    simp only [Functor.id_map, Functor.comp_map, Functor.uncurry_obj_map] at h
    rw [← NatTrans.naturality] at h
    refine (cancel_mono ((joinIso.app l.unop).hom)).1 ?_
    refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) h).trans
      (Iso.inv_hom_id_assoc (joinIso.app l'.unop) f.unop)).trans ?_)
    exact ((Category.assoc _ _ _).trans
      ((congrArg (f.unop ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))).symm

/-- The inner parts of the multi-simplicial space with given inner parts are these. -/
def innerPartIso (Q : (MultiSimplex k)ᵒᵖ ⥤ MultiSimplicialSpace.{u} n) (o : MultiSimplex k) :
    (ofInnerParts Q).innerPart o ≅ Q.obj (op o) :=
  Functor.isoWhiskerRight (NatIso.ofComponents
      (fun b ↦ Iso.prod ((innerInclOuterIso o).app b.unop).op.symm
        ((innerInclInnerIso o).app b.unop).op.symm)
      (fun f ↦ Prod.ext (Quiver.Hom.unop_inj ((innerInclOuterIso o).inv.naturality f.unop).symm)
        (Quiver.Hom.unop_inj ((innerInclInnerIso o).inv.naturality f.unop).symm)) :
      (innerIncl o).op ⋙ Functor.prod' (outerProj k n).op (innerProj k n).op ≅
        Prod.sectR (op o) (MultiSimplex n)ᵒᵖ)
      (Functor.uncurry.obj Q) ≪≫
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (· ≫ _) (NatTrans.congr_app (Q.map_id _) _)).trans (Category.id_comp _))

/-- One of the first directions, read off the inner parts. -/
def directionIsoEval (Q : (MultiSimplex k)ᵒᵖ ⥤ MultiSimplicialSpace.{u} n) (i : Fin k)
    (l : MultiSimplex (k + n)) :
    (ofInnerParts Q).direction (Fin.castAdd n i) l ≅
      (Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (l (Fin.castAdd n j))).op ⋙ Q ⋙
        (evaluation _ _).obj (op fun j ↦ l (Fin.natAdd k j)) :=
  let D : SimplexCategory ⥤ MultiSimplex (k + n) := Functor.pi' fun j ↦
    if j = Fin.castAdd n i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (l j)
  let D' : SimplexCategory ⥤ MultiSimplex k := Functor.pi' fun j ↦
    if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (l (Fin.castAdd n j))
  let b : MultiSimplex n := fun j ↦ l (Fin.natAdd k j)
  let e₁ : D ⋙ outerProj k n ≅ D' := NatIso.pi' fun j ↦ eqToIso (show
    (if Fin.castAdd n j = Fin.castAdd n i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (l (Fin.castAdd n j))) =
    if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (l (Fin.castAdd n j)) by simp [Fin.ext_iff])
  let e₂ : D ⋙ innerProj k n ≅ (Functor.const SimplexCategory).obj b :=
    NatIso.pi' fun j ↦ eqToIso (show
      (if Fin.natAdd k j = Fin.castAdd n i then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (l (Fin.natAdd k j))) =
      (Functor.const SimplexCategory).obj (b j) by rw [if_neg (by simp [Fin.ext_iff]; omega)])
  Functor.isoWhiskerRight (NatIso.ofComponents
      (fun p ↦ Iso.prod (e₁.app p.unop).op.symm (e₂.app p.unop).op.symm)
      (fun f ↦ Prod.ext (Quiver.Hom.unop_inj (e₁.inv.naturality f.unop).symm)
        (Quiver.Hom.unop_inj (e₂.inv.naturality f.unop).symm)) :
      D.op ⋙ Functor.prod' (outerProj k n).op (innerProj k n).op ≅
        Functor.prod' D'.op ((Functor.const _).obj (op b)))
      (Functor.uncurry.obj Q) ≪≫
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (_ ≫ ·) ((Q.obj _).map_id _)).trans (Category.comp_id _))

end MultiSimplicialSpace

end Canon
