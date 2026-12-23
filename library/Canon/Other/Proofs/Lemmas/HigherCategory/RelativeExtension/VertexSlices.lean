import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Sections

/-!
# Slices over vertices and their diagrams

For a simplicial set over a nerve, a property of its vertices and a vertex `x`, the slice over `x`
with this property maps, together with an arrow from the object of `x` to `c`, into the simplices
over `c`, and so does its cylinder collapsing onto `x`. A section turns them into a diagram and a
cocone on it.

## Main definitions

* `Canon.RelativeExtension.slice`
* `Canon.RelativeExtension.sliceDiagram`
* `Canon.RelativeExtension.sliceCocone`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet.overVertex (initialFace collapseMap extendLast)

universe u

namespace Canon.RelativeExtension

variable {I : Type} [SmallCategory I] {X : SSet.{u}}
  (p : X ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve I)) {F : I ⥤ SSet.{u}}

/-- A section composed with a map to the simplices over an object on which it is defined. -/
def PartialSection.lift {S : ∀ {m : SimplexCategoryᵒᵖ}, X.obj m → Prop}
    (Φ : PartialSection p F S) {K : SSet.{u}} {c : I} (f : K ⟶ over p c)
    (hf : ∀ m (x : K.obj m), S (under (f.app m x))) : K ⟶ F.obj c where
  app m := ↾fun x ↦ Φ.val c (f.app m x) (hf m x)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have e := NatTrans.naturality_apply f g x
    exact (Φ.val_congr e _ ((congrArg (fun z ↦ S (under z)) e).mp (hf m' (K.map g x)))).trans
      (Φ.val_map g _ (hf m x) _)

theorem exists_restrictHom_eq_eqToHom {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (σ : X.obj m)
    (hg : g.unop.toOrderHom (Fin.last _) = Fin.last _) :
    ∃ q, restrictHom p g σ = eqToHom q := by
  have key : ∀ i : Fin (m.unop.len + 1), i = Fin.last _ →
      ∃ q, (baseChain p σ).map (homOfLE (Fin.le_last i)) = eqToHom q := by
    rintro _ rfl
    exact ⟨rfl, (baseChain p σ).map_id _⟩
  obtain ⟨q, hq⟩ := key _ hg
  exact ⟨_, (congrArg (eqToHom _ ≫ ·) hq).trans (eqToHom_trans _ _)⟩

variable (P : X _⦋0⦌ → Prop)

/-- The slice over a vertex on the vertices with a property. -/
abbrev slice (x : X _⦋0⦌) : (SSet.overVertex x).Subcomplex :=
  (SSet.overVertex x).fullSubcomplex_o fun v ↦ P ((SSet.overVertex.forget x).app _ v)

/-- The object of a vertex. -/
abbrev vertexObj (x : X _⦋0⦌) : I := (baseChain p x).obj 0

theorem forget_mem {x : X _⦋0⦌} {m : SimplexCategoryᵒᵖ} (σ : (slice P x : SSet.{u}).obj m) :
    (SSet.overVertex.forget x).app m σ.1 ∈ (X.fullSubcomplex_o P).obj m := fun i ↦
  (congrArg P (NatTrans.naturality_apply (SSet.overVertex.forget x) _ σ.1)).mp (σ.2 i)

variable {P} in
theorem last_obj {x : X _⦋0⦌} {m : SimplexCategoryᵒᵖ} (σ : (slice P x : SSet.{u}).obj m) :
    (baseChain p σ.1.1).obj (Fin.last _) = vertexObj p x := by
  conv_rhs => rw [vertexObj, ← σ.1.2]
  exact (Functor.congr_obj (baseChain_map p
    (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op σ.1.1) (0 : Fin 1)).symm

variable {P} {c : I} {x : X _⦋0⦌}

/-- A simplex of the slice with an arrow from the object of the vertex, over the object. -/
def extendOver (h : vertexObj p x ⟶ c) {m : SimplexCategoryᵒᵖ}
    (σ : (slice P x : SSet.{u}).obj m) : (over p c : SSet.{u}).obj (op ⦋m.unop.len + 1⦌) :=
  mk p σ.1.1 (eqToHom (last_obj p σ) ≫ h)

theorem map_extendOver (h : vertexObj p x ⟶ c) {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (slice P x : SSet.{u}).obj m) :
    extendOver p h ((slice P x : SSet.{u}).map g σ) =
      (over p c : SSet.{u}).map (extendLast g.unop).op (extendOver p h σ) := by
  refine Eq.trans ?_ (map_mk _ _ _).symm
  refine congrArg (mk p _) ?_
  obtain ⟨q, hq⟩ := exists_restrictHom_eq_eqToHom p (extendLast g.unop).op σ.1.1
    (SSet.overVertex.extendLast_last _)
  show eqToHom _ ≫ h = restrictHom p (extendLast g.unop).op σ.1.1 ≫ eqToHom _ ≫ h
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom _ ≫ h) hq).symm
  rw [← Category.assoc, eqToHom_trans]

/-- The slice as simplices over an object. -/
def sliceOver (h : vertexObj p x ⟶ c) : (slice P x : SSet.{u}) ⟶ over p c where
  app m := ↾fun σ ↦ (over p c : SSet.{u}).map (initialFace m.unop).op (extendOver p h σ)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    show (over p c : SSet.{u}).map _ (extendOver p h ((slice P x : SSet.{u}).map g σ)) =
      (over p c : SSet.{u}).map g ((over p c : SSet.{u}).map _ _)
    rw [map_extendOver]
    refine ((over p c : SSet.{u}).map_comp_apply _ _ _).symm.trans
      (Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _))
    refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    exact SSet.overVertex.extendLast_castSucc g.unop i

/-- The cylinder of a slice collapsing onto its vertex, over an object. -/
def sliceCylinder (h : vertexObj p x ⟶ c) : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶ over p c where
  app m := ↾fun σ ↦ (over p c : SSet.{u}).map
    (collapseMap m.unop (SSet.stdSimplex.objEquiv σ.2)).op (extendOver p h σ.1)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    show (over p c : SSet.{u}).map (collapseMap m'.unop (g.unop ≫ SSet.stdSimplex.objEquiv σ.2)).op
        (extendOver p h ((slice P x : SSet.{u}).map g σ.1)) =
      (over p c : SSet.{u}).map g ((over p c : SSet.{u}).map _ _)
    rw [map_extendOver]
    refine ((over p c : SSet.{u}).map_comp_apply _ _ _).symm.trans
      (Eq.trans ?_ ((over p c : SSet.{u}).map_comp_apply _ _ _))
    refine congrArg (fun θ ↦ (over p c : SSet.{u}).map θ _) (Quiver.Hom.unop_inj ?_)
    ext i : 3
    show (extendLast g.unop).toOrderHom
        (if (SSet.stdSimplex.objEquiv σ.2).toOrderHom (g.unop.toOrderHom i) = 0 then i.castSucc
          else Fin.last _) =
      if (SSet.stdSimplex.objEquiv σ.2).toOrderHom (g.unop.toOrderHom i) = 0 then
        (g.unop.toOrderHom i).castSucc else Fin.last _
    split_ifs
    exacts [SSet.overVertex.extendLast_castSucc g.unop i,
      SSet.overVertex.extendLast_last g.unop]

/-- The diagram on a slice given by a section on the vertices with the property. -/
def sliceDiagram (Φ : PartialSection p F fun {m} σ ↦ σ ∈ (X.fullSubcomplex_o P).obj m)
    (x : X _⦋0⦌) {c : I} (h : vertexObj p x ⟶ c) : (slice P x : SSet.{u}) ⟶ F.obj c :=
  Φ.lift p (sliceOver p h) fun _ σ ↦ forget_mem P σ

/-- The cocone of a total section on a slice, with the value at the vertex as point. -/
def sliceCocone (Φ : PartialSection p F fun {_} _ ↦ True) (x : X _⦋0⦌) {c : I}
    (h : vertexObj p x ⟶ c) : (slice P x : SSet.{u}) ⊗ Δ[1] ⟶ F.obj c :=
  Φ.lift p (sliceCylinder p h) fun _ _ ↦ trivial

/-- The value of a total section at a vertex with an arrow to an object. -/
def vertexValue (Φ : PartialSection p F fun {_} _ ↦ True) (x : X _⦋0⦌) {c : I}
    (h : vertexObj p x ⟶ c) : (F.obj c) _⦋0⦌ :=
  Φ.val c (mk p x h) trivial

theorem sliceCocone_comp (Φ : PartialSection p F fun {_} _ ↦ True) (x : X _⦋0⦌) {c c' : I}
    (h : vertexObj p x ⟶ c) (g : c ⟶ c') :
    sliceCocone p (P := P) Φ x (h ≫ g) = sliceCocone p Φ x h ≫ F.map g := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  refine (Φ.val_congr ?_ _ trivial).trans (Φ.val_push g _ trivial)
  show (over p c' : SSet.{u}).map _ (mk p σ.1.1.1 (eqToHom _ ≫ h ≫ g)) = _
  rw [← Category.assoc, ← overMap_mk]
  exact (NatTrans.naturality_apply (overMap p g) _ _).symm

theorem vertexValue_comp (Φ : PartialSection p F fun {_} _ ↦ True) (x : X _⦋0⦌) {c c' : I}
    (h : vertexObj p x ⟶ c) (g : c ⟶ c') :
    vertexValue p Φ x (h ≫ g) = (F.map g).app _ (vertexValue p Φ x h) :=
  (Φ.val_congr (overMap_mk g x h).symm _ trivial).trans (Φ.val_push g _ trivial)

end Canon.RelativeExtension
