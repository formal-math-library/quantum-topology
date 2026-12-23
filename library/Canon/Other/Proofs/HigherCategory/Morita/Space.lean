import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.HigherCategory.SegalSpace.Truncation
import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.Category.SliceCocartesian
import Mathlib.CategoryTheory.Products.Basic

/-!
# The multi-simplicial space of algebras and bimodules

For a diagram of quasicategories on `(Δ^op)^n` depending on a parameter in a category `J`, the
space at `(k, l)` consists of the composite algebras over the maps into `k`, in families over
`Δ^l`, with equivalences between them as paths.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- The chains of maps into `k`, with parameters in `Δ^l × Δ^q`. -/
abbrev moritaDomain (v : MultiSimplex (n + 1)) (q : SimplexCategory) : SSet.{0} :=
  nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ ⊗
    (SSet.stdSimplex.obj (v (Fin.last n)) ⊗ SSet.stdSimplex.obj q)

/-- The projection of the chains with parameters to `(Δ^op)^n`. -/
abbrev moritaProjection (v : MultiSimplex (n + 1)) (q : SimplexCategory) :
    moritaDomain v q ⟶ nerve (MultiSimplex n)ᵒᵖ :=
  fst _ _ ≫ nerveMap (Over.forget ((MultiSimplex.firstIndices n).obj v)).op

/-- The effect on chains and parameters of maps of the indices. -/
def moritaDomainMap {v v' : MultiSimplex (n + 1)} {q q' : SimplexCategory}
    (g : v' ⟶ v) (h : q' ⟶ q) : moritaDomain v' q' ⟶ moritaDomain v q :=
  nerveMap (Over.map ((MultiSimplex.firstIndices n).map g)).op ⊗ₘ
    (SSet.stdSimplex.map (g (Fin.last n)) ⊗ₘ SSet.stdSimplex.map h)

/-- The inclusion of the chains at a vertex of the parameters. -/
def moritaVertex (v : MultiSimplex (n + 1)) (q : SimplexCategory) (i : Fin ((v (Fin.last n)).len + 1))
    (j : Fin (q.len + 1)) :
    nerve (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ ⟶ moritaDomain v q :=
  lift (𝟙 _) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)))

/-- The restriction of a family at a vertex of the parameters: a section over the maps into
`k`. -/
def NerveSection.atVertex {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v : MultiSimplex (n + 1)}
    {q : SimplexCategory} (s : NerveSection (moritaProjection v q) F)
    (i : Fin ((v (Fin.last n)).len + 1)) (j : Fin (q.len + 1)) :
    NerveSection (nerveMap (Over.forget ((MultiSimplex.firstIndices n).obj v)).op) F :=
  s.pullback (moritaVertex v q i j)

/-- The restriction of a family along maps of the indices, pushed forward along a map of
diagrams. -/
def NerveSection.transport {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v v' : MultiSimplex (n + 1)}
    {q q' : SimplexCategory} (s : NerveSection (moritaProjection v q) F) (φ : F ⟶ F')
    (g : v' ⟶ v) (h : q' ⟶ q) : NerveSection (moritaProjection v' q') F' :=
  (s.push φ).pullback (moritaDomainMap g h)


namespace NerveSection

variable {G G' G'' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v v' v'' : MultiSimplex (n + 1)}
  {q q' q'' : SimplexCategory}

theorem app_heq {X : SSet.{0}} {I : Type} [SmallCategory I] {p : X ⟶ nerve I} {H : I ⥤ SSet.{u}}
    (s : NerveSection p H) {m : SimplexCategoryᵒᵖ} {x y : X.obj m} (e : x = y) :
    HEq (s.app x) (s.app y) := by
  subst e; rfl

theorem moritaDomainMap_id (v : MultiSimplex (n + 1)) (q : SimplexCategory) :
    moritaDomainMap (𝟙 v) (𝟙 q) = 𝟙 (moritaDomain v q) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (x.1 ⋙ (Over.map (𝟙 _)).op) = x.1
    rw [Over.mapId_eq]
    rfl
  · exact congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom
      (NatTrans.congr_app (SSet.stdSimplex.map_id (v (Fin.last n))) m))) x.2.1
  · exact congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom
      (NatTrans.congr_app (SSet.stdSimplex.map_id q) m))) x.2.2

theorem moritaDomainMap_comp (g' : v'' ⟶ v') (g : v' ⟶ v) (h' : q'' ⟶ q') (h : q' ⟶ q) :
    moritaDomainMap (g' ≫ g) (h' ≫ h) = moritaDomainMap g' h' ≫ moritaDomainMap g h := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (x.1 ⋙ (Over.map (((MultiSimplex.firstIndices n).map g') ≫
      ((MultiSimplex.firstIndices n).map g))).op) = _
    rw [Over.mapComp_eq]
    rfl
  · exact congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom
      (NatTrans.congr_app (SSet.stdSimplex.map_comp (g' (Fin.last n)) (g (Fin.last n))) m))) x.2.1
  · exact congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom
      (NatTrans.congr_app (SSet.stdSimplex.map_comp h' h) m))) x.2.2

theorem transport_id (s : NerveSection (moritaProjection v q) G) :
    s.transport (𝟙 G) (𝟙 v) (𝟙 q) = s := by
  refine NerveSection.ext ?_
  funext m x
  exact eq_of_heq (app_heq s (ConcreteCategory.congr_hom
    (NatTrans.congr_app (moritaDomainMap_id v q) m) x))

theorem transport_transport (s : NerveSection (moritaProjection v q) G) (φ : G ⟶ G')
    (g : v' ⟶ v) (h : q' ⟶ q) (φ' : G' ⟶ G'') (g' : v'' ⟶ v') (h' : q'' ⟶ q') :
    (s.transport φ g h).transport φ' g' h' = s.transport (φ ≫ φ') (g' ≫ g) (h' ≫ h) := by
  refine NerveSection.ext ?_
  funext m x
  refine eq_of_heq ?_
  have hx := ConcreteCategory.congr_hom
    (NatTrans.congr_app (moritaDomainMap_comp g' g h' h) m) x
  have key : ∀ (y z : (moritaDomain v q).obj m), y = z →
      HEq ((φ'.app _).app m ((φ.app _).app m (s.app y)))
        ((φ'.app _).app m ((φ.app _).app m (s.app z))) := by
    rintro y _ rfl; rfl
  exact key _ _ hx.symm

end NerveSection

variable (F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The condition on a section over the maps into `k`, with parameters in `Δ^l × Δ^q`, to be a
`q`-simplex of `moritaSpace` at `(j, k, [l])`: at every vertex of the parameters an algebra over
the maps into `k`, composite also after applying any map of the indices, the edges in the
direction of `q` being equivalences. -/
def IsMoritaFamily {j : J} {v : MultiSimplex (n + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q) (F.obj j)) : Prop :=
  (∀ i r, (s.atVertex i r).PreservesCocartesian (MultiSimplex.inert n)) ∧
  (∀ e : (moritaDomain v q) _⦋1⦌,
    (∃ a, e.1 = (nerve _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
    (∃ b, e.2.1 = (SSet.stdSimplex.obj _).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))) ∧
  ∀ ⦃j' : J⦄ (f : j ⟶ j') ⦃v' : MultiSimplex (n + 1)⦄ (g : v' ⟶ v) i r,
    IsCompositeAlgebra ((s.transport (F.map f) g (𝟙 q)).atVertex i r)

namespace IsMoritaFamily

variable {F} {j j' : J} {v v' : MultiSimplex (n + 1)} {q q' : SimplexCategory}
  {s : NerveSection (moritaProjection v q) (F.obj j)}

theorem atVertex_transport {G G' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    (t : NerveSection (moritaProjection v q) G) (φ : G ⟶ G') (g : v' ⟶ v) (h : q' ⟶ q)
    (i : Fin ((v' (Fin.last n)).len + 1)) (r : Fin (q'.len + 1)) :
    (t.transport φ g h).atVertex i r =
      (t.transport φ g (𝟙 q)).atVertex i (h.toOrderHom r) := by
  rfl

theorem transport (hs : IsMoritaFamily F s) (f : j ⟶ j') (g : v' ⟶ v) (h : q' ⟶ q) :
    IsMoritaFamily F (s.transport (F.map f) g h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i r e _ he
    let e₀ : ComposableArrows (Over ((MultiSimplex.firstIndices n).obj v))ᵒᵖ 1 :=
      e ⋙ (Over.map ((MultiSimplex.firstIndices n).map g)).op
    exact SSet.isEquivalenceEdge_mk'_app
      (hs.1 ((g (Fin.last n)).toOrderHom i) (h.toOrderHom r) e₀
        (isStronglyCocartesian_forget_op _ e₀.hom) he)
      ((F.map f).app ((Over.forget ((MultiSimplex.firstIndices n).obj v)).op.obj e₀.right))
  · intro e
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine SSet.isEquivalenceEdge_mk'_app (hs.2.1 ((moritaDomainMap g h).app _ e) ?_ ?_) _
    · exact ⟨(nerveMap (Over.map ((MultiSimplex.firstIndices n).map g)).op).app _ a,
        (congrArg ((nerveMap (Over.map ((MultiSimplex.firstIndices n).map g)).op).app _) ha).trans
          (NatTrans.naturality_apply _ _ _)⟩
    · exact ⟨(SSet.stdSimplex.map (g (Fin.last n))).app _ b,
        (congrArg ((SSet.stdSimplex.map (g (Fin.last n))).app _) hb).trans
          (NatTrans.naturality_apply _ _ _)⟩
  · intro j'' f' v'' g' i r
    rw [NerveSection.transport_transport, ← CategoryTheory.Functor.map_comp, Category.id_comp,
      atVertex_transport]
    exact hs.2.2 (f ≫ f') (g' ≫ g) i _

end IsMoritaFamily

/-- The space of composite algebras of a diagram of quasicategories on `(Δ^op)^n`, functorially
in the parameter: at `(j, k, [l])` its `q`-simplices are the families over `Δ^l × Δ^q` of
composite algebras over the maps into `k` whose edges along `Δ^q` are equivalences. For an
`E_n`-monoidal quasicategory with good relative tensor products, the objects are `E_n`-algebras,
the morphisms in the first `n` directions iterated bimodules composed by relative tensor products,
and those in the last direction maps of algebras.


-/
def moritaSpace : J × (MultiSimplex (n + 1))ᵒᵖ ⥤ SSet.{u} where
  obj p :=
    { obj := fun q ↦
        {s : NerveSection (moritaProjection p.2.unop q.unop) (F.obj p.1) // IsMoritaFamily F s}
      map := fun h ↦ ↾fun s ↦ ⟨s.1.transport (F.map (𝟙 _)) (𝟙 _) h.unop,
        s.2.transport (𝟙 _) (𝟙 _) h.unop⟩
      map_id := fun q ↦ by
        refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
        refine Subtype.ext ?_
        show s.1.transport (F.map (𝟙 _)) (𝟙 _) (𝟙 _) = s.1
        rw [F.map_id, NerveSection.transport_id]
      map_comp := fun h h' ↦ by
        refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
        refine Subtype.ext ?_
        show s.1.transport (F.map (𝟙 _)) (𝟙 _) (h'.unop ≫ h.unop) =
          (s.1.transport (F.map (𝟙 _)) (𝟙 _) h.unop).transport (F.map (𝟙 _)) (𝟙 _) h'.unop
        rw [NerveSection.transport_transport, ← F.map_comp, Category.comp_id, Category.comp_id] }
  map {p p'} g :=
    { app := fun q ↦ ↾fun s ↦ ⟨s.1.transport (F.map g.1) g.2.unop (𝟙 _),
        s.2.transport g.1 g.2.unop (𝟙 _)⟩
      naturality := fun q q' h ↦ by
        refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
        refine Subtype.ext ?_
        show (s.1.transport (F.map (𝟙 _)) (𝟙 _) h.unop).transport (F.map g.1) g.2.unop (𝟙 _) =
          (s.1.transport (F.map g.1) g.2.unop (𝟙 _)).transport (F.map (𝟙 _)) (𝟙 _) h.unop
        rw [NerveSection.transport_transport, NerveSection.transport_transport, ← F.map_comp,
          ← F.map_comp]
        simp }
  map_id p := by
    refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine Subtype.ext ?_
    show s.1.transport (F.map (𝟙 _)) (𝟙 _) (𝟙 _) = s.1
    rw [F.map_id, NerveSection.transport_id]
  map_comp {p p' p''} g g' := by
    refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine Subtype.ext ?_
    show s.1.transport (F.map (g.1 ≫ g'.1)) (g'.2.unop ≫ g.2.unop) (𝟙 _) =
      (s.1.transport (F.map g.1) g.2.unop (𝟙 _)).transport (F.map g'.1) g'.2.unop (𝟙 _)
    rw [NerveSection.transport_transport, ← F.map_comp, Category.comp_id]

end Canon
