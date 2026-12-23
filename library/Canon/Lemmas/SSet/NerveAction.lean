import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.Lemmas.SSet.HomotopyEdge
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Nerves of functors of two variables

A functor of two variables gives a map from the product of two nerves, and a natural transformation
gives a homotopy with its components. An equation between composites of edges of a nerve holds in
the homotopy category exactly if it holds in the category, so the pentagon and the triangle for the
nerve of an action are those of category theory. Examples are the multiplication of a commutative
group and the trivial action of a monoid, with homotopies given by group elements.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.Truncated.HomotopyCategory

namespace AdditionalLemmas.NerveAction

section Nerve

variable {E F G : Type u} [Category.{u} E] [Category.{u} F] [Category.{u} G]

/-- The nerve of a functor of two variables. -/
def nerveTwo (T : E × F ⥤ G) : nerve E ⊗ nerve F ⟶ nerve G where
  app _ := ↾fun p => p.1.prod' p.2 ⋙ T
  naturality _ _ _ := rfl

/-- Three simplices of nerves form a simplex of the nerve of the product. -/
def nerveTriple (E F G : Type u) [Category.{u} E] [Category.{u} F] [Category.{u} G] :
    nerve E ⊗ (nerve F ⊗ nerve G) ⟶ nerve (E × (F × G)) where
  app _ := ↾fun p => p.1.prod' (p.2.1.prod' p.2.2)
  naturality _ _ _ := rfl

/-- The homotopy between two maps to a nerve that are nerves of functors after one map `j`, given
by a natural transformation of these functors. -/
noncomputable def homotopyOn {X : SSet.{u}} (j : X ⟶ nerve E) {S T : E ⥤ F} (α : S ⟶ T)
    {f g : X ⟶ nerve F} (hf : j ≫ nerveMap S = f) (hg : j ≫ nerveMap T = g) : Homotopy f g where
  h := j ▷ Δ[1] ≫ HigherCat.nerveHomotopyMap α
  h₀ := by rw [ι₀_comp_assoc, HigherCat.nerveHomotopyMap_ι₀, hf]; rfl
  h₁ := by rw [ι₁_comp_assoc, HigherCat.nerveHomotopyMap_ι₁, hg]; rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The component of this homotopy at a vertex is that of the natural transformation. -/
theorem edge_component_homotopyOn {X : SSet.{u}} (j : X ⟶ nerve E) {S T : E ⥤ F} (α : S ⟶ T)
    {f g : X ⟶ nerve F} (hf : j ≫ nerveMap S = f) (hg : j ≫ nerveMap T = g) (x : X _⦋0⦌) :
    ((homotopyOn j α hf hg).component x).edge =
      ComposableArrows.mk₁ (α.app (nerveEquiv (j.app _ x))) := by
  rw [← HigherCat.nerveHomotopy_h_zero α (j.app _ x)]
  change (HigherCat.nerveHomotopyMap α).app _ (j.app _ (X.σ 0 x), stdSimplex.objMk₁ 1) =
    (HigherCat.nerveHomotopyMap α).app _ ((nerve E).σ 0 (j.app _ x), stdSimplex.objMk₁ 1)
  rw [← SSet.σ_naturality_apply]

/-- An edge of a nerve that is given by the morphism `f` has the morphism `f`, up to equalities of
its ends. -/
theorem eqToHom_hom_eqToHom {e : ComposableArrows F 1} {x y x' y' : F} {f : x ⟶ y}
    (h : e = ComposableArrows.mk₁ f) (p : x' = e.left) (q : e.right = y') (p' : x' = x)
    (q' : y = y') : eqToHom p ≫ e.hom ≫ eqToHom q = eqToHom p' ≫ f ≫ eqToHom q' := by
  subst h
  rfl

/-- The morphism of the component of this homotopy at a vertex. -/
theorem homEquiv_component {X : SSet.{u}} (j : X ⟶ nerve E) {S T : E ⥤ F} (α : S ⟶ T)
    {f g : X ⟶ nerve F} (hf : j ≫ nerveMap S = f) (hg : j ≫ nerveMap T = g) (x : X _⦋0⦌) :
    nerve.homEquiv ((homotopyOn j α hf hg).component x) = eqToHom (by subst hf; rfl) ≫
      α.app (nerveEquiv (j.app _ x)) ≫ eqToHom (by subst hg; rfl) := by
  subst hf hg
  exact (nerve.homEquiv_apply _).trans
    (eqToHom_hom_eqToHom (edge_component_homotopyOn j α rfl rfl x) _ _ _ _)

/-- This homotopy is componentwise invertible if the natural transformation is invertible. -/
theorem componentwiseInvertible_homotopyOn {X : SSet.{u}} (j : X ⟶ nerve E) {S T : E ⥤ F}
    (α : S ≅ T) {f g : X ⟶ nerve F} (hf : j ≫ nerveMap S = f) (hg : j ≫ nerveMap T = g) :
    (homotopyOn j α.hom hf hg).ComponentwiseInvertible := fun x =>
  (HigherCat.nonempty_invStruct_iff_isIso_app α.hom (j.app _ x) _
    ((edge_component_homotopyOn j α.hom hf hg x).trans
      (HigherCat.nerveHomotopy_h_zero α.hom _).symm)).2 inferInstance

/-- The edge `t (e, f)`, for edges `e` and `f`. -/
def mapEdge {C M Y : SSet.{u}} (t : C ⊗ M ⟶ Y) {x x' : C _⦋0⦌} {m m' : M _⦋0⦌} (e : Edge x x')
    (f : Edge m m') : Edge (t.app (op ⦋0⦌) (x, m)) (t.app (op ⦋0⦌) (x', m')) :=
  Edge.ofTruncated ((e.toTruncated.tensor f.toTruncated).map ((truncation 2).map t))

/-- A functor of two variables takes the morphisms of two edges to that of the edge `T (e, f)`. -/
theorem homEquiv_mapEdge (T : E × F ⥤ G) {x x' : (nerve E) _⦋0⦌} {y y' : (nerve F) _⦋0⦌}
    (e : Edge x x') (f : Edge y y') : nerve.homEquiv (mapEdge (nerveTwo T) e f) =
      T.map (Prod.mkHom (nerve.homEquiv e) (nerve.homEquiv f)) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨x', rfl⟩ := nerveEquiv.symm.surjective x'
  obtain ⟨y', rfl⟩ := nerveEquiv.symm.surjective y'
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective f
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk]
  exact (nerve.homEquiv_apply _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The functor from the homotopy category of the nerve of `F` to `F`. -/
def ofNerve : ((truncation 2).obj (nerve F)).HomotopyCategory ⥤ F :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (nerve F))
    (fun x => nerveEquiv (show (nerve F) _⦋0⦌ from x))
    (fun e => nerve.homEquiv (Edge.ofTruncated e)) (fun _ => nerve.homEquiv_id _)
    (fun h => nerve.homEquiv_comp (Edge.CompStruct.ofTruncated h))

set_option backward.isDefEq.respectTransparency.types false in
/-- This functor takes the class of an edge to the morphism that the edge is. -/
theorem ofNerve_map_homMk {x y : (nerve F) _⦋0⦌} (e : Edge x y) :
    (ofNerve (F := F)).map (homMk e.toTruncated) = nerve.homEquiv e :=
  Category.id_comp _

/-- The morphism of the homotopy category given by an edge of a nerve determines the edge. -/
theorem homMk_eq_iff {x y : (nerve F) _⦋0⦌} (e e' : Edge x y) :
    homMk e.toTruncated = homMk e'.toTruncated ↔ nerve.homEquiv e = nerve.homEquiv e' :=
  ⟨fun h => by rw [← ofNerve_map_homMk, h, ofNerve_map_homMk],
    fun h => congrArg (fun e : Edge x y => homMk e.toTruncated) (nerve.homEquiv.injective h)⟩

/-- Edges of a nerve compose in the homotopy category as their morphisms do. -/
theorem homMk_comp_nerve {x y z : (nerve F) _⦋0⦌} (e : Edge x y) (e' : Edge y z) :
    homMk e.toTruncated ≫ homMk e'.toTruncated =
      homMk (nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv e')).toTruncated := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e'
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk]
  exact homMk_comp_homMk ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some.toTruncated

/-- A pentagon of edges of a nerve commutes in the homotopy category exactly if it does in `F`. -/
theorem pentagon_nerve_iff {x₁ x₂ x₃ x₄ x₅ : (nerve F) _⦋0⦌} {e₁ : Edge x₁ x₂} {e₂ : Edge x₂ x₃}
    {e₃ : Edge x₃ x₄} {f₁ : Edge x₁ x₅} {f₂ : Edge x₅ x₄}
    {p₁ : nerveEquiv x₁ ⟶ nerveEquiv x₂} {p₂ : nerveEquiv x₂ ⟶ nerveEquiv x₃}
    {p₃ : nerveEquiv x₃ ⟶ nerveEquiv x₄} {q₁ : nerveEquiv x₁ ⟶ nerveEquiv x₅}
    {q₂ : nerveEquiv x₅ ⟶ nerveEquiv x₄} (h₁ : nerve.homEquiv e₁ = p₁)
    (h₂ : nerve.homEquiv e₂ = p₂) (h₃ : nerve.homEquiv e₃ = p₃) (h₄ : nerve.homEquiv f₁ = q₁)
    (h₅ : nerve.homEquiv f₂ = q₂) :
    homMk e₁.toTruncated ≫ homMk e₂.toTruncated ≫ homMk e₃.toTruncated =
      homMk f₁.toTruncated ≫ homMk f₂.toTruncated ↔ p₁ ≫ p₂ ≫ p₃ = q₁ ≫ q₂ := by
  rw [homMk_comp_nerve e₂, homMk_comp_nerve, homMk_comp_nerve, homMk_eq_iff]
  simp only [Equiv.apply_symm_apply, h₁, h₂, h₃, h₄, h₅]

/-- A triangle of edges of a nerve commutes in the homotopy category exactly if it does in `F`. -/
theorem triangle_nerve_iff {x₁ x₂ x₃ : (nerve F) _⦋0⦌} {e₁ : Edge x₁ x₂} {e₂ : Edge x₂ x₃}
    {f : Edge x₁ x₃} {p₁ : nerveEquiv x₁ ⟶ nerveEquiv x₂} {p₂ : nerveEquiv x₂ ⟶ nerveEquiv x₃}
    {q : nerveEquiv x₁ ⟶ nerveEquiv x₃} (h₁ : nerve.homEquiv e₁ = p₁)
    (h₂ : nerve.homEquiv e₂ = p₂) (h₃ : nerve.homEquiv f = q) :
    homMk e₁.toTruncated ≫ homMk e₂.toTruncated = homMk f.toTruncated ↔ p₁ ≫ p₂ = q := by
  rw [homMk_comp_nerve, homMk_eq_iff]
  simp only [Equiv.apply_symm_apply, h₁, h₂, h₃]

end Nerve

section Constant

variable {E D : Type u} [Category.{u} E] [Category.{u} D] (T : E × E ⥤ E) (A : E × D ⥤ D) (U : E)

/-- The object `U` put in the second place. -/
theorem lift_const_right : 𝟙 _ ≫ nerveMap (Prod.sectL E U ⋙ T) =
    lift (𝟙 (nerve E)) (const (nerveEquiv.symm U)) ≫ nerveTwo T :=
  rfl

/-- The object `U` put in the first place. -/
theorem lift_const_left : 𝟙 _ ≫ nerveMap (Prod.sectR U D ⋙ A) =
    lift (const (nerveEquiv.symm U)) (𝟙 (nerve D)) ≫ nerveTwo A :=
  rfl

end Constant

section Rules

variable {E D : Type u} [Category.{u} E] [Category.{u} D] {T : E × E ⥤ E} {A : E × D ⥤ D} {U : E}
  (α : (prod.associativity E E E).inverse ⋙ T.prod (𝟭 E) ⋙ T ⟶ (𝟭 E).prod T ⋙ T)
  (r : Prod.sectL E U ⋙ T ⟶ 𝟭 E)
  (β : (prod.associativity E E D).inverse ⋙ T.prod (𝟭 D) ⋙ A ⟶ (𝟭 E).prod A ⋙ A)
  (l : Prod.sectR U D ⋙ A ⟶ 𝟭 D)

/-- The associativity homotopy on nerves that a natural transformation gives. -/
noncomputable abbrev assocHomotopy :
    Homotopy ((α_ (nerve E) (nerve E) (nerve D)).inv ≫ nerveTwo T ▷ nerve D ≫ nerveTwo A)
      (nerve E ◁ nerveTwo A ≫ nerveTwo A) :=
  homotopyOn (nerveTriple E E D) β rfl rfl

/-- The right unit homotopy on nerves that a natural transformation gives. -/
noncomputable abbrev rightHomotopy :
    Homotopy (lift (𝟙 (nerve E)) (const (nerveEquiv.symm U)) ≫ nerveTwo T) (𝟙 (nerve E)) :=
  homotopyOn (𝟙 _) r (lift_const_right T U) rfl

/-- The left unit homotopy on nerves that a natural transformation gives. -/
noncomputable abbrev leftHomotopy :
    Homotopy (lift (const (nerveEquiv.symm U)) (𝟙 (nerve D)) ≫ nerveTwo A) (𝟙 (nerve D)) :=
  homotopyOn (𝟙 _) l (lift_const_left A U) rfl

/-- The components of the associativity homotopy. -/
theorem homEquiv_assocHomotopy (x y : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌) :
    nerve.homEquiv ((assocHomotopy β).component (x, y, m)) =
      β.app (nerveEquiv x, nerveEquiv y, nerveEquiv m) :=
  (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The components of the right unit homotopy. -/
theorem homEquiv_rightHomotopy (x : (nerve E) _⦋0⦌) :
    nerve.homEquiv ((rightHomotopy r).component x) = r.app (nerveEquiv x) :=
  (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The components of the left unit homotopy. -/
theorem homEquiv_leftHomotopy (m : (nerve D) _⦋0⦌) :
    nerve.homEquiv ((leftHomotopy l).component m) = l.app (nerveEquiv m) :=
  (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- On nerves the pentagon of edges is the pentagon of category theory. -/
theorem pentagon_iff : (∀ (w x y : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌),
    homMk (mapEdge (nerveTwo A) ((assocHomotopy α).component (w, x, y)) (.id m)).toTruncated ≫
      homMk ((assocHomotopy β).component (w, (nerveTwo T).app _ (x, y), m)).toTruncated ≫
        homMk (mapEdge (nerveTwo A) (.id w) ((assocHomotopy β).component (x, y, m))).toTruncated =
    homMk ((assocHomotopy β).component ((nerveTwo T).app _ (w, x), y, m)).toTruncated ≫
      homMk ((assocHomotopy β).component (w, x, (nerveTwo A).app _ (y, m))).toTruncated) ↔
    ∀ (w x y : E) (m : D), A.map (Prod.mkHom (α.app (w, x, y)) (𝟙 m)) ≫
      β.app (w, T.obj (x, y), m) ≫ A.map (Prod.mkHom (𝟙 w) (β.app (x, y, m))) =
        β.app (T.obj (w, x), y, m) ≫ β.app (w, x, A.obj (y, m)) := by
  have h (w x y : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌) := pentagon_nerve_iff
    ((homEquiv_mapEdge A _ _).trans (congrArg A.map
      (congrArg₂ Prod.mkHom (homEquiv_assocHomotopy α w x y) (nerve.homEquiv_id m))))
    (homEquiv_assocHomotopy β w ((nerveTwo T).app _ (x, y)) m)
    ((homEquiv_mapEdge A _ _).trans (congrArg A.map
      (congrArg₂ Prod.mkHom (nerve.homEquiv_id w) (homEquiv_assocHomotopy β x y m))))
    (homEquiv_assocHomotopy β ((nerveTwo T).app _ (w, x)) y m)
    (homEquiv_assocHomotopy β w x ((nerveTwo A).app _ (y, m)))
  exact ⟨fun k w x y m => (h (nerveEquiv.symm w) (nerveEquiv.symm x) (nerveEquiv.symm y)
    (nerveEquiv.symm m)).1 (k _ _ _ _), fun k w x y m => (h w x y m).2 (k _ _ _ _)⟩

/-- On nerves the triangle of edges is the triangle of category theory. -/
theorem triangle_iff : (∀ (x : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌),
    homMk ((assocHomotopy β).component
        (x, (const (nerveEquiv.symm U) : nerve D ⟶ nerve E).app _ m, m)).toTruncated ≫
      homMk (mapEdge (nerveTwo A) (.id x) ((leftHomotopy l).component m)).toTruncated =
    homMk (mapEdge (nerveTwo A) ((rightHomotopy r).component x) (.id m)).toTruncated) ↔
    ∀ (x : E) (m : D), β.app (x, U, m) ≫ A.map (Prod.mkHom (𝟙 x) (l.app m)) =
      A.map (Prod.mkHom (r.app x) (𝟙 m)) := by
  have h (x : (nerve E) _⦋0⦌) (m : (nerve D) _⦋0⦌) := triangle_nerve_iff
    (homEquiv_assocHomotopy β x ((const (nerveEquiv.symm U) : nerve D ⟶ nerve E).app _ m) m)
    ((homEquiv_mapEdge A _ _).trans (congrArg A.map
      (congrArg₂ Prod.mkHom (nerve.homEquiv_id x) (homEquiv_leftHomotopy l m))))
    ((homEquiv_mapEdge A _ _).trans (congrArg A.map
      (congrArg₂ Prod.mkHom (homEquiv_rightHomotopy r x) (nerve.homEquiv_id m))))
  exact ⟨fun k x m => (h (nerveEquiv.symm x) (nerveEquiv.symm m)).1 (k _ _),
    fun k x m => (h x m).2 (k _ _)⟩

end Rules

section Actions

open MonoidalLeftAction

variable (E D : Type u) [Category.{u} E] [MonoidalCategory E] [Category.{u} D]
  [MonoidalLeftAction E D]

/-- The action of a monoidal category, as a functor of two variables. -/
def actionFunctor : E × D ⥤ D where
  obj p := p.1 ⊙ₗ p.2
  map f := f.1 ⊙ₗₘ f.2
  map_id p := by simp

end Actions

section Scalars

variable {G : Type} [CommGroup G]

/-- The multiplication of a commutative group, as a functor of two variables. -/
def mulFunctor (G : Type) [CommGroup G] : SingleObj G × SingleObj G ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := (f.1 * f.2 : G)
  map_id _ := mul_one (1 : G)
  map_comp (f : G × G) (g : G × G) := mul_mul_mul_comm g.1 f.1 g.2 f.2

/-- The element `a` of `G`, as a transformation from `(x y) z` to `x (y z)`. -/
def scalarAssoc (a : G) : (prod.associativity (SingleObj G) (SingleObj G) (SingleObj G)).inverse ⋙
    (mulFunctor G).prod (𝟭 _) ⋙ mulFunctor G ⟶ (𝟭 _).prod (mulFunctor G) ⋙ mulFunctor G where
  app _ := a
  naturality _ _ (f : G × G × G) := by
    change a * (f.1 * f.2.1 * f.2.2) = f.1 * (f.2.1 * f.2.2) * a
    rw [mul_assoc f.1, mul_comm]

/-- The element `a` of `G`, as a transformation from `x 1` to `x`. -/
def scalarRight (a : G) :
    Prod.sectL (SingleObj G) (SingleObj.star G) ⋙ mulFunctor G ⟶ 𝟭 (SingleObj G) where
  app _ := a
  naturality _ _ (f : G) := by
    change a * (f * 1) = f * a
    rw [mul_one, mul_comm]

/-- The element `a` of `G`, as a transformation from `1 x` to `x`. -/
def scalarLeft (a : G) :
    Prod.sectR (SingleObj.star G) (SingleObj G) ⋙ mulFunctor G ⟶ 𝟭 (SingleObj G) where
  app _ := a
  naturality _ _ (f : G) := by
    change a * (1 * f) = f * a
    rw [one_mul, mul_comm]

end Scalars

section Cocycle

variable {H G : Type} [Monoid H] [CommMonoid G]

/-- A function of two variables, as the associativity of the trivial action of `H` on `G`. -/
def cocycleAssoc (f : H → H → G) :
    (prod.associativity (Discrete H) (Discrete H) (SingleObj G)).inverse ⋙
      (tensor (Discrete H)).prod (𝟭 _) ⋙ CategoryTheory.Prod.snd (Discrete H) (SingleObj G) ⟶
        (𝟭 _).prod (CategoryTheory.Prod.snd (Discrete H) (SingleObj G)) ⋙
          CategoryTheory.Prod.snd (Discrete H) (SingleObj G) where
  app p := f p.1.as p.2.1.as
  naturality p q g := by
    change f q.1.as q.2.1.as * (g.2.2 : G) = (g.2.2 : G) * f p.1.as p.2.1.as
    rw [Discrete.eq_of_hom g.1, Discrete.eq_of_hom g.2.1, mul_comm]

/-- The element `d` of `G`, as the unit of the trivial action of `H` on `G`. -/
def cocycleUnit (H : Type) [Monoid H] (d : G) :
    Prod.sectR (𝟙_ (Discrete H)) (SingleObj G) ⋙
      CategoryTheory.Prod.snd (Discrete H) (SingleObj G) ⟶ 𝟭 (SingleObj G) where
  app _ := d
  naturality _ _ (g : G) := mul_comm d g

end Cocycle

end AdditionalLemmas.NerveAction
