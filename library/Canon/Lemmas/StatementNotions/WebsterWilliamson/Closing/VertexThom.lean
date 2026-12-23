import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CycleClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ThomProducts

/-!
# Thom isomorphisms for the vertices of a cube

The restrictions of a sheaf to the common zeros of some coordinates of a sum of line bundles are the
vertices of a cube. Here the Thom isomorphisms are stated for the values of the functors
`zeroParts`.

## Main definitions

* `WebsterWilliamson.QuotientStack.lineSum.vertexThom`: the Thom isomorphism of a vertex.
* `WebsterWilliamson.QuotientStack.lineSum.vertexHom`: the map of the vertices for a smooth map.

## Main results

* `WebsterWilliamson.QuotientStack.lineSum.bijective_vertexThom`: it is an isomorphism.
* `WebsterWilliamson.QuotientStack.lineSum.mk₀_comp_vertexThom_insert`: the edges of the cube are
  the products with Chern classes.
* `WebsterWilliamson.QuotientStack.lineSum.vertexHom_comp_vertexThom`: it is natural.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T : QuotientStack k}

namespace lineSum

variable {ι : Type} {χ : ι → Character S} (hπ : (projection χ).IsSmooth) (I : Finset ι)
  (P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))

/-- The restriction of the inverse image of a sheaf to the zeros of some coordinates, as value of a
functor. -/
def vertexZeros : ((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj ((inverseImage hπ ℤ_[ℓ]).obj P) ≅
    zeros @hπ P I :=
  .refl _

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem map_vertexZeros {I I' : Finset ι} (u : I ⟶ I') :
    ((zeroParts F ℤ_[ℓ] (coordinate χ)).map u).app ((inverseImage hπ ℤ_[ℓ]).obj P) ≫
      (vertexZeros @hπ I' P).hom = (vertexZeros @hπ I P).hom ≫ zerosMap @hπ P u :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The restriction map to a vertex. -/
def toVertex : (inverseImage hπ ℤ_[ℓ]).obj P ⟶
    ((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj ((inverseImage hπ ℤ_[ℓ]).obj P) :=
  toZeros @hπ P I ≫ (vertexZeros @hπ I P).inv

omit [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem map_toVertex (f : P ⟶ P) : (inverseImage hπ ℤ_[ℓ]).map f ≫ toVertex @hπ I P =
    toVertex @hπ I P ≫
      ((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).map ((inverseImage hπ ℤ_[ℓ]).map f) := by
  have h := toClosedPart_closedPartHom (hP := noCommonZero_of_hom (t := coordinate χ) (I := I))
    (hQ := noCommonZero_of_hom (t := coordinate χ) (I := I)) le_rfl ((inverseImage hπ ℤ_[ℓ]).map f)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.symm)).trans ?_
  refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (toZeros @hπ P I ≫ ·) ((Category.comp_id _).trans (Category.id_comp _).symm)

variable [Finite ι] {b b' b₁ b₁' : ℤ} {n n' n₁ n₁' : ℕ}

/-- The Thom isomorphism of a vertex. -/
def vertexThom (hb : b + I.card = b') (hn : n + 2 * I.card = n') :
    Ext P (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
      Ext (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj ((inverseImage hπ ℤ_[ℓ]).obj P))
        (constantSheaf F ℓ ∅ b') n' :=
  (Ext.mk₀ (vertexZeros @hπ I P).hom).precompOfLinear ℤ_[ℓ] _ (zero_add n') ∘ₗ
    thomAt c @hπ I P (smoothGerbe χ) hb hn

omit [Finite ι] [IsAlgClosed F] [NeZero (ℓ : k)] in
theorem bijective_vertexZeros_comp (L : Sheaf (etaleTopology (lineSum χ) F) (ModuleCat.{0} ℤ_[ℓ]))
    (n : ℕ) : Function.Bijective fun y : Ext (zeros @hπ P I) L n ↦
      (Ext.mk₀ (vertexZeros @hπ I P).hom).comp y (zero_add n) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun y ↦ (Ext.mk₀ (vertexZeros @hπ I P).inv).comp y (zero_add n), fun y ↦ by simp,
      fun y ↦ by simp⟩

theorem bijective_vertexThom (hb : b + I.card = b') (hn : n + 2 * I.card = n') :
    Function.Bijective (vertexThom c @hπ I P hb hn) :=
  (bijective_vertexZeros_comp @hπ I P _ n').comp (bijective_thomAt c @hπ I _ hb hn)

include c in
variable {I} {P} in
/-- There are no classes of low degree on a vertex. -/
theorem vertex_eq_zero_of_lt (hn : n < 2 * I.card)
    (y : Ext (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj ((inverseImage hπ ℤ_[ℓ]).obj P))
      (constantSheaf F ℓ ∅ b) n) : y = 0 := by
  obtain ⟨y, rfl⟩ := (bijective_vertexZeros_comp @hπ I P _ n).2 y
  rw [eq_zero_of_lt c @hπ (smoothGerbe χ) hn y]
  exact Ext.comp_zero ..

/-- The edges of the cube are the products with Chern classes. -/
theorem mk₀_comp_vertexThom_insert [DecidableEq ι] {s : ι} (hs : s ∉ I) (u : I ⟶ insert s I)
    (hb : b + (insert s I).card = b') (hn : n + 2 * (insert s I).card = n') (hb₁ : b + 1 = b₁)
    (hn₁ : n + 2 = n₁) (hb₁' : b₁ + I.card = b') (hn₁' : n₁ + 2 * I.card = n')
    (y : Ext P (constantSheaf F ℓ ∅ b) n) :
    (Ext.mk₀ (((zeroParts F ℤ_[ℓ] (coordinate χ)).map u).app ((inverseImage hπ ℤ_[ℓ]).obj P))).comp
      (vertexThom c @hπ (insert s I) P hb hn y) (zero_add n') =
        vertexThom c @hπ I P hb₁' hn₁' (y.comp (c.chern (χ s) hb₁) hn₁) := by
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  refine .trans ?_ (congrArg (fun y ↦ (Ext.mk₀ (vertexZeros @hπ I P).hom).comp y (zero_add n'))
    (zerosMap_comp_thomAt c @hπ I (smoothGerbe χ) hs u hb hn hb₁ hn₁ hb₁' hn₁' y))
  refine .trans ?_ (Ext.mk₀_comp_mk₀_assoc _ _ _).symm
  exact congrArg (fun f ↦ (Ext.mk₀ f).comp _ (zero_add n'))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {P} {Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} in
/-- The Thom isomorphism of a vertex is natural in the sheaf. -/
theorem mk₀_comp_vertexThom (f : P ⟶ Q) (hb : b + I.card = b') (hn : n + 2 * I.card = n')
    (y : Ext Q (constantSheaf F ℓ ∅ b) n) :
    (Ext.mk₀ (((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).map ((inverseImage hπ ℤ_[ℓ]).map f))).comp
      (vertexThom c @hπ I Q hb hn y) (zero_add n') =
        vertexThom c @hπ I P hb hn ((Ext.mk₀ f).comp y (zero_add n)) := by
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_
  refine .trans ?_ (congrArg (fun y ↦ (Ext.mk₀ (vertexZeros @hπ I P).hom).comp y (zero_add n'))
    (thomAt_mk₀_comp @hπ I c (smoothGerbe χ) f hb hn y)).symm
  refine .trans ?_ (Ext.mk₀_comp_mk₀_assoc _ _ _).symm
  exact congrArg (fun f ↦ (Ext.mk₀ f).comp _ (zero_add n'))
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The Thom isomorphism of a vertex is linear. -/
theorem vertexThom_comp_chern (θ : Character S) (hb : b + I.card = b') (hn : n + 2 * I.card = n')
    (hb₁ : b + 1 = b₁) (hn₁ : n + 2 = n₁) (hb₁' : b₁ + I.card = b₁') (hn₁' : n₁ + 2 * I.card = n₁')
    (hb' : b' + 1 = b₁') (hn' : n' + 2 = n₁') (y : Ext P (constantSheaf F ℓ ∅ b) n) :
    vertexThom c @hπ I P hb₁' hn₁' (y.comp (c.chern θ hb₁) hn₁) =
      (vertexThom c @hπ I P hb hn y).comp (c.chern (θ.pullback (projection χ)) hb') hn' := by
  refine (congrArg (fun y ↦ (Ext.mk₀ (vertexZeros @hπ I P).hom).comp y (zero_add n₁'))
    (thomAt_comp_chern c @hπ I (smoothGerbe χ) θ hb hn hb₁ hn₁ hb₁' hn₁' hb' hn' y)).trans ?_
  exact (Ext.comp_assoc _ _ _ (zero_add n') hn' (by omega)).symm

section Map

variable {P} {χ' : ι → Character T} (hπ' : (projection χ').IsSmooth) {φ : Map S T}
  (hφ : φ.IsSmooth) {h : ∀ i, (χ' i).pullback φ = χ i} (hΦ : (map φ h).IsSmooth)
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ (inverseImage hφ ℤ_[ℓ]).obj Q)

/-- The map of the restrictions to the zeros of some coordinates. -/
def vertexHom : ((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).obj ((inverseImage hπ ℤ_[ℓ]).obj P) ⟶
    (inverseImage hΦ ℤ_[ℓ]).obj
      (((zeroParts F ℤ_[ℓ] (coordinate χ')).obj I).obj ((inverseImage hπ' ℤ_[ℓ]).obj Q)) :=
  (vertexZeros @hπ I P).hom ≫ zerosHom @hπ @hπ' @hφ @hΦ f I ≫
    (inverseImage hΦ ℤ_[ℓ]).map (vertexZeros @hπ' I Q).inv

omit [Finite ι] [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem map_vertexHom {I I' : Finset ι} (u : I ⟶ I') :
    ((zeroParts F ℤ_[ℓ] (coordinate χ)).map u).app ((inverseImage hπ ℤ_[ℓ]).obj P) ≫
        vertexHom @hπ I' @hπ' @hφ @hΦ f =
      vertexHom @hπ I @hπ' @hφ @hΦ f ≫ (inverseImage hΦ ℤ_[ℓ]).map
        (((zeroParts F ℤ_[ℓ] (coordinate χ')).map u).app ((inverseImage hπ' ℤ_[ℓ]).obj Q)) := by
  have h₁ := map_vertexZeros @hπ P u
  have h₂ : (vertexZeros @hπ' I Q).inv ≫ ((zeroParts F ℤ_[ℓ] (coordinate χ')).map u).app
      ((inverseImage hπ' ℤ_[ℓ]).obj Q) = zerosMap @hπ' Q u ≫ (vertexZeros @hπ' I' Q).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, map_vertexZeros]
  rw [vertexHom, vertexHom, ← Category.assoc, h₁, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, h₂, Functor.map_comp, ← Category.assoc (zerosHom @hπ @hπ' @hφ @hΦ f I),
    zerosHom_map_zerosMap, Category.assoc]

omit [Finite ι] [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem toVertex_vertexHom : toVertex @hπ I P ≫ vertexHom @hπ I @hπ' @hφ @hΦ f =
    sheafHom @hπ @hπ' @hφ @hΦ f ≫ (inverseImage hΦ ℤ_[ℓ]).map (toVertex @hπ' I Q) := by
  rw [toVertex, vertexHom, Category.assoc, Iso.inv_hom_id_assoc, toVertex, Functor.map_comp,
    ← Category.assoc, toZeros_zerosHom, Category.assoc]

omit [Finite ι] [IsAlgClosed F] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] in
theorem map_comp_vertexHom {t : P ⟶ P} {t' : Q ⟶ Q}
    (ht : t ≫ f = f ≫ (inverseImage hφ ℤ_[ℓ]).map t') :
    ((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).map ((inverseImage hπ ℤ_[ℓ]).map t) ≫
        vertexHom @hπ I @hπ' @hφ @hΦ f =
      vertexHom @hπ I @hπ' @hφ @hΦ f ≫ (inverseImage hΦ ℤ_[ℓ]).map
        (((zeroParts F ℤ_[ℓ] (coordinate χ')).obj I).map ((inverseImage hπ' ℤ_[ℓ]).map t')) := by
  have h₁ : ((zeroParts F ℤ_[ℓ] (coordinate χ)).obj I).map ((inverseImage hπ ℤ_[ℓ]).map t) ≫
      (vertexZeros @hπ I P).hom = (vertexZeros @hπ I P).hom ≫ zerosFunctorMap @hπ I t :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ : (vertexZeros @hπ' I Q).inv ≫
      ((zeroParts F ℤ_[ℓ] (coordinate χ')).obj I).map ((inverseImage hπ' ℤ_[ℓ]).map t') =
        zerosFunctorMap @hπ' I t' ≫ (vertexZeros @hπ' I Q).inv :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  rw [vertexHom, ← Category.assoc, h₁, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, h₂, Functor.map_comp, ← Category.assoc (zerosHom @hπ @hπ' @hφ @hΦ f I),
    zerosHom_map, ← Category.assoc (zerosFunctorMap @hπ I t), map_zerosHom, ht]

/-- The Thom isomorphism of a vertex is natural for smooth maps. -/
theorem vertexHom_comp_vertexThom (hb : b + I.card = b') (hn : n + 2 * I.card = n')
    (y : Ext Q (constantSheaf F ℓ ∅ b) n) :
    (Ext.mk₀ (vertexHom @hπ I @hπ' @hφ @hΦ f)).comp (extMap ℤ_[ℓ] (inverseImage hΦ ℤ_[ℓ]) (.refl _)
        (constantIso F hΦ ℓ b') n' (vertexThom c @hπ' I Q hb hn y)) (zero_add n') =
      vertexThom c @hπ I P hb hn ((Ext.mk₀ f).comp (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (.refl _)
        (constantIso F hφ ℓ b) n y) (zero_add n)) := by
  have h₁ := extMap_mk₀_comp ℤ_[ℓ] (inverseImage hΦ ℤ_[ℓ]) (g := constantIso F hΦ ℓ b')
    (u := (vertexZeros @hπ' I Q).hom) (e := .refl _) (f := .refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (thomAt c @hπ' I Q (smoothGerbe χ') hb hn y)
  refine (congrArg (fun y ↦ (Ext.mk₀ (vertexHom @hπ I @hπ' @hφ @hΦ f)).comp y (zero_add n'))
    h₁).trans ((Ext.mk₀_comp_mk₀_assoc _ _ _).trans ?_)
  refine .trans ?_ (congrArg (fun y ↦ (Ext.mk₀ (vertexZeros @hπ I P).hom).comp y (zero_add n'))
    (zerosHom_comp_thomAt c @hπ I (smoothGerbe χ) @hπ' @hφ @hΦ f (smoothGerbe χ') hb hn y))
  refine .trans ?_ (Ext.mk₀_comp_mk₀_assoc _ _ _).symm
  refine congrArg (fun f ↦ (Ext.mk₀ f).comp _ (zero_add n')) ?_
  rw [vertexHom, Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end Map

end lineSum

end WebsterWilliamson.QuotientStack
