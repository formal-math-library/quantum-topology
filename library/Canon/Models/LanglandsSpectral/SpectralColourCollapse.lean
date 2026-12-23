import Canon.LanglandsStatement.LocalSystemPoints.Restriction
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Point
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Models.LanglandsSpectral.ColourOperationLifts
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Points of representations with one image among the spectral points

The map from the points of the spaces of representations over kept operations to the spectral
spaces forgets the values at parts that come from no part of a Hecke action.  For two isomorphic
points over every algebra as values it takes two different maps to one.

## Main results

* `LanglandsSpectral.ColourCollapse.not_injective_representationPointsToLocalSystemPoints`
* `LanglandsSpectral.ColourCollapse.keep_values_eq`: restriction to kept colours has equal values at
  points with one image.
-/

universe u v w

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.RepresentationFamilyFixtures LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace LanglandsSpectral.ColourCollapse

/-- Two isomorphic points, as a simplicial set. -/
abbrev pairSet : SSet.{u + 1} := nerve (Codiscrete (ULift.{u + 1} Bool))

/-- A function on vertices gives a map to two isomorphic points. -/
def ofVertices {K : SSet.{u + 1}} (f : K _⦋0⦌ → Bool) : K ⟶ pairSet.{u} where
  app d := ↾fun x => Codiscrete.functor fun i =>
    ⟨f (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine CategoryTheory.Functor.hext (fun i => ?_) fun _ _ _ => Subsingleton.helim rfl _ _
    change Codiscrete.mk (ULift.up (f (K.map _ (K.map θ x)))) = Codiscrete.mk (ULift.up (f (K.map _ x)))
    rw [← Functor.map_comp_apply]
    rfl

/-- Maps to two isomorphic points are determined by their vertices. -/
theorem hom_ext {K : SSet.{u + 1}} {g g' : K ⟶ pairSet.{u}}
    (h : ∀ x, g.app (op ⦋0⦌) x = g'.app (op ⦋0⦌) x) : g = g' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CategoryTheory.Functor.hext (fun i => ?_) fun _ _ _ => Subsingleton.helim rfl _ _
  have hg : ∀ q : K ⟶ pairSet.{u}, (q.app d x).obj i =
      (q.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)).obj 0 := fun q =>
    (congrArg (fun c : ComposableArrows (Codiscrete (ULift.{u + 1} Bool)) 0 => c.obj 0)
      (NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d.unop i).op x)).symm
  rw [hg, hg, h]

/-- The values at the vertices. -/
theorem ofVertices_app {K : SSet.{u + 1}} (f : K _⦋0⦌ → Bool) (x : K _⦋0⦌) :
    ((ofVertices f).app (op ⦋0⦌) x).obj 0 = Codiscrete.mk ⟨f x⟩ := by
  change Codiscrete.mk (ULift.up (f (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x))) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

variable (k : Type u) [Field k]

/-- Two isomorphic points over every algebra. -/
def isomorphicPoints : Prestack k :=
  ⟨Over.mk (fst (animatedAlgebras k) pairSet.{u}), by
    let : Groupoid (Codiscrete (ULift.{u + 1} Bool)) := { inv := fun _ => () }
    have : SSet.KanComplex pairSet.{u} := HigherCat.kanComplex_nerve_of_groupoid _
    exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _)
        SSet.stdSimplex.isTerminalObj₀).flip
      (InfinityFoundations.leftFibrations_toPoint _)⟩

variable [CharZero k]

/-- The tuple of the one point of `Spec k` over the operation with the second colour as output. -/
def keptTuple : OperationTuple (spectrum k)
    ((KeptOperation.toKept _).obj ColourLifts.operation.{u + 1}, groundReduced k) :=
  ⟨fun _ => Over.homMk (testScheme (groundReduced k)).hom (Category.comp_id _),
    fun _ _ h => absurd trivial h⟩

/-- The same over the part with the labels merged. -/
def partTuple : OperationTuple (spectrum k) (ColourLifts.merged.{u + 1}, groundReduced k) :=
  ⟨fun _ => Over.homMk (testScheme (groundReduced k)).hom (Category.comp_id _),
    fun _ _ h => absurd trivial h⟩

/-- The tuple at the operation as an element. -/
def keptElement : (operationTupleFunctor (spectrum k)).Elements :=
  ⟨((KeptOperation.toKept _).obj ColourLifts.operation.{u + 1}, groundReduced k), ⟨keptTuple k⟩⟩

/-- The tuple at the part as an element. -/
def partElement : (operationTupleFunctor (spectrum k)).Elements :=
  ⟨(ColourLifts.merged.{u + 1}, groundReduced k), ⟨partTuple k⟩⟩

/-- The map of the tuples over the merging. -/
def tupleArrow : keptElement k ⟶ partElement k :=
  ⟨(ColourLifts.mergedPart, 𝟙 _), congrArg ULift.up (Subtype.ext (funext fun _ =>
    Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      ((Over.w _).trans ((Over.w _).symm.trans (Category.comp_id _))))))⟩

/-- The vertex of tuples. -/
def base : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples (spectrum k)).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₀ ((KeptOperation.toKept _).obj ColourLifts.operation.{u + 1}),
        groundAnimated k))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (keptElement k)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- A chain of length zero is its object. -/
theorem eq_mk₀ {C : Type v} [Category.{w} C] (c : ComposableArrows C 0) :
    c = ComposableArrows.mk₀ (ComposableArrows.left c) :=
  ComposableArrows.ext₀ rfl

/-- A map of simplicial sets takes a constant edge to a constant edge. -/
theorem app_σ {K L : SSet.{v}} (φ : K ⟶ L) (a : K _⦋0⦌) :
    φ.app (op ⦋1⦌) (K.σ 0 a) = L.σ 0 (φ.app (op ⦋0⦌) a) :=
  NatTrans.naturality_apply φ (SimplexCategory.σ (0 : Fin 1)).op a

/-- The reduced algebras along the constant algebra. -/
theorem reducedPiZero_constant :
    (animatedAlgebras.reducedPiZero k).app (op ⦋1⦌)
        ((animatedAlgebras k).σ 0 (groundAnimated k)) =
      ComposableArrows.mk₁ (𝟙 (groundReduced k)) := by
  refine (app_σ (animatedAlgebras.reducedPiZero k) (groundAnimated k)).trans ?_
  have h : (animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) (groundAnimated k) =
      ComposableArrows.mk₀ (groundReduced k) := by
    unfold groundReduced
    exact eq_mk₀ _
  exact (congrArg ((nerve (CommAlgCat.{u} k)).σ (0 : Fin 1)) h).trans (nerve.σ₀_mk₀_eq _)

/-- An arrow of pairs as a chain. -/
theorem mk₁_prod {C D : Type (u + 1)} [Category.{v} C] [Category.{w} D] {a b : C × D} (f : a ⟶ b) :
    (ComposableArrows.mk₁ f.1).prod' (ComposableArrows.mk₁ f.2) = ComposableArrows.mk₁ f :=
  ComposableArrows.ext₁ rfl rfl (by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

omit [CharZero k] in
/-- Reduced chains of a pair of an edge of operations and an edge of algebras. -/
theorem reducedChains_app (x : (nerve FactorisationOperation.{u + 1}) _⦋1⦌)
    (a : (animatedAlgebras k) _⦋1⦌) :
    (reducedChains (k := k)).app (op ⦋1⦌) (x, a) =
      (x.prod' ((animatedAlgebras.reducedPiZero k).app (op ⦋1⦌) a) :
        ComposableArrows (OperationWithAlgebra k) 1) :=
  rfl

/-- The edge of tuples over the merging. -/
def edge : SSet.stdSimplex.obj ⦋1⦌ ⟶ (operationTuples (spectrum k)).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1},
      (animatedAlgebras k).σ 0 (groundAnimated k)))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (tupleArrow k)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans (congrArg SSet.yonedaEquiv.symm ?_) (SSet.yonedaEquiv_symm_comp _ _).symm)
      refine (reducedChains_app k _ _).trans (Eq.trans ?_
        (nerveMap_app_mk₁ (CategoryOfElements.π (operationTupleFunctor (spectrum k)))
          (tupleArrow k)).symm)
      refine Eq.trans ?_ (mk₁_prod ((CategoryOfElements.π (operationTupleFunctor (spectrum k))).map
        (tupleArrow k)))
      exact congrArg (fun c => ((ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1}).prod' c :
        ComposableArrows (OperationWithAlgebra k) 1)) (reducedPiZero_constant k))

/-- The algebra of a constant edge at either end. -/
theorem map_σ {K : SSet.{v}} (a : K _⦋0⦌) (θ : ⦋0⦌ ⟶ ⦋1⦌) : K.map θ.op (K.σ 0 a) = a := by
  change K.map θ.op (K.map (SimplexCategory.σ (0 : Fin 1)).op a) = a
  rw [← Functor.map_comp_apply, ← op_comp,
    show θ ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- A vertex of the standard edge, followed by an edge. -/
theorem const_comp_symm {K : SSet.{v}} (c : K _⦋1⦌) (θ : ⦋0⦌ ⟶ ⦋1⦌) :
    SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm c = SSet.yonedaEquiv.symm (K.map θ.op c) := by
  apply SSet.yonedaEquiv.injective
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A vertex of the edge, as operation and algebra. -/
theorem vertex_edge_fst (θ : ⦋0⦌ ⟶ ⦋1⦌) :
    (SSet.stdSimplex.map θ ≫ edge k) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm ((nerve FactorisationOperation.{u + 1}).map θ.op
        (ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1}), groundAnimated k) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((const_comp_symm _ θ).trans (congrArg SSet.yonedaEquiv.symm ?_)))
  exact Prod.ext rfl (map_σ (K := animatedAlgebras k) (groundAnimated k) θ)

/-- A vertex of the edge, as tuple. -/
theorem vertex_edge_snd (θ : ⦋0⦌ ⟶ ⦋1⦌) :
    (SSet.stdSimplex.map θ ≫ edge k) ≫ pullback.snd _ _ =
      SSet.yonedaEquiv.symm ((nerve (operationTupleFunctor (spectrum k)).Elements).map θ.op
        (ComposableArrows.mk₁ (tupleArrow k))) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
    (const_comp_symm _ θ))

/-- The end of the edge. -/
def endVertex : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples (spectrum k)).left :=
  SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ edge k

/-- The edge starts at the vertex. -/
theorem edge_source : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ edge k = base k := by
  refine pullback.hom_ext ?_ ?_
  · refine (vertex_edge_fst k _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    exact congrArg SSet.yonedaEquiv.symm (Prod.ext (ComposableArrows.ext₀ rfl) rfl)
  · refine (vertex_edge_snd k _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)

/-- The point of the output, as an incidence over the part. -/
def pairElement : (operationIncidenceProperty (spectrum k)).FullSubcategory :=
  ⟨⟨(ColourLifts.merged.{u + 1}, groundReduced k),
      ⟨(partTuple k, (partTuple k).1 ⟨0, Nat.succ_pos _⟩)⟩⟩,
    rfl, fun _ => ⟨⟨0, Nat.succ_pos _⟩, congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩

/-- The incidence over the end. -/
def incidence : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationIncidence (spectrum k)).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.merged.{u + 1}, groundAnimated k))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (pairElement k)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- It lies over the end. -/
theorem incidence_hom : incidence k ≫ (operationIncidence (spectrum k)).hom = endVertex k := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (incidence k ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.symm ?_)))
    exact (vertex_edge_fst k _).trans
      (congrArg SSet.yonedaEquiv.symm (Prod.ext (ComposableArrows.ext₀ rfl) rfl))
  · refine (Category.assoc _ _ _).trans ((congrArg (incidence k ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.symm ?_)))
    refine (vertex_edge_snd k _).trans
      ((congrArg SSet.yonedaEquiv.symm ?_).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
    exact ComposableArrows.ext₀ rfl

/-- An edge as a vertex of the arrows. -/
def asArrow {K : SSet.{u + 1}} (f : SSet.stdSimplex.obj ⦋1⦌ ⟶ K) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj K :=
  MonoidalClosed.curry (fst _ _ ≫ f)

/-- An end of the arrow of an edge. -/
theorem asArrow_evalAt {K : SSet.{u + 1}} (f : SSet.stdSimplex.obj ⦋1⦌ ⟶ K)
    (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    asArrow f ≫ SSet.evalAt K i = SSet.const i ≫ f := by
  rw [SSet.evalAt, comp_lift_assoc, SSet.comp_const, Category.comp_id]
  trans lift (SSet.const i) (𝟙 _) ≫ (Δ[1] ◁ asArrow f) ≫ (ihom.ev (Δ[1] : SSet.{u + 1})).app K
  · rw [lift_whiskerLeft_assoc, Category.id_comp]
  · rw [← MonoidalClosed.uncurry_eq, asArrow, MonoidalClosed.uncurry_curry, lift_fst_assoc]

/-- The ends of the standard edge. -/
theorem const_obj₀Equiv (i : Fin 2) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
      SSet.stdSimplex.obj ⦋0⦌ ⟶ (Δ[1] : SSet.{u + 1})) =
      SSet.stdSimplex.map (SimplexCategory.δ i.rev) := by
  apply SSet.yonedaEquiv.injective
  refine SSet.stdSimplex.obj₀Equiv.injective ?_
  fin_cases i <;> rfl

/-- The triples over the vertex. -/
abbrev Triples : SSet.{u + 1} :=
  pullback (pullback.snd (base k) (arrowSource _) ≫ arrowTarget _)
    (operationIncidence (spectrum k)).hom

/-- The triple of the merging and the point of the output. -/
def triple : SSet.stdSimplex.obj ⦋0⦌ ⟶ Triples k :=
  pullback.lift
    (pullback.lift (𝟙 _) (asArrow (edge k)) (by
      rw [Category.id_comp, arrowSource_eq, asArrow_evalAt, const_obj₀Equiv]
      exact (edge_source k).symm))
    (incidence k)
    (by
      rw [pullback.lift_snd_assoc, arrowTarget_eq, asArrow_evalAt, const_obj₀Equiv, incidence_hom]
      rfl)

/-- A map equal to another up to its ends. -/
theorem comp_eqToHom_of_conj {C : Type v} [Category.{w} C] {x x' y y' : C} (m : x ⟶ y)
    (n : x' ⟶ y') (p : x = x') (q : y' = y) (r : y = y') (h : m = eqToHom p ≫ n ≫ eqToHom q) :
    m ≫ eqToHom r = eqToHom p ≫ n := by
  subst p q
  simpa using h

/-- No edge of kept operations starts at the operation and becomes the merging. -/
theorem not_exists_edge :
    ¬ ∃ E : ComposableArrows ColourOperation.{u + 1} 1, E.obj 0 = ColourLifts.operation ∧
      E ⋙ KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1} =
        ComposableArrows.mk₁ ColourLifts.mergedPart := by
  rintro ⟨E, h₀, h⟩
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective E
  obtain rfl : a = ColourLifts.operation := h₀
  have h₁ : (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}).obj b =
      ColourLifts.merged := CategoryTheory.Functor.congr_obj h 1
  refine ColourLifts.not_exists_lift_mergedPart ⟨b, g, h₁, ?_⟩
  have h₂ := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  refine (comp_eqToHom_of_conj _ _ _ _ h₁ h₂).trans ?_
  exact Category.id_comp _

/-- The edge of a vertex of the arrows. -/
def asEdge {K : SSet.{u + 1}} (a : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj K) :
    (Δ[1] : SSet.{u + 1}) ⟶ K :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry a

/-- Edges of arrows are natural. -/
theorem asEdge_map {K L : SSet.{u + 1}}
    (a : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj K) (φ : K ⟶ L) :
    asEdge (a ≫ (ihom (Δ[1] : SSet.{u + 1})).map φ) = asEdge a ≫ φ := by
  rw [asEdge, asEdge, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- The edge of the arrow of an edge. -/
theorem asEdge_asArrow {K : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ K) :
    asEdge (asArrow f) = f := by
  refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (lift_fst _ _))).trans
    (Category.id_comp f)

/-- The ends of the edge of an arrow. -/
theorem const_asEdge {K : SSet.{u + 1}}
    (a : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj K)
    (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    SSet.const i ≫ asEdge a = a ≫ SSet.evalAt K i := by
  have h : (SSet.const i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
      lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) = lift (SSet.const i) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [SSet.evalAt, comp_lift_assoc, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc,
    Category.id_comp, SSet.comp_const, Category.comp_id]

/-- The triple comes from no triple along a map from tuples with kept operations, over a vertex
that starts at the operation. -/
theorem triple_not_mem_range_of {T : SSet.{u + 1}}
    (q : T ⟶ (operationTuples (spectrum k)).left) {S : Over T}
    (j : (Over.map q).obj S ⟶ operationIncidence (spectrum k))
    (p : T ⟶ nerve ColourOperation.{u + 1})
    (hp : p ≫ nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}) =
      q ≫ (operationTuples (spectrum k)).hom ≫ fst _ _)
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ T) (hσ : σ ≫ q = base k)
    (hκ : σ ≫ p =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1})) :
    SSet.yonedaEquiv (triple k) ∉
      Set.range ((mappingFibration.triplesAlong q j σ (base k) hσ).app (op ⦋0⦌)) := by
  rintro ⟨z, hz⟩
  let ζ := SSet.yonedaEquiv.symm z
  have hz' : ζ ≫ mappingFibration.triplesAlong q j σ (base k) hσ = triple k :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hz))
  let a := ζ ≫ pullback.fst _ _ ≫ pullback.snd σ (arrowSource _)
  have ha : a ≫ (ihom (Δ[1] : SSet.{u + 1})).map q = asArrow (edge k) := by
    refine Eq.trans ?_ (((congrArg (· ≫ pullback.fst _ _ ≫ pullback.snd (base k) (arrowSource _))
      hz').trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd (base k) (arrowSource _)) (pullback.lift_fst _ _ _)).trans
          (pullback.lift_snd _ _ _)))))
    simp only [a, mappingFibration.triplesAlong, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_snd]
  have hs : a ≫ arrowSource _ = σ := by
    refine (Category.assoc _ _ _).trans ((congrArg (ζ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (pullback.fst _ _ ≫ ·) pullback.condition.symm))).trans ?_)
    refine (congrArg (ζ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp σ)
  refine not_exists_edge ⟨SSet.yonedaEquiv (asEdge a ≫ p), ?_, ?_⟩
  · have h : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ asEdge a ≫ p =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}) := by
      refine Eq.trans ?_ ((congrArg (· ≫ p) hs).trans hκ)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ?_)
      refine (congrArg (· ≫ asEdge a) (const_obj₀Equiv (0 : Fin 2)).symm).trans ?_
      exact (const_asEdge a _).trans (congrArg (a ≫ ·) (arrowSource_eq _).symm)
    have h' := (SSet.yonedaEquiv_naturality _ _).trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
    exact congrArg (fun c : ComposableArrows ColourOperation.{u + 1} 0 => c.obj 0) h'
  · have h : (asEdge a ≫ p) ≫ nerveMap (KeptOperation.toKept
          HeckeActionOperad.algebraEmbedding.{u + 1}) =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1}) := by
      refine (Category.assoc _ _ _).trans ((congrArg (asEdge a ≫ ·) hp).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ (operationTuples (spectrum k)).hom ≫ fst _ _)
        ((asEdge_map a _).symm.trans ((congrArg asEdge ha).trans (asEdge_asArrow _)))).trans ?_
      exact (pullback.lift_fst_assoc _ _ _ _).trans (SSet.yonedaEquiv_symm_comp _ _)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))

/-- The triple comes from no triple over a tuple at colours over the vertex that starts at the
operation. -/
theorem triple_not_mem_range (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ (colourTuples (spectrum k)).left)
    (hσ : σ ≫ colourTuples.toOperationTuples (spectrum k) = base k)
    (hκ : σ ≫ (colourTuples (spectrum k)).hom ≫ fst _ _ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1})) :
    SSet.yonedaEquiv (triple k) ∉
      Set.range ((mappingFibration.triplesAlong (colourTuples.toOperationTuples (spectrum k))
        (colourSupportToOperationIncidence (spectrum k)) σ (base k) hσ).app (op ⦋0⦌)) :=
  triple_not_mem_range_of k (colourTuples.toOperationTuples (spectrum k))
    (colourSupportToOperationIncidence (spectrum k)) ((colourTuples (spectrum k)).hom ≫ fst _ _)
    (by
      refine (Category.assoc _ _ _).trans (Eq.symm ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg ((colourTuples (spectrum k)).hom ≫ ·) (lift_fst _ _)) σ hσ hκ

/-- The map to two points with algebras that `f` gives. -/
def valuesMap (f : (Triples k) _⦋0⦌ → Bool) :
    (arrowsOut (operationIncidence (spectrum k))).obj (Over.mk (base k)) ⟶
      (Over.pullback (operationTuples.toAlgebras (spectrum k))).obj (isomorphicPoints k).obj :=
  Over.homMk
    (pullback.lift
      (lift ((pullback.snd _ _ ≫ (operationIncidence (spectrum k)).hom) ≫
        operationTuples.toAlgebras (spectrum k)) (ofVertices f))
      (pullback.snd _ _ ≫ (operationIncidence (spectrum k)).hom) (lift_fst _ _))
    (pullback.lift_snd _ _ _)

/-- The point with values `f`. -/
def point (f : (Triples k) _⦋0⦌ → Bool) :
    (representationPoints (spectrum k) (isomorphicPoints k)).left.obj (op ⦋0⦌) :=
  MappingSimplex.mk (base k) (valuesMap k f)

/-- Points with different values differ. -/
theorem point_injective : Function.Injective (point k) := fun f g h => by
  have e : valuesMap k f = valuesMap k g := eq_of_heq (Sigma.mk.inj h).2
  funext z
  have hq : ∀ f : (Triples k) _⦋0⦌ → Bool,
      (valuesMap k f).left ≫ pullback.fst _ _ ≫ snd _ _ = ofVertices f := fun f =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans
      (lift_snd _ _))
  have h' : ofVertices f = ofVertices g :=
    (hq f).symm.trans ((congrArg (fun q => q.left ≫ pullback.fst _ _ ≫ snd _ _) e).trans (hq g))
  have e' := congrArg (fun c : ComposableArrows (Codiscrete (ULift.{u + 1} Bool)) 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) z)
  simp only [ofVertices_app] at e'
  exact congrArg (fun c : Codiscrete (ULift.{u + 1} Bool) => c.as.down) e'

/-- The point under the operation. -/
def keptPoint (f : (Triples k) _⦋0⦌ → Bool) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶
      pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
        (representationPoints.toOperation (spectrum k) (isomorphicPoints k)) :=
  pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}))
    (SSet.yonedaEquiv.symm (point k f))
    (by
      have hb : SSet.yonedaEquiv.symm (point k f) ≫
          (representationPoints (spectrum k) (isomorphicPoints k)).hom = base k :=
        SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg _ (Equiv.apply_symm_apply _ _)))
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- The point over the vertex. -/
theorem keptPoint_hom (f : (Triples k) _⦋0⦌ → Bool) :
    keptPoint k f ≫ pullback.snd _ _ ≫
      (representationPoints (spectrum k) (isomorphicPoints k)).hom = base k := by
  rw [keptPoint, pullback.lift_snd_assoc]
  exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The operation and algebra of the points do not depend on the values. -/
theorem keptPoint_base (f g : (Triples k) _⦋0⦌ → Bool) :
    keptPoint k f ≫ lift
        (pullback.fst (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
          (representationPoints.toOperation (spectrum k) (isomorphicPoints k)))
        (pullback.snd _ _ ≫ representationPoints.toAlgebras (spectrum k) (isomorphicPoints k)) =
      keptPoint k g ≫ lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ representationPoints.toAlgebras (spectrum k) (isomorphicPoints k)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, keptPoint, pullback.lift_fst]
  · simp only [Category.assoc, lift_snd, representationPoints.toAlgebras]
    rw [reassoc_of% keptPoint_hom k f, reassoc_of% keptPoint_hom k g]

/-- The tuple at colours of the points does not depend on the values. -/
theorem keptPoint_tuple (f g : (Triples k) _⦋0⦌ → Bool) :
    keptPoint k f ≫ keptPointTuple (spectrum k) (isomorphicPoints k) =
      keptPoint k g ≫ keptPointTuple (spectrum k) (isomorphicPoints k) := by
  have hb := keptPoint_base k f g
  refine pullback.hom_ext ?_ ?_
  · simpa only [keptPointTuple, Category.assoc, pullback.lift_fst] using hb
  · refine (isPullback_nerveMap_elements_of_iso colourToFactorisation
      (operationTupleFunctor (spectrum k)) (colourTupleIso (spectrum k))).hom_ext ?_ ?_
    · simp only [keptPointTuple, Category.assoc, pullback.lift_snd, IsPullback.lift_fst]
      refine ((congrArg (keptPoint k f ≫ ·) (Category.assoc _ _ _)).trans ?_).trans
        (congrArg (keptPoint k g ≫ ·) (Category.assoc _ _ _)).symm
      have hfg := congrArg (· ≫ pullback.snd _ _)
        ((keptPoint_hom k f).trans (keptPoint_hom k g).symm)
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans (hfg.trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
    · simp only [keptPointTuple, Category.assoc, pullback.lift_snd, IsPullback.lift_snd]
      simpa only [Category.assoc] using congrArg (· ≫ reducedColourChains) hb

/-- Restriction along a map to the tuples sees only the values at triples along it. -/
theorem comap_point_of {T : SSet.{u + 1}} (q : T ⟶ (operationTuples (spectrum k)).left)
    {S : Over T} (j : (Over.map q).obj S ⟶ operationIncidence (spectrum k))
    (f g : (Triples k) _⦋0⦌ → Bool) (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ T) (hσ : σ ≫ q = base k)
    (hfg : ∀ z, f ((mappingFibration.triplesAlong q j σ (base k) hσ).app (op ⦋0⦌) z) =
      g ((mappingFibration.triplesAlong q j σ (base k) hσ).app (op ⦋0⦌) z)) :
    mappingFibration.comapSimplex q j (n := op ⦋0⦌) σ (point k f) hσ =
      mappingFibration.comapSimplex q j (n := op ⦋0⦌) σ (point k g) hσ := by
  let t := mappingFibration.triplesAlong q j σ (base k) hσ
  refine congrArg (MappingSimplex.mk σ) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    change t ≫ (valuesMap k f).left = t ≫ (valuesMap k g).left
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (t ≫ ·) (pullback.lift_fst _ _ _))).symm))
      refine (comp_lift _ _ _).trans (Eq.trans (congrArg (lift _) (hom_ext fun z => ?_))
        (comp_lift _ _ _).symm)
      refine ComposableArrows.ext₀ ?_
      refine (ofVertices_app f _).trans (Eq.trans ?_ (ofVertices_app g _).symm)
      exact congrArg (fun b => Codiscrete.mk (ULift.up b)) (hfg z)
    · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((congrArg (t ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- Restriction to the tuples at colours sees only the values at triples over them. -/
theorem comap_point (f g : (Triples k) _⦋0⦌ → Bool)
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ (colourTuples (spectrum k)).left)
    (hσ : σ ≫ colourTuples.toOperationTuples (spectrum k) = base k)
    (hfg : ∀ z, f ((mappingFibration.triplesAlong (colourTuples.toOperationTuples (spectrum k))
        (colourSupportToOperationIncidence (spectrum k)) σ (base k) hσ).app (op ⦋0⦌) z) =
      g ((mappingFibration.triplesAlong (colourTuples.toOperationTuples (spectrum k))
        (colourSupportToOperationIncidence (spectrum k)) σ (base k) hσ).app (op ⦋0⦌) z)) :
    mappingFibration.comapSimplex (colourTuples.toOperationTuples (spectrum k))
        (colourSupportToOperationIncidence (spectrum k)) (n := op ⦋0⦌) σ (point k f) hσ =
      mappingFibration.comapSimplex (colourTuples.toOperationTuples (spectrum k))
        (colourSupportToOperationIncidence (spectrum k)) (n := op ⦋0⦌) σ (point k g) hσ :=
  comap_point_of k (colourTuples.toOperationTuples (spectrum k))
    (colourSupportToOperationIncidence (spectrum k)) f g σ hσ hfg

/-- The tuples over kept operations, as tuples. -/
abbrev keptToTuples :
    pullback (colourBaseToFactorisation (k := k)) (operationTuples (spectrum k)).hom ⟶
      (operationTuples (spectrum k)).left :=
  pullback.snd (colourBaseToFactorisation (k := k)) (operationTuples (spectrum k)).hom

/-- **Two points with one image**: the map to the spectral spaces is not injective. -/
theorem not_injective_representationPointsToLocalSystemPoints :
    ¬ Function.Injective ((representationPointsToLocalSystemPoints (spectrum k)
      (isomorphicPoints k)).app (op ⦋0⦌)) := fun hinj => by
  classical
  let f : (Triples k) _⦋0⦌ → Bool := fun _ => false
  let g : (Triples k) _⦋0⦌ → Bool := fun z => decide (z = SSet.yonedaEquiv (triple k))
  suffices h : keptPoint k f ≫ representationPointsToLocalSystemPoints _ _ =
      keptPoint k g ≫ representationPointsToLocalSystemPoints _ _ by
    have e : keptPoint k f = keptPoint k g := SSet.yonedaEquiv.injective (hinj (by
      rw [← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_comp]))
    have e' := point_injective k (SSet.yonedaEquiv.symm.injective
      ((pullback.lift_snd _ _ _).symm.trans ((congrArg (· ≫ pullback.snd _ _) e).trans
        (pullback.lift_snd _ _ _))))
    have := congrFun e' (SSet.yonedaEquiv (triple k))
    simp [f, g] at this
  let b := lift
    (pullback.fst (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation (spectrum k) (isomorphicPoints k)))
    (pullback.snd _ _ ≫ representationPoints.toAlgebras (spectrum k) (isomorphicPoints k))
  let c := mappingFibration.comap (keptToTuples k) (keptIncidence (spectrum k))
    ((Over.pullback (operationTuples.toAlgebras (spectrum k))).obj (isomorphicPoints k).obj)
  have hp : (pullback.fst (colourBaseToFactorisation (k := k)) (operationTuples (spectrum k)).hom ≫
        fst _ _) ≫ nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}) =
      keptToTuples k ≫ (operationTuples (spectrum k)).hom ≫ fst _ _ := by
    refine (Category.assoc _ _ _).trans (Eq.symm ?_)
    refine (pullback.condition_assoc _).symm.trans ?_
    exact congrArg (pullback.fst (colourBaseToFactorisation (k := k))
      (operationTuples (spectrum k)).hom ≫ ·) (lift_fst _ _)
  have hL : ∀ (B : pullback
        (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
        (representationPoints.toOperation (spectrum k) (isomorphicPoints k)) ⟶
      pullback (representationPoints (spectrum k) (isomorphicPoints k)).hom (keptToTuples k)),
      B ≫ pullback.fst _ _ = pullback.snd _ _ →
      B ≫ pullback.snd _ _ ≫ pullback.fst _ _ = b →
      ∀ {W : Over (pullback (colourBaseToFactorisation (k := k))
          (operationTuples (spectrum k)).hom)} (R : _ ⟶ W) {Z : SSet.{u + 1}} (D : W.left ⟶ Z),
        ((keptPoint k f ≫ B) ≫ (c ≫ R).left) ≫ D =
          ((keptPoint k g ≫ B) ≫ (c ≫ R).left) ≫ D := by
    intro B hB₁ hB₂ W R Z D
    have h₀ : ∀ φ, (keptPoint k φ ≫ B) ≫ pullback.fst _ _ = keptPoint k φ ≫ pullback.snd _ _ :=
      fun φ => (Category.assoc _ _ _).trans (congrArg (keptPoint k φ ≫ ·) hB₁)
    have h₁ : ∀ φ, ((keptPoint k φ ≫ B) ≫ pullback.snd _ _) ≫ keptToTuples k = base k := fun φ =>
      (Category.assoc _ _ _).trans
        ((congrArg ((keptPoint k φ ≫ B) ≫ ·) pullback.condition.symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (representationPoints (spectrum k) (isomorphicPoints k)).hom)
              (h₀ φ)).trans ((Category.assoc _ _ _).trans (keptPoint_hom k φ)))))
    have h₂ : ∀ φ, ((keptPoint k φ ≫ B) ≫ pullback.snd _ _) ≫ pullback.fst _ _ =
        keptPoint k φ ≫ b := fun φ =>
      (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (keptPoint k φ ≫ ·) hB₂))
    let σ := (keptPoint k f ≫ B) ≫ pullback.snd _ _
    have hσ : σ ≫ keptToTuples k = base k := h₁ f
    have hκ : σ ≫ pullback.fst _ _ ≫ fst _ _ =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (h₂ f)).trans
        ((Category.assoc _ _ _).trans ((congrArg (keptPoint k f ≫ ·) (lift_fst _ _)).trans
          (pullback.lift_fst _ _ _))))
    have hs : ∀ φ, (keptPoint k φ ≫ B) ≫ pullback.snd _ _ = σ := fun φ =>
      pullback.hom_ext ((h₂ φ).trans ((keptPoint_base k φ f).trans (h₂ f).symm))
        ((h₁ φ).trans (h₁ f).symm)
    refine congrArg (· ≫ D) ((Category.assoc (keptPoint k f ≫ B) c.left R.left).symm.trans
      ((congrArg (· ≫ R.left) ?_).trans (Category.assoc (keptPoint k g ≫ B) c.left R.left)))
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    have hfst : ∀ φ, (pullback.fst _ _ : pullback (representationPoints (spectrum k)
        (isomorphicPoints k)).hom (keptToTuples k) ⟶ _).app
          (op ⦋0⦌) (SSet.yonedaEquiv (keptPoint k φ ≫ B)) = point k φ := fun φ =>
      (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        ((h₀ φ).trans (pullback.lift_snd _ _ _))).trans (Equiv.apply_symm_apply _ _))
    have hsnd : ∀ φ, SSet.yonedaEquiv.symm ((pullback.snd _ _ : pullback
        (representationPoints (spectrum k) (isomorphicPoints k)).hom (keptToTuples k) ⟶ _).app
          (op ⦋0⦌) (SSet.yonedaEquiv (keptPoint k φ ≫ B))) = σ := fun φ =>
      (congrArg SSet.yonedaEquiv.symm ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv (hs φ)))).trans (Equiv.symm_apply_apply _ _)
    refine (mappingFibration.comapSimplex_congr _ _ (hsnd f) (hfst f) (h' := hσ)).trans
      ((comap_point_of k (keptToTuples k) (keptIncidence (spectrum k)) f g σ hσ fun z => ?_).trans
        (mappingFibration.comapSimplex_congr _ _ (hsnd g) (hfst g) (h' := hσ)).symm)
    refine Eq.symm (decide_eq_false fun hz => triple_not_mem_range_of k (keptToTuples k)
      (keptIncidence (spectrum k)) _ hp σ hσ hκ ⟨z, hz⟩)
  refine ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans ?_
  refine (hL _ ?_ ?_ _ _).trans ?_
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- **Restricted sections have equal values at points with one image**: so a family whose values
at such points differ is no restriction. -/
theorem keep_values_eq {O O' : Type v} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{v}}
    {π' : O' ⥤ FinPtd.{v}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{v}}
    {ω : W ⟶ nerve (InfinityCat.Operation π)} {β : W ⟶ B}
    {ω' : W' ⟶ nerve (InfinityCat.Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{v})
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
    (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
    (hβ : α ≫ β = pullback.snd _ _ ≫ β') {d : SimplexCategoryᵒᵖ}
    (x : (correspondenceFamily ω β p).obj d) {K : SSet.{v}}
    (P P' : K ⟶ partPoints ω' (x.1 ⋙ Φ))
    (hfst : P ≫ pullback.fst _ _ = P' ≫ pullback.fst _ _)
    (hα : (P ≫ partPoints.toKept ι x.1) ≫ α = (P' ≫ partPoints.toKept ι x.1) ≫ α) :
    P ≫ ((correspondenceFamily.keep ι p α hω hβ).app d x).2.1 =
      P' ≫ ((correspondenceFamily.keep ι p α hω hβ).app d x).2.1 := by
  have h : P ≫ partPoints.keep ι α hω x.1 = P' ≫ partPoints.keep ι α hω x.1 := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, partPoints.keep_fst, reassoc_of% hfst]
    · simpa only [Category.assoc, partPoints.keep_snd] using hα
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.2.1) h).trans (Category.assoc _ _ _))

end LanglandsSpectral.ColourCollapse
