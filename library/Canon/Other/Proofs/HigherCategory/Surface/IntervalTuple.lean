import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.HigherCategory.Quasicategory.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.Surface.Tuple
import Canon.Other.Proofs.Category.GammaCategory

/-!
# Tuples of intervals, their algebras, and relative tensor products

An algebra on the intervals in an open interval which does not distinguish intervals inside one
another is an `E₁`-algebra. On the intervals of a closed interval it is an `E₁`-algebra with a
right and a left module, whose relative tensor product is the colimit over the ways of covering
both end points by finitely many disjoint intervals.
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial TopologicalSpace
open scoped Manifold

universe u

namespace Canon

/-- A tuple of open subsets of a part `T` of the real line is one of disjoint intervals. -/
def intervalTupleProperty (T : Set ℝ) : ObjectProperty (OpenTuple T) :=
  fun U ↦ (Pairwise fun i j ↦ Disjoint (U.member i) (U.member j)) ∧
    ∀ i, _root_.IsConnected (U.member i : Set T)

/-- The tuples of disjoint intervals open in a subset `T` of the real line, with the maps of
tuples of open subsets, given by inclusions. An interval is a connected open subset: for an open
interval a disc, for `[-1, 1]` also a half-open one or the whole. -/
abbrev IntervalTuple (T : Set ℝ) : Type := (intervalTupleProperty T).FullSubcategory

/-- The open interval `(-1, 1)`, standing for the real line.

-/
abbrev openInterval : Set ℝ := Ioo (-1) 1

/-- The closed interval `[-1, 1]`, the target of collar-gluings.

-/
abbrev closedInterval : Set ℝ := Icc (-1) 1

/-- The open interval `(-1, 1)` as an open subset of the line, standing for the line.

-/
def openIntervalOpens : Opens ℝ := ⟨openInterval, isOpen_Ioo⟩

/-- The model of a product of a `1`-dimensional manifold with corners and a line.



coordinate, the half-plane, occurs. -/
noncomputable abbrev cylinderModel :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) (ModelProd (EuclideanQuadrant 1) ℝ) :=
  (modelWithCornersEuclideanQuadrant 1).prod 𝓘(ℝ)

namespace IntervalTuple

variable {T : Set ℝ}

/-- The finite pointed set under a tuple of intervals, functorially. -/
def toGamma (T : Set ℝ) : IntervalTuple T ⥤ SegalGamma where
  obj U := U.obj.index
  map f := f.hom.1

variable {M : Type} [TopologicalSpace M]

/-- The tuple of preimages of a tuple of intervals under a map, the preimages of intervals being
finitary. -/
def preimage (f : C(M, T))
    (h : ∀ J : Opens T, _root_.IsConnected (J : Set T) → IsFinitarySurface (f ⁻¹' (J : Set T))) :
    IntervalTuple T ⥤ SurfaceTuple M where
  obj U := ⟨⟨U.obj.index, fun i ↦ ⟨f ⁻¹' (U.obj.member i : Set T),
      (U.obj.member i).isOpen.preimage f.continuous⟩⟩,
    fun i j hij ↦ Opens.coe_disjoint.1 ((Opens.coe_disjoint.2 (U.property.1 hij)).preimage f),
    fun i ↦ h _ (U.property.2 i)⟩
  map {U V} g := ObjectProperty.homMk ⟨g.hom.1,
    fun i j hij x hx ↦ g.hom.2.1 i j hij hx,
    fun i i' j hne hi hi' ↦ Opens.coe_disjoint.1
      ((Opens.coe_disjoint.2 (g.hom.2.2 i i' j hne hi hi')).preimage f)⟩

end IntervalTuple

variable {G : SegalGamma ⥤ SSet.{u}} {C : SymmetricMonoidalQuasicategory.{u}} {T : Set ℝ}

/-- A section over tuples of intervals in `T`, with values in a symmetric monoidal quasicategory,
is a locally constant algebra: inert maps go to coCartesian edges, and inclusions of single
intervals in one another which contain the same end points of `T` go to equivalences. On an open
interval these are the locally constant algebras over discs, that is `E₁`-algebras. On a closed
interval they are an `E₁`-algebra with a right module at the left end and a left one at the right
end: this is the restriction of the section to discs, open and half-open intervals; nothing is
asked at the whole interval, which is no disc.


-/
def IsIntervalAlgebra (s : NerveSection (nerveMap (IntervalTuple.toGamma T)) C.diagram) : Prop :=
  s.PreservesCocartesian (fun _ _ f ↦ SegalGamma.IsInert f) ∧
    ∀ e : ComposableArrows (IntervalTuple T) 1, e.left.obj.index.card = 1 →
      e.right.obj.index.card = 1 → SegalGamma.IsInert e.hom.hom.1 →
      (∀ i j, e.hom.hom.1.toFun i = some j → ∀ t : T, (t : ℝ) ∉ interior T →
        (t ∈ e.left.obj.member i ↔ t ∈ e.right.obj.member j)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))

/-- A tuple of intervals of the closed interval which covers both end points, no member being the
whole. -/
def barTupleProperty : ObjectProperty (IntervalTuple closedInterval) :=
  fun U ↦ (∀ i, (U.obj.member i : Set closedInterval) ≠ univ) ∧
    ∀ t : closedInterval, (t : ℝ) = -1 ∨ (t : ℝ) = 1 → ∃ i, t ∈ U.obj.member i

/-- The index of the two-sided bar construction: tuples of intervals of the closed interval, the
first and the last at its end points, and the inclusions which forget no interval.


-/
structure BarTuple where
  /-- The tuple. -/
  tuple : IntervalTuple closedInterval
  property : barTupleProperty tuple

namespace BarTuple

/-- A map of tuples which forgets no member. -/
def IsActive {U V : IntervalTuple T} (f : U ⟶ V) : Prop :=
  ∀ i, f.hom.1.toFun i ≠ none

instance : Category BarTuple where
  Hom U V := {f : U.tuple ⟶ V.tuple // IsActive f}
  id U := ⟨𝟙 U.tuple, fun _ ↦ Option.some_ne_none _⟩
  comp f g := ⟨f.1 ≫ g.1, fun i h ↦ by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (f.2 i)
    exact g.2 j (by
      have h' : (f.1.hom.1.toFun i).bind g.1.hom.1.toFun = none := h
      rwa [hj] at h')⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The underlying tuple, functorially. -/
def forget : BarTuple ⥤ IntervalTuple closedInterval where
  obj U := U.tuple
  map f := f.1

/-- The closed interval as the tuple of one member. -/
def whole : IntervalTuple closedInterval :=
  ⟨⟨SegalGamma.mk 1, fun _ ↦ ⊤⟩, fun _ _ h ↦ absurd (Subsingleton.elim (α := Fin 1) _ _) h,
    fun _ ↦ by
      have : ConnectedSpace closedInterval :=
        Subtype.connectedSpace (isConnected_Icc (by norm_num))
      simp [_root_.IsConnected, isPreconnected_univ]⟩

/-- The inclusion of a tuple into the whole interval. -/
def toWhole (U : IntervalTuple closedInterval) : U ⟶ whole :=
  ObjectProperty.homMk ⟨SegalGamma.sumMap U.obj.index.card, fun _ _ _ ↦ le_top,
    fun _ _ _ hne _ _ ↦ U.property.1 hne⟩

theorem toGamma_comp_sumMap {U V : IntervalTuple T} (f : U ⟶ V) (hf : IsActive f) :
    f.hom.1 ≫ SegalGamma.sumMap V.obj.index.card = SegalGamma.sumMap U.obj.index.card := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show (f.hom.1.toFun i).bind (fun _ ↦ some 0) = some 0
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  rw [hj]
  rfl

theorem isActive_comp {U V W : IntervalTuple T} {f : U ⟶ V} {g : V ⟶ W} (hf : IsActive f)
    (hg : IsActive g) : IsActive (f ≫ g) := fun i h ↦ by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  have h' : (f.hom.1.toFun i).bind g.hom.1.toFun = none := h
  rw [hj] at h'
  exact hg j h'

theorem isActive_id (U : IntervalTuple T) : IsActive (𝟙 U) := fun _ ↦ Option.some_ne_none _

/-- The bar index with the whole interval as cone point, as a functor from its cylinder. -/
def cylinder : Fin 2 × BarTuple ⥤ IntervalTuple closedInterval :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun U ↦ toWhole U.tuple
       naturality := fun U V f ↦ ObjectProperty.hom_ext _ (Subtype.ext
         ((toGamma_comp_sumMap f.1 f.2).trans (Category.comp_id _).symm)) } :
      forget ⟶ (Functor.const BarTuple).obj whole))

/-- The folds of the tuples under the cylinder to one point. -/
def fold : cylinder ⋙ IntervalTuple.toGamma closedInterval ⟶
    (Functor.const _).obj (SegalGamma.mk 1) where
  app X := SegalGamma.sumMap (cylinder.obj X).obj.index.card
  naturality X Y f := by
    refine (toGamma_comp_sumMap (cylinder.map f) ?_).trans (Category.comp_id _).symm
    obtain ⟨a, U⟩ := X
    obtain ⟨b, V⟩ := Y
    obtain ⟨h, g⟩ := f
    refine isActive_comp ?_ ?_
    · fin_cases a <;> fin_cases b
      · exact isActive_id _
      · exact fun _ ↦ Option.some_ne_none _
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom h) (by decide)
      · exact isActive_id _
    · fin_cases b
      · exact g.2
      · exact isActive_id _

end BarTuple

/-- The bar construction of a section over tuples of intervals of the closed interval, with its
map to the value at the whole interval: a map from the prism on the nerve of the bar index to the
underlying simplicial set, given by pushing forward along the folds. -/
def intervalBarMap (s : NerveSection (nerveMap (IntervalTuple.toGamma closedInterval)) G) :
    SSet.uliftFunctor.{u, 0}.obj (nerve BarTuple) ⊗ Δ[1] ⟶ G.obj (SegalGamma.mk 1) :=
  nerveCylinder _ ≫
    NerveSection.pushforwardNerve (G := BarTuple.cylinder ⋙ IntervalTuple.toGamma closedInterval)
      (s.pullback (nerveMap BarTuple.cylinder)) BarTuple.fold

/-- The value of a section at the whole closed interval. -/
def intervalWholeValue (s : NerveSection (nerveMap (IntervalTuple.toGamma closedInterval)) G) :
    (G.obj (SegalGamma.mk 1)) _⦋0⦌ :=
  s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ BarTuple.whole)

/-- The bar construction of a section has the value at the whole interval as colimit, through
the inclusions. -/
def IsIntervalBarColimit (s : NerveSection (nerveMap (IntervalTuple.toGamma closedInterval)) G) :
    Prop :=
  ∃ H : SSet.Homotopy (SSet.ι₀ ≫ intervalBarMap s) (SSet.const (intervalWholeValue s)),
    H.h = intervalBarMap s ∧ SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H)

/-- The value at the whole closed interval is the relative tensor product, over the algebra on the
inner intervals, of the right module at the left end and the left module at the right end: the
section is an algebra with two modules, whose two-sided bar construction has that value as colimit
through the inclusions. As every inclusion is compatible with that of the empty set, this is an
equivalence under the unit.


-/
def IsRelativeTensorProduct
    (s : NerveSection (nerveMap (IntervalTuple.toGamma closedInterval)) C.diagram) : Prop :=
  IsIntervalAlgebra s ∧ IsIntervalBarColimit s

end Canon
