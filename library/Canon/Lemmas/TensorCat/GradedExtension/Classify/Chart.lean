/-
Charts of graded extensions over the data of simplicial maps.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.NerveData
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Charts of an extension

A chart of an extension `E` over data `D` on a category `J` whose morphisms have degrees in the
group is, for each morphism, an identification of its bimodule category with the component of
that degree, with comparisons for the composites whose associativity isomorphisms are those of
`D`.  Bimodule functors with comparisons define such data.

* `TensorCat.GradedExtension.Chart E deg D`: the charts.
* `TensorCat.GradedExtension.Comparisons`, `TensorCat.GradedExtension.Comparisons.data`: the data
  defined by comparisons, with its chart.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w t v' u'

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G) {J : Type u'} [Category.{v'} J] (deg : ∀ {a b : J}, (a ⟶ b) → G)

set_option linter.checkUnivs false in
/-- Identifications of bimodule categories on the morphisms with the components of their degrees,
composites on the commutative triangles, and comparisons of these with the tensor product. -/
structure Comparisons where
  /-- The category on a morphism. -/
  obj {a b : J} (f : a ⟶ b) : (brauerPicardClass k C).Obj
  /-- Its identification with the component. -/
  map {a b : J} (f : a ⟶ b) : (brauerPicardClass k C).toBimod (obj f) ⟶ E.toBimod
  /-- It is full. -/
  full {a b : J} (f : a ⟶ b) : (intoTotal (map f)).Full
  /-- It is faithful. -/
  faithful {a b : J} (f : a ⟶ b) : (intoTotal (map f)).Faithful
  /-- Its image is the component. -/
  essImage {a b : J} (f : a ⟶ b) (x : E.total.carrier) :
    E.grading.component (deg f) x ↔ (intoTotal (map f)).essImage x
  /-- The composite on a triangle. -/
  comp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    FinBimodCat.Composite ((brauerPicardClass k C).toBimod (obj f))
      ((brauerPicardClass k C).toBimod (obj g)) ((brauerPicardClass k C).toBimod (obj h))
  /-- Its comparison with the tensor product. -/
  cmp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    Comparison (comp p) (map f) (map g) (map h)

namespace Comparisons

variable {E} {deg} (K : E.Comparisons deg)

instance {a b : J} (f : a ⟶ b) : (intoTotal (K.map f)).Full := K.full f

instance {a b : J} (f : a ⟶ b) : (intoTotal (K.map f)).Faithful := K.faithful f

theorem map_mem {a b : J} (f : a ⟶ b) (x : ((brauerPicardClass k C).toBimod (K.obj f)).carrier) :
    E.grading.component (deg f) ((intoTotal (K.map f)).obj x) :=
  (K.essImage f _).2 (Functor.obj_mem_essImage _ x)

/-- The associativity isomorphism given by the comparisons on a chain of three morphisms. -/
abbrev assocIso {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
    {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) :
    BimodClass.AssocIso (K.comp p) (K.comp p') (K.comp q) (K.comp q') :=
  Comparison.assocIso (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q')

/-- The data of composites and associativity isomorphisms given by comparisons. -/
def data : (brauerPicardClass k C).NerveData J where
  obj f := K.obj f
  comp p := K.comp p
  isComposite _ := trivial
  assoc p q p' q' := K.assocIso p q p' q'
  pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₀ u v r s :=
    Comparison.assocIso_pentagon (K.cmp p₁) (K.cmp p₂) (K.cmp p₃) (K.cmp p₄) (K.cmp p₅)
      (K.cmp p₆) (K.cmp p₇) (K.cmp p₈) (K.cmp p₉) (K.cmp p₀) u v r s

end Comparisons

set_option linter.checkUnivs false in
/-- A chart of an extension over data: comparisons whose categories, composites and associativity
isomorphisms are those of the data. -/
structure Chart (D : (brauerPicardClass k C).NerveData J) where
  /-- The identification of a category with the component. -/
  map {a b : J} (f : a ⟶ b) : (brauerPicardClass k C).toBimod (D.obj f) ⟶ E.toBimod
  /-- It is full. -/
  full {a b : J} (f : a ⟶ b) : (intoTotal (map f)).Full
  /-- It is faithful. -/
  faithful {a b : J} (f : a ⟶ b) : (intoTotal (map f)).Faithful
  /-- Its image is the component. -/
  essImage {a b : J} (f : a ⟶ b) (x : E.total.carrier) :
    E.grading.component (deg f) x ↔ (intoTotal (map f)).essImage x
  /-- The comparison with the tensor product. -/
  cmp {a b c : J} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (p : f ≫ g = h) :
    Comparison (D.comp p) (map f) (map g) (map h)
  /-- The associativity isomorphisms are those of the data. -/
  assoc_eq {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
    {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) :
    haveI := full m; haveI := faithful m
    Comparison.assocIso (cmp p) (cmp p') (cmp q) (cmp q') = D.assoc p q p' q'

namespace Chart

variable {E} {deg} {D : (brauerPicardClass k C).NerveData J} (K : E.Chart deg D)

instance {a b : J} (f : a ⟶ b) : (intoTotal (K.map f)).Full := K.full f

instance {a b : J} (f : a ⟶ b) : (intoTotal (K.map f)).Faithful := K.faithful f

theorem assocMap_eq {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d}
    {m : a ⟶ d} (p : f ≫ g = fg) (q : g ≫ l = gl) (p' : fg ≫ l = m) (q' : f ≫ gl = m) (u v x) :
    Comparison.assocMap (K.cmp p) (K.cmp p') (K.cmp q) (K.cmp q') u v x =
      (D.assoc p q p' q').iso u v x :=
  congrArg (fun α => α.iso u v x) (K.assoc_eq p q p' q')

end Chart

variable {E} {deg} in
/-- The chart over the data given by comparisons. -/
def Comparisons.chart (K : E.Comparisons deg) :
    Chart (J := J) E deg K.data where
  map f := K.map f
  full f := K.full f
  faithful f := K.faithful f
  essImage f := K.essImage f
  cmp p := K.cmp p
  assoc_eq _ _ _ _ := rfl

end GradedExtension

end TensorCat

end
