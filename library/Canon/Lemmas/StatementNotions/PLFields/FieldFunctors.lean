/-
Systems of fields as functors with boundary, union, gluing and product maps.
-/
import Canon.StatementNotions.PLFields
import Canon.Lemmas.StatementNotions.PLFields.TransverseCuts
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.PFun

/-!
# The functors of fields

An `n`-dimensional system of fields as Morrison and Walker describe it: functors `𝒞_k`, for `k ≤ n`,
from the compact piecewise-linear `k`-manifolds and their homeomorphisms to sets, with maps for
boundaries, disjoint unions, gluings and pinched products.

## Main definitions

* `PLBlob.FieldMaps`: the functors and the maps.
* `PLBlob.FieldMaps.Restricts F f x z`: by these maps, `x` pulls back along `f` to `z`.
* `PLBlob.FieldFunctors n`: the functors and maps that satisfy the laws.
-/

open CategoryTheory Set Topology
open scoped Manifold

noncomputable section

namespace PLBlob

namespace Manifold

/-- The groupoid `ℳ_k` of compact piecewise-linear `k`-manifolds and their homeomorphisms.

See more: morrison-walker-blob-complex p.14 -/
instance groupoid (k : ℕ) : Groupoid (Manifold k) where
  Hom := Homeo
  id X := .refl X.carrier
  comp e f := e.trans f
  inv e := e.symm
  inv_comp e := PLHomeo.ext fun x => e.apply_symm_apply x
  comp_inv e := PLHomeo.ext fun x => e.symm_apply_apply x

/-- The boundary, as a functor. -/
def boundaryFunctor (k : ℕ) : Manifold (k + 1) ⥤ Manifold k where
  obj := boundary
  map e := Homeo.boundary e

end Manifold

variable {n k : ℕ}

/-- The **sets of fields** and the maps between them: functors to sets from the groupoids of compact
piecewise-linear manifolds, with boundary values, disjoint unions, gluings and product fields.

See more: morrison-walker-blob-complex p.14 ; morrison-walker-blob-complex p.15 ; morrison-walker-blob-complex p.56
Convention: the symmetric monoidal category `𝒮` is that of sets. -/
structure FieldMaps where
  /-- The functors `𝒞_k`. -/
  fields (k : ℕ) : Manifold k ⥤ Type
  /-- Boundary values. -/
  boundary (k : ℕ) : fields (k + 1) ⟶ Manifold.boundaryFunctor k ⋙ fields k
  /-- Fields on a disjoint union are pairs of fields. -/
  sum {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j) :
    (fields k).obj Z ≃ (fields k).obj X × (fields k).obj Y
  /-- Gluing, of the fields that restrict to the same field on the two copies of the seam. -/
  glue {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) :
    (fields (k + 1)).obj X →. (fields (k + 1)).obj W
  /-- Product fields along a pinched product, of the fields that have one. -/
  product {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} (hπ : IsProduct π) :
    (fields k).obj Y →. (fields l).obj E

namespace FieldMaps

variable (F : FieldMaps)

/-- The fields on a manifold. -/
abbrev Field (X : Manifold k) : Type := (F.fields k).obj X

/-- The action of a homeomorphism on fields. -/
def map {X Y : Manifold k} (e : X.Homeo Y) : F.Field X → F.Field Y := (F.fields k).map e

/-- The boundary value of a field. -/
def bd {X : Manifold (k + 1)} : F.Field X → F.Field X.boundary := (F.boundary k).app X

/-- The field `x` on `X` **pulls back** along `f : Z → X` to the field `z`, as far as the maps
between fields tell: they give pull-backs, which can be composed and cancelled, and which are found
on the summands of a disjoint union and before a gluing.  As in the source, a piece of `X` is a
subset of `X`, and the part outside a blob need not be a manifold: so whether two fields agree on a
piece does not depend on the manifold that is mapped onto it.

See more: morrison-walker-blob-complex p.52 ; morrison-walker-blob-complex p.20 ; morrison-walker-blob-complex p.22 -/
inductive Restricts : ∀ {k l : ℕ} {Z : Manifold l} {X : Manifold k},
    (Z → X) → F.Field X → F.Field Z → Prop
  | map {k : ℕ} {X Y : Manifold k} (e : X.Homeo Y) (x : F.Field X) : Restricts e (F.map e x) x
  | boundary {k : ℕ} {X : Manifold (k + 1)} (x : F.Field X) : Restricts X.incl x (F.bd x)
  | left {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
      (z : F.Field Z) : Restricts i z (F.sum h z).1
  | right {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
      (z : F.Field Z) : Restricts j z (F.sum h z).2
  | glue {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {x : F.Field X} {w : F.Field W} :
      w ∈ F.glue g x → Restricts g.proj w x
  | product {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} (hπ : IsProduct π)
      {y : F.Field Y} {x : F.Field E} : x ∈ F.product hπ y → Restricts π y x
  | comp {k l m : ℕ} {W : Manifold m} {Z : Manifold l} {X : Manifold k} {f : Z → X} {g : W → Z}
      {x : F.Field X} {z : F.Field Z} {w : F.Field W} :
      Restricts f x z → Restricts g z w → Restricts (f ∘ g) x w
  | of_comp {k l m : ℕ} {W : Manifold m} {Z : Manifold l} {X : Manifold k} {f : Z → X} {g : W → Z}
      {x : F.Field X} {z : F.Field Z} {w : F.Field W} :
      IsPL g → Restricts f x z → Restricts (f ∘ g) x w → Restricts g z w
  | of_sum {k l : ℕ} {X Y Z : Manifold k} {W : Manifold l} {i : X → Z} {j : Y → Z} {f : Z → W}
      {w : F.Field W} {x : F.Field X} {y : F.Field Y} {z : F.Field Z} (h : Manifold.IsSum i j) :
      Restricts i z x → Restricts j z y → Restricts (f ∘ i) w x → Restricts (f ∘ j) w y →
        Restricts f w z
  | of_glue {k l : ℕ} {X W : Manifold (k + 1)} {V : Manifold l} (g : Gluing X W) {f : W → V}
      {v : F.Field V} {w : F.Field W} {x : F.Field X} :
      Restricts g.proj w x → Restricts (f ∘ g.proj) v x → Restricts f v w
  | of_range {k : ℕ} {Z W X : Manifold k} {f : Z → X} {g : W → X} {x x' : F.Field X}
      {z : F.Field Z} {w : F.Field W} : InjOn f Z.rimᶜ → range f = range g → Restricts g x w →
        Restricts g x' w → Restricts f x z → Restricts f x' z

/-- A **collar map** takes the field `x` to `x'`: the restriction `y` of `x` to the base of a collar
has a product field on the collar, and `x'` is `x` glued to it, carried to `M` by a collaring
homeomorphism.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.57 -/
def IsCollarImage {M : Manifold (k + 1)} (x x' : F.Field M) : Prop :=
  ∃ (C : CollaringHomeo M) (y : _) (e : _), F.Restricts (M.incl ∘ C.base) x y ∧
    e ∈ F.product C.isProduct_proj y ∧ x' ∈ F.glue C.glue ((F.sum C.isSum).symm (x, e))

/-- **Extended isotopy** of fields: the equivalence relation that is generated by the homeomorphisms
isotopic to the identity relative to the boundary and the collar maps.

See more: morrison-walker-blob-complex p.16 ; morrison-walker-blob-complex p.57 -/
def ExtendedIsotopic {M : Manifold (k + 1)} : F.Field M → F.Field M → Prop :=
  Relation.EqvGen fun x x' =>
    (∃ e : M.Homeo M, IsIsotopicToId e ∧ F.map e x = x') ∨ F.IsCollarImage x x'

end FieldMaps

/-- An **`n`-dimensional system of fields**, given by functors `𝒞_k` and the maps between them.

The maps are compatible (`restricts_unique`): a field that is pulled back in two ways along the same
map, directly, through larger pieces or piece by piece, gives one field.  So all squares of the
source commute, and gluing is strictly associative: `PLBlob.FieldFunctors.eq_of_isGlued`.

The source's list on pp.14–15 reads here as follows.  Boundary restrictions, a natural
transformation: `boundary`.  Disjoint unions: `sum`.  Gluing, without and with corners: `glue`, an
injective map on the fields that restrict to the same field on both copies of the seam
(`dom_glue_iff`), which is surjective up to isotopy and collaring (`exists_extendedIsotopic`; if
there are no corners, then for all fields: `PLBlob.FieldFunctors.exists_glue_without_corners`).
Splittings: `exists_stringLocus`.  Product fields: `product`.

The source's two examples are of this kind: continuous maps to a space
(`PLBlob.exists_fieldFunctors_continuousMaps`) and, in dimension one, labelled cell complexes
(`PLBlob.exists_fieldFunctors_cells`).

See more: morrison-walker-blob-complex p.14 ; morrison-walker-blob-complex p.15 ; morrison-walker-blob-complex p.53 ; morrison-walker-blob-complex p.56 ; morrison-walker-blob-complex p.58
Convention: there are no fields above dimension `n`. -/
structure FieldFunctors (n : ℕ) extends FieldMaps where
  isEmpty_field {k : ℕ} (X : Manifold k) : n < k → IsEmpty (toFieldMaps.Field X)
  /-- The empty manifold has a field, and by the law for disjoint unions only one. -/
  nonempty_field {k : ℕ} (X : Manifold k) : k ≤ n → IsEmpty X → Nonempty (toFieldMaps.Field X)
  /-- All maps are compatible: a field has only one pull-back along a map. -/
  restricts_unique {k l : ℕ} {Z : Manifold l} {X : Manifold k} {f : Z → X} {x z z'} :
    toFieldMaps.Restricts f x z → toFieldMaps.Restricts f x z' → z = z'
  /-- The fields that can be glued are those that restrict to the same field on both copies of the
  seam. -/
  dom_glue_iff {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {x} : (glue g x).Dom ↔
    ∃ y, toFieldMaps.Restricts (X.incl ∘ g.fst) x y ∧ toFieldMaps.Restricts (X.incl ∘ g.snd) x y
  /-- A field that pulls back to `x` before a gluing is glued from `x`. -/
  mem_glue {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {w x} :
    toFieldMaps.Restricts g.proj w x → w ∈ glue g x
  /-- The boundary value of a glued field only depends on that of the field that is glued. -/
  bd_eq_of_mem_glue {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {w w' x x'} : w ∈ glue g x →
    w' ∈ glue g x' → toFieldMaps.bd x = toFieldMaps.bd x' → toFieldMaps.bd w = toFieldMaps.bd w'
  /-- Gluing is surjective up to extended isotopy, for fields whose boundary value splits: it pulls
  back to the closure `R` of the rest of the boundary. -/
  exists_extendedIsotopic {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) (w)
    (R : Manifold k) (r : R → X.boundary) : IsPL r → Function.Injective r →
      range r = closure (range g.fst ∪ range g.snd)ᶜ →
        (∃ c, toFieldMaps.Restricts (g.proj ∘ X.incl ∘ r) w c) →
          ∃ x, ∃ w' ∈ glue g x, toFieldMaps.ExtendedIsotopic w w'
  /-- The map `product` is defined wherever the pull-back along the pinched product is. -/
  mem_product {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} (hπ : IsProduct π) {y x} :
    toFieldMaps.Restricts π y x → x ∈ product hπ y
  /-- All fields on `Y` have product fields on `Y × I`, pinched nowhere or over the whole boundary
  of `Y`: the function `h` shows that `E` lies in `Y × ℝ`. -/
  exists_mem_product {k : ℕ} {Y : Manifold k} {E : Manifold (k + 1)} {π : E → Y} {h : E → ℝ}
    (hπ : IsProduct π) : k < n → PL.IsPLMap 𝓘(ℝ, ℝ) h → (∀ y, InjOn h (π ⁻¹' {y})) →
      (∀ y ∈ Y.rim, (π ⁻¹' {y}).Nontrivial) ∨ (∀ y ∈ Y.rim, (π ⁻¹' {y}).Subsingleton) →
        ∀ y, ∃ x, x ∈ product hπ y
  /-- Splittings: every field has a **string locus**, an embedded cell complex `K` such that the
  field splits along all cuts that are transverse to `K`. -/
  exists_stringLocus {k : ℕ} {W : Manifold (k + 1)} (w : toFieldMaps.Field W) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin W.ambientDim → ℝ), K.faces.Finite ∧
      K.space ⊆ W.carrier ∧ ∀ {X : Manifold (k + 1)} (g : Gluing X W),
        IsTransverse W.carrier ((↑) '' g.cut) {C | ∃ s ∈ K.faces, convexHull ℝ ↑s = C} →
          ∃ x, w ∈ glue g x

end PLBlob

end
