/-
A simplicial monoid is the fibre of its bar construction.
-/
import Canon.Lemmas.HigherCat.ShearEquivalence
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Cartesian
import Canon.Lemmas.StatementNotions.WittDelooping.Bar

/-!
# A simplicial monoid is the fibre of its bar construction

Let `N` be a simplicial monoid in which the right translations by vertices are weak equivalences.
Then `N` is the homotopy fibre of the map from the space of paths, which is contractible, to the
classifying space.  A string of paths is a string in the monoid together with the element at its
last object, and its restrictions change this element by right translations.

## Main definitions

* `StatementNotions.toPaths`: the inclusion of the monoid into the space of paths.
* `StatementNotions.monoidClassifyingSpaceBase`: the vertex of the classifying space.

## Main results

* `StatementNotions.isHomotopyPullback_monoidPaths`: the monoid is the homotopy fibre.
* `StatementNotions.isWeakEquivalence_toUnit_monoidPaths`: the space of paths is contractible.
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram.Bisimplicial AdditionalLemmas.PBordSegal CobordismSingularities.Pullback
open Published2.SharpMap (IsSharp isPullback_whiskerRight isWeakEquivalence_baseChange_iff)

namespace StatementNotions

/-- A map of products over a map `f` of the first factors is a homotopy fibre product if it is a
weak equivalence of the second factors at every vertex. -/
theorem isHomotopyPullback_lift_fst {A B K L : SSet.{u}} (f : A ⟶ B) (h : A ⊗ K ⟶ L)
    (H : ∀ a : A _⦋0⦌, IsWeakEquivalence (lift (SSet.const a) (𝟙 K) ≫ h)) :
    IsHomotopyPullback (lift (fst A K ≫ f) h) (fst A K) (fst B L) f := by
  have hs : IsSharp (fst B L) := fun _ A w hw => (isWeakEquivalence_baseChange_iff w
    (isPullback_whiskerRight A.hom L) (isPullback_whiskerRight w.left L)).2 (hw.tensor_right L)
  have sq := (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_isSharp hs (isPullback_whiskerRight f L).flip)
  have hid (Z : SSet.{u}) := isWeakEquivalence_id Z
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_lift_fst h H) (hid _)
    (hid _) (hid _) ((Category.comp_id _).trans (lift_whiskerRight _ _ _).symm) (by simp) (by simp)
    (by simp) (by simp) sq.1).2 sq

section Monoid

variable {M : Type u} [Monoid M]

/-- Functors to the category over the vertex of a monoid agree if their morphisms and their objects
do, as elements of the monoid. -/
theorem functor_ext_over {J : Type w} [Category.{v} J] {x y : J ⥤ Over (SingleObj.star M)}
    (h : x ⋙ Over.forget _ = y ⋙ Over.forget _)
    (h' : ∀ j, id (α := M) (x.obj j).hom = (y.obj j).hom) : x = y := by
  obtain ⟨o, m, _, _⟩ := x
  obtain ⟨o', m', _, _⟩ := y
  obtain rfl : o = o' := funext fun j => congrArg (Over.mk (Y := SingleObj.star M)) (h' j)
  congr 2
  funext i j f
  exact Over.OverMorphism.ext (eq_of_heq (Functor.hcongr_hom h f))

variable (M) in
/-- A string of paths in a monoid is a string in the monoid with the element at its last object. -/
def splitPath (n : ℕ) : ComposableArrows (Over (SingleObj.star M)) n ≃
    ComposableArrows (SingleObj M) n × M where
  toFun x := (x ⋙ Over.forget _, (x.obj (Fin.last n)).hom)
  invFun s := Over.lift s.1
    { app := fun i => s.1.map (homOfLE i.le_last) ≫ s.2
      naturality := fun _ _ f => ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s.2) (s.1.map_comp f _).symm)).trans (Category.comp_id _).symm }
  left_inv x := functor_ext_over rfl fun j => Over.w (x.map (homOfLE j.le_last))
  right_inv s := Prod.ext rfl ((congrArg (· ≫ _) (s.1.map_id _)).trans
    (Category.id_comp (X := SingleObj.star M) (Y := SingleObj.star M) s.2))

end Monoid

variable (N : SimplexCategoryᵒᵖ ⥤ MonCat.{u})

/-- The strings in a simplicial monoid, as a simplicial space. -/
abbrev monoidStrings : SimplexCategoryᵒᵖ ⥤ SSet.{u} := (N ⋙ monoidClassifyingSpace).flip

/-- The strings of paths in a simplicial monoid, as a simplicial space. -/
abbrev pathStrings : SimplexCategoryᵒᵖ ⥤ SSet.{u} := (N ⋙ monoidPaths).flip

/-- The string below a string of paths. -/
def pathStrings.start : pathStrings N ⟶ monoidStrings N where
  app a := { app := fun q => (monoidPaths.start.app (N.obj q)).app a }

/-- Strings of paths are strings with an element of the monoid. -/
def splitPaths (a : SimplexCategoryᵒᵖ) :
    (pathStrings N).obj a ⟶ (monoidStrings N).obj a ⊗ (N ⋙ forget MonCat : SSet.{u}) where
  app q := ↾splitPath (N.obj q) a.unop.len

instance (a : SimplexCategoryᵒᵖ) : IsIso (splitPaths N a) :=
  have : ∀ q, IsIso ((splitPaths N a).app q) := fun q =>
    (isIso_iff_bijective _).2 (splitPath (N.obj q) a.unop.len).bijective
  NatIso.isIso_of_isIso_app _

/-- The elements at the last objects of the restrictions of strings of paths. -/
def lastElement {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) :
    (monoidStrings N).obj a ⊗ (N ⋙ forget MonCat : SSet.{u}) ⟶ N ⋙ forget MonCat where
  app q := ↾fun x => (show N.obj q from x.2) *
    show N.obj q from (show ComposableArrows (SingleObj (N.obj q)) a.unop.len from x.1).map
      (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))
  naturality q q' φ := by
    ext x
    exact (map_mul (N.map φ).hom (show N.obj q from x.2) _).symm

/-- Restrictions of strings of paths, in terms of strings and elements. -/
theorem map_splitPaths {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) :
    (pathStrings N).map θ ≫ splitPaths N b =
      splitPaths N a ≫ lift (fst _ _ ≫ (monoidStrings N).map θ) (lastElement N θ) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by rfl) ?_
  ext q x
  exact (Over.w ((show ComposableArrows (Over (SingleObj.star (N.obj q))) a.unop.len from x).map
    (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _)))))).symm

/-- An element of a simplicial monoid is a constant string of paths. -/
def constantPaths (a : SimplexCategoryᵒᵖ) :
    (N ⋙ forget MonCat : SSet.{u}) ⟶ (pathStrings N).obj a where
  app n := ↾fun m : N.obj n =>
    ((Functor.const _).obj (Over.mk (Y := SingleObj.star (N.obj n)) m) : ComposableArrows _ _)
  naturality n n' θ := by
    ext m
    exact functor_ext_over (Functor.hext (fun _ => rfl) fun i j f =>
      heq_of_eq (map_one (N.map θ).hom).symm) fun j => rfl

/-- The constant string in a simplicial monoid. -/
def constantStrings (a : SimplexCategoryᵒᵖ) : 𝟙_ SSet.{u} ⟶ (monoidStrings N).obj a where
  app n := ↾fun _ => ((Functor.const _).obj (SingleObj.star (N.obj n)) : ComposableArrows _ _)
  naturality n n' θ := by
    ext m
    exact Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (map_one (N.map θ).hom).symm

/-- The inclusion of a simplicial monoid into its space of paths, as the fibre over the vertex of
its classifying space. -/
def toPaths : (N ⋙ forget MonCat : SSet.{u}) ⟶ diag.obj (N ⋙ monoidPaths) where
  app n := (constantPaths N n).app n
  naturality _ n θ := (constantPaths N n).naturality θ

/-- The vertex of the classifying space of a simplicial monoid. -/
def monoidClassifyingSpaceBase : 𝟙_ SSet.{u} ⟶ diag.obj (N ⋙ monoidClassifyingSpace) where
  app n := (constantStrings N n).app n
  naturality _ n θ := (constantStrings N n).naturality θ

/-- **The space of paths of a simplicial monoid is contractible.** -/
theorem isWeakEquivalence_toUnit_monoidPaths :
    IsWeakEquivalence (toUnit (diag.obj (N ⋙ monoidPaths))) :=
  isWeakEquivalence_diag_map (W := N ⋙ monoidPaths) (Z := (Functor.const _).obj (𝟙_ SSet.{u}))
    { app := fun n => toUnit _ } fun n =>
      isWeakEquivalence_toUnit_nerve (C := Over (SingleObj.star (N.obj n))) Over.mkIdTerminal

/-- **A simplicial monoid is the homotopy fibre of its bar construction**, if its right translations
by vertices are weak equivalences. -/
theorem isHomotopyPullback_monoidPaths (hN : ∀ a, IsWeakEquivalence (mulRight N a)) :
    IsHomotopyPullback (toPaths N) (toUnit _) (diag.map (Functor.whiskerLeft N monoidPaths.start))
      (monoidClassifyingSpaceBase N) := by
  have hid (Z : SSet.{u}) := isWeakEquivalence_id Z
  have key := isHomotopyPullback_vertexToDiag (pathStrings.start N) fun {a b} θ => by
    have h := isHomotopyPullback_lift_fst ((monoidStrings N).map θ) (lastElement N θ) fun s => hN
      ((show ComposableArrows (SingleObj (N.obj (op ⦋0⦌))) a.unop.len from s).map
        (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _)))))
    exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso (splitPaths N a))
      (isWeakEquivalence_of_isIso (splitPaths N b)) (hid _) (hid _) (map_splitPaths N θ) (by rfl)
      (by rfl) (by rfl) ((pathStrings.start N).naturality θ) h.1).2 h
  -- strings of length zero are elements of the monoid, and their strings are constant
  have h₁ n : IsIso ((constantPaths N (op ⦋0⦌)).app n) := (isIso_iff_bijective _).2
    ⟨fun m m' h => congrArg (fun x : ComposableArrows (Over (SingleObj.star (N.obj n))) 0 =>
      show N.obj n from (x.obj 0).hom) h, fun x => ⟨((show ComposableArrows
        (Over (SingleObj.star (N.obj n))) 0 from x).obj 0).hom, ComposableArrows.ext₀ rfl⟩⟩
  have h₂ n : IsIso ((constantStrings N (op ⦋0⦌)).app n) := (isIso_iff_bijective _).2
    ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, ComposableArrows.ext₀ rfl⟩⟩
  have := NatIso.isIso_of_isIso_app (constantPaths N (op ⦋0⦌))
  have := NatIso.isIso_of_isIso_app (constantStrings N (op ⦋0⦌))
  -- the diagonal does not depend on the order of the two directions
  let flip (W : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : diag.obj W ≅ diag.obj W.flip :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans
      (((W.map f).naturality f).symm.trans (Category.id_comp _).symm)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence
    (isWeakEquivalence_of_isIso (constantPaths N (op ⦋0⦌)))
    (isWeakEquivalence_of_isIso (flip (N ⋙ monoidPaths)).hom)
    (isWeakEquivalence_of_isIso (constantStrings N (op ⦋0⦌)))
    (isWeakEquivalence_of_isIso (flip (N ⋙ monoidClassifyingSpace)).hom) (by rfl) (by rfl) (by rfl)
    (by rfl) (by rfl) key.1).2 key

end StatementNotions
