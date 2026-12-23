import Canon.Lemmas.HigherCat.ModExamples
import Canon.Lemmas.StatementNotions.Supercohomology.Invariant
import Canon.Lemmas.StatementNotions.Supercohomology.Operation
import Canon.Lemmas.StatementNotions.Supercohomology.SumMap

/-!
# Natural operations on supercohomology classes

Every natural operation on pairs of supercohomology classes is given by an operation on cocycles.
Its value on the two projections of `Σ⁴SH × Σ⁴SH` is the class of a map of superspaces, and the
values of this map on the sequences of vertices of two cocycles form a cocycle on all vertices.

## Main definitions

* `StatementNotions.PairOperation.ofMap`: the operation on cocycles given by a map of superspaces.

## Main results

* `StatementNotions.mk_mapSpacePost_pair`: it gives the composite with the map on classes.
* `StatementNotions.exists_pairOperation`: every natural operation on classes is of this form.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace HigherFusion.Superspace

variable (X Y : Superspace.{0}) [SSet.KanComplex Y.X]

/-- A map of superspaces up to coherent homotopy from the product of `X` with the universal space
gives one from `X`, by the diagonal of the universal space. -/
noncomputable def restrictDiagonal :
    mapSpace (ModExamples.freeResolution X) Y ⟶ mapSpace X Y where
  app n := ↾fun a => ⟨{
      app := fun c b => ↾fun p => a.1.app c b (p.1, (p.2, p.1))
      naturality := fun {c d} φ b => by
        ext p
        exact congrArg (fun m => m (p.1, (p.2, p.1))) (a.1.naturality φ b) },
    fun c b z p => a.2 c b z (p.1, (p.2, p.1))⟩

/-- Classes of maps of superspaces are determined by their pullbacks to the product of the source
with the universal space. -/
theorem mapπ₀_freeResolutionProj_injective :
    Function.Injective (SSet.mapπ₀ (mapSpacePre (ModExamples.freeResolutionProj X) Y)) := by
  refine Function.LeftInverse.injective (g := SSet.mapπ₀ (restrictDiagonal X Y)) fun a => ?_
  induction a with | mk f
  rfl

end HigherFusion.Superspace

namespace StatementNotions

open Supercocycle Supersimplex

section Map

variable (g : supercohomologySpace.prod supercohomologySpace ⟶ supercohomologySpace)

/-- The value of a map of superspaces on two cocycles on a simplex. -/
def pairValue {n : ℕ} (x y : Supersimplex (Fin (n + 1))) : Supersimplex (Fin (n + 1)) :=
  g.hom.app (op ⦋n⦌) (x, y)

theorem pairValue_pullback {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)} (hφ : Monotone φ)
    (x y : Supersimplex (Fin (n + 1))) :
    pairValue g (pullback φ x) (pullback φ y) = pullback φ (pairValue g x y) :=
  congrArg (fun m => m (x, y)) (g.hom.naturality (SimplexCategory.mkHom ⟨φ, hφ⟩ : ⦋m⦌ ⟶ ⦋n⦌).op)

theorem translate_potential_word {n : ℕ} (p : Fin (n + 1) → ZMod 2)
    (x : Supersimplex (Fin (n + 1))) : translate (potential (word p)) x = translate p x := by
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
  exact congrArg (x.parity i j + ·) (h (p i) (p j) (p 0))

theorem pairValue_translate {n : ℕ} (p : Fin (n + 1) → ZMod 2) (x y : Supersimplex (Fin (n + 1))) :
    pairValue g (translate p x) (translate p y) = translate p (pairValue g x y) := by
  refine (congrArg₂ (pairValue g) (translate_potential_word p x)
    (translate_potential_word p y)).symm.trans ?_
  exact ((isModHom_iff_smulApp _ _ _ _).1 g.isModHom (op ⦋n⦌) (word p) (x, y)).trans
    (translate_potential_word _ _)

/-- The values of a map of superspaces on the pullbacks of two cocycles to sequences of vertices. -/
def pairFamily {ι : Type} (x y : Supersimplex ι) : MonotoneFamily ι where
  val v := pairValue g (pullback v x) (pullback v y)
  val_comp v _ hφ := pairValue_pullback g hφ (pullback v x) (pullback v y)

theorem pairFamily_translate {ι : Type} (p : ι → ZMod 2) (x y : Supersimplex ι) {n : ℕ}
    (v : Fin (n + 1) → ι) : (pairFamily g (translate p x) (translate p y)).val v =
      translate (p ∘ v) ((pairFamily g x y).val v) :=
  pairValue_translate g (p ∘ v) (pullback v x) (pullback v y)

/-- The operation on cocycles given by a map of superspaces. -/
noncomputable def PairOperation.ofMap : PairOperation where
  val x y := withParity x.parity (pairFamily g x y).cocycle
  parity_val _ _ := parity_withParity _ _
  val_pullback φ x y := congrArg (withParity fun a b => x.parity (φ a) (φ b))
    ((pairFamily g x y).cocycle_comap φ)
  val_translate p x y := (congrArg (withParity _) (MonotoneFamily.cocycle_translate
    (pairFamily_translate g p x y))).trans (withParity_translate _ _ _)

variable {X : Superspace.{0}} (f f' : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)

/-- The map up to coherent homotopy whose values are the cocycles on all vertices. -/
noncomputable def pairCocycle : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌ :=
  ⟨{ app := fun c b => ↾fun p => (pairFamily g (f.1.app c b p) (f'.1.app c b p)).cocycle
     naturality := fun {c d} θ b => by
      ext p
      refine (congrArg₂ (fun x y => (pairFamily g x y).cocycle)
        (congrArg (fun m => m p) (f.1.naturality θ b))
        (congrArg (fun m => m p) (f'.1.naturality θ b))).trans ?_
      exact (pairFamily g _ _).cocycle_comap θ.unop.toOrderHom },
    fun c b z p => (congrArg₂ (fun x y => (pairFamily g x y).cocycle) (f.2 c b z p)
      (f'.2 c b z p)).trans (MonotoneFamily.cocycle_translate
        (pairFamily_translate g (potential z) (f.1.app c b p) (f'.1.app c b p)))⟩

/-- **The composite of two maps with a map of superspaces** has the class of the operation on
cocycles. -/
theorem mk_mapSpacePost_pair :
    SSet.π₀.mk ((Superspace.mapSpacePost X g).app (op ⦋0⦌) (Superspace.pair f f')) =
      SSet.π₀.mk ((PairOperation.ofMap g).map f f') := by
  refine Eq.trans ?_ (mk_matched f (pairCocycle g f f')).symm
  let e : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p =>
         (pairFamily g (value f p) (value f' p)).homotopy id b.unop.toOrderHom
       naturality := fun {c d} θ b => by
        ext p
        refine (congrArg₂ (fun x y => (pairFamily g x y).homotopy id
          fun i => b.unop.toOrderHom (θ.unop.toOrderHom i)) (value_map f θ p)
          (value_map f' θ p)).trans ?_
        exact (pairFamily g (value f p) (value f' p)).homotopy_comp id b.unop.toOrderHom
          θ.unop.toOrderHom.monotone },
      fun c b z p => by
        refine (congrArg₂ (fun x y => (pairFamily g x y).homotopy id b.unop.toOrderHom)
          (f.2 c _ z p) (f'.2 c _ z p)).trans ?_
        exact (pairFamily g (value f p) (value f' p)).homotopy_translate
          (pairFamily_translate g (potential z) (value f p) (value f' p)) b.unop.toOrderHom⟩
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (((pairFamily g (value f p) (value f' p)).homotopy_zero id).trans
      (congrArg₂ (pairValue g) (app_eq_value f b p).symm (app_eq_value f' b p).symm))
    exact congrArg ((pairFamily g (value f p) (value f' p)).homotopy id) (funext fun i =>
      congrArg (Fin.succAbove (1 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine Eq.trans ?_ (((pairFamily g (value f p) (value f' p)).homotopy_one id).trans
      (congrArg₂ (fun x y => (pairFamily g x y).cocycle) (app_eq_value f b p).symm
        (app_eq_value f' b p).symm))
    exact congrArg ((pairFamily g (value f p) (value f' p)).homotopy id) (funext fun i =>
      congrArg (Fin.succAbove (0 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))

end Map

/-- Fermion parity acts freely on pairs of cocycles. -/
theorem smulApp_prod_injective (c : SimplexCategoryᵒᵖ)
    (x : (supercohomologySpace.prod supercohomologySpace).X.obj c) :
    Function.Injective fun z : BZTwo.{0}.X.obj c =>
      smulApp BZTwo.X (supercohomologySpace.prod supercohomologySpace).X z x := by
  intro z w h
  refine (word_potential z).symm.trans (Eq.trans (word_eq fun i j => ?_) (word_potential w))
  have h1 : x.1.parity i j + (potential z i + potential z j) =
      x.1.parity i j + (potential w i + potential w j) := congrArg (fun y => y.1.parity i j) h
  have h2 : ∀ a b c d : ZMod 2, a + b = c + d → b - a = d - c := by decide
  exact h2 _ _ _ _ (add_left_cancel h1)

/-- **Every natural operation on pairs of supercohomology classes is given by an operation on
cocycles.** -/
theorem exists_pairOperation
    (m : ∀ X : Superspace.{0}, SSet.π₀ (Superspace.mapSpace X supercohomologySpace) →
      SSet.π₀ (Superspace.mapSpace X supercohomologySpace) →
        SSet.π₀ (Superspace.mapSpace X supercohomologySpace))
    (hm : ∀ {X Y : Superspace.{0}} (f : X ⟶ Y)
      (a b : SSet.π₀ (Superspace.mapSpace Y supercohomologySpace)),
      m X (SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) a)
          (SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) b) =
        SSet.mapπ₀ (Superspace.mapSpacePre f supercohomologySpace) (m Y a b)) :
    ∃ D : PairOperation, ∀ (X : Superspace.{0})
      (f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌),
      m X (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk (D.map f g) := by
  let p := Superspace.prodFst supercohomologySpace supercohomologySpace
  let q := Superspace.prodSnd supercohomologySpace supercohomologySpace
  obtain ⟨u, hu⟩ := SSet.π₀.mk_surjective (m (supercohomologySpace.prod supercohomologySpace)
    (SSet.π₀.mk (Superspace.toMapSpace p)) (SSet.π₀.mk (Superspace.toMapSpace q)))
  obtain ⟨g, hg⟩ := exists_toMapSpace smulApp_prod_injective u
  have key {X : Superspace.{0}} (hX : ∀ (c : SimplexCategoryᵒᵖ) (x : X.X.obj c),
      Function.Injective fun z : BZTwo.{0}.X.obj c => smulApp BZTwo.X X.X z x)
      (f f' : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
      m X (SSet.π₀.mk f) (SSet.π₀.mk f') =
        SSet.π₀.mk ((Superspace.mapSpacePost X g).app (op ⦋0⦌) (Superspace.pair f f')) := by
    obtain ⟨h, hh⟩ := exists_toMapSpace hX (Superspace.pair f f')
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X g)) hh)
    refine (congrArg₂ (m X) (congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X p)) hh)
      (congrArg (SSet.mapπ₀ (Superspace.mapSpacePost X q)) hh)).symm.trans ?_
    exact (hm h (SSet.π₀.mk (Superspace.toMapSpace p)) (SSet.π₀.mk (Superspace.toMapSpace q))).trans
      (congrArg (SSet.mapπ₀ (Superspace.mapSpacePre h _)) (hu.symm.trans hg.symm))
  refine ⟨.ofMap g, fun X f f' => Eq.trans ?_ (mk_mapSpacePost_pair g f f')⟩
  refine Superspace.mapπ₀_freeResolutionProj_injective X _ ((hm _ _ _).symm.trans (key ?_ _ _))
  exact fun c x z w h => smulApp_universalSpace_injective _ x.2
    (congrArg (fun y : (X.X ⊗ homotopyFixedPoints.universalSpace BZTwo.{0}.X).obj c => y.2) h)

end StatementNotions
