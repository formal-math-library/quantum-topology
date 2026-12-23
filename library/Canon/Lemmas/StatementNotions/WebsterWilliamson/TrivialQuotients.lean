import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraPoints
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Quotients by the trivial group and of the point

## Main definitions

* `WebsterWilliamson.spaceStack P`, `schemeStack X`: a functor, and the functor of points of a
  scheme, as a quotient by the trivial group.
* `WebsterWilliamson.pointQuotient G`: the quotient of the point by a functor of groups.
* `WebsterWilliamson.sequences k`: the space of all sequences.
* `WebsterWilliamson.unityRoots k m`: the group of the roots of unity.
-/

open AlgebraicGeometry CategoryTheory Opposite Polynomial

noncomputable section

namespace WebsterWilliamson

variable (k : Type) [Field k]

/-- The trivial group. -/
def trivialGroup : CommAlgCat.{0} k ⥤ GrpCat.{0} := (Functor.const _).obj (.of PUnit)

/-- The point. -/
def pointSpace : CommAlgCat.{0} k ⥤ Type := (Functor.const _).obj PUnit

/-- The trivial group is the spectrum of the field. -/
def trivialGroupCorepresentableBy : (trivialGroup k ⋙ forget GrpCat).CorepresentableBy (.of k k) :=
  corepresentableByOfExistsUnique PUnit.unit fun B _ ↦
    ⟨CommAlgCat.ofHom (Algebra.ofId k B), rfl, fun _ _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩

/-- The point is the spectrum of the field. -/
def pointSpaceCorepresentableBy : (pointSpace k).CorepresentableBy (.of k k) :=
  corepresentableByOfExistsUnique PUnit.unit fun B _ ↦
    ⟨CommAlgCat.ofHom (Algebra.ofId k B), rfl, fun _ _ ↦ CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩

variable {k} in
/-- A functor as a quotient by the trivial group. -/
def spaceStack (P : CommAlgCat.{0} k ⥤ Type) : QuotientStack k :=
  .mk (trivialGroup k) P (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl })
    fun _ _ _ ↦ rfl

variable {k} in
/-- The functor of points of a scheme as a quotient by the trivial group. -/
abbrev schemeStack (X : Over (Spec (.of k))) : QuotientStack k :=
  spaceStack ((algSpec (.of k)).rightOp ⋙ yoneda.obj X)

variable {k} in
/-- The quotient of the point by a functor of groups. -/
def pointQuotient (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) : QuotientStack k :=
  .mk G (pointSpace k) (fun _ ↦ { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl })
    fun _ _ _ ↦ rfl

/-- The space of all sequences. -/
def sequences : CommAlgCat.{0} k ⥤ Type where
  obj A := ℕ → A
  map f := ↾fun x i ↦ f.hom (x i)

/-- The space of all sequences is the spectrum of a polynomial ring. -/
def sequencesCorepresentableBy : (sequences k).CorepresentableBy (.of k (MvPolynomial ℕ k)) :=
  corepresentableByOfExistsUnique (MvPolynomial.X : ℕ → MvPolynomial ℕ k) fun B (y : ℕ → B) ↦
    ⟨CommAlgCat.ofHom (MvPolynomial.aeval y), funext fun i ↦ MvPolynomial.aeval_X y i, fun _ hg ↦
      CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦
        (congrFun hg i).trans (MvPolynomial.aeval_X y i).symm)⟩

/-- The roots of unity. -/
def unityRoots (m : ℕ) : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := .of (rootsOfUnity m A)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom.toRingHom m)

/-- The roots of unity are the spectrum of a finite algebra. -/
theorem nonempty_corepresentableBy_unityRoots (m : ℕ) [NeZero m] :
    Nonempty ((unityRoots k m ⋙ forget GrpCat).CorepresentableBy
      (.of k (AdjoinRoot (X ^ m - 1 : k[X])))) := by
  have h : (AdjoinRoot.root (X ^ m - 1 : k[X])) ^ m = 1 := by
    rw [← sub_eq_zero]
    exact (map_sub (AdjoinRoot.mk _) _ _).symm.trans AdjoinRoot.mk_self
  refine ⟨corepresentableByOfExistsUnique (rootsOfUnity.mkOfPowEq _ h)
    fun B (y : rootsOfUnity m B) ↦ ?_⟩
  have hy : ((y : Bˣ) : B) ^ m = 1 := congrArg Units.val y.2
  have h' : (X ^ m - 1 : k[X]).eval₂ (Algebra.ofId k B).toRingHom ((y : Bˣ) : B) = 0 := by
    simp [hy]
  let f := AdjoinRoot.liftAlgHom (X ^ m - 1 : k[X]) (Algebra.ofId k B) ((y : Bˣ) : B) h'
  have hf : f (AdjoinRoot.root _) = ((y : Bˣ) : B) := AdjoinRoot.lift_root h'
  exact ⟨CommAlgCat.ofHom f, Subtype.ext (Units.ext hf), fun g hg ↦
    CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (congr(($hg).1.1).trans hf.symm))⟩

end WebsterWilliamson
