import Canon.Other.Proofs.Lemmas.Algebra.ComparisonLattice.Bijective
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Endomorphism

/-!
# Comparison data between objects of a linear category

A comparison datum between objects of a `k`-linear category gives one on the morphisms out of each
object. If the morphism spaces are finite-dimensional and every endomorphism of the middle object
lifts to one datum, two such comparisons with coprime annihilators have commuting frames, so their
coupled comparison is bijective on the morphisms out of each object.

## Main statements

* `Canon.ComparisonLattice.HomDatum.bijective_coupled`: the coupled comparison is bijective.
-/

noncomputable section

open CategoryTheory Polynomial

namespace Canon.ComparisonLattice

universe v u z

variable {k : Type z} [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- The maps of a comparison as morphisms. -/
structure HomDatum (P Q M : E) where
  /-- The comparison map `σ`. -/
  sigma : P ⟶ Q
  /-- The counit `ε`. -/
  counit : P ⟶ M
  /-- The unit `η`. -/
  unit : M ⟶ Q
  /-- The dot on `P`. -/
  x : P ⟶ P
  /-- The dot on `Q`. -/
  y : Q ⟶ Q
  sigma_x : x ≫ sigma = sigma ≫ y - counit ≫ unit

namespace HomDatum

variable {P Q M : E} (A : HomDatum P Q M)

/-- The datum on the morphisms out of `T`. -/
def datum (T : E) : Datum k (T ⟶ P) (T ⟶ Q) (T ⟶ M) where
  sigma := Linear.rightComp k T A.sigma
  counit := Linear.rightComp k T A.counit
  unit := Linear.rightComp k T A.unit
  x := Linear.rightComp k T A.x
  y := Linear.rightComp k T A.y
  sigma_x a := by
    show (a ≫ A.x) ≫ A.sigma = (a ≫ A.sigma) ≫ A.y - (a ≫ A.counit) ≫ A.unit
    simp only [Category.assoc, ← Preadditive.comp_sub, A.sigma_x]

/-- Every endomorphism of the middle object lifts to the datum. -/
def Lifts : Prop :=
  ∀ φ : M ⟶ M, ∃ (fP : P ⟶ P) (fQ : Q ⟶ Q), fP ≫ A.sigma = A.sigma ≫ fQ ∧
    fP ≫ A.counit = A.counit ≫ φ ∧ φ ≫ A.unit = A.unit ≫ fQ ∧
      fP ≫ A.x = A.x ≫ fP ∧ fQ ≫ A.y = A.y ≫ fQ

variable {A} {Z : k[X]} {n : ℤ} (hA : ∀ T, (A.datum (k := k) T).IsComparison Z n)

/-- A coefficient of the frame is composition with one endomorphism of the middle object. -/
lemma frameCoeff_eq (T : E) (j : ℕ) (c : T ⟶ M) :
    Datum.frameCoeff (hA T) j c = c ≫ Datum.frameCoeff (hA M) j (𝟙 M) := by
  have h := Datum.frame_natural (hA M) (hA T) (Linear.leftComp k P c) (Linear.leftComp k Q c)
    (Linear.leftComp k M c) (fun a => Category.assoc _ _ _) (fun a => Category.assoc _ _ _)
    (fun a => Category.assoc _ _ _) (fun a => Category.assoc _ _ _)
    (fun a => Category.assoc _ _ _) j (𝟙 M)
  simpa using h

/-- These endomorphisms commute with every endomorphism that lifts. -/
lemma frameCoeff_comm (hL : A.Lifts) (j : ℕ) (φ : M ⟶ M) :
    φ ≫ Datum.frameCoeff (hA M) j (𝟙 M) = Datum.frameCoeff (hA M) j (𝟙 M) ≫ φ := by
  obtain ⟨fP, fQ, hs, he, hu, hx, hy⟩ := hL φ
  have h := Datum.frame_natural (hA M) (hA M) (Linear.rightComp k M fP) (Linear.rightComp k M fQ)
    (Linear.rightComp k M φ)
    (fun a => (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) hs).trans (Category.assoc _ _ _).symm))
    (fun a => (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) he).trans (Category.assoc _ _ _).symm))
    (fun a => (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) hu).trans (Category.assoc _ _ _).symm))
    (fun a => (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) hx).trans (Category.assoc _ _ _).symm))
    (fun a => (Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) hy).trans (Category.assoc _ _ _).symm))
    j (𝟙 M)
  rw [← frameCoeff_eq hA M j φ]
  simpa using h

variable {P' Q' : E} {B : HomDatum P' Q' M} {Z' : k[X]} {n' : ℤ}

/-- Two coupled comparisons with coprime annihilators are bijective out of every object. -/
theorem bijective_coupled (hL : A.Lifts) (hcop : IsCoprime Z Z') {U U' : k[X]}
    (hU : Z ∣ U * Z' - 1) (hU' : Z' ∣ U' * Z - 1) (c : P ⟶ Q') (c' : P' ⟶ Q)
    (hc : ∀ (T : E) (a : T ⟶ P), a ≫ c = (B.datum T).delta (U' • (A.datum T).numerator Z a))
    (hc' : ∀ (T : E) (b : T ⟶ P'), b ≫ c' = (A.datum T).delta (U • (B.datum T).numerator Z' b))
    (T : E) [FiniteDimensional k (T ⟶ P)] [FiniteDimensional k (T ⟶ Q)]
    [FiniteDimensional k (T ⟶ P')] [FiniteDimensional k (T ⟶ Q')] [FiniteDimensional k (T ⟶ M)]
    (hA : ∀ T, (A.datum (k := k) T).IsComparison Z n)
    (hB : ∀ T, (B.datum (k := k) T).IsComparison Z' n') :
    Function.Bijective (coupledMap (A.datum T) (B.datum T) (Linear.rightComp k T c)
      (Linear.rightComp k T c') (n + n')) :=
  bijective_coupledMap (hA T) (hB T) hcop
    (frame_comm (hA T) (hB T) fun i j m => by
      rw [frameCoeff_eq hB T j m, frameCoeff_eq hA T i, frameCoeff_eq hA T i m,
        frameCoeff_eq hB T j, Category.assoc, Category.assoc, frameCoeff_comm hA hL])
    hU hU' _ _ (hc T) (hc' T)

end HomDatum

end Canon.ComparisonLattice
