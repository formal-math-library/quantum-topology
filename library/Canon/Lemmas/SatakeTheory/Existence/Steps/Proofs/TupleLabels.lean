import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.TupleLabels
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.CoveredOutput
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.OperationPrestacks

/-!
# Labels that meet at the tuples over an operation

Labels only meet over algebras that are not zero, and there they meet when their points are equal.

## Main definitions and results

* `SatakeTheory.nontrivial_of_mem_meetingLocus`, `SatakeTheory.mem_meetingLocus_of_eq`:
  labels that meet.
* `SatakeTheory.tupleOver`: the tuple over one operation at a vertex.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Meeting

variable {K : SSet.{u + 1}} (t : K ⟶ (operationTuples X).left) {J : Type}
  {l : ∀ x : K _⦋0⦌, J → TupleLabel X (tupleAt t x)} {i j : J} (x : K _⦋0⦌)

/-- The base of a tuple is nonempty when the algebra is not zero. -/
theorem nonempty_tupleAt_iff :
    Nonempty (testScheme (tupleAt t x).1.2).left ↔ Nontrivial
      (pointRing (animatedAlgebras.piZero k) (t ≫ operationTuples.toAlgebras X) x) := by
  have h₁ : (t ≫ tupleNerve X) ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X)) =
      t ≫ (operationTuples X).hom ≫ reducedChains := by
    rw [Category.assoc]
    exact congrArg (t ≫ ·) pullback.condition.symm
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x
  have h : (tupleAt t x).1.2 = (CommAlgCat.nilradicalReduction k).obj
      (pointRing (animatedAlgebras.piZero k) (t ≫ operationTuples.toAlgebras X) x) :=
    congrArg (fun z : (nerve (OperationWithAlgebra k) : SSet.{u + 1}) _⦋0⦌ => (nerveEquiv z).2) h₂
  rw [h]
  refine ⟨fun ⟨p⟩ => ?_, fun _ => nonempty_testScheme _⟩
  let R := pointRing (animatedAlgebras.piZero k) (t ≫ operationTuples.toAlgebras X) x
  have := PrimeSpectrum.nontrivial (show PrimeSpectrum (R ⧸ nilradical R) from p)
  exact (Ideal.Quotient.mk (nilradical R)).domain_nontrivial

variable {t x}

/-- Labels only meet over algebras that are not zero. -/
theorem nontrivial_of_mem_meetingLocus (h : x ∈ meetingLocus t l i j) :
    Nontrivial (pointRing (animatedAlgebras.piZero k) (t ≫ operationTuples.toAlgebras X) x) :=
  (nonempty_tupleAt_iff t x).1 (not_isEmpty_iff.1 fun h' => h fun y => h'.elim y)

/-- Labels with equal points meet over algebras that are not zero. -/
theorem mem_meetingLocus_of_eq
    (h : (tupleAt t x).2.down.1 (l x i) = (tupleAt t x).2.down.1 (l x j))
    (hx : Nontrivial (pointRing (animatedAlgebras.piZero k) (t ≫ operationTuples.toAlgebras X) x)) :
    x ∈ meetingLocus t l i j := by
  obtain ⟨y⟩ := (nonempty_tupleAt_iff t x).2 hx
  change LabelsMeet X _ _ _
  rw [LabelsMeet, h]
  exact fun h' => h' y ⟨⟩ rfl

end Meeting

variable (X) in
/-- The tuple over one operation at a vertex. -/
@[reducible]
def tupleOver (ρ : FactorisationOperation.{u + 1}) (x : (tuplePrestack X ρ).points _⦋0⦌) :
    (classicalTuples X ρ).obj :=
  nerveEquiv ((ClassicalPrestack.deRhamPoints (classicalTuples X ρ)).app _
    ((Prestack.Hom.points (classicalTuplesIso X ρ).inv).app _ x))

/-- It is the tuple at this vertex. -/
theorem tupleOver_val {ρ : FactorisationOperation.{u + 1}}
    (x : (tuplePrestack X ρ).points _⦋0⦌) : (tupleOver X ρ x).1 = tupleAt (pullback.snd _ _) x := by
  have h : (Prestack.Hom.points (classicalTuplesIso X ρ).hom).app _
      ((Prestack.Hom.points (classicalTuplesIso X ρ).inv).app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun f => Prestack.Hom.points f)
      (classicalTuplesIso X ρ).inv_hom_id) (op ⦋0⦌)) x
  refine (tupleAt_fibreTuples X ρ _).symm.trans ?_
  exact congrArg (fun y => nerveEquiv ((pullback.snd _ _ ≫ tupleNerve X).app (op ⦋0⦌) y)) h

end SatakeTheory

end
