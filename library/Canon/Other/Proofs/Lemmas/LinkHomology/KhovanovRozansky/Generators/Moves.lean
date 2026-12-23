import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.Move
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.BraidTriangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KinkMove
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.LocalInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ParallelBigonMove

/-!
# Moves of either code keep a generator

Codes joined by moves have complexes that differ by the shift of their crossings, and the shifts are
autoequivalences of `hmf_w`. So a generator of a pair of codes passes to any pair reached from it by
moves of either code.

## Main results

* `Canon.LinkHomology.KhovanovRozansky.IsShiftedComplex.of_moveEquiv`;
* `Canon.LinkHomology.KhovanovRozansky.HasGenerator.moveEquiv`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory MatrixFactorization VirtualTangleDiagram

namespace MatrixFactorization

variable {σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The shift `⟨p⟩{q}` is an autoequivalence of `hmf_w`. -/
def shiftEquivalence (p : ZMod 2) (q : ℤ) : HMF n w ≌ HMF n w :=
  CategoryTheory.Equivalence.mk (shiftFunctor n w p q) (shiftFunctor n w (-p) (-q))
    ((eqToIso (by rw [add_neg_cancel, add_neg_cancel]) ≪≫ shiftFunctorZero n w).symm ≪≫
      (shiftFunctorComp n w p (-p) q (-q)).symm)
    (shiftFunctorComp n w (-p) p (-q) q ≪≫
      eqToIso (by rw [neg_add_cancel, neg_add_cancel]) ≪≫ shiftFunctorZero n w)

instance (p : ZMod 2) (q : ℤ) : (shiftFunctor n w p q).IsEquivalence :=
  (shiftEquivalence p q).isEquivalence_functor

end MatrixFactorization

variable {n b : ℕ} {D D' E E' : VirtualTangleDiagram b} {χ : ℤ}

/-- Codes joined by moves have complexes that differ by the shift of their crossings. -/
theorem IsShiftedComplex.of_moveEquiv (hn : 0 < n) (h : D.MoveEquiv E) :
    IsShiftedComplex n D E :=
  .of_local_moves (fun O => isShiftedComplex_splice n O) (IsShiftedComplex.kinkAt hn)
    (fun _ _ _ _ hs => (em _).elim (IsShiftedComplex.bigonAt_of_parallel n hs)
      (IsShiftedComplex.bigonAt_of_antiparallel hn hs))
    (isShiftedComplex_triangle n) h

/-- A generator, read over the potential of given directions of both codes at the boundary. -/
theorem HasGenerator.hom_directions (h : HasGenerator n D D' χ) {ε : Fin b → Bool}
    (hε : D.isInward = ε) (hε' : D'.isInward = ε) (μ : Marking D) (μ' : Marking D') :
    Nonempty ((μ.tangleComplex n hε ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + D.numCrossings + D'.numCrossings)
        (((n : ℤ) - 1) * χ)).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          (μ'.tangleComplex n hε')) ≃+ ℚ) ∧
    ∀ s : ℤ, ((n : ℤ) - 1) * χ < s → Subsingleton (μ.tangleComplex n hε ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + D.numCrossings + D'.numCrossings)
        s).mapHomotopyCategory (ComplexShape.up ℤ)).obj (μ'.tangleComplex n hε')) := by
  subst hε
  exact h.choose_spec μ μ'

/-- A pair of codes with the complexes, up to the shifts of the crossings, of one with a generator
has a generator. -/
theorem HasGenerator.of_isShiftedComplex (h : HasGenerator n D D' χ)
    (e : IsShiftedComplex n D E) (e' : IsShiftedComplex n D' E') : HasGenerator n E E' χ := by
  obtain ⟨hD, H⟩ := h
  have he : E.isInward = D.isInward := (e _ rfl).1
  have he' : E'.isInward = D'.isInward := (e' _ rfl).1
  refine ⟨he'.trans (hD.trans he.symm), fun ν ν' => ?_⟩
  obtain ⟨hE, I⟩ := e _ he.symm
  obtain ⟨hE', I'⟩ := e' _ (hD.trans he.symm)
  obtain ⟨hsmall, hlarge⟩ := HasGenerator.hom_directions ⟨hD, H⟩ he.symm (hD.trans he.symm)
    (Marking.oneOnEach D) (Marking.oneOnEach D')
  obtain ⟨i⟩ := I (Marking.oneOnEach D) ν
  obtain ⟨j⟩ := I' (Marking.oneOnEach D') ν'
  set k : ZMod 2 := D.numCrossings + E.numCrossings with hk
  have key : ∀ s : ℤ, Nonempty ((ν.tangleComplex n hE ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + E.numCrossings + E'.numCrossings)
        s).mapHomotopyCategory (ComplexShape.up ℤ)).obj (ν'.tangleComplex n hE')) ≃+
      ((Marking.oneOnEach D).tangleComplex n he.symm ⟶
      ((shiftFunctor n _ ((χ : ZMod 2) + D.numCrossings + D'.numCrossings)
        s).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((Marking.oneOnEach D').tangleComplex n (hD.trans he.symm)))) := fun s => by
    let S := (shiftFunctor n (boundaryPotential n E.isInward) k 0).mapHomotopyCategory
      (ComplexShape.up ℤ)
    let F := Functor.FullyFaithful.ofFullyFaithful S
    have hp : (χ : ZMod 2) + E.numCrossings + E'.numCrossings + k =
        (D'.numCrossings + E'.numCrossings) +
          ((χ : ZMod 2) + D.numCrossings + D'.numCrossings) := by
      linear_combination (CharTwo.add_self_eq_zero (E.numCrossings : ZMod 2)) -
        (CharTwo.add_self_eq_zero (D'.numCrossings : ZMod 2))
    let t := (shiftComplexesComp n _ (ComplexShape.up ℤ) _ k s 0).app (ν'.tangleComplex n hE') ≪≫
      shiftComplexesCongr n _ _ hp (by ring) _ ≪≫
      ((shiftComplexesComp n _ (ComplexShape.up ℤ) (D'.numCrossings + E'.numCrossings)
        ((χ : ZMod 2) + D.numCrossings + D'.numCrossings) 0 s).app _).symm ≪≫
      ((shiftFunctor n _ _ s).mapHomotopyCategory _).mapIso j.symm
    exact ⟨(AddEquiv.mk' (F.homEquiv) fun f g => S.map_add).trans
      (AddEquiv.mk' (i.symm.homCongr t) fun f g => by
        simp [Iso.homCongr, Preadditive.comp_add, Preadditive.add_comp])⟩
  exact ⟨(key _).elim fun a => hsmall.map a.trans,
    fun s hs => (key s).elim fun a => haveI := hlarge s hs; a.toEquiv.subsingleton⟩

/-- Moves of either code keep a generator. -/
theorem HasGenerator.moveEquiv (hn : 0 < n) (h : HasGenerator n D D' χ) (e : D.MoveEquiv E)
    (e' : D'.MoveEquiv E') : HasGenerator n E E' χ :=
  h.of_isShiftedComplex (.of_moveEquiv hn e) (.of_moveEquiv hn e')

/-- Isomorphic codes keep a generator. -/
theorem HasGenerator.of_isIso (h : HasGenerator n D D' χ) (e : E.IsIso D) (e' : E'.IsIso D') :
    HasGenerator n E E' χ :=
  h.of_isShiftedComplex (IsShiftedComplex.of_isIso n e).symm (IsShiftedComplex.of_isIso n e').symm

end Canon.LinkHomology.KhovanovRozansky

end
