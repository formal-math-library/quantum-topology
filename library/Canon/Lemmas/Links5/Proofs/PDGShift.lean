/-
The grading shift of p-DG modules: the official versions agree with those of the proofs.
-/
import Canon.Lemmas.PDG.Derived.Shift
import Canon.Published5.PDGShift

/-!
# The two versions of the grading shift of p-DG modules

`Canon.Published5.PDGShift` defines the shift of the homotopy category and of the derived category
of p-DG modules from the source.  The proofs use functors of their own, from
`Canon.Lemmas.PDG.Derived.Shift`.  On the homotopy category the two shifts are equal.  On the
derived category both extend the shift of the homotopy category, but they are chosen differently:
exactly one isomorphism between them carries one comparison with the shift of modules to the other.

## Main results

* `Links5.PDG.shiftFunctorZeroIso_eq`: the isomorphisms of the shift by zero with the identity.
* `Links5.PDG.homotopyShift_eq`: the shifts of the homotopy category.
* `Links5.PDG.existsUnique_derivedShift_iso`: the shifts of the derived category and their
  comparisons with the shift of modules.
-/

open CategoryTheory PDG

namespace Links5.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ)

/-- The official isomorphism of the shift by zero with the identity functor is the one of the
proofs. -/
theorem shiftFunctorZeroIso_eq :
    Published5.PDG.shiftFunctorZeroIso A = Mod.shiftFunctorZeroIso A :=
  rfl

/-- The official shift of the homotopy category is the one of the proofs. -/
theorem homotopyShift_eq (t : ℤ) : Published5.PDG.homotopyShift A t = homotopyShift A t :=
  rfl

/-- The official shift of the derived category is isomorphic to the one of the proofs, by exactly
one isomorphism that is compatible with the two comparisons with the shift of modules. -/
theorem existsUnique_derivedShift_iso (t : ℤ) :
    ∃! e : Published5.PDG.derivedShift A t ≅ derivedShift A t, ∀ M : Mod A,
      e.app (toDerived M) ≪≫ derivedShiftIso M t = (Published5.PDG.derivedShiftIso A t).app M := by
  let F := homotopyShift A t ⋙ derivedQ A
  let : Localization.Lifting (derivedQ A) (quasiIso A) F (Published5.PDG.derivedShift A t) :=
    ⟨Iso.refl _⟩
  have key : ∀ M : Mod A, (Localization.liftNatIso (derivedQ A) (quasiIso A) F F
      (Published5.PDG.derivedShift A t) (derivedShift A t) (Iso.refl _)).app (toDerived M) ≪≫
        derivedShiftIso M t = (Published5.PDG.derivedShiftIso A t).app M := fun M => Iso.ext <|
    (congrArg (· ≫ (derivedShiftIso M t).hom) (Localization.liftNatTrans_app (derivedQ A)
      (quasiIso A) F F (Published5.PDG.derivedShift A t) (derivedShift A t) (𝟙 _)
        ((toHomotopy A).obj M))).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Category.id_comp _))).trans <|
    (Category.id_comp _).trans (Iso.inv_hom_id_app _ _)
  refine ⟨_, key, fun e he => Iso.ext (Localization.natTrans_ext (derivedQ A) (quasiIso A)
    fun X => (cancel_mono (derivedShiftIso X.as t).hom).1 ?_)⟩
  exact congrArg Iso.hom ((he X.as).trans (key X.as).symm)

end Links5.PDG
