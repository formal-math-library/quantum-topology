import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.LetterClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.EmptyWord
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LetterCone
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WordModel

/-!
# The complexes of the braid words

The hypercohomology groups of the graded pieces of the extensions on the space of a braid word, with
the classes of the strands before the first and after the last letter, are models of the Rouquier
complexes.

## Main results

* `StatementNotions.WebsterWilliamson.nonempty_model_wordOuter`.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace WebsterWilliamson.OpenBraid

attribute [local instance] HasDerivedCategory.standard sheafLinear endGRing endGAlgebra
  directImagePlusCommShift

variable {n : ℕ}

/-- The closed sets of the letters of a word, with signs. -/
abbrev signedWalls {w : List (Fin (n - 1) × Bool)} (ε : Fin w.length → Bool) :
    List (Closeds (OpenBraid w) × Bool) :=
  List.ofFn fun a ↦ (wall a, ε a)

theorem signedWalls_cons (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (ε : Fin (w.length + 1) → Bool) :
    signedWalls (w := l :: w) ε = (firstWall l w, ε 0) ::
      (signedWalls fun a ↦ ε a.succ).map (Prod.map (Closeds.preimage · tail.continuous) id) := by
  refine (List.ofFn_succ ..).trans (congrArg _ ?_)
  rw [signedWalls, List.map_ofFn]
  refine congrArg List.ofFn (funext fun a ↦ Prod.ext (TopologicalSpace.Closeds.ext ?_) rfl)
  ext y
  exact tail_mem_wall_iff.symm

/-- The closed sets of the letters of a word with their signs. -/
abbrev letters (w : List (Fin (n - 1) × Bool)) : List (Closeds (OpenBraid w) × Bool) :=
  signedWalls fun a ↦ (w.get a).2

theorem letters_cons (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    letters (l :: w) = (firstWall l w, l.2) ::
      (letters w).map (Prod.map (Closeds.preimage · tail.continuous) id) :=
  signedWalls_cons ..

/-- The hypercohomology of a direct image. -/
def hypercohomologyImageIso {X Y : TopCat.{0}} (f : X ⟶ Y) (t : ℤ) :
    directImagePlus ℂ f ⋙ hypercohomologyPlus Y t ≅ hypercohomologyPlus X t :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (directImageGlobalSectionsIso ℂ f) _

/-- The hypercohomology in degree `t` of the graded pieces of the extension of a word. -/
abbrev wordFunctor (t : ℤ) (w : List (Fin (n - 1) × Bool)) :
    DPlus ℂ (TopCat.of (OpenBraid w)) ⥤ CochainComplex (ModuleCat.{0} ℂ) ℤ :=
  pieceComplex (letters w) ⋙ (hypercohomologyPlus _ t).mapHomologicalComplex _

variable (t : ℤ)

/-- The functor of a word with a positive first letter is a cone over that of the word without this
letter. -/
theorem nonempty_coneOf (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Nonempty (ConeOf (wordFunctor t ((i, true) :: w))
      (directImagePlus ℂ (TopCat.ofHom (tail (l := (i, true)))) ⋙ wordFunctor t w)
      (supportPlusMap ℂ (X := TopCat.of (OpenBraid ((i, true) :: w)))
        (firstWall (i, true) w))) := by
  rw [wordFunctor, letters_cons]
  exact ⟨coneOfLetter (hypercohomologyPlus (TopCat.of (OpenBraid w)) t)
    (hypercohomologyPlus (TopCat.of (OpenBraid ((i, true) :: w))) t) isClosedMap_tail
      isCompact_tail_fibre (hypercohomologyImageIso (TopCat.ofHom tail) t) (firstWall (i, true) w)
        (letters w)⟩

/-- The functor of a word with a negative first letter is a shifted cone over that of the word
without this letter. -/
theorem nonempty_coconeOf (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Nonempty (CoconeOf (wordFunctor t ((i, false) :: w))
      (directImagePlus ℂ (TopCat.ofHom (tail (l := (i, false)))) ⋙ wordFunctor t w)
      (cutClosedPlusMap ℂ (X := TopCat.of (OpenBraid ((i, false) :: w)))
        (firstWall (i, false) w))) := by
  rw [wordFunctor, letters_cons]
  exact ⟨coconeOfLetter (hypercohomologyPlus (TopCat.of (OpenBraid w)) t)
    (hypercohomologyPlus (TopCat.of (OpenBraid ((i, false) :: w))) t) isClosedMap_tail
      isCompact_tail_fibre (hypercohomologyImageIso (TopCat.ofHom tail) t) (firstWall (i, false) w)
        (letters w)⟩

variable {x : CohomologyClass ℂ (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)

/-- The hypercohomology groups of the complex of a word with the classes of the strands. -/
abbrev wordOuter (w : List (Fin (n - 1) × Bool)) : OuterComplex.{0} ℂ n :=
  ((classFamily hx w).operators (-t)).outer (wordFunctor t w)

end WebsterWilliamson.OpenBraid

namespace StatementNotions.WebsterWilliamson

open _root_.WebsterWilliamson OpenBraid

attribute [local instance] HasDerivedCategory.standard sheafLinear endGRing endGAlgebra

variable {n : ℕ} (t : ℤ) {x : CohomologyClass ℂ (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)

/-- A positive first letter: the complex of the crossing is `R → B`. -/
theorem nonempty_unitStep (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Nonempty (OuterComplex.UnitStep (wordOuter t hx w) (wordOuter t hx ((i, true) :: w))
      (Soergel.lo n i) (Soergel.hi n i)) :=
  (nonempty_coneOf t i w).map fun C ↦ (openPart hx (i, true) w (-t)).unitStep C

/-- A negative first letter: the complex of the crossing is `B → R`. -/
theorem nonempty_mulStep (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Nonempty (OuterComplex.MulStep (wordOuter t hx w) (wordOuter t hx ((i, false) :: w))
      (Soergel.lo n i) (Soergel.hi n i)) :=
  (nonempty_coconeOf t i w).map fun C ↦ (closedPart hx (i, false) w (-t)).mulStep C

theorem nonempty_model_nil : Nonempty (OuterComplex.Model
    (wordOuter t hx ([] : List (Fin (n - 1) × Bool))) (Soergel.regular ℂ n) 0) := by
  obtain ⟨A, hA⟩ := ChainSpace.exists_algEquiv_nil (n := n) hx
  exact nonempty_model_regular A (classFamily hx []) hA rfl
    (hasUniversalElement_hypercohomology ℂ _ t)

/-- The hypercohomology groups of the complex of a word are a model of the Rouquier complex of the
word with its letters inverted in place. -/
theorem nonempty_model_wordOuter (w : List (Fin (n - 1) × Bool)) :
    Nonempty (OuterComplex.Model (wordOuter t hx w)
      (Soergel.rouquierModel ℂ n (w.map fun l ↦ (l.1, !l.2))) (-w.length)) :=
  OuterComplex.WordFamily.nonempty_model_rouquierModel
    ⟨wordOuter t hx, nonempty_model_nil t hx, nonempty_unitStep t hx, nonempty_mulStep t hx⟩ w

end StatementNotions.WebsterWilliamson
