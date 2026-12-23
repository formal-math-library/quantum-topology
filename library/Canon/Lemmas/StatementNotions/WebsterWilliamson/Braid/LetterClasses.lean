import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Generation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedUnit
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantUnit
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Recollement

/-!
# The classes of a letter

The classes of the strands before the first and after the last letter of a braid word are two
families of commuting endomorphisms of the constant sheaf. For two words that differ by a first
letter they satisfy the relations of a bundle of projective lines, and the family of the longer word
has an open and a closed part.
-/

universe w

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson Soergel

noncomputable section

namespace WebsterWilliamson.OpenBraid

variable {n : ℕ} {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)

/-- The classes of the strands before the first and after the last letter. -/
def classFamily (w : List (Fin (n - 1) × Bool)) :
    ClassFamily (constantPlus k (TopCat.of (OpenBraid w))) n where
  xl := firstClass x w
  xr := lastClass x w
  xl_xl _ _ := pullClass_comp_pullClass hx _ _
  xl_xr _ _ := pullClass_comp_pullClass hx _ _

attribute [local instance] sheafLinear endGRing endGAlgebra directImagePlusCommShift
  commShift_directImageAdjunction

variable [IsDomain k] (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))

/-- The relations between the classes of two words that differ by a first letter. -/
theorem classStep : ClassStep (constantUnit k (TopCat.ofHom (tail (l := l) (w := w))))
    (classFamily hx w) (classFamily hx (l :: w)) (lo n l.1) (hi n l.1) where
  xl q hq hq' := by
    have := isOver_pullClass (TopCat.ofHom (tail (l := l))) (firstClass x w q)
    rwa [← firstClass_cons hq hq'] at this
  add := by
    have := isOver_pullClass (TopCat.ofHom (tail (l := l)))
      (firstClass x w (lo n l.1) + firstClass x w (hi n l.1))
    rwa [← firstClass_add_firstClass hx] at this
  mul := by
    obtain ⟨A, hA⟩ := ChainSpace.exists_algEquiv_nil (n := n) hx
    have := isOver_pullClass (TopCat.ofHom (tail (l := l)))
      ((firstClass x w (lo n l.1)).comp (firstClass x w (hi n l.1)) rfl)
    rwa [← firstClass_comp_firstClass hx A hA,
      pullClass_comp_pullClass hx (TopCat.ofHom (firstLine w (lo n l.1))),
      pullClass_comp_pullClass hx (TopCat.ofHom (firstLine (l :: w) (lo n l.1)))] at this
  xr q := by
    have := isOver_pullClass (TopCat.ofHom (tail (l := l))) (lastClass x w q)
    rwa [← lastClass_cons] at this
  isIso := isIso_desc_constantUnit (isIso_biprodDesc_tail hx l w)

/-- Where the matrix of the first letter is not triangular, the family of the longer word is that of
the shorter one. -/
def openPart (r : ℤ) : ((classStep hx l w).bundleStep r).OpenPart
    (supportPlus k (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w))
    (supportPlusMap k (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)) :=
  have := HasDerivedCategory.standard (ModuleCat.{0} k)
  (classStep hx l w).openPart r (isIso_unit_comp (isIso_unit_cell k))
    (exists_triangle_supportPlusMap _) ((pullClass_eq_iff _ _ _).1 pullClass_cell)

/-- Where the matrix of the first letter is triangular, the family of the longer word is that of the
shorter one. -/
theorem closedPart (r : ℤ) : ((classStep hx l w).bundleStep r).ClosedPart
    (cutClosedPlus k (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w))
    (cutClosedPlusMap k (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w)) :=
  have := HasDerivedCategory.standard (ModuleCat.{0} k)
  (classStep hx l w).closedPart r (isIso_unit_comp (isIso_unit_firstWall k)) (closedUnitIso _)
    (unit_closedUnitIso _) ((pullClass_eq_iff _ _ _).1 (pullClass_firstWall _))

end WebsterWilliamson.OpenBraid
