/-
The zero section of a sum of tautological lines and the curves on it.
-/
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology
import Canon.StatementNotions.TautologicalZeroSection

/-!
# Curves in the resolved conifold lie on the zero section

A map to the total space of `O(-1)^n` is a map `φ` to the line with sections of `φ^* O(-1)`, one for
each copy.  On a connected proper curve they vanish when `φ` has positive degree.

## Main results

* `StatementNotions.GromovWitten.comp_zeroSection`: such a map factors through the zero section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits GromovWitten

namespace StatementNotions.GromovWitten

variable {k : Type} [Field k] {n : Type}

/-- The zero section over a standard chart. -/
@[reassoc]
theorem ι_zeroSection (i : Fin 2) : (standardChart k i).ι ≫ zeroSection k n =
    AffineSpace.homOfVector (𝟙 _) 0 ≫ tautologicalSpace.chart k n i :=
  Scheme.Cover.ι_glueMorphisms ((projectiveLine k).left.openCoverOfIsOpenCover (standardChart k)
    (.mk (iSup_standardChart_eq_top k)))
    (fun i => AffineSpace.homOfVector (𝟙 _) 0 ≫ tautologicalSpace.chart k n i) _ i

/-- The zero section is a section of the projection. -/
@[reassoc (attr := simp)]
theorem zeroSection_hom : zeroSection k n ≫ (tautologicalSpace k n).hom = 𝟙 _ := by
  refine Scheme.Cover.hom_ext ((projectiveLine k).left.openCoverOfIsOpenCover (standardChart k)
    (.mk (iSup_standardChart_eq_top k))) _ _ fun (i : Fin 2) => ?_
  show (standardChart k i).ι ≫ zeroSection k n ≫ (tautologicalSpace k n).hom =
    (standardChart k i).ι ≫ 𝟙 _
  rw [ι_zeroSection_assoc]
  simp

/-- **A curve of positive degree over the line lies on the zero section.** -/
theorem comp_zeroSection [IsAlgClosed k] {C : Scheme.{0}}
    (ψ : C ⟶ (tautologicalSpace k n).left)
    [IsProper (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom)] [IsReduced C]
    [ConnectedSpace C] (hC : topologicalKrullDim C ≤ 1) {η : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) (hd : 0 < (ψ ≫ (tautologicalSpace k n).hom).finrank η) :
    (ψ ≫ (tautologicalSpace k n).hom) ≫ zeroSection k n = ψ := by
  have : IsProper ((ψ ≫ (tautologicalSpace k n).hom) ≫ (projectiveLine k).hom) := by
    rwa [Category.assoc]
  have h0 := eq_zero_of_section_pullbackTautologicalLine (ψ ≫ (tautologicalSpace k n).hom)
    hC hη hd
  let T := Over.mk (ψ ≫ (tautologicalSpace k n).hom)
  let a : T ⟶ tautologicalSpace k n := Over.homMk ψ rfl
  let b : T ⟶ tautologicalSpace k n :=
    Over.homMk ((ψ ≫ (tautologicalSpace k n).hom) ≫ zeroSection k n) (by simp [T])
  exact congrArg (fun f => f.left)
    (tautologicalSpace.hom_ext fun l => (h0 _).trans (h0 _).symm : b = a)

end StatementNotions.GromovWitten
