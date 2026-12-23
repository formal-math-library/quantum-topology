import Canon.Lemmas.SatakeTheory.PointWindow.FibrePoints
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows

/-!
# Classes of loops land in the closed part of their level

The point of the lattices of level `N` given by a class of loops over an algebra lies in the
closure of the points of the level, whatever the algebra is: smooth locally the loop is the class
of a chain at a rational point of the curve, and for these classes it is known.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra Opposite
open SatakeTheory.OneLabel SatakeTheory.PointFibre

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {ρ : MatrixRealisation k H} {N : ℕ}

include hH ht

/-- **The point of a class of loops of level `N` lies in the closed part of the level.** -/
theorem range_classWindow_subset {R : CommAlgCat.{u} k}
    {c : (torsorGrassmannian (hopfGroup k H)).obj R} (hc : IsLoopClass ρ N c) :
    Set.range (classWindow hc).left ⊆ closure (ρ.levelPoints N Set.univ) := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨g, hg, rfl⟩ := id hc
  obtain ⟨a, φ, -, ⟨q, rfl⟩, ha⟩ := exists_fibrePoint_of_loop hH ht g p
  have hb : (fibreClass ht).level ρ N a := (congrArg (IsLoopClass ρ N) ha).mpr (hc.map φ)
  have e : (algSpec (.of k)).map φ.op ≫ classWindow hc = classWindow hb :=
    (map_classWindow hc φ).trans ((classWindow_eq_iff _ _).2 ha.symm)
  exact OneLabel.range_classWindow_subset ht hH ⟨a, hb⟩ ⟨q, congrArg (fun f => f.left q) e.symm⟩

end SatakeTheory.OpenWindow
