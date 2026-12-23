/-
The conjugates of the points of a Kostant slice by a polynomial family of points of the group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.AdjointProducts
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Canon.Lemmas.StatementNotions.Transporter.SliceSpace

/-!
# Conjugates of the points of a Kostant slice

The conjugates `κ v` of the points `e + v` of a Kostant slice by a polynomial family `g v` of points
of the group depend polynomially on `v`.  The coordinates of `v` are polynomial functions of `κ v`,
namely invariant functions.

## Main results

* `StatementNotions.isPolynomialMap_conjugates`: the map `κ` is polynomial.
* `StatementNotions.exists_forall_apply_conjugates_eq`: it has a polynomial left inverse.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} {e h f : G.LieAlg} {g : SliceSpace f → PointGroup G}
  {κ : SliceSpace f → G.LieAlg}
  (hκ : ∀ v : SliceSpace f, lieAdjointRepresentation ℂ G.functions (g v) (e + v) = κ v)

include hκ

/-- The conjugates depend polynomially on the point of the slice. -/
theorem isPolynomialMap_conjugates (hg : IsPolynomialFamily g) : IsPolynomialMap ℂ κ := fun l ↦ by
  obtain ⟨c, hc, -⟩ := exists_adjointCoefficient l
  let b := finBasis ℂ G.LieAlg
  have he : IsPolynomialMap ℂ fun v : SliceSpace f ↦ e + (v : G.LieAlg) :=
    (isPolynomialMap_const e).add (isPolynomialMap_linear (Submodule.subtype _))
  have h := sum_mem (S := polynomialFunctions ℂ (SliceSpace f)) (t := Finset.univ)
    fun i _ ↦ mul_mem (he (b.coord i)) (hg (c (b i)))
  convert h using 1
  ext v
  rw [← hκ, ← b.sum_repr (e + (v : G.LieAlg)), Finset.sum_apply]
  simp [hc]

/-- The coordinates of the slice are polynomial functions of the conjugates. -/
theorem exists_forall_apply_conjugates_eq [IsSemisimple ℂ G.LieAlg]
    [ConnectedSpace (PrimeSpectrum G.functions)] (hehf : IsPrincipalSl2Triple e h f)
    (l : Dual ℂ (SliceSpace f)) : ∃ P ∈ polynomialFunctions ℂ G.LieAlg, ∀ v, P (κ v) = l v := by
  obtain ⟨l', hl'⟩ := l.exists_extend
  obtain ⟨P, ⟨hP, hPl⟩, -⟩ :=
    existsUnique_invariant hehf.1 hehf.2 (q := l') (Algebra.subset_adjoin ⟨l', rfl⟩)
  refine ⟨P, hP.1, fun v ↦ ?_⟩
  rw [← hκ, hP.2, hPl _ v.2]
  exact LinearMap.congr_fun hl' v

end StatementNotions
