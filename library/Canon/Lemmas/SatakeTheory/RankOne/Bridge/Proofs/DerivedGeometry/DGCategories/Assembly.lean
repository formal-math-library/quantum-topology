import Canon.Bridge.Proofs.DerivedGeometry.VectRigid
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Pairs
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.Lemmas.DerivedGeometry.AffineProduct.DGCoproduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.FibreMapPullback
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ExteriorProductExistence
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.FunctorModule.Comparison

/-!
# DG categories are modules over complexes, from the clauses on modules

The clauses of the theorem that DG categories are modules over complexes follow from those on
modules over semifree algebras: dg algebras model animated algebras, the shifts of units are
compact, the tensor product preserves colimits in each variable and base change has a right
adjoint, together with the universality of exterior products on affine prestacks.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.9-I.1.10.

Route: `Vect` is rigid because its compact objects are retracts of finite modules, which have
strict duals; the modules over an algebra form a DG category as the functor module of base change;
sheaves on an affine prestack are evaluated at its strongly initial dg point; the product of two
spectra is read off from the tensor product of semifree algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet (Quasicategory)

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The modules over a semifree algebra are presentable once the shifts of its unit are
compact. -/
theorem isPresentable_moduleCategory_of_compact_unitShifts
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hu : ∀ n : ℤ, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) :
    ∃ h : Quasicategory (moduleCategory R),
      @InfinityCat.IsPresentable.{u} (moduleCategory R) h := by
  have : Small.{u} (Set.range fun n : ℤ =>
      moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :=
    inferInstanceAs (Small.{u} (Set.range _))
  exact isPresentable_moduleCategory_of_detecting R Cardinal.isRegular_aleph0
    (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
    (fun g ⟨n, hn⟩ => hn ▸ hu n) (detectsInvertible_unitShifts R)

end SatakeTheory.RankOne.DerivedGeometry
