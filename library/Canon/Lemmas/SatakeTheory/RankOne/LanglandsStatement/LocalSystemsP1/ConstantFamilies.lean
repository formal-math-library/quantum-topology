import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.FirstOrder
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsTower
import Canon.Lemmas.RingTheory.Nilpotent.Log
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic

/-!
# Natural families over a chart are constant

Over a chart sheet `t` whose functions with equal images in the first order thickening are the
constants, as on the line, the punctured line and a curve with an étale coordinate, a family of
elements of `z.alg ⊗ T` natural in the point with a sheet `z` is `1 ⊗ u` for one `u`: at `t` it is
killed by the difference of the two maps to the first order thickening.  At a chart point this
difference is the derivation.

## Main results

* `LanglandsStatement.FormalLine.exists_eq_one_tmul`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct Polynomial LaurentPolynomial

namespace SatakeTheory.RankOne.LanglandsStatement.FormalLine

open _root_.LanglandsStatement.FormalLine
open _root_.DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [Field k] [Algebra ℚ k]

variable {Q : ObjectProperty (LinePoint k)}

section Sheets

variable {k : Type u} [Field k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} {t : SheetsOf J}
  {hQ : ∀ z, Q z → ∀ m, Q (LinePoint.thickening z m)} (ht : IsChartSheet t hQ)
  (hconst : ∀ p : t ⟶ thickPoint hQ t 2,
    ((sheetsIncl J).map p).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
        coord k (((sheetsIncl J).obj t).thickening 2).alg →
      ∀ a, ((sheetsIncl J).map p).toAlgHom a =
          (((sheetsIncl J).obj t).toThickening 2).toAlgHom a →
        a ∈ Set.range (algebraMap k ((sheetsIncl J).obj t).alg))

include ht hconst in
/-- **Natural families of elements over a chart sheet are constant**, as soon as the functions
with equal images in the first order thickening are. -/
theorem exists_eq_one_tmul {N : Type v} [AddCommGroup N] [Module k N]
    (x : ∀ z : SheetsOf J, ((sheetsIncl J).obj z).alg ⊗[k] N)
    (hx : ∀ {z w : SheetsOf J} (f : z ⟶ w),
      LinearMap.rTensor N ((sheetsIncl J).map f).toAlgHom.toLinearMap (x z) = x w) :
    ∃ n : N, ∀ z, x z = 1 ⊗ₜ n := by
  obtain ⟨p, hp⟩ := ht.exists_hom t 2
  let i := toThickPoint hQ t 2
  let L := ((sheetsIncl J).map p).toAlgHom.toLinearMap -
    ((sheetsIncl J).map i).toAlgHom.toLinearMap
  have hex : Function.Exact (Algebra.linearMap k ((sheetsIncl J).obj t).alg) L := fun a =>
    ⟨fun ha => hconst p hp a (sub_eq_zero.1 ha), by
      rintro ⟨c, rfl⟩
      exact sub_eq_zero.2 ((((sheetsIncl J).map p).toAlgHom.commutes c).trans
        (((sheetsIncl J).map i).toAlgHom.commutes c).symm)⟩
  have hL : LinearMap.rTensor N L (x t) = 0 := by
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, hx p, hx i, sub_self]
  obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact N hex (x t)).1 hL
  refine ⟨TensorProduct.lid k N y, fun z => ?_⟩
  obtain ⟨g, -⟩ := ht.exists_hom z 1
  let j := ((sheetsIncl J).map (toThickPoint hQ z 1)).toAlgHom
  have hj : Function.Injective j := fun a b h => by
    obtain ⟨r, ⟨hr, -⟩, -⟩ := Thickening.existsUnique_lift (m := 1)
      (AlgHom.id k ((sheetsIncl J).obj z).alg) (coord k ((sheetsIncl J).obj z).alg)
      (by rw [AlgHom.id_apply, sub_self, pow_one])
    exact (AlgHom.congr_fun hr a).symm.trans ((congrArg r h).trans (AlgHom.congr_fun hr b))
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := N) j.toLinearMap hj ?_
  refine (hx (toThickPoint hQ z 1)).trans ((hx g).symm.trans ?_)
  rw [← hy, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  clear hy hL
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h']
  | tmul a n =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] n)
      ((((sheetsIncl J).map g).toAlgHom.commutes a).trans (Algebra.algebraMap_eq_smul_one a))

end Sheets

end SatakeTheory.RankOne.LanglandsStatement.FormalLine

end
