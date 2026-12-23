import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.ChartOrthogonal
import Canon.Lemmas.SatakeTheory.Values.Proofs.OpenCharts
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# D-modules in degree the dimension are coconnective crystals

On a smooth separated scheme of finite type of dimension `d` over an algebraically closed field the
crystal of a complex of D-modules without cohomology below degree `d` is coconnective for the
perverse t-structure, which is seen at all smooth varieties that map quasi-finitely to the scheme.

## Main results

* `SatakeTheory.ringKrullDim_eq_of_isOpenImmersion`: the dimension of charts;
* `SatakeTheory.mem_perverseCoconnective_of_exactAt`: the crystal of a complex.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (fromKFlat)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra SmoothCrystals.functionsModule
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A chart of a smooth scheme of dimension `d` has dimension `d`. -/
theorem ringKrullDim_eq_of_isOpenImmersion {X : Over (Spec (CommRingCat.of k))} {d : ℕ}
    [SmoothOfRelativeDimension d X.hom] (c : ReductionPoint X) [IsDomain c.1.obj]
    [IsOpenImmersion c.2.left] : ringKrullDim c.1.obj = d := by
  let B : CommAlgCat.{u} k := (CommAlgCat.nilradicalReduction k).obj c.1.obj
  let e : (c.1.obj ⧸ nilradical c.1.obj) ≃+* c.1.obj :=
    (Ideal.quotEquivOfEq (nilradical_eq_zero c.1.obj)).trans (RingEquiv.quotientBot _)
  have : Nontrivial (c.1.obj ⧸ nilradical c.1.obj) := e.toEquiv.nontrivial
  let j : Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj)) ⟶ X.left := c.2.left
  have : IsOpenImmersion j := ‹_›
  have : SmoothOfRelativeDimension d (j ≫ X.hom) :=
    zero_add d ▸ (inferInstance : SmoothOfRelativeDimension (0 + d) (j ≫ X.hom))
  have hne : Nonempty (Spec (CommRingCat.of (c.1.obj ⧸ nilradical c.1.obj))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (c.1.obj ⧸ nilradical c.1.obj)))
  refine (ringKrullDim_eq_of_ringEquiv e.symm).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans ?_)
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (j ≫ X.hom) d

variable [CharZero k] (X : (smoothSeparatedFiniteType k).FullSubcategory)

/-- **The crystal of a complex of D-modules without cohomology below the dimension is
coconnective.** -/
theorem mem_perverseCoconnective_of_exactAt {d : ℕ} [SmoothOfRelativeDimension d X.obj.hom]
    {L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hL : ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
      (∀ a, ((tupleOf ((SatakeTheory.SmoothCrystalsLight.ReductionPoint.crystalFamily X).app
          (op ⦋0⦌) (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
            (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory)
    (hK : ∀ j : ℤ, j < d → ((fromKFlat X.obj).obj K).ExactAt j) :
    L.app (op ⦋0⦌) (nerveEquiv.symm K) ∈ perverseCoconnective (schemePrestack X.obj) := by
  refine (mem_perverseCoconnective_iff _).2 fun z hs hd hfin b hb n hn => ?_
  refine homologyVanishes_of_openCharts (U := ⊤) (fun _ _ => trivial) (s := 0)
    (fun c a hcs hcd hco _ ha n hn => ?_) hfin hb (by omega)
  have h : (a : WithBot ℕ∞) = d := ha.symm.trans (ringKrullDim_eq_of_isOpenImmersion c)
  obtain rfl : a = d := by exact_mod_cast h
  exact homologyVanishes_valueTuple_chart X hL hcs hco K (hK (-n) (by omega))

end SatakeTheory

end
