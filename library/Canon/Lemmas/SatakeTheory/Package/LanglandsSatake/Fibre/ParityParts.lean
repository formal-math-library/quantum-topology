import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DimensionParity
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParityDegrees

/-!
# A Satake module is the sum of parts with classes of one parity

The splitting by the parity of the Schubert varieties and by the dimension of the components of
the ambient writes a Satake module as the sum of retracts each of whose classes out of `O` have
degrees of one parity.

## Main results

* `LanglandsSatake.exists_retracts_ext_parity`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H)

include hG

/-- **A Satake module is the sum of retracts with classes of one parity.** -/
theorem exists_retracts_ext_parity {N : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) :
    ∃ (K' : ZMod 2 × ℕ → SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
      (s : Finset (ZMod 2 × ℕ)) (r : ∀ a, Retract (K' a) M),
      ∑ a ∈ s, (r a).r ≫ (r a).i = 𝟙 M ∧
        ∀ a, ∃ par : ℕ, ∀ p : ℕ, ¬ Even (p + par) →
          ∀ x : Ext (structureModule (ρ.latticeAmbient N k)) (K' a) p, x = 0 := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨Y, i, q, hiq, hsum, hY⟩ := exists_parity_splitting_level P ρ hG hM
  have hSY : ∀ e, ρ.IsSatakeModule P N (Y e) := fun e =>
    have : IsSplitMono (i e) := IsSplitMono.mk' ⟨q e, hiq e⟩
    isSatakeModule_of_mono hM (i e)
      (isQuasicoherentDModule_of_retract ⟨i e, q e, hiq e⟩ hM.1.isQuasicoherent)
  let R := differentialOperatorSheaf (ρ.latticeAmbient N k)
  let W := fun n => dimensionLocus (ρ.latticeAmbient N k) n
  have hW := fun n => isClosed_dimensionLocus' (ρ.latticeAmbient N k) n
  let r : ∀ a : ZMod 2 × ℕ, Retract ((extendFromOpen (W a.2) R).obj (Y a.1)) M := fun a =>
    Retract.trans
      { i := extendFromClopenSection R (hW a.2) (Y a.1)
        r := (extendFromOpenUnit (W a.2) R).app (Y a.1)
        retract := extendFromClopenSection_unit R (hW a.2) (Y a.1) }
      { i := i a.1, r := q a.1, retract := hiq a.1 }
  obtain ⟨s, hs⟩ := exists_sum_extendFromClopenSection (ρ.latticeAmbient N k) M
  refine ⟨_, Finset.univ ×ˢ s, r, ?_, fun a => ⟨(a.1 + a.2).val, fun p hp x => ?_⟩⟩
  · have hnat : ∀ e n, (r (e, n)).r ≫ (r (e, n)).i =
        (q e ≫ i e) ≫ (clopenProjection R (hW n)).app M := fun e n => by
      have h := ((clopenProjection R (hW n)).naturality (i e)).symm
      simp only [r, Retract.trans, Category.assoc]
      exact congrArg (q e ≫ ·) ((Category.assoc _ _ _).symm.trans h)
    rw [Finset.sum_product, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl,
      Finset.sum_pair (by decide)]
    simp only [hnat, ← Finset.sum_add_distrib, ← Preadditive.add_comp, hsum, Category.id_comp]
    exact hs
  · refine ext_extendFromOpen_dimensionLocus_eq_zero _ (Y a.1)
      (fun j hj => subsingleton_pointPushforward_of_isParityModule hG P ρ (hSY a.1) (hY a.1) hj)
      (fun h => hp ?_) x
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_add, h, ZMod.natCast_zmod_val]
    exact CharTwo.add_self_eq_zero _

end SatakePackage.LanglandsSatake

end
