import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.PointEndomorphisms

/-!
# Maps into an algebra without higher homology

Maps from a connective module to an algebra with homology in degree zero only agree as soon as
their base changes do along maps that are jointly injective on this homology.

## Main results

* `SatakeTheory.Tori.moduleHom_ext_of_baseChange`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry CommDGAlgCat

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Maps into an algebra without higher homology** are determined by their base changes along
maps that are jointly injective on homology in degree zero. -/
theorem moduleHom_ext_of_baseChange {I : Type*} {S : I → {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : ∀ i, R.1 ⟶ (S i).1)
    (hφ : ∀ c d : R.1.zeroHomology, (∀ i, zeroHomologyMap (φ i) c = zeroHomologyMap (φ i) d) →
      c = d)
    (hR : ∀ n : ℤ, 0 < n → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    {N : (moduleCategory R) _⦋0⦌}
    (hN : ∀ n : ℤ, n < 0 → (moduleOf R N).toDGModule.HomologyVanishes n)
    {M U : hoFunctor.obj (moduleCategory R)} (eM : M = hoObj N) (eU : U = hoObj (unitObject R))
    {f g : M ⟶ U}
    (h : ∀ i, (hoFunctor.map (moduleCategoryBaseChange (φ i))).toFunctor.map f =
      (hoFunctor.map (moduleCategoryBaseChange (φ i))).toFunctor.map g) : f = g := by
  subst eM eU
  have hU : ∀ n : ℤ, 0 < n → (moduleOf R (unitObject R)).toDGModule.HomologyVanishes n :=
    fun n hn => (congrArg (fun P : SemifreeModule R.1.obj => P.toDGModule.HomologyVanishes n)
      (moduleOf_moduleObject (SemifreeModule.unit R.1.obj))).mpr (hR n hn)
  refine hom_ext_of_forall_unitShift_comp hN hU f g fun σ => ?_
  let ε : (hoObj (unitObject R) : hoFunctor.obj (moduleCategory R)) ≅
    hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) := unitShiftZeroIso
  obtain ⟨c, hc⟩ := bijective_scalarEnd_unitObject.2 (ε.hom ≫ σ ≫ f)
  obtain ⟨d, hd⟩ := bijective_scalarEnd_unitObject.2 (ε.hom ≫ σ ≫ g)
  obtain rfl : c = d := hφ c d fun i => by
    let G := (hoFunctor.map (moduleCategoryBaseChange (φ i))).toFunctor
    let j : G.obj (hoObj (unitObject R)) ≅ hoObj (unitObject (S i)) :=
      G.mapIso ε ≪≫ (moduleBaseChangeUnitShiftIso (φ i) 0).symm ≪≫ unitShiftZeroIso.symm
    refine bijective_scalarEnd_unitObject.1 ((cancel_epi j.hom).1 ?_)
    refine (scalarEnd_naturality _ j.hom).trans
      (Eq.trans (congrArg (· ≫ j.hom) ?_) (scalarEnd_naturality _ j.hom).symm)
    rw [← map_baseChange_scalarEnd, ← map_baseChange_scalarEnd]
    refine (congrArg G.map hc).trans (Eq.trans ?_ (congrArg G.map hd).symm)
    rw [G.map_comp, G.map_comp, h, G.map_comp, G.map_comp]
  exact (cancel_epi ε.hom).1 (hc.symm.trans hd)

end SatakeTheory.Tori

end
