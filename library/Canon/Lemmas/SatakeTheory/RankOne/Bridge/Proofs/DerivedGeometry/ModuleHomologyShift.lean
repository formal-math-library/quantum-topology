import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleHomologyExact

/-!
# Shifts and the homology of modules

For an exact functor to modules, the degree zero homology of the `n`-th shift of an object
vanishes exactly when its module has no homology in degree `-n`.

## Main results

* `DerivedGeometry.isZero_moduleHomologyHo_iff`: vanishing of degree zero homology;
* `DerivedGeometry.homologyVanishes_shift_iff`: shifts shift homology;
* `DerivedGeometry.isZero_moduleHomologyHo_shift_iff`: both together.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SimplicialCategory SSet InfinityCat
  SatakeTheory.RankOne.InfinityCat InfinityFoundations
open DerivedGeometry.DGModule (homCycleOfHom)

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Degree zero homology vanishes exactly when the module has none in degree zero. -/
theorem isZero_moduleHomologyHo_iff (x : (moduleCategory R) _⦋0⦌) :
    IsZero ((moduleHomologyHo R ⋙
        forget₂ (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) AddCommGrpCat.{u}).obj (hoObj x)) ↔
      (moduleOf R x).toDGModule.HomologyVanishes 0 := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  rw [moduleOf_moduleObject, AddCommGrpCat.isZero_iff_subsingleton]
  obtain ⟨h₀, -, -⟩ := exists_homEquiv_eq
    ((chainMapEdge (R := R) (homCycleOfHom (𝟙 M.toDGModule))).map (moduleHomology R))
    (moduleHomology_chainMapEdge (homCycleOfHom (𝟙 M.toDGModule)))
  refine ((eqToIso h₀).toLinearEquiv.toEquiv.subsingleton_congr).trans ⟨fun h z hz => ?_,
    fun h => ⟨fun a b => ?_⟩⟩
  · exact AddSubgroup.mem_map.2 ((DGModule.mk_eq_zero_iff (⟨z, hz⟩ : M.toDGModule.cycles 0)).1
      (@Subsingleton.elim _ h _ _))
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact ((DGModule.mk_eq_zero_iff a).2 (AddSubgroup.mem_map.1 (h a.2))).trans
      ((DGModule.mk_eq_zero_iff b).2 (AddSubgroup.mem_map.1 (h b.2))).symm

variable {C : SSet.{u + 1}} [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (hC : IsStableCategory C)
  (G : C ⟶ moduleCategory R) (hG : InfinityCat.PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) G)
  (hG₀ : ∀ v, IsZeroVertex C v → IsZeroVertex (moduleCategory R) (G.app _ v))

include φ hC hG hG₀

/-- **Shifts shift homology.** -/
theorem homologyVanishes_shift_iff (n : ℤ) :
    ∀ (X : hoFunctor.obj C) (m : ℤ),
      (moduleOf R (G.app _ (X⟦n⟧).as.as)).toDGModule.HomologyVanishes m ↔
        (moduleOf R (G.app _ X.as.as)).toDGModule.HomologyVanishes (m - n) := by
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  let v : hoFunctor.obj C → ℤ → Prop := fun X m =>
    (moduleOf R (G.app _ X.as.as)).toDGModule.HomologyVanishes m
  have hiso : ∀ {X Y : hoFunctor.obj C}, (X ≅ Y) → ∀ m, v X m ↔ v Y m := fun e m => by
    let e' := (hoFunctor.map G).toFunctor.mapIso e
    exact ⟨homologyVanishes_moduleOf_of_iso e', homologyVanishes_moduleOf_of_iso e'.symm⟩
  have hone : ∀ X m, v (X⟦(1 : ℤ)⟧) m ↔ v X (m - 1) := fun X m => by
    obtain ⟨y, hy⟩ := InfinityCat.exists_isSuspension hC X.as.as
    obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ hy
    exact (hiso e m).trans (homologyVanishes_iff_of_isSuspension (isSuspension_map hG hG₀ hy) m)
  change ∀ X m, v (X⟦n⟧) m ↔ v X (m - n)
  induction n using Int.induction_on with
  | zero =>
    intro X m
    rw [sub_zero]
    exact hiso ((shiftFunctorZero _ ℤ).app X) m
  | succ j ih =>
    intro X m
    refine (hiso ((shiftFunctorAdd' _ (j : ℤ) 1 _ rfl).app X) m).trans ((hone _ m).trans ?_)
    rw [show m - ((j : ℤ) + 1) = m - 1 - j by ring]
    exact ih X (m - 1)
  | pred j ih =>
    intro X m
    have h := (hiso ((shiftFunctorAdd' _ (-(j : ℤ) - 1) 1 (-(j : ℤ)) (by omega)).app X)
      (m + 1)).symm.trans (ih X (m + 1))
    have h' := (hone _ (m + 1)).symm.trans h
    rw [add_sub_cancel_right] at h'
    rw [show m - (-(j : ℤ) - 1) = m + 1 - -(j : ℤ) by ring]
    exact h'

/-- The degree zero homology of a shift vanishes exactly when homology vanishes in the opposite
degree. -/
theorem isZero_moduleHomologyHo_shift_iff (X : hoFunctor.obj C) (n : ℤ) :
    IsZero ((((hoFunctor.map G).toFunctor ⋙ moduleHomologyHo R) ⋙
        forget₂ (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) AddCommGrpCat.{u}).obj (X⟦n⟧)) ↔
      (moduleOf R (G.app _ X.as.as)).toDGModule.HomologyVanishes (-n) := by
  rw [← zero_sub, ← homologyVanishes_shift_iff φ hC G hG hG₀ n X 0]
  exact isZero_moduleHomologyHo_iff (G.app _ (X⟦n⟧).as.as)

end SatakeTheory.RankOne.DerivedGeometry
