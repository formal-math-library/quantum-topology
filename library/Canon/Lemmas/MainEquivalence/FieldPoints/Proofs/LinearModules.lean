import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.Lemmas.InfinityCat.Stable.EndomorphismShift
import Canon.Lemmas.MainEquivalence.FieldPoints.ModuleHeart
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# The derived category of a dg algebra is linear over its homology in degree zero

A cycle of degree zero acts on every module.  These endomorphisms form one of the identity of the
derived infinity-category, so they commute with the shifts.

## Main results

* `SatakeTheory.MainEquivalence.linearModules`: the linear structure.
* `SatakeTheory.MainEquivalence.linear_shiftFunctor_modules`: the shifts are linear.
* `SatakeTheory.MainEquivalence.heart`: the modules over homology in degree zero, linearly.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.DGModule

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The derived category of a dg algebra is linear over its homology in degree zero. -/
instance linearModules : Linear (CommDGAlgCat.zeroHomology R.1)
    (StableHomotopy (isStableCategory_moduleCategory R)) :=
  letI := hoPreadditive (isStableCategory_moduleCategory R)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
  moduleCategoryLinear R

section Shift

variable {R}

omit [CharZero k] in
/-- The multiplication by a cycle of degree zero is natural. -/
theorem exists_scalarCycle_natTrans (a : CommDGAlgCat.zeroCycles R.1) :
    ∃ τ : 𝟭 (SemifreeModuleCat R.1.obj) ⟶ 𝟭 (SemifreeModuleCat R.1.obj),
      ∀ M : SemifreeModule R.1.obj, homCycleOfHom (τ.app M).hom = scalarCycle M.toDGModule a := by
  choose g hg using fun M : SemifreeModule R.1.obj =>
    exists_homCycleOfHom_eq (P := M) (Q := M) (scalarCycle M.toDGModule a)
  have h (M : SemifreeModule R.1.obj) (x : M.toDGModule.carrier) :
      (g M).toLinearMap x = a.1 • x :=
    congrArg (fun c : homCycles M.toDGModule M.toDGModule 0 => c.1 x) (hg M)
  exact ⟨{ app := fun M => InducedCategory.homMk (g M)
           naturality := fun M N f => InducedCategory.hom_ext (Hom.ext (LinearMap.ext fun x =>
             (h N _).trans ((f.hom.toLinearMap.map_smul a.1 x).symm.trans
               (congrArg f.hom.toLinearMap (h M x).symm)))) }, hg⟩

/-- The action of a class of degree zero commutes with the shifts. -/
theorem shift_map_scalarEnd (r : CommDGAlgCat.zeroHomology R.1)
    (X : StableHomotopy (isStableCategory_moduleCategory R)) (n : ℤ) :
    (shiftFunctor (StableHomotopy (isStableCategory_moduleCategory R)) n).map (scalarEnd r X) =
      scalarEnd r (X⟦n⟧ : StableHomotopy (isStableCategory_moduleCategory R)) := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  obtain ⟨τ, hτ⟩ := exists_scalarCycle_natTrans a
  have hC := isStableCategory_moduleCategory R
  have := hC.quasicategory
  let := suspensionHasShift hC
  obtain ⟨Z, hZ, hs⟩ := exists_hoEndo_commShift_of_isLocalizationAt hC
    (isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_semifreeModules R)
      (isEquivalence_of_isIso (toModuleCategory R))) τ
  have h₀ {x y : (moduleCategory R) _⦋0⦌} {e : SSet.Edge x x} {e' : SSet.Edge y y}
      (hz : Z.app (hoObj x) = Truncated.HomotopyCategory.homMk e.toTruncated) (hxy : x = y)
      (he : e.edge = e'.edge) :
      Truncated.HomotopyCategory.homMk e'.toTruncated = Z.app (hoObj y) := by
    subst hxy
    rw [hz, SSet.Edge.ext he]
  have key (Y : hoFunctor.obj (moduleCategory R)) :
      scalarEnd (CommDGAlgCat.toZeroHomology R.1 a) Y = Z.app Y := by
    obtain ⟨M, rfl⟩ := exists_hoObj_eq Y
    have h₁ : (nerveMap (moduleFunctor R)).app (op ⦋1⦌) (ComposableArrows.mk₁ (τ.app M)) =
        ComposableArrows.mk₁ (moduleHom (τ.app M).hom) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine (scalarEnd_moduleObject _).trans (Eq.trans ?_
      (h₀ (e' := chainMapEdge (homCycleOfHom (τ.app M).hom)) (hZ M)
        ((congrArg ((toModuleCategory R).app (op ⦋0⦌))
          (CoherentNerve.eq_vertexOf_obj _)).trans (toModuleCategory_vertexOf M))
        ((congrArg (fun e => (toModuleCategory R).app (op ⦋1⦌)
          ((CoherentNerve.ofNerve (semifreeModules R).Obj).app (op ⦋1⦌) e)) h₁).trans
            (toModuleCategory_edge (τ.app M).hom))))
    exact congrArg hoClass (congrArg homClass ((Subtype.ext rfl).trans (hτ M).symm))
  exact (congrArg (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).map (key X)).trans
    ((hs (suspensionShiftIso hC) n X).trans (key _).symm)

/-- The shifts are linear. -/
instance linear_shiftFunctor_modules (n : ℤ) :
    (shiftFunctor (StableHomotopy (isStableCategory_moduleCategory R)) n).Linear
      (CommDGAlgCat.zeroHomology R.1) where
  map_smul f r := (Functor.map_comp _ (scalarEnd r _) f).trans
    (congrArg (· ≫ _) (shift_map_scalarEnd r _ n))

end Shift

/-- Modules over the homology in degree zero. -/
abbrev heart : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) ⥤
    StableHomotopy (isStableCategory_moduleCategory R) :=
  heartFunctor R

variable {R} {V W : ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)}

/-- The map of a linear map is the class of any chain map with these values on homology. -/
theorem heart_map_eq {f : V ⟶ W}
    {y : homHomology (heartModule R V).toDGModule (heartModule R W).toDGModule 0}
    (h : heartHomEquiv R V W y = f.hom) : (heart R).map f = hoClass y :=
  congrArg hoClass ((heartHomEquiv R V W).symm_apply_eq.2 h.symm)

/-- Sums go to sums. -/
instance : (heart R).Additive where
  map_add {V W f g} := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
      inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
    obtain ⟨y, hy⟩ := (heartHomEquiv R V W).surjective f.hom
    obtain ⟨z, hz⟩ := (heartHomEquiv R V W).surjective g.hom
    refine (heart_map_eq (y := y + z) ?_).trans ((hoClass_add y z).trans
      (congrArg₂ (· + ·) (heart_map_eq hy) (heart_map_eq hz)).symm)
    rw [heartHomEquiv_apply, map_add, LinearMap.add_comp, LinearMap.comp_add,
      ← heartHomEquiv_apply, ← heartHomEquiv_apply, hy, hz, ModuleCat.hom_add]

/-- Scalars go to scalars. -/
instance : (heart R).Linear (CommDGAlgCat.zeroHomology R.1) where
  map_smul {V W} f r := by
    let := hoPreadditive (isStableCategory_moduleCategory R)
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
      inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
    obtain ⟨y, hy⟩ := (heartHomEquiv R V W).surjective f.hom
    refine (heart_map_eq (y := r • y) ?_).trans ((smul_hoHomEquiv r y).symm.trans
      (congrArg (scalarEnd r _ ≫ ·) (heart_map_eq hy)).symm)
    have h : homologyZeroMap (r • y) = r • homologyZeroMap y := by
      obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
      induction y using QuotientAddGroup.induction_on with
      | H c =>
        refine LinearMap.ext fun z => ?_
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
        rfl
    rw [heartHomEquiv_apply, h, LinearMap.smul_comp, LinearMap.comp_smul, ← heartHomEquiv_apply,
      hy, ModuleCat.hom_smul]

end SatakeTheory.MainEquivalence
