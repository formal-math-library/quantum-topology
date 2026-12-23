/-
Extension of scalars along a map of S-algebras is left adjoint to restriction of scalars.
-/
import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule
import Canon.Lemmas.StableHomotopy.SphereBraidUnit

/-!
# Extension and restriction of scalars over S-algebras

Along a map of S-algebras `f : R → R'` an `R'`-module is an `R`-module, and an `R`-module `M` gives
the `R'`-module `R' ∧_R M`.  The second construction is left adjoint to the first: the unit is
`m ↦ 1 ∧ m`, and the counit is the action `R' ∧_R N → N`.

## Main results

* `CoordinateFree.LSmashStructure.SAlgebra.nonempty_extendScalars_adj_restrictScalars`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace CoordinateFree.LSmashStructure.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R R' : L.SAlgebra} [HasCoequalizers 𝕃.Algebra] (f : R.carrier.obj ⟶ R'.carrier.obj)
  (hfη : R.unit ≫ f = R'.unit)
  (hfφ : R.mul ≫ f = (L.smash.map f).app R.carrier.obj ≫ (L.smash.obj R'.carrier.obj).map f ≫
    R'.mul)

/-- The quotient map `R' ∧ M → R' ∧_R M`. -/
def scalarsπ (M : R.Mod) : (L.smash.obj R'.carrier.obj).obj M.obj.carrier ⟶
    ((extendScalars f hfη hfφ).obj M).obj.carrier :=
  relSmashπ (rightModOfHom f hfη hfφ) M

/-- The action of `R` moves from one factor of `R' ∧_R M` to the other. -/
theorem scalarsπ_condition (M : R.Mod) :
    (L.smash.map ((L.smash.obj R'.carrier.obj).map f ≫ R'.mul)).app M.obj.carrier ≫
        scalarsπ f hfη hfφ M =
      (L.assoc R'.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
        (L.smash.obj R'.carrier.obj).map M.obj.act ≫ scalarsπ f hfη hfφ M :=
  (relSmashπ_condition (rightModOfHom f hfη hfφ) M).trans (Category.assoc _ _ _)

/-- The map `M → R' ∧_R M` that sends `m` to `1 ∧ m`. -/
def oneSmash (M : R.Mod) : M.obj.carrier ⟶ ((extendScalars f hfη hfφ).obj M).obj.carrier :=
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  inv (L.unitMap.app M.obj.carrier) ≫ (L.smash.map R'.unit).app M.obj.carrier ≫
    scalarsπ f hfη hfφ M

/-- The map `m ↦ 1 ∧ m` in terms of the unit of `R'`. -/
theorem unitMap_oneSmash (M : R.Mod) : L.unitMap.app M.obj.carrier ≫ oneSmash f hfη hfφ M =
    (L.smash.map R'.unit).app M.obj.carrier ≫ scalarsπ f hfη hfφ M :=
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  IsIso.hom_inv_id_assoc _ _

/-- In `R' ∧_R M` one has `1 ∧ r m = f r ∧ m`. -/
theorem act_oneSmash (M : R.Mod) : M.obj.act ≫ oneSmash f hfη hfφ M =
    (L.smash.map f).app M.obj.carrier ≫ scalarsπ f hfη hfφ M := by
  have : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) :=
    L.isSModule_smash R.carrier.property _
  have h₁ := L.unitMap.naturality M.obj.act
  have h₂ := L.unitMap.naturality f
  simp only [Functor.id_obj, Functor.id_map] at h₁ h₂
  rw [← cancel_epi (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)),
    ← cancel_epi (L.assoc L.sphere R.carrier.obj M.obj.carrier).hom, ← reassoc_of% h₁,
    unitMap_oneSmash, (L.smash.map R'.unit).naturality_assoc,
    ← reassoc_of% (L.assoc_naturality_left R'.unit R.carrier.obj M.obj.carrier),
    ← scalarsπ_condition, reassoc_of% (L.unitMap_assoc R.carrier.obj M.obj.carrier),
    ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← h₂, ← (L.smash.map R'.unit).naturality_assoc, R'.unit_mul]

/-- The action on `R' ∧_R M`, on the quotient map. -/
theorem map_scalarsπ_act (M : R.Mod) :
    (L.smash.obj R'.carrier.obj).map (scalarsπ f hfη hfφ M) ≫
        ((extendScalars f hfη hfφ).obj M).obj.act =
      (L.assoc R'.carrier.obj R'.carrier.obj M.obj.carrier).inv ≫
        (L.smash.map R'.mul).app M.obj.carrier ≫ scalarsπ f hfη hfφ M :=
  extendScalars_obj_act f hfη hfφ M

/-- In `R' ∧_R M` one has `r' (1 ∧ m) = r' ∧ m`. -/
theorem map_oneSmash_act (M : R.Mod) :
    (L.smash.obj R'.carrier.obj).map (oneSmash f hfη hfφ M) ≫
      ((extendScalars f hfη hfφ).obj M).obj.act = scalarsπ f hfη hfφ M := by
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  have h := L.assoc_comp_map_unitMap R'.carrier.obj M.obj.carrier
  refine (cancel_epi ((L.assoc R'.carrier.obj L.sphere M.obj.carrier).hom ≫
    (L.smash.obj R'.carrier.obj).map (L.unitMap.app M.obj.carrier))).1 ?_
  rw [Category.assoc, ← Functor.map_comp_assoc, unitMap_oneSmash, Functor.map_comp_assoc,
    map_scalarsπ_act, ← reassoc_of% (L.assoc_naturality_middle R'.carrier.obj R'.unit
      M.obj.carrier), Iso.hom_inv_id_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    R'.mul_unit, h]

/-- The map `m ↦ 1 ∧ m` as a map of `R`-modules. -/
def oneSmashHom (M : R.Mod) :
    M ⟶ (restrictScalars f hfη hfφ).obj ((extendScalars f hfη hfφ).obj M) :=
  ObjectProperty.homMk ⟨oneSmash f hfη hfφ M, by
    change (L.smash.obj R.carrier.obj).map (oneSmash f hfη hfφ M) ≫ (L.smash.map f).app _ ≫
      ((extendScalars f hfη hfφ).obj M).obj.act = M.obj.act ≫ oneSmash f hfη hfφ M
    rw [(L.smash.map f).naturality_assoc, map_oneSmash_act, act_oneSmash]⟩

/-- The map `R' ∧_R g`, on the quotient maps. -/
theorem scalarsπ_map {M M' : R.Mod} (g : M ⟶ M') :
    scalarsπ f hfη hfφ M ≫ ((extendScalars f hfη hfφ).map g).hom.hom =
      (L.smash.obj R'.carrier.obj).map g.hom.hom ≫ scalarsπ f hfη hfφ M' :=
  relSmashπ_extendScalars_map f hfη hfφ g

/-- The action of `R'` on an `R'`-module `N` as a map `R' ∧_R N → N`. -/
def relAct (N : R'.Mod) :
    ((extendScalars f hfη hfφ).obj ((restrictScalars f hfη hfφ).obj N)).obj.carrier ⟶
      N.obj.carrier :=
  coequalizer.desc N.obj.act (by
    change (L.smash.map ((L.smash.obj R'.carrier.obj).map f ≫ R'.mul)).app N.obj.carrier ≫
      N.obj.act = ((L.assoc _ _ _).hom ≫ (L.smash.obj R'.carrier.obj).map
        ((L.smash.map f).app N.obj.carrier ≫ N.obj.act)) ≫ N.obj.act
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, N.obj.act_assoc,
      reassoc_of% (L.assoc_naturality_middle R'.carrier.obj f N.obj.carrier), Functor.map_comp,
      Category.assoc, Category.assoc])

/-- The map `R' ∧_R N → N` on the quotient map. -/
theorem scalarsπ_relAct (N : R'.Mod) :
    scalarsπ f hfη hfφ ((restrictScalars f hfη hfφ).obj N) ≫ relAct f hfη hfφ N = N.obj.act :=
  coequalizer.π_desc _ _

/-- The map `R' ∧_R N → N` as a map of `R'`-modules. -/
def relActHom (N : R'.Mod) :
    (extendScalars f hfη hfφ).obj ((restrictScalars f hfη hfφ).obj N) ⟶ N :=
  ObjectProperty.homMk ⟨relAct f hfη hfφ N, by
    have : Epi ((L.smash.obj R'.carrier.obj).map
        (scalarsπ f hfη hfφ ((restrictScalars f hfη hfφ).obj N))) :=
      epi_smash_relSmashπ _ _ _
    rw [← cancel_epi ((L.smash.obj R'.carrier.obj).map
        (scalarsπ f hfη hfφ ((restrictScalars f hfη hfφ).obj N))), ← Functor.map_comp_assoc,
      scalarsπ_relAct, reassoc_of% (map_scalarsπ_act f hfη hfφ), scalarsπ_relAct]
    exact ((Iso.inv_comp_eq _).2 N.obj.act_assoc).symm⟩

/-- **Extension of scalars is left adjoint to restriction of scalars** along a map of
S-algebras. -/
theorem nonempty_extendScalars_adj_restrictScalars :
    Nonempty (extendScalars f hfη hfφ ⊣ restrictScalars f hfη hfφ) := by
  refine ⟨Adjunction.mkOfUnitCounit
    { unit := { app := oneSmashHom f hfη hfφ
                naturality := fun M M' g => ObjectProperty.hom_ext _
                  (LSmashStructure.ModuleSpectrum.Hom.ext ?_) }
      counit := { app := relActHom f hfη hfφ
                  naturality := fun N N' g => ObjectProperty.hom_ext _
                    (LSmashStructure.ModuleSpectrum.Hom.ext (relSmash_hom_ext ?_)) }
      left_triangle := NatTrans.ext (funext fun M => ObjectProperty.hom_ext _
        (LSmashStructure.ModuleSpectrum.Hom.ext (relSmash_hom_ext ?_)))
      right_triangle := NatTrans.ext (funext fun N => ObjectProperty.hom_ext _
        (LSmashStructure.ModuleSpectrum.Hom.ext ?_)) }⟩
  · have : IsIso (L.unitMap.app M.obj.carrier) := M.property
    have h := L.unitMap.naturality g.hom.hom
    refine (cancel_epi (L.unitMap.app M.obj.carrier)).1 ?_
    change L.unitMap.app M.obj.carrier ≫ g.hom.hom ≫ oneSmash f hfη hfφ M' =
      L.unitMap.app M.obj.carrier ≫ oneSmash f hfη hfφ M ≫ ((extendScalars f hfη hfφ).map g).hom.hom
    simp only [Functor.id_obj, Functor.id_map] at h
    rw [← reassoc_of% h, unitMap_oneSmash, reassoc_of% (unitMap_oneSmash f hfη hfφ M),
      scalarsπ_map, (L.smash.map R'.unit).naturality_assoc]
  · change scalarsπ f hfη hfφ ((restrictScalars f hfη hfφ).obj N) ≫
        ((extendScalars f hfη hfφ).map ((restrictScalars f hfη hfφ).map g)).hom.hom ≫
          relAct f hfη hfφ N' =
      scalarsπ f hfη hfφ ((restrictScalars f hfη hfφ).obj N) ≫ relAct f hfη hfφ N ≫ g.hom.hom
    rw [reassoc_of% (scalarsπ_map f hfη hfφ ((restrictScalars f hfη hfφ).map g)),
      scalarsπ_relAct, reassoc_of% (scalarsπ_relAct f hfη hfφ N)]
    exact g.hom.comm
  · change scalarsπ f hfη hfφ M ≫
        ((extendScalars f hfη hfφ).map (oneSmashHom f hfη hfφ M)).hom.hom ≫ 𝟙 _ ≫
          relAct f hfη hfφ ((extendScalars f hfη hfφ).obj M) = scalarsπ f hfη hfφ M ≫ 𝟙 _
    rw [Category.id_comp, reassoc_of% (scalarsπ_map f hfη hfφ (oneSmashHom f hfη hfφ M)),
      scalarsπ_relAct, Category.comp_id]
    exact map_oneSmash_act f hfη hfφ M
  · have : IsIso (L.unitMap.app N.obj.carrier) := N.property
    refine (cancel_epi (L.unitMap.app N.obj.carrier)).1 ?_
    change L.unitMap.app ((restrictScalars f hfη hfφ).obj N).obj.carrier ≫
        oneSmash f hfη hfφ ((restrictScalars f hfη hfφ).obj N) ≫ 𝟙 _ ≫ relAct f hfη hfφ N =
      L.unitMap.app N.obj.carrier ≫ 𝟙 _
    rw [Category.id_comp, reassoc_of% (unitMap_oneSmash f hfη hfφ), scalarsπ_relAct,
      Category.comp_id]
    exact N.obj.act_unit

end CoordinateFree.LSmashStructure.SAlgebra
