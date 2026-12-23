import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictedHeart
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Modules over an ordinary algebra in the derived category of its resolution

The modules over an ordinary algebra `B` are objects of the derived category of its resolution,
compatibly with restriction of scalars.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ordinaryModules`
* `SatakeTheory.MainEquivalence.nonempty_freeModule_iso`: the module `B` is the algebra.
* `SatakeTheory.MainEquivalence.nonempty_restrict_ordinaryModules`: restriction of scalars.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

section

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The endomorphisms of the algebra are scalars. -/
theorem bijective_smul_id_freeModule :
    Function.Bijective fun r : zeroHomology R.1 => r • 𝟙 (freeModule R) := by
  have h : (fun r : zeroHomology R.1 => r • 𝟙 (freeModule R)) =
      fun r => scalarEnd r (freeModule R) := funext fun r => smul_id_eq_scalarEnd _ _
  rw [h]
  exact bijective_scalarEnd_unitObject

/-- An algebra with homology in degree zero alone is a module over it. -/
theorem nonempty_freeModule_iso_heart
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0) :
    Nonempty (freeModule R ≅ (heart R).obj (ModuleCat.of _ (zeroHomology R.1))) := by
  obtain ⟨V, ⟨i⟩⟩ := essImage_heart hR
  let L : zeroHomology R.1 →ₗ[zeroHomology R.1] V :=
    LinearMap.toSpanSingleton _ _ (homHeartEquiv R V i.inv)
  have hL : Function.Bijective L := by
    have h : (L : zeroHomology R.1 → V) =
        homHeartEquiv R V ∘ (fun f => f ≫ i.inv) ∘ fun r => r • 𝟙 (freeModule R) :=
      funext fun r => by
        change r • homHeartEquiv R V i.inv = homHeartEquiv R V ((r • 𝟙 _) ≫ i.inv)
        rw [Linear.smul_comp, Category.id_comp, map_smul]
    rw [h]
    exact (homHeartEquiv R V).bijective.comp
      (((isIso_iff_yoneda_map_bijective _).1 (inferInstanceAs (IsIso i.inv)) _).comp
        bijective_smul_id_freeModule)
  exact ⟨i.symm ≪≫ (heart R).mapIso (LinearEquiv.ofBijective L hL).toModuleIso.symm⟩

end

variable (B : CommAlgCat.{u} k)

/-- The resolution of an ordinary algebra has homology in degree zero alone. -/
theorem hom_shift_freeModule_eq_zero {n : ℤ} (hn : n ≠ 0)
    (f : (freeModule (resolvedObj k B))⟦n⟧ ⟶ freeModule (resolvedObj k B)) : f = 0 := by
  let := hoPreadditive (isStableCategory_moduleCategory (resolvedObj k B))
  let := suspensionHasShift (isStableCategory_moduleCategory (resolvedObj k B))
  refine (forall_hom_shift_eq_zero_iff (suspensionShiftIso (isStableCategory_moduleCategory _))
    (SemifreeModule.unit (resolvedObj k B).1.obj) n).2 ?_ f
  exact (SemifreeModule.homologyVanishes_unit_iff _).2 fun a ha hd => mem_homogeneousBoundaries.1
    (mem_homogeneousBoundaries_resolvedObj B hn ⟨a, mem_homogeneousCycles.2 ⟨ha, hd⟩⟩)

/-- Modules over an ordinary algebra, in the derived category of its resolution. -/
def ordinaryModules : ModuleCat.{u} B ⥤
    StableHomotopy (isStableCategory_moduleCategory (resolvedObj k B)) :=
  ModuleCat.restrictScalars (resolvedZeroHomologyEquiv B).toRingHom ⋙ heart (resolvedObj k B)

instance : (ordinaryModules B).Additive :=
  have h (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : (heart R).Additive := inferInstance
  have := h (resolvedObj k B)
  inferInstanceAs (ModuleCat.restrictScalars (resolvedZeroHomologyEquiv B).toRingHom ⋙
    heart (resolvedObj k B)).Additive

instance : (ordinaryModules B).Full :=
  have h (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : (heart R).Full := inferInstance
  have := h (resolvedObj k B)
  inferInstanceAs (ModuleCat.restrictScalars (resolvedZeroHomologyEquiv B).toRingHom ⋙
    heart (resolvedObj k B)).Full

/-- The module `B` is the algebra. -/
theorem nonempty_freeModule_iso : Nonempty (freeModule (resolvedObj k B) ≅
    (ordinaryModules B).obj (ModuleCat.of B B)) := by
  obtain ⟨i⟩ := nonempty_freeModule_iso_heart fun n hn f => hom_shift_freeModule_eq_zero B hn f
  let e : zeroHomology (resolvedObj k B).1 ≃ₗ[zeroHomology (resolvedObj k B).1]
      (ModuleCat.restrictScalars (resolvedZeroHomologyEquiv B).toRingHom).obj (ModuleCat.of B B) :=
    { resolvedZeroHomologyEquiv B with
      map_smul' := fun r s => map_mul (resolvedZeroHomologyEquiv B) r s }
  exact ⟨i ≪≫ (heart _).mapIso e.toModuleIso⟩

/-- Every module over the homology of the resolution is one over the algebra. -/
theorem nonempty_ordinaryModules_iso
    (V : ModuleCat.{u} (zeroHomology (resolvedObj k B).1)) :
    Nonempty ((ordinaryModules B).obj ((ModuleCat.restrictScalars
      (resolvedZeroHomologyEquiv B).symm.toRingHom).obj V) ≅ (heart _).obj V) := by
  let e : (ModuleCat.restrictScalars (resolvedZeroHomologyEquiv B).toRingHom).obj
      ((ModuleCat.restrictScalars (resolvedZeroHomologyEquiv B).symm.toRingHom).obj V)
        ≃ₗ[zeroHomology (resolvedObj k B).1] V :=
    { AddEquiv.refl V with
      map_smul' := fun r v => congrArg (· • (show V from v))
        ((resolvedZeroHomologyEquiv B).symm_apply_apply r) }
  exact ⟨(heart _).mapIso e.toModuleIso⟩

variable {B}

/-- Maps from the shifts of the algebra to a module vanish. -/
theorem hom_shift_ordinaryModules_eq_zero {n : ℤ} (hn : n ≠ 0) (V : ModuleCat.{u} B)
    (f : (freeModule (resolvedObj k B))⟦n⟧ ⟶ (ordinaryModules B).obj V) : f = 0 :=
  hom_shift_heart_eq_zero hn _ f

/-- The elements of a module are the maps from the algebra. -/
theorem exists_elements : ∃ E : ∀ V : ModuleCat.{u} B,
    (freeModule (resolvedObj k B) ⟶ (ordinaryModules B).obj V) ≃+ V,
      ∀ (V W : ModuleCat.{u} B) (f : V ⟶ W) (a),
        E W (a ≫ (ordinaryModules B).map f) = f (E V a) := by
  have h (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
      ∃ E : ∀ V : ModuleCat.{u} (zeroHomology R.1), (freeModule R ⟶ (heart R).obj V) ≃+ V,
        ∀ (V W : ModuleCat.{u} (zeroHomology R.1)) (f : V ⟶ W) (a),
          E W (a ≫ (heart R).map f) = f (E V a) :=
    ⟨fun V => (homHeartEquiv R V).toAddEquiv, fun _ _ f a => homHeartEquiv_comp_map f a⟩
  obtain ⟨E, hE⟩ := h (resolvedObj k B)
  let F := ModuleCat.restrictScalars.{u} (resolvedZeroHomologyEquiv B).toRingHom
  exact ⟨fun V => E (F.obj V), fun V W f a => hE _ _ (F.map f) a⟩

/-- **Short exact sequences of modules go to triangles.** -/
theorem exists_triangle_ordinaryModules (S : ShortComplex (ModuleCat.{u} B)) (hS : S.ShortExact) :
    ∃ δ, Triangle.mk ((ordinaryModules B).map S.f) ((ordinaryModules B).map S.g) δ ∈
      distTriang (StableHomotopy (isStableCategory_moduleCategory (resolvedObj k B))) :=
  exists_triangle_heart (S.map (ModuleCat.restrictScalars _)) (hS.map_of_exact _)

variable {C : CommAlgCat.{u} k} (f : B ⟶ C)
  {H : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k C)) ⥤
    StableHomotopy (isStableCategory_moduleCategory (resolvedObj k B))}
  (adj : extendScalars (R := resolvedObj k B) (S := resolvedObj k C)
    (resolutionMap ((degreeZeroAlgebras k).map f)) ⊣ H)

include adj

/-- **Restriction of scalars.** -/
theorem nonempty_restrict_ordinaryModules : Nonempty (ordinaryModules C ⋙ H ≅
    ModuleCat.restrictScalars f.hom.toRingHom ⋙ ordinaryModules B) := by
  obtain ⟨i⟩ := nonempty_restrict_heart adj
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((ModuleCat.restrictScalarsComp' _ _ _ rfl).symm ≪≫ ModuleCat.restrictScalarsCongr
        (RingHom.ext fun r => resolvedZeroHomologyEquiv_natural f r) ≪≫
          ModuleCat.restrictScalarsComp' _ _ _ rfl) _ ≪≫ Functor.associator _ _ _⟩

end SatakeTheory.MainEquivalence
