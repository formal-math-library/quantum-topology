import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension
import Canon.Lemmas.StatementNotions.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.EssentialImage

/-!
# Modules on a stable cover are equivariant sheaves on the scheme

On a smooth variety with an action of the multiplicative group, glued from the members of a stable
affine cover closed under intersection, the equivariant quasi-coherent sheaves are the
quasi-coherent modules on the cover, that is the compatible families of graded modules over the
functions on the members, and the coherent sheaves are the coherent modules.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.toQuasicoherentModules`: the module on the cover of an equivariant
  quasi-coherent sheaf.
* `FurtherTheory.EquivariantSheaf.isEquivalence_toQuasicoherentModules`: an equivalence.
* `FurtherTheory.EquivariantSheaf.isCoherent_toCoverModules_iff`: coherent sheaves.
* `FurtherTheory.EquivariantSheaf.isEquivalence_toCoherentModules`: the equivalence for these.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry GradedRingDiagram
open ComplementaryLemmas StatementNotions.EquivariantSheaf
open FurtherNotions.EquivariantSheaf (memberFunction)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

/-- The module on the cover of an equivariant sheaf on the scheme. -/
def toCoverModules : EquivariantQcSheaf multiplicativeGroup (overScheme X) ⥤ X.Modules :=
  toGradedSections ⋙ (toGradedSystem X).inv

instance : (toCoverModules (X := X)).Full :=
  inferInstanceAs (toGradedSections ⋙ (toGradedSystem X).inv).Full

instance : (toCoverModules (X := X)).Faithful :=
  inferInstanceAs (toGradedSections ⋙ (toGradedSystem X).inv).Faithful

/-- Its graded modules are the sections of the sheaf. -/
def toGradedSystemIso (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) :
    (toGradedSystem X).obj (toCoverModules.obj E) ≅ gradedSections E :=
  (toGradedSystem X).asEquivalence.counitIso.app _

/-- It is quasi-coherent. -/
theorem isQuasicoherent_toCoverModules
    (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) :
    isQuasicoherent X (toCoverModules.obj E) :=
  sectionsLocalize_toGradedSystem_iff.1
    (.of_iso (toGradedSystemIso E).symm (sectionsLocalize_gradedSections E))

/-- Every quasi-coherent module on the cover comes from an equivariant sheaf. -/
theorem exists_iso_toCoverModules {M : X.Modules} (hM : isQuasicoherent X M) :
    ∃ E : EquivariantQcSheaf multiplicativeGroup (overScheme X),
      Nonempty (toCoverModules.obj E ≅ M) := by
  obtain ⟨E, ⟨e⟩⟩ := exists_iso_gradedSections (sectionsLocalize_toGradedSystem_iff.2 hM)
  exact ⟨E, ⟨(toGradedSystem X).preimageIso (toGradedSystemIso E ≪≫ e)⟩⟩

/-- The functor from equivariant quasi-coherent sheaves to quasi-coherent modules on the cover. -/
def toQuasicoherentModules : EquivariantQcSheaf multiplicativeGroup (overScheme X) ⥤
    (isQuasicoherent X).FullSubcategory :=
  (isQuasicoherent X).lift toCoverModules isQuasicoherent_toCoverModules

/-- **Equivariant quasi-coherent sheaves are the quasi-coherent modules on the cover.** -/
instance isEquivalence_toQuasicoherentModules :
    (toQuasicoherentModules (X := X)).IsEquivalence where
  full := inferInstanceAs ((isQuasicoherent X).lift _ _).Full
  faithful := inferInstanceAs ((isQuasicoherent X).lift _ _).Faithful
  essSurj := ⟨fun M => by
    obtain ⟨E, ⟨e⟩⟩ := exists_iso_toCoverModules M.property
    exact ⟨E, ⟨(isQuasicoherent X).isoMk e⟩⟩⟩

/-! ### Coherent sheaves -/

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The graded modules of the module on the cover are finitely generated if the sections are. -/
theorem finite_tot_iff (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) (U : P) :
    Module.Finite (X.ring U) (Tot (toCoverModules.obj E) U) ↔
      Module.Finite Γ(coverScheme X, member X U) Γ(E.sheaf, member X U) := by
  have h := Module.Finite.equiv_iff (R := X.ring U)
    (LinearEquiv.ofLinearMap ((toGradedSystemIso E).hom.app U) ((toGradedSystemIso E).inv.app U)
      congr(($((toGradedSystemIso E).inv_hom_id)).app U)
      congr(($((toGradedSystemIso E).hom_inv_id)).app U))
  let σ : X.ring U ≃+* Γ(coverScheme X, member X U) := memberFunction X U
  let f : MemberSections E.sheaf U →ₛₗ[σ.toRingHom] Γ(E.sheaf, member X U) :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let g : Γ(E.sheaf, member X U) →ₛₗ[σ.symm.toRingHom] MemberSections E.sheaf U :=
    { toFun := id, map_add' := fun _ _ => rfl
      map_smul' := fun a m => congrArg (· • m) (σ.apply_symm_apply a).symm }
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  exact h.trans ⟨fun h => .of_surjective (hM := h) f fun m => ⟨m, rfl⟩,
    fun h => .of_surjective (hM := h) g fun m => ⟨m, rfl⟩⟩

/-- **The module on the cover is coherent if and only if the sheaf is.** -/
theorem isCoherent_toCoverModules_iff
    (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) :
    IsCoherent (toCoverModules.obj E) ↔ Scheme.Modules.coherent E.sheaf := by
  have := E.quasicoherent
  rw [isCoherent_iff]
  refine ⟨fun h => ⟨E.quasicoherent, Scheme.Modules.hasFiniteSections_of_iSup_eq_top (member X)
    (isAffineOpen_member X) (iSup_member X) fun U => (finite_tot_iff E U).1 (h.2 U)⟩,
    fun h => ⟨isQuasicoherent_toCoverModules E, fun U =>
      (finite_tot_iff E U).2 (h.2 _ (isAffineOpen_member X U))⟩⟩

/-- The coherent equivariant sheaves. -/
def isCoherentSheaf : ObjectProperty (EquivariantQcSheaf multiplicativeGroup (overScheme X)) :=
  fun E => Scheme.Modules.coherent E.sheaf

/-- The functor from equivariant coherent sheaves to coherent modules on the cover. -/
def toCoherentModules : (isCoherentSheaf (X := X)).FullSubcategory ⥤
    (isCoherent X).FullSubcategory :=
  (isCoherent X).lift (isCoherentSheaf.ι ⋙ toCoverModules)
    fun E => (isCoherent_toCoverModules_iff E.obj).2 E.property

/-- **Equivariant coherent sheaves are the coherent modules on the cover.** -/
instance isEquivalence_toCoherentModules : (toCoherentModules (X := X)).IsEquivalence where
  full := inferInstanceAs ((isCoherent X).lift _ _).Full
  faithful := inferInstanceAs ((isCoherent X).lift _ _).Faithful
  essSurj := ⟨fun M => by
    obtain ⟨E, ⟨e⟩⟩ := exists_iso_toCoverModules (isCoherent_iff.1 M.property).1
    exact ⟨⟨E, (isCoherent_toCoverModules_iff E).1 ((isCoherent X).prop_of_iso e.symm M.property)⟩,
      ⟨(isCoherent X).isoMk e⟩⟩⟩

end FurtherTheory.EquivariantSheaf
