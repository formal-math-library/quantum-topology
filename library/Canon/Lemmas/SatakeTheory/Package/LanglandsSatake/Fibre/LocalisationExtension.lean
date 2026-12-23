import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClosedExtension

/-!
# Localisation at a function is extension from where it is invertible

For a quasi-coherent module `L` let `E` be its extension from the open where `s` is invertible.
The germs of `s` act bijectively on `E`, so `E ⟶ E[1/s]` is invertible, and the kernel and cokernel
of `L ⟶ E` vanish on that open, so they have no localisation. Hence `L[1/s]` is `E`: it is
quasi-coherent and determined on that open.

## Main results

* `LanglandsSatake.nonempty_localisation_iso_extendFromOpen`
* `LanglandsSatake.isQuasicoherentDModule_localisation`
* `LanglandsSatake.isIso_extendFromOpenUnit_localisation`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

open ClassicalLanglands.DerivedTensor (moduleGerm moduleGerm_res)

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (s : Γ(X.left, ⊤))

/-- The open where a function is invertible meets affine opens in affine opens. -/
theorem isAffineOpen_basicOpen_inf {V : X.left.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (X.left.basicOpen s ⊓ V) := by
  rw [inf_comm, ← X.left.basicOpen_res s (homOfLE (le_top : V ≤ ⊤)).op]
  exact hV.basicOpen _

/-- The inclusion of the open where a function is invertible is quasi-compact. -/
theorem quasiCompact_basicOpen_ι : QuasiCompact (X.left.basicOpen s).ι :=
  quasiCompact_iff_forall_isAffineOpen.2 fun V hV => by
    refine ((X.left.basicOpen s).ι.isOpenEmbedding.isInducing.isCompact_iff).2 ?_
    rw [← Scheme.Hom.coe_image, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    exact (isAffineOpen_basicOpen_inf s hV).isCompact

/-- A unit among the functions is one among the operators. -/
theorem isUnit_functionOperator {U : X.left.Opens} {a : Γ(X.left, U)} (h : IsUnit a) :
    IsUnit (functionOperator a) :=
  h.map ((structureToDifferentialOperatorSheaf X).hom.app (op U)).hom

/-- Restricting a function restricts the operator that multiplies by it. -/
theorem map_functionOperator_le {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U)) :
    (differentialOperatorSheaf X).obj.map (homOfLE h).op (functionOperator a) =
      functionOperator (restrictSections X h a) :=
  restrictOperators_mulOn h a

/-- If `s` acts bijectively on the sections over every open, its germs act bijectively. -/
theorem bijective_cutGerm_smul (E : SheafOfModules.{u} (differentialOperatorSheaf X))
    (hb : ∀ W : X.left.Opens, Function.Bijective fun g : E.val.obj (op W) =>
      functionOperator (restrictSections X (le_top : W ≤ ⊤) s) • g) (x : X.left) :
    Function.Bijective fun t : StalkModule X E x => cutGerm s x • t := by
  have hsmul : ∀ (W : X.left.Opens) (hx : x ∈ W) (g : E.val.obj (op W)),
      cutGerm s x • (show StalkModule X E x from moduleGerm E.val W x hx g) =
        moduleGerm E.val W x hx
          (functionOperator (restrictSections X (le_top : W ≤ ⊤) s) • g) := fun W hx g =>
    (congrArg (fun a => a • (show StalkModule X E x from moduleGerm E.val W x hx g))
      (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (le_top : W ≤ ⊤)) x hx s).symm).trans
        (germ_smul_moduleGerm E hx _ g)
  refine ⟨fun t t' h => ?_, fun t => ?_⟩
  · obtain ⟨W, hx, g, g', -, rfl, rfl, -⟩ :=
      exists_two_germs E E t t' (1 : X.left.presheaf.stalk x)
    obtain ⟨V, hV, i, j, he⟩ := TopCat.Presheaf.germ_eq E.val.presheaf x hx hx _ _
      ((hsmul W hx g).symm.trans (h.trans (hsmul W hx g')))
    have hres : ∀ g₀ : E.val.obj (op W),
        resHom E i.le (functionOperator (restrictSections X (le_top : W ≤ ⊤) s) • g₀) =
          functionOperator (restrictSections X (le_top : V ≤ ⊤) s) • resHom E i.le g₀ :=
      fun g₀ => (E.val.map_smul i.op _ g₀).trans (congrArg (· • resHom E i.le g₀)
        ((map_functionOperator_le i.le _).trans
          (congrArg _ (restrictSections_restrictSections X _ _ s))))
    rw [Subsingleton.elim j i] at he
    have e : resHom E i.le g = resHom E i.le g' :=
      (hb V).1 ((hres g).symm.trans (he.trans (hres g')))
    exact ((moduleGerm_res i.le hV g).symm.trans (congrArg _ e)).trans (moduleGerm_res i.le hV g')
  · obtain ⟨W, hx, g, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := E.val) t
    obtain ⟨g', hg'⟩ := (hb W).2 g
    exact ⟨moduleGerm E.val W x hx g', (hsmul W hx g').trans (congrArg _ hg')⟩

/-- The operator of `s` is invertible where `s` is. -/
theorem isUnit_map_functionOperator_basicOpen (W : X.left.Opens) :
    IsUnit ((differentialOperatorSheaf X).obj.map
      (homOfLE (inf_le_right : X.left.basicOpen s ⊓ W ≤ W)).op
        (functionOperator (restrictSections X (le_top : W ≤ ⊤) s))) := by
  rw [map_functionOperator_le, restrictSections_restrictSections]
  exact isUnit_functionOperator (isUnit_restrictSections_basicOpen s inf_le_left)

variable (L : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- `s` acts bijectively on the sections of the extension from where it is invertible. -/
theorem bijective_functionOperator_smul_extendFromOpen (W : X.left.Opens) :
    Function.Bijective
      fun g : ((extendFromOpen (X.left.basicOpen s) (differentialOperatorSheaf X)).obj L).val.obj
        (op W) => functionOperator (restrictSections X (le_top : W ≤ ⊤) s) • g := by
  obtain ⟨v, hv⟩ := isUnit_map_functionOperator_basicOpen s W
  exact hv.subst (motive := fun r => Function.Bijective
    fun g : L.val.obj (op (X.left.basicOpen s ⊓ W)) => r • g) (MulAction.bijective v)

/-- The germs of `s` act bijectively on the extension from where it is invertible. -/
theorem bijective_cutGerm_smul_extendFromOpen (x : X.left) :
    Function.Bijective fun t : StalkModule X
      ((extendFromOpen (X.left.basicOpen s) (differentialOperatorSheaf X)).obj L) x =>
        cutGerm s x • t :=
  bijective_cutGerm_smul s _ (bijective_functionOperator_smul_extendFromOpen s L) x

variable [CharZero k] [Smooth X.hom] {L} (hL : isQuasicoherentDModule X L)

include hL

/-- **Localisation at `s` is extension from the open where `s` is invertible.** -/
theorem nonempty_localisation_iso_extendFromOpen :
    Nonempty ((localisation s).obj L ≅
      (extendFromOpen (X.left.basicOpen s) (differentialOperatorSheaf X)).obj L) := by
  let D := X.left.basicOpen s
  let E := (extendFromOpen D (differentialOperatorSheaf X)).obj L
  let f : L ⟶ E := (extendFromOpenUnit D (differentialOperatorSheaf X)).app L
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) D
  have : QuasiCompact D.ι := quasiCompact_basicOpen_ι s
  have hE : isQuasicoherentDModule X E :=
    isQuasicoherentDModule_extendFromOpen_of_quasiCompact D hL
  have hf : IsIso (F.map f) := isIso_over_extendFromOpenUnit
  have hk : IsZero (F.obj (kernel f)) := (IsZero.iff_id_eq_zero _).2
    ((cancel_mono (F.map (kernel.ι f))).1 (by
      rw [zero_comp, Category.id_comp, ← cancel_mono (F.map f), ← F.map_comp, kernel.condition,
        F.map_zero, zero_comp]))
  have hc : IsZero (F.obj (cokernel f)) := (IsZero.iff_id_eq_zero _).2
    ((cancel_epi (F.map (cokernel.π f))).1 (by
      rw [comp_zero, Category.comp_id, ← cancel_epi (F.map f), ← F.map_comp, cokernel.condition,
        F.map_zero, comp_zero]))
  have hk' := isZero_localisation_of_isZeroOn s (isQuasicoherentDModule_kernel f hL hE)
    ((SheafOfModules.isZero_over_iff _).1 hk)
  have hc' := isZero_localisation_of_isZeroOn s (isQuasicoherentDModule_cokernel f hL hE)
    ((SheafOfModules.isZero_over_iff _).1 hc)
  let G := localisation s
  have : Mono (G.map f) := Preadditive.mono_of_kernel_zero
    ((cancel_epi (PreservesKernel.iso G f).hom).1 (hk'.eq_of_src _ _))
  have : Epi (G.map f) := Preadditive.epi_of_cokernel_zero
    ((cancel_mono (PreservesCokernel.iso G f).inv).1 (hc'.eq_of_tgt _ _))
  have : IsIso (G.map f) := isIso_of_mono_of_epi _
  have : IsIso ((localisationUnit s).app E) :=
    isIso_localisationUnit s (bijective_cutGerm_smul_extendFromOpen s L)
  exact ⟨asIso (G.map f) ≪≫ (asIso ((localisationUnit s).app E)).symm⟩

/-- The localisation of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherentDModule_localisation :
    isQuasicoherentDModule X ((localisation s).obj L) := by
  obtain ⟨e⟩ := nonempty_localisation_iso_extendFromOpen s hL
  have := quasiCompact_basicOpen_ι s
  exact (isQuasicoherentDModule X).prop_of_iso e.symm
    (isQuasicoherentDModule_extendFromOpen_of_quasiCompact _ hL)

/-- **The localisation is determined where `s` is invertible.** -/
theorem isIso_extendFromOpenUnit_localisation :
    IsIso ((extendFromOpenUnit (X.left.basicOpen s) (differentialOperatorSheaf X)).app
      ((localisation s).obj L)) := by
  obtain ⟨e⟩ := nonempty_localisation_iso_extendFromOpen s hL
  exact (NatTrans.isIso_app_iff_of_iso _ e).2
    (isIso_unit_of_bijective_restriction (bijective_restriction_extendFromOpen _))

end SatakePackage.LanglandsSatake

end
