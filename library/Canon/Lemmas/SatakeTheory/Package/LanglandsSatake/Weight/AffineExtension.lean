import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.AffineSections
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.IntermediateExistence
import Mathlib.Tactic.Clean

/-!
# Extensions of sections on an affine open from those of sheaves

Let `Q` be quasi-coherent and determined on an affine open `U`. If the extensions of a
quasi-coherent `A` by `Q` vanish, every extension of the sections of `A` on `U` by those of `Q`
with finitely presented middle term splits: it is realised by modules determined on `U`, and the
unit of `A` lifts to it.

## Main results

* `LanglandsSatake.exists_rightInverse_of_subsingleton_ext`.
-/

universe u w

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands TopologicalSpace Abelian

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra opRing SheafOfModules.hasExt

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens}

/-- The inverse of a bijective linear map. -/
theorem exists_isLinearMap_inverse {D A B : Type*} [Semiring D] [AddCommMonoid A] [Module D A]
    [AddCommMonoid B] [Module D B] {f : A → B} (hf : IsLinearMap D f) (h : Function.Bijective f) :
    ∃ g : B → A, IsLinearMap D g ∧ (∀ x, g (f x) = x) ∧ ∀ y, f (g y) = y :=
  let e := LinearEquiv.ofBijective (hf.mk' f) h
  ⟨e.symm, e.symm.toLinearMap.isLinear, e.symm_apply_apply, e.apply_symm_apply⟩

omit [CharZero k] in
/-- A map of quasi-coherent modules determined on an affine open is an epimorphism when it is
surjective on the sections there. -/
theorem epi_of_surjective_app [IsSeparated X.hom] (hU : IsAffineOpen U)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N)
    (hMd : ∀ V : X.left.Opens,
      Function.Bijective (M.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (hNd : ∀ V : X.left.Opens,
      Function.Bijective (N.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    {g : M ⟶ N} (hg : Function.Surjective (g.val.app (op U))) : Epi g := zeta% clean% by
  have hsep : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  let C := cokernel g
  have hC : isQuasicoherentDModule X C := isQuasicoherentDModule_cokernel g hM hN
  have hCU : ∀ m : sectionsModule X C U, m = 0 := fun m => by
    obtain ⟨y, rfl⟩ := app_surjective_of_epi hU (cokernel.π g) hN hC m
    exact (app_cokernel_π_eq_zero_iff hU g hM hN y).2 (hg y)
  have hover : IsZero (C.over U) := (IsZero.iff_id_eq_zero _).2 (hom_over_ext hU hC fun m => by
    rw [hCU m]
    exact (SheafOfModules.overApp_zero (𝟙 (C.over U)) le_rfl).trans
      (SheafOfModules.overApp_zero (0 : C.over U ⟶ C.over U) le_rfl).symm)
  have h0 := (SheafOfModules.isZero_over_iff C).1 hover
  have hzero : IsZeroOn C ⊤ := isZeroOn_of_subsingleton fun V m _ _ => by
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨y, rfl⟩ := app_surjective_of_epi V.2 (cokernel.π g) hN hC z
    refine (app_cokernel_π_eq_zero_iff V.2 g hM hN y).2 ?_
    have hW : IsAffineOpen (V.1 ⊓ U) := V.2.inf hU
    obtain ⟨x, hx⟩ := (app_cokernel_π_eq_zero_iff hW g hM hN
      (N.val.map (homOfLE (inf_le_left : V.1 ⊓ U ≤ V.1)).op y)).1
        (@Subsingleton.elim _ (h0 _ inf_le_right) _ _)
    obtain ⟨x', rfl⟩ := (hMd V.1).2 x
    exact ⟨x', (hNd V.1).1 ((PresheafOfModules.naturality_apply g.val
      (homOfLE (inf_le_left : V.1 ⊓ U ≤ V.1)).op x').symm.trans hx)⟩
  refine Abelian.epi_of_cokernel_π_eq_zero g (IsZero.eq_of_tgt ?_ _ _)
  rw [IsZero.iff_id_eq_zero]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ?_)
  ext s
  exact @Subsingleton.elim _ (hzero V.unop le_top) _ _

omit [CharZero k] [Smooth X.hom] in
/-- The kernel of a map of modules determined on an open is determined on it. -/
theorem bijective_restriction_kernel {L B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : L ⟶ B) {V W : X.left.Opens} (r : W ≤ V)
    (hL : Function.Bijective (L.val.map (homOfLE r).op))
    (hB : Function.Injective (B.val.map (homOfLE r).op)) :
    Function.Bijective ((kernel g).val.map (homOfLE r).op) := by
  refine ⟨fun a b hab => app_injective_of_mono (kernel.ι g) V (hL.1 ?_), fun z => ?_⟩
  · exact (PresheafOfModules.naturality_apply (kernel.ι g).val (homOfLE r).op a).symm.trans
      ((congrArg _ hab).trans (PresheafOfModules.naturality_apply (kernel.ι g).val _ b))
  · obtain ⟨y, hy⟩ := hL.2 ((kernel.ι g).val.app (op W) z)
    have hk : g.val.app (op W) ((kernel.ι g).val.app (op W) z) = 0 :=
      congr(($(kernel.condition g)).val.app (op W) z)
    have hgy : g.val.app (op V) y = 0 := hB
      ((PresheafOfModules.naturality_apply g.val (homOfLE r).op y).symm.trans
        ((congrArg (g.val.app (op W)) hy).trans (hk.trans (map_zero _).symm)))
    obtain ⟨t, rfl⟩ := exists_kernel_app_eq g V hgy
    exact ⟨t, app_injective_of_mono (kernel.ι g) W
      ((PresheafOfModules.naturality_apply (kernel.ι g).val (homOfLE r).op t).trans hy)⟩

/-- A sequence of modules determined on an affine open that is exact at its first two terms on the
sections there identifies the first with the kernel. -/
theorem isIso_kernel_lift_of_exact_sections (hU : IsAffineOpen U)
    {Q L B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hQ : isQuasicoherentDModule X Q) (hL : isQuasicoherentDModule X L)
    (hB : isQuasicoherentDModule X B)
    (hQd : ∀ V : X.left.Opens,
      Function.Bijective (Q.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (hLd : ∀ V : X.left.Opens,
      Function.Bijective (L.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (hBd : ∀ V : X.left.Opens,
      Function.Bijective (B.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    {ι : Q ⟶ L} {g : L ⟶ B} (hw : ι ≫ g = 0) (hi : Function.Injective (ι.val.app (op U)))
    (hex : ∀ z, g.val.app (op U) z = 0 → ∃ m, ι.val.app (op U) m = z) :
    IsIso (kernel.lift g ι hw) := by
  have hl : ∀ m, (kernel.ι g).val.app (op U) ((kernel.lift g ι hw).val.app (op U) m) =
      ι.val.app (op U) m := fun m => congr(($(kernel.lift_ι g ι hw)).val.app (op U) m)
  have hlU : Function.Bijective ((kernel.lift g ι hw).val.app (op U)) := by
    refine ⟨fun a b hab => hi ?_, fun z => ?_⟩
    · exact (hl a).symm.trans ((congrArg _ hab).trans (hl b))
    obtain ⟨m, hm⟩ := hex ((kernel.ι g).val.app (op U) z)
      congr(($(kernel.condition g)).val.app (op U) z)
    exact ⟨m, app_injective_of_mono (kernel.ι g) U ((hl m).trans hm)⟩
  obtain ⟨φ, hφ, hφl, hlφ⟩ := exists_isLinearMap_inverse (isLinearMap_app _ U) hlU
  have hK : isQuasicoherentDModule X (kernel g) := isQuasicoherentDModule_kernel g hL hB
  have hKd : ∀ V : X.left.Opens,
      Function.Bijective ((kernel g).val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := fun V =>
    bijective_restriction_kernel g inf_le_left (hLd V) (hBd V).1
  obtain ⟨l', hl'⟩ := exists_hom_app_eq_of_determined hU hK hQd hφ
  exact ⟨l', hom_ext_of_determined hU hQ hQd fun m => (hl' _).trans (hφl m),
    hom_ext_of_determined hU hK hKd fun m => (congrArg _ (hl' m)).trans (hlφ m)⟩

/-- A map to the target of an epimorphism lifts when the extensions of its source by an object
isomorphic to the kernel vanish. -/
theorem exists_lift_of_subsingleton_ext {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    {A Q L B : C} (g : L ⟶ B) [Epi g] (l : Q ⟶ kernel g) [IsIso l]
    (hext : Subsingleton (Ext.{w} A Q 1)) (f : A ⟶ B) : ∃ t : A ⟶ L, t ≫ g = f := by
  have hS : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_kernel g }
  have hδ : (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 := by
    have hx := fun z : Ext.{w} A (kernel g) 1 =>
      show z = (z.comp (Ext.mk₀ (inv l)) (add_zero 1)).comp (Ext.mk₀ l) (add_zero 1) by
        rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
          Ext.comp_mk₀_id]
    rw [hx (Ext.comp _ _ _), hext.elim (Ext.comp _ _ _) (0 : Ext.{w} A Q 1), Ext.zero_comp]
  obtain ⟨t', ht'⟩ := Ext.covariant_sequence_exact₃ A hS (Ext.mk₀ f) (zero_add 1) hδ
  obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective _ _).2 t'
  exact ⟨t, (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans ht')⟩

/-- **Splitting on an affine open.** Extensions of sections by those of a module determined on the
open split when the extensions of the sheaves vanish. -/
theorem exists_rightInverse_of_subsingleton_ext [IsSeparated X.hom] (hU : IsAffineOpen U)
    {A Q : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hA : isQuasicoherentDModule X A) (hQ : isQuasicoherentDModule X Q)
    (hQd : ∀ V : X.left.Opens,
      Function.Bijective (Q.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op))
    (hext : Subsingleton (Ext.{u} A Q 1))
    {E : Type u} [AddCommGroup E] [Module (differentialOperatorsOn X U) E]
    [Module.FinitePresentation (differentialOperatorsOn X U) E]
    (i : sectionsModule X Q U →ₗ[differentialOperatorsOn X U] E)
    (π : E →ₗ[differentialOperatorsOn X U] sectionsModule X A U)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hiπ : Function.Exact i π) :
    ∃ s : sectionsModule X A U →ₗ[differentialOperatorsOn X U] E, π ∘ₗ s = LinearMap.id :=
  zeta% clean% by
  obtain ⟨L, hL, hLd, ⟨e⟩⟩ := exists_determined_linearEquiv hU E
  let B := (extendFromOpen U (differentialOperatorSheaf X)).obj A
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  have := quasiCompact_ι_of_isAffineOpen hU
  have hB : isQuasicoherentDModule X B :=
    isQuasicoherentDModule_extendFromOpen_of_quasiCompact U hA
  have hBd : ∀ V : X.left.Opens,
      Function.Bijective (B.val.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) :=
    fun V => bijective_restriction_extendFromOpen U V
  let u := (extendFromOpenUnit U (differentialOperatorSheaf X)).app A
  have hu : Function.Bijective (u.val.app (op U)) := bijective_extendFromOpenUnit_app le_rfl
  obtain ⟨g, hg⟩ := exists_hom_app_eq_of_determined hU hL hBd
    (isLinearMap_comp (isLinearMap_app u U) (isLinearMap_comp π.isLinear e.symm.isLinear))
  obtain ⟨ι, hι⟩ := exists_hom_app_eq_of_determined hU hQ hLd
    (isLinearMap_comp e.isLinear i.isLinear)
  have hw : ι ≫ g = 0 := hom_ext_of_determined hU hQ hBd fun m =>
    (congrArg (g.val.app (op U)) (hι m)).trans ((hg _).trans
      ((congrArg (u.val.app (op U)) ((congrArg π (e.symm_apply_apply _)).trans
        (hiπ.apply_apply_eq_zero m))).trans (map_zero _)))
  have hgU : ∀ z, g.val.app (op U) z = 0 → ∃ m, ι.val.app (op U) m = z := fun z hz => by
    obtain ⟨m, hm⟩ := (hiπ (e.symm z)).1 (hu.1 (((hg z).symm.trans hz).trans (map_zero _).symm))
    exact ⟨m, (hι m).trans ((congrArg e hm).trans (e.apply_symm_apply z))⟩
  have hιU : Function.Injective (ι.val.app (op U)) := fun a b hab =>
    hi (e.injective ((hι a).symm.trans (hab.trans (hι b))))
  have := isIso_kernel_lift_of_exact_sections hU hQ hL hB hQd hLd hBd hw hιU hgU
  have : Epi g := epi_of_surjective_app hU hL hB hLd hBd fun y => by
    obtain ⟨a, rfl⟩ := hu.2 y
    obtain ⟨x, rfl⟩ := hπ a
    exact ⟨e x, (hg _).trans (congrArg (fun z => u.val.app (op U) (π z)) (e.symm_apply_apply x))⟩
  obtain ⟨t, ht⟩ := exists_lift_of_subsingleton_ext g (kernel.lift g ι hw) hext u
  refine ⟨(isLinearMap_comp e.symm.isLinear (isLinearMap_app t U)).mk' _,
    LinearMap.ext fun m => hu.1 ?_⟩
  exact (hg _).symm.trans congr(($ht).val.app (op U) m)

end SatakePackage.LanglandsSatake

end
