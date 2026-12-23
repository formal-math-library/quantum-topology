/-
A braided essentially surjective functor between Drinfeld centres of fusion categories makes
them Morita equivalent.
-/
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.TensorCat.MoritaUniverse
import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion
import Canon.Lemmas.TensorCat.MoritaCentre.InductionExistence
import Canon.Lemmas.TensorCat.MoritaCentre.Dominant
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Absorb
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.BlockCenter
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Generator
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Limits
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Fusion
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Restriction

/-!
# Categories with the same centre are Morita equivalent

Let `P : Z(D) ⥤ Z(C)` be a braided linear essentially surjective functor between the Drinfeld
centres of fusion categories. The functors `D ⥤ C` over the centre form a finite semisimple
module category over `C`; an indecomposable block `M` of it is stable under precomposition with
`d ⊗ -`, and the resulting functor `D ⥤ (ModuleEnd k C M)ᴹᵒᵖ` is a tensor equivalence.

* `TensorCat.MoritaCentre.fixedBy_precompObj`: blocks are stable under precomposition.
* `TensorCat.MoritaCentre.isMoritaEquivalent_of_essSurj`: the statement.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction DrinfeldCenter
open Functor.LaxMonoidal
open ModuleEnd (fixedBy restrictFixed)
open ModFunctor (precomp precompMap dualFunctor toCenter)
open MoritaCentre (InductionSection)

namespace MoritaCentre

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- A block of functors over the centre is stable under precomposition with `d ⊗ -`: for an
object underlying a central object `Y` this is the action of `P Y`, and every object is a
retract of such an object. -/
theorem fixedBy_precompObj {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Braided]
    [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k P ⥤ ModFunctor k P)]
    [∀ X : C, PreservesFiniteColimits (actionLeft (ModFunctor k P) X)]
    (S : InductionSection k D) (z : 𝟙_ (ModuleEnd k C (ModFunctor k P)) ⟶ 𝟙_ _) (d : D)
    (G : ModFunctor k P) (h : fixedBy z G) : fixedBy z ((precomp d).obj G) := by
  let e := ModFunctor.precompCenterApp (k := k) (P := P) (S.J.obj d) G
  refine ModuleEnd.fixedBy_of_fac z ((precompMap (S.η d)).app G)
    ((precompMap (S.κ d)).app G) ?_ (ModuleEnd.fixedBy_of_fac z e.inv e.hom
      e.inv_hom_id (ModuleEnd.fixedBy_actionObj z _ G h))
  refine ModFunctor.hom_ext fun x => ?_
  change G.toFunctor.map (S.η d ▷ x) ≫ G.toFunctor.map (S.κ d ▷ x) = 𝟙 _
  rw [← G.toFunctor.map_comp, ← comp_whiskerRight, S.η_κ, id_whiskerRight,
    CategoryTheory.Functor.map_id]

variable [IsAlgClosed k] [CharZero k] [IsFusion k C] [IsFusion k D]

/-- **Fusion categories with the same centre are Morita equivalent**: a braided linear
essentially surjective functor `Z(D) ⥤ Z(C)` makes `C` and `D` Morita equivalent. -/
theorem isMoritaEquivalent_of_essSurj (P : DrinfeldCenter D ⥤ DrinfeldCenter C) [P.Braided]
    [P.Additive] [P.Linear k] [P.EssSurj] : IsMoritaEquivalent k C D := by
  obtain ⟨S⟩ := nonempty_inductionSection k D
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  let R : RetractGenerator k C (ModFunctor k P) := ModFunctor.retractGenerator S
  have : IsSemisimple (ModFunctor k P) := R.isSemisimple
  have : IsFiniteAbelian k (ModFunctor k P) := R.isFiniteAbelian
  have hpre : ∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k P ⥤ ModFunctor k P) :=
    fun d => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hact : ∀ X : C, PreservesFiniteColimits (actionLeft (ModFunctor k P) X) := fun X =>
    have : (actionLeft (ModFunctor k P) X).Additive :=
      ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hfree : ¬ IsZero (ModFunctor.free (P := P) S) := by
    have : Simple (𝟙_ D) := IsFusion.simple_unit k D
    have : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion_of_charZero k
    have : IsFusion k (DrinfeldCenter D) := isFusion_of_isFusion_of_charZero k
    have : Simple (𝟙_ (DrinfeldCenter C)) := IsFusion.simple_unit k _
    have : P.Faithful := faithful_of_isFusion k P (id_nonzero _)
    exact ModFunctor.not_isZero_of_not_isZero_obj
      (ModFunctor.not_isZero_value_J S fun h => id_nonzero (𝟙_ D) (h.eq_of_src _ _))
  obtain ⟨z, ⟨R₁⟩, hfin, hss, hscalar, n, hn⟩ := R.exists_block hfree
  have := R₁.isFusion_moduleEnd_mop hscalar
  have : ∀ X : C, PreservesFiniteColimits (actionLeft (fixedBy z).FullSubcategory X) := fun X =>
    have : (actionLeft (fixedBy z).FullSubcategory X).Additive :=
      ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hF : ∀ d G, fixedBy z G → fixedBy z (((dualFunctor k P).obj d).unmop.toFunctor.obj G) :=
    fixedBy_precompObj S z
  let F := restrictFixed z (dualFunctor k P) hF
  have hretract : ∀ X : (ModuleEnd k C (fixedBy z).FullSubcategory)ᴹᵒᵖ,
      ∃ (d : D) (i : X ⟶ F.obj d) (p : F.obj d ⟶ X), i ≫ p = 𝟙 X := by
    intro X
    obtain ⟨Z, i, p, hip⟩ := exists_retract_centerObj k hn X.unmop
    let Y := P.objPreimage Z
    let e₁ := (DoubleCentralizer.toModuleEnd k C (fixedBy z).FullSubcategory).mapIso
      (P.objObjPreimageIso Z : toCenter (P.obj Y) ≅ Z)
    let e : centerObj k (fixedBy z).FullSubcategory Z ≅ (F.obj ((forget D).obj Y)).unmop :=
      e₁.symm ≪≫ restrictCenterIso z hF Y
    refine ⟨(forget D).obj Y, (i ≫ e.hom).mop, (e.inv ≫ p).mop, Quiver.Hom.unmop_inj ?_⟩
    change (i ≫ e.hom) ≫ e.inv ≫ p = 𝟙 _
    rw [Category.assoc, e.hom_inv_id_assoc, hip]
  have h : IsTensorEquivalent k D (ModuleEnd k C (fixedBy z).FullSubcategory)ᴹᵒᵖ := by
    have : Simple (𝟙_ (ModuleEnd k C (fixedBy z).FullSubcategory)ᴹᵒᵖ) :=
      IsFusion.simple_unit k _
    have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C (fixedBy z).FullSubcategory
    refine isTensorEquivalent_of_absorb k (restrictFixed z (dualFunctor k P) hF) (id_nonzero _)
      (fun f => ?_) (fun d => ?_) hretract
    · obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k)
        (C := (ModuleEnd k C (fixedBy z).FullSubcategory)ᴹᵒᵖ)).2 f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
    · obtain ⟨N, a, b, hab⟩ := ModFunctor.exists_absorb (P := P) S d (fixedBy z)
        (fun c G => ModuleEnd.fixedBy_actionObj z c G)
        (fun e hG => ModuleEnd.fixedBy_of_fac z e.inv e.hom e.inv_hom_id hG)
      refine ⟨N, a, b, fun g => ?_⟩
      rw [← cancel_epi (ε (restrictFixed z (dualFunctor k P) hF))]
      let ν := ε (restrictFixed z (dualFunctor k P) hF) ≫ g
      rw [← Category.assoc]
      refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => (fixedBy z).hom_ext ?_)
      exact hab (fun G hG => ((ModuleEnd.natTrans ν.unmop).app ⟨G, hG⟩).hom)
        (fun {G G'} hG hG' f => congrArg (fun t => t.hom)
          ((ModuleEnd.natTrans ν.unmop).naturality
            (ObjectProperty.homMk f :
              (⟨G, hG⟩ : (fixedBy z).FullSubcategory) ⟶ ⟨G', hG'⟩)))
        (fun c G hG => (congrArg (fun t => t.hom)
          (ModuleEnd.natTrans_μₗ ν.unmop c (⟨G, hG⟩ : (fixedBy z).FullSubcategory))).trans
            (Category.id_comp _)) m.obj m.property
  have := isExactModuleCategory_of_isSemisimple k C (fixedBy z).FullSubcategory
  exact IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance _ h

end MoritaCentre

end TensorCat
