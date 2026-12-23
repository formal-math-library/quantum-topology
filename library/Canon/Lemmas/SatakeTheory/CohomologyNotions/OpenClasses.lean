import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.ExtHomBijective
import Canon.Lemmas.StatementNotions.EtaleCohomology.ExtMap

/-!
# Classes of the functions of an open subscheme

For an open immersion `j : V ⟶ Y` with image `U` the extensions of a left D-module `N` by the
functions of `U` extended by zero are those of the restriction of `N` by the functions of `V`.

## Main results

* `SatakeTheory.OpenClasses.nonempty_ext_linearEquiv`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite ClassicalLanglands LanglandsStatement SheafOfModules

namespace SatakeTheory.OpenClasses

section Sheaf

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {A B : SheafOfModules.{u} R}

/-- A map that is bijective on all sections is invertible. -/
theorem isIso_of_bijective (f : A ⟶ B) (h : ∀ W, Function.Bijective (f.val.app W)) : IsIso f := by
  have : ∀ W, IsIso (f.val.app W) := fun W => (ConcreteCategory.isIso_iff_bijective _).2 (h W)
  have : IsIso ((SheafOfModules.forget _).map f) :=
    (PresheafOfModules.isoMk (fun W => asIso (f.val.app W))
      fun {_ _} i => f.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso f (SheafOfModules.forget _)

/-- Restriction between equal opens is bijective. -/
theorem bijective_restrictSection (M : SheafOfModules.{u} R) {V W : Opens X} (h : V ≤ W)
    (e : V = W) : Function.Bijective (restrictSection M h) := by
  subst e
  rw [show ⇑(restrictSection M h) = id from funext fun s =>
    (ConcreteCategory.congr_hom (M.val.presheaf.map_id _) s)]
  exact Function.bijective_id

end Sheaf

variable {k : Type u} [Field k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left] (N : SheafOfModules.{u} (differentialOperatorSheaf Y))

/-- The map of a module to the direct image of its restriction is invertible on the image. -/
theorem isIso_map_unit : IsIso ((openDirectImage (R := differentialOperatorSheaf Y)
    j.left.opensRange).map ((restrictDModulesAdjunction j).unit.app N)) :=
  isIso_of_bijective _ fun _ => bijective_restrictSection N (j.left.image_preimage_le _)
    ((j.left.image_preimage_eq_opensRange_inf _).trans (inf_eq_right.2 inf_le_left))

/-- The direct image of a restriction is a direct image from the image. -/
theorem isIso_toDirectImage : IsIso (toDirectImage (sectionsSupportedInι
    ((restrictDModules j ⋙ pushforwardDModules j).obj N) j.left.opensRange)) :=
  isIso_of_bijective _ fun _ => bijective_restrictSection N
    (j.left.image_mono (j.left.preimage_mono inf_le_right)) (by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
        ← inf_assoc, inf_idem])

/-- Restriction along an open immersion keeps injectives. -/
theorem preservesInjectiveObjects : (restrictDModules j).PreservesInjectiveObjects where
  injective_obj {I} hI := by
    have hf := (restrictDModulesAdjunction j).fullyFaithfulROfIsIsoCounit
    have := hf.full
    have := hf.faithful
    refine (restrictDModulesAdjunction j).injective_of_map_injective _ ?_
    have := isIso_map_unit j I
    have := isIso_toDirectImage j I
    have := injective_openDirectImage j.left.opensRange I
    exact Injective.of_iso (asIso ((openDirectImage (R := differentialOperatorSheaf Y)
      j.left.opensRange).map ((restrictDModulesAdjunction j).unit.app I)) ≪≫
        (asIso (toDirectImage (sectionsSupportedInι
          ((restrictDModules j ⋙ pushforwardDModules j).obj I) j.left.opensRange))).symm) this

/-- Maps out of sections supported in the image are the maps of the restrictions. -/
theorem bijective_map (A : SheafOfModules.{u} (differentialOperatorSheaf Y)) : Function.Bijective
    fun f : sectionsSupportedIn A j.left.opensRange ⟶ N => (restrictDModules j).map f := by
  let adj := restrictDModulesAdjunction j
  let adj' := openDirectImageAdj (R := differentialOperatorSheaf Y) j.left.opensRange
  have := isIso_map_unit j N
  have h : Function.Bijective fun f : sectionsSupportedIn A j.left.opensRange ⟶ N =>
      f ≫ adj.unit.app N := by
    refine (Function.Bijective.of_comp_iff' (adj'.homEquiv A _).bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun f => ?_)).mp
      ((asIso ((openDirectImage j.left.opensRange).map (adj.unit.app N))).homToEquiv.bijective.comp
        (adj'.homEquiv A N).bijective)
    exact (adj'.homEquiv_naturality_right f (adj.unit.app N)).symm
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((adj.homEquiv _ _).symm.bijective.comp h)
  rw [Function.comp_apply, Equiv.symm_apply_eq, adj.homEquiv_unit]
  exact adj.unit.naturality f

/-- Restriction along an open immersion is linear over the constants. -/
theorem linear_restrictDModules : (restrictDModules j).Linear k where
  map_smul {_ N} f c := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun s =>
      congrArg (fun P : (differentialOperatorSheaf Y).obj.obj (op (j.left ''ᵁ W.unop)) =>
        P • (f.val.app (op (j.left ''ᵁ W.unop)) s : N.val.obj (op (j.left ''ᵁ W.unop))))
        ((openOperatorsEquiv j W.unop).symm.commutes c).symm

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

/-- Functions restrict to functions. -/
def restrictStructure : (restrictDModules j).obj (structureModule Y) ⟶ structureModule V :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (sectionsAlgEquiv j (j.left.image_le_opensRange W.unop)
        (eq_preimage_image j W.unop)).toAlgHom.toRingHom.toAddMonoidHom
      naturality := fun W W' i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s =>
        (restrict_sectionsAlgEquiv j (j.left.image_le_opensRange W.unop)
          (eq_preimage_image j W.unop) (j.left.image_le_opensRange W'.unop)
          (eq_preimage_image j W'.unop) (j.left.image_mono i.unop.le) i.unop.le s).symm) }
    fun W P s => pushOperators_apply' j (j.left.image_le_opensRange W.unop)
      (j.left.preimage_image_eq W.unop).le P ⟨_, le_rfl⟩ ⟨_, le_rfl⟩ (eq_preimage_image j W.unop) s⟩

instance isIso_restrictStructure : IsIso (restrictStructure j) :=
  isIso_of_bijective _ fun W => (sectionsAlgEquiv j (j.left.image_le_opensRange W.unop)
    (eq_preimage_image j W.unop)).bijective

/-- Sections supported in the image restrict to all sections. -/
theorem isIso_map_sectionsSupportedInι :
    IsIso ((restrictDModules j).map (sectionsSupportedInι N j.left.opensRange)) :=
  isIso_of_bijective _ fun W => ⟨Subtype.val_injective, fun s =>
    ⟨⟨s, fun _ hx hxU => absurd (j.left.image_le_opensRange W.unop hx) hxU⟩, rfl⟩⟩

/-- **The classes of the functions of the image are those of the functions of the source.** -/
theorem nonempty_ext_linearEquiv (n : ℕ) :
    Nonempty (Ext (sectionsSupportedIn (structureModule Y) j.left.opensRange) (structureModule Y) n
      ≃ₗ[k] Ext (structureModule V) (structureModule V) n) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := preservesInjectiveObjects j
  have := linear_restrictDModules j
  have := isIso_map_sectionsSupportedInι j (structureModule Y)
  let e := asIso (restrictStructure j)
  let e' := asIso ((restrictDModules j).map (sectionsSupportedInι (structureModule Y)
    j.left.opensRange)) ≪≫ e
  exact ⟨(LinearEquiv.ofBijective ((restrictDModules j).mapExtLinearMap k _ _ n)
    (bijective_mapExtAddHom_of_hom (restrictDModules j) _
      (fun N => bijective_map j N (structureModule Y)) _ n)).trans
        (StatementNotions.EtaleCohomology.extCongr k e' e n)⟩

end SatakeTheory.OpenClasses
