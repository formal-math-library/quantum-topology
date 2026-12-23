import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorModule
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Sections of the sheaf associated with a presheaf of modules

The sections of a presheaf of modules are often given by elements of other groups, such as tensor
products of sections. Such a model determines the associated sheaf: its germs are those of elements
of the groups, and maps out of its stalks are given by compatible maps out of the groups.

## Main results

* `ClassicalLanglands.SectionModel.exists_germ_eq`,
  `ClassicalLanglands.SectionModel.exists_stalkHom`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace SatakePackage.ClassicalLanglands

open SatakePackage

open ClassicalLanglands.DerivedTensor

variable {X : Type u} [TopologicalSpace X] {R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Groups with restriction maps, mapped to the sections of a presheaf of modules. -/
structure SectionModel (M : PresheafOfModules.{u} R₀) (S : Opens X → Type u)
    [∀ U, AddZeroClass (S U)] where
  /-- The sections given by the elements of the group. -/
  hom (U : Opens X) : S U →+ M.obj (op U)
  /-- Restriction of elements. -/
  res {U V : Opens X} (h : V ≤ U) : S U → S V
  hom_res {U V : Opens X} (i : op U ⟶ op V) (z : S U) :
    hom V (res i.unop.le z) = M.map i (hom U z)

variable {α : R₀ ⟶ R.obj} [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
  {M : PresheafOfModules.{u} R₀} {B : SheafOfModules.{u} R}
  {S : Opens X → Type u} [∀ U, AddZeroClass (S U)]

namespace SectionModel

variable (σ : SectionModel M S)

/-- Every section of the presheaf comes from exactly one element. -/
def IsPresheaf : Prop := ∀ U, Function.Bijective (σ.hom U)

/-- The sections of the associated sheaf given by the elements. -/
def toSheaf (U : Opens X) :
    S U →+ (sheafify (Opens.grothendieckTopology X) M.presheaf).obj (op U) :=
  ((toSheafify (Opens.grothendieckTopology X) M.presheaf).app (op U)).hom.comp (σ.hom U)

end SectionModel

namespace SectionModel

variable {X : TopCat.{u}} {R₀ : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {α : R₀ ⟶ R.obj}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]
  {M : PresheafOfModules.{u} R₀} {B : SheafOfModules.{u} R}
  {S : Opens X → Type u} [∀ U, AddZeroClass (S U)] {σ : SectionModel M S}
  {s : ∀ U, S U →+ B.val.obj (op U)} (hB : B = (PresheafOfModules.sheafification α).obj M)
  (hs : ∀ U, HEq (s U) (σ.toSheaf U))

include hB hs

/-- Near the point every germ of the associated sheaf is that of an element. -/
theorem exists_germ_eq (hσ : σ.IsPresheaf) {x : X} (y : stalkObj B.val x) :
    ∃ W : Opens X, x ∈ W ∧ ∀ V ≤ W, ∀ hx : x ∈ V,
      ∃ z : S V, ((moduleGerm B.val V x hx).comp (s V)) z = y := by
  subst hB
  obtain ⟨V₀, hV₀, t, rfl⟩ := exists_moduleGerm_eq y
  obtain ⟨W, i, ⟨w, hw⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) M.presheaf) t x hV₀
  refine ⟨W, hxW, fun V hV hx => ?_⟩
  obtain ⟨z, hz⟩ := (hσ V).2 (M.map (homOfLE hV).op w)
  refine ⟨z, ?_⟩
  rw [← moduleGerm_res (hV.trans i.le) hx t]
  refine congrArg (moduleGerm _ V x hx) ?_
  rw [eq_of_heq (hs V)]
  refine (congrArg ((toSheafify (Opens.grothendieckTopology X) M.presheaf).app _) hz).trans ?_
  refine (ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology X)
    M.presheaf).naturality (homOfLE hV).op) w).trans ?_
  exact (congrArg _ hw).trans (PresheafOfModules.map_comp_apply _ i.op (homOfLE hV).op t).symm

/-- Compatible maps out of the groups near `x` give a map out of the stalk of the associated
sheaf. -/
theorem exists_stalkHom (hσ : σ.IsPresheaf) {x : X} {A : Type u} [AddCommGroup A]
    {g : ∀ {U : Opens X}, x ∈ U → S U →+ A}
    (hg : ∀ {U V : Opens X} (h : V ≤ U) (hx : x ∈ V) (z : S U), g hx (σ.res h z) = g (h hx) z) :
    ∃ θ : stalkObj B.val x →+ A, ∀ (U : Opens X) (hx : x ∈ U) (z : S U),
      θ (((moduleGerm B.val U x hx).comp (s U)) z) = g hx z := by
  subst hB
  let e := fun U => AddEquiv.ofBijective (σ.hom U) (hσ U)
  let P : TopCat.Presheaf AddCommGrpCat.{u} X := M.presheaf
  let φ : P.stalk x →+ A := stalkDesc (P := P)
    (fun U hx => (g hx).comp (e U).symm.toAddMonoidHom) fun U U' hx hx' h t => by
      obtain ⟨z, rfl⟩ := (e U).surjective t
      exact ((congrArg (g hx') ((AddEquiv.symm_apply_eq (e U')).2
        (σ.hom_res (homOfLE h).op z).symm)).trans (hg h hx' z)).trans
          (congrArg (g hx) ((e U).symm_apply_apply z).symm)
  let η := toSheafify (Opens.grothendieckTopology X) P
  let η' := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map η
  have : IsIso η' := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ _
  refine ⟨φ.comp (inv η').hom, fun U hx z => ?_⟩
  refine Eq.trans (congrArg φ (a₂ := P.germ U x hx (σ.hom U z)) ?_)
    ((stalkDesc_germ (P := P) _ _ U hx _).trans (congrArg (g hx) ((e U).symm_apply_apply z)))
  rw [eq_of_heq (hs U)]
  refine (congrArg (inv η')
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx η (σ.hom U z)).symm).trans ?_
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id η') _

end SectionModel

end SatakePackage.ClassicalLanglands

end
