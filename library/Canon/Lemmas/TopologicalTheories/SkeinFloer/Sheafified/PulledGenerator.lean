/-
Generators of the cohomology sheaves of an inverse image of a complex.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.StalkMap
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PiecewiseConstant

/-!
# Inverse images of piecewise constant complexes

The germ of a section of a cohomology sheaf of a complex, pulled back, is the germ of a section of
the cohomology sheaf of the inverse image; the pulled back stalks are the stalks.  So the inverse
image of a piecewise constant complex is piecewise constant.

## Main results

* `FarTopology.SkeinFloer.stalkHomologyMap_eq_comp`: maps out of an inverse image on stalks.
* `FarTopology.SkeinFloer.exists_pieceGenerators_pullback`: the pulled back generators.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [Field k] {P P' : TopCat.{0}} {f : P' ⟶ P}
  {C : CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ}

variable (f C) in
/-- The inverse image of a complex of sheaves. -/
abbrev pulledComplex : CochainComplex (P'.Sheaf (ModuleCat.{0} k)) ℤ :=
  ((TopCat.Sheaf.pullback (ModuleCat.{0} k) f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

/-- A map out of an inverse image acts on stalks as the pullback followed by itself. -/
theorem stalkHomologyMap_eq_comp {C' : CochainComplex (P'.Sheaf (ModuleCat.{0} k)) ℤ}
    (Φ : pulledComplex f C ⟶ C') (x : P') (n : ℤ) :
    stalkHomologyMap Φ x n = stalkHomologyMap (𝟙 (pulledComplex f C)) x n ≫
      (moduleStalk k x).map (HomologicalComplex.homologyMap Φ n) := by
  rw [stalkHomologyMap, stalkHomologyMap, Category.assoc, ← Functor.map_comp]
  refine congrArg (fun a => pullbackStalkHom f (C.homology n) x ≫ (moduleStalk k x).map a) ?_
  exact (congrArg (fun a => a ≫ HomologicalComplex.homologyMap Φ n) ((congrArg (fun a =>
    ((C.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) f)).inv ≫ a)
      (HomologicalComplex.homologyMap_id (pulledComplex f C) n)).trans (Category.comp_id _))).symm

/-- The pullback of stalks of cohomology sheaves is bijective. -/
theorem bijective_stalkHomologyMap_id (x : P') (n : ℤ) :
    Function.Bijective (stalkHomologyMap (𝟙 (pulledComplex f C)) x n) := by
  let ψ := ((C.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) f)).inv ≫
    HomologicalComplex.homologyMap (𝟙 (pulledComplex f C)) n
  have hψ : IsIso ψ := IsIso.comp_isIso' (Iso.isIso_inv _)
    ((HomologicalComplex.homologyMap_id (pulledComplex f C) n).symm ▸ IsIso.id _)
  exact ((ConcreteCategory.isIso_iff_bijective _).1 (Functor.map_isIso (moduleStalk k x) ψ)).comp
    ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_pullbackStalkHom f (C.homology n) x))

/-- The pullback of a global section of a cohomology sheaf has the pulled back germs. -/
theorem exists_pulledSection (n : ℤ) (s : (C.homology n).presheaf.obj (op ⊤)) :
    ∃ σ : ((pulledComplex f C).homology n).presheaf.obj (op ⊤), ∀ x : P',
      ((pulledComplex f C).homology n).presheaf.germ ⊤ x (Opens.mem_top x) σ =
        stalkHomologyMap (𝟙 (pulledComplex f C)) x n
          ((C.homology n).presheaf.germ ⊤ (f x) (Opens.mem_top (f x)) s) := by
  let ψ := ((C.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) f)).inv ≫
    HomologicalComplex.homologyMap (𝟙 (pulledComplex f C)) n
  refine ⟨ψ.hom.app (op ⊤) (pullSectionOn f (C.homology n) ⊤ s), fun x => ?_⟩
  refine (moduleStalk_map_germ ψ ⊤ (Opens.mem_top x)
    (pullSectionOn f (C.homology n) ⊤ s)).symm.trans ?_
  exact congrArg ((moduleStalk k x).map ψ)
    (germ_pullSectionOn f (C.homology n) ⊤ s x (Opens.mem_top (f x)))

/-- **The inverse image of a piecewise constant complex is piecewise constant**, with the pulled
back generators. -/
theorem exists_pieceGenerators_pullback {ι : Type} {S : ι → Opens P} {d : ι → ℤ}
    {s : ∀ j, (C.homology j).presheaf.obj (op ⊤)}
    (hs : ∀ j, IsPieceGenerator (degreePiece S d j) (C.homology j) (s j)) :
    ∃ σ : ∀ j, ((pulledComplex f C).homology j).presheaf.obj (op ⊤),
      (∀ j, IsPieceGenerator (degreePiece (fun i => (Opens.map f).obj (S i)) d j)
        ((pulledComplex f C).homology j) (σ j)) ∧
      ∀ j x, ((pulledComplex f C).homology j).presheaf.germ ⊤ x (Opens.mem_top x) (σ j) =
        stalkHomologyMap (𝟙 (pulledComplex f C)) x j
          ((C.homology j).presheaf.germ ⊤ (f x) (Opens.mem_top (f x)) (s j)) := by
  choose σ hσ using fun j => exists_pulledSection (f := f) j (s j)
  refine ⟨σ, fun j => ?_, hσ⟩
  have hmem : ∀ x, x ∈ degreePiece (fun i => (Opens.map f).obj (S i)) d j ↔
      f x ∈ degreePiece S d j := fun x => by
    simp only [degreePiece, Opens.mem_iSup]
    rfl
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have : Subsingleton ((moduleStalk k (f x)).obj (C.homology j)) :=
      ModuleCat.subsingleton_of_isZero ((hs j).1 (f x) (mt (hmem x).2 hx))
    have : Subsingleton ((moduleStalk k x).obj ((pulledComplex f C).homology j)) :=
      (bijective_stalkHomologyMap_id (f := f) (C := C) x j).2.subsingleton
    exact @ModuleCat.isZero_of_subsingleton _ _
      ((moduleStalk k x).obj ((pulledComplex f C).homology j)) this
  · refine (congrArg Function.Bijective ?_).mp
      ((bijective_stalkHomologyMap_id (f := f) (C := C) x j).comp
        ((hs j).2 (f x) ((hmem x).1 hx)))
    funext a
    rw [hσ j x]
    exact map_smul (stalkHomologyMap (𝟙 (pulledComplex f C)) x j).hom a _

end FarTopology.SkeinFloer

end
