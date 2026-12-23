import Canon.Lemmas.LanglandsSpectral.LS.Bridge.DeformationPaths
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratedComponents

/-!
# The points at the start of deformations

A deformation of a point `σ` over a simplicial module `M` starts at a point over `K ⊕ M`.  This is
compatible with transports along maps of modules, and every point over `K ⊕ M` that the
augmentation carries to `σ` is the start of a deformation.

## Main definitions

* `LanglandsSpectral.augmentationStart`, `LanglandsSpectral.deformationStart`.

## Main results

* `LanglandsSpectral.transports_deformationStart`
* `LanglandsSpectral.exists_deformationStart_eq`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (hoObj edgeClass leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k]

variable (K : CommAlgCat.{u} k) in
/-- The algebra at the start of the augmentation of a simplicial module. -/
def augmentationStart :
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  augmentations K ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0)

variable {K : CommAlgCat.{u} k}

/-- A map respects the equality of classes of edges. -/
theorem edgeClass_map_congr {A B : SSet.{u}} (φ : A ⟶ B) {x y : A _⦋0⦌} {e e' : Edge x y}
    (h : edgeClass e = edgeClass e') : edgeClass (e.map φ) = edgeClass (e'.map φ) :=
  congrArg ((SSet.Truncated.mapHomotopyCategory ((truncation 2).map φ)).map) h

/-- The class of a map of simplicial modules, between the starts. -/
abbrev startClass {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M') :
    hoObj ((augmentationStart K).app _ (moduleVertex M)) ⟶
      hoObj ((augmentationStart K).app _ (moduleVertex M')) :=
  edgeClass ((nerve.edgeMk f).map (augmentationStart K))

variable {Y : Prestack k} {σ : Y.points _⦋0⦌}

variable (Y σ) in
/-- The starts of the deformations. -/
def deformationStartHom : (deformationsOver K Y σ).left ⟶ Y.points :=
  (deformations K Y σ).ι ≫ pullback.fst _ _ ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 0)

/-- The starts lie over the starts of the augmentations. -/
theorem deformationStartHom_proj :
    deformationStartHom Y σ ≫ Y.proj =
      (deformationsOver K Y σ).hom ≫ augmentationStart K := by
  have h : evalAt Y.points (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ Y.proj =
      (ihom (Δ[1] : SSet.{u + 1})).map Y.proj ≫
        evalAt (animatedAlgebras k : SSet.{u + 1}) (stdSimplex.obj₀Equiv.symm 0) := by
    have e := (ihom.ev (Δ[1] : SSet.{u + 1})).naturality Y.proj
    dsimp at e
    rw [SSet.evalAt, SSet.evalAt, Category.assoc, ← e, comp_lift_assoc, lift_whiskerLeft_assoc,
      Category.id_comp, Category.comp_id, SSet.comp_const]
  rw [deformationStartHom, Category.assoc, Category.assoc, h, reassoc_of% pullback.condition]
  rfl

variable (Y σ) in
/-- The starts of the deformations over a simplicial module. -/
def deformationStart (M : SimplicialObject (ModuleCat.{u} K)) :
    moduleFibre (deformationsOver K Y σ) M ⟶
      pullback Y.proj (SSet.const (X := Δ[0]) ((augmentationStart K).app _ (moduleVertex M))) :=
  pullback.lift (pullback.fst _ _ ≫ deformationStartHom Y σ) (pullback.snd _ _) (by
    rw [Category.assoc, deformationStartHom_proj, reassoc_of% pullback.condition,
      SSet.const_comp])

/-- The start of a deformation, among the points. -/
theorem fst_app_deformationStart {M : SimplicialObject (ModuleCat.{u} K)}
    (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    (pullback.fst _ _ : _ ⟶ Y.points).app _ ((deformationStart Y σ M).app _ z) =
      (deformationStartHom Y σ).app _
        ((pullback.fst _ _ : moduleFibre (deformationsOver K Y σ) M ⟶
          (deformationsOver K Y σ).left).app _ z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (show deformationStart Y σ M ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _) (op ⦋0⦌)) z

/-- The start of a deformation is the start of its path. -/
theorem fst_app_deformationStart_eq_path {M : SimplicialObject (ModuleCat.{u} K)}
    (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    (pullback.fst _ _ : _ ⟶ Y.points).app _ ((deformationStart Y σ M).app _ z) =
      Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z)) := by
  have h : SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ deformationPath z =
      SSet.yonedaEquiv.symm z ≫ pullback.fst _ _ ≫ deformationStartHom Y σ := by
    rw [deformationPath, comp_lift_assoc, Category.comp_id, SSet.comp_const,
      deformationEdges, deformationStartHom, SSet.evalAt, MonoidalClosed.uncurry_eq,
      lift_whiskerLeft_assoc]
    simp only [← Category.assoc]
    rw [comp_lift, SSet.comp_const, Category.comp_id]
    simp only [Category.assoc]
    rw [SSet.yonedaEquiv_symm_zero]
  rw [fst_app_deformationStart, ← stdSimplex.yonedaEquiv_δ_comp,
    show SSet.stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) from
      SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl), h, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

/-- **The starts respect transports.** -/
theorem transports_deformationStart {M M' : SimplicialObject (ModuleCat.{u} K)} {f : M ⟶ M'}
    {z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌}
    {z' : (moduleFibre (deformationsOver K Y σ) M') _⦋0⦌}
    (h : Transports (moduleClass f) z z') :
    Transports (W := Y.obj) (startClass f) ((deformationStart Y σ M).app _ z)
      ((deformationStart Y σ M').app _ z') := by
  obtain ⟨ε, e, hε, he⟩ := h
  refine ⟨(ε.map (deformationStartHom Y σ)).ofEq (fst_app_deformationStart z).symm
    (fst_app_deformationStart z').symm, e.map (augmentationStart K), ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app deformationStartHom_proj (op ⦋1⦌)) ε.edge).trans ?_
    exact congrArg ((augmentationStart K).app _) hε
  · exact edgeClass_map_congr _ he

/-- The edge of the augmentation. -/
def augmentationEdge (M : SimplicialObject (ModuleCat.{u} K)) :
    Edge ((augmentationStart K).app _ (moduleVertex M)) (CotangentSpacePoint.pointVertex K) :=
  Edge.mk (SSet.yonedaEquiv (augmentationPath M)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        show SSet.stdSimplex.δ (1 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) from
          SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl), augmentationPath,
        MonoidalClosed.uncurry_eq, comp_lift_assoc, Category.comp_id, SSet.comp_const,
        lift_whiskerLeft_assoc, augmentationStart, SSet.evalAt, ← SSet.yonedaEquiv_const
          ((augmentations K ≫ _).app (op ⦋0⦌) (moduleVertex M)), ← SSet.const_comp]
      simp only [← Category.assoc]
      rw [comp_lift, SSet.comp_const, Category.comp_id])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp,
        show SSet.stdSimplex.δ (0 : Fin 2) = SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))
          from
          SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl), SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      exact augmentationPath_one M)

/-- **Every point carried to `σ` by the augmentation is the start of a deformation.** -/
theorem exists_deformationStart_eq (hσ : Y.proj.app _ σ = CotangentSpacePoint.pointVertex K)
    {M : SimplicialObject (ModuleCat.{u} K)}
    {x : (pullback Y.proj
      (SSet.const (X := Δ[0]) ((augmentationStart K).app _ (moduleVertex M)))) _⦋0⦌}
    {y : (pullback Y.proj (SSet.const (X := Δ[0]) (CotangentSpacePoint.pointVertex K))) _⦋0⦌}
    (hy : (pullback.fst _ _ : _ ⟶ Y.points).app _ y = σ)
    (hx : Transports (W := Y.obj) (edgeClass (augmentationEdge M)) x y) :
    ∃ z, (deformationStart Y σ M).app _ z = x := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨δ, hδ⟩ := (transports_id_self (W := Y.obj) x).div Y.property hx (augmentationEdge M)
    (Category.id_comp _)
  obtain ⟨z, hz⟩ := exists_deformationPath_eq hσ (SSet.yonedaEquiv.symm δ.edge)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hδ))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_const, show SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
          SSet.stdSimplex.δ (0 : Fin 2) from SSet.yonedaEquiv.injective
            (by ext i; fin_cases i; rfl),
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact δ.tgt_eq.trans hy))
  refine ⟨z, fibre_point_ext (W := Y.obj) ?_⟩
  rw [fst_app_deformationStart_eq_path, hz, Equiv.apply_symm_apply]
  exact δ.src_eq

end SatakeTheory.RankOne.LanglandsSpectral
