import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantFamily

/-!
# Kernels along an edge

A map of left fibrations with sections has a trivial kernel on components over the start of an
edge when it has one over the end and the points over the edge that end at the value of the
section form a connected space.

## Main result

* `InfinityCat.mappingFibration.π₀_mk_eq_of_transport`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet hiding IsWeakEquivalence
open SSet.modelCategoryQuillen HomotopicalAlgebra HigherCat InfinityCat.mapOver

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat

variable {S : SSet.{u}} {M G : Over S}

/-- The value of a section on a cylinder, as a point of the maps over it. -/
def sectionCylinderPoint (c : Over.mk (𝟙 S) ⟶ M) {A : SSet.{u}} (K : A ⟶ S) :
    (mapOver K M.hom) _⦋0⦌ :=
  ⟨fst _ _ ≫ K ≫ c.left, by
    rw [Category.assoc, Category.assoc, Over.w c]
    exact congrArg (fst _ _ ≫ ·) (Category.comp_id K)⟩

/-- Values of sections restrict to values of sections. -/
theorem precomp_sectionCylinderPoint (c : Over.mk (𝟙 S) ⟶ M) {A A' : SSet.{u}} {K : A ⟶ S}
    {K' : A' ⟶ S} (j : A' ⟶ A) (hj : j ≫ K = K') :
    (mapOver.precomp j hj M.hom).app _ (sectionCylinderPoint c K) = sectionCylinderPoint c K' := by
  subst hj
  refine Subtype.ext ?_
  exact (whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _).symm)

/-- The value of a section at a vertex. -/
theorem pointIso_hom_sectionCylinderPoint (c : Over.mk (𝟙 S) ⟶ M) (s : S _⦋0⦌) :
    (pointIso M.hom s).hom.app _ (sectionCylinderPoint c (SSet.const (X := Δ[0]) s)) =
      SSet.yonedaEquiv (sectionFibrePoint c s) := by
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [Equiv.symm_apply_apply]
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [sectionFibrePoint, pullback.lift_fst, ← SSet.yonedaEquiv.apply_eq_iff_eq,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const,
    ← NatTrans.comp_app_apply, pointIso]
  erw [pullback.lift_fst]
  exact congrArg (c.left.app _) (InfinityCat.const_app_vertex s _)

variable (e : M ⟶ G) (cM : Over.mk (𝟙 S) ⟶ M) (cG : Over.mk (𝟙 S) ⟶ G)

/-- **Kernels along an edge.** -/
theorem π₀_mk_eq_of_transport (hM : leftFibrations M.hom) (hG : leftFibrations G.hom)
    {s t : S _⦋0⦌} {K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ S}
    (h₀ : ι₀ ≫ K = SSet.const s) (h₁ : ι₁ ≫ K = SSet.const t)
    (ht : ∀ v : (pullback M.hom (SSet.const (X := Δ[0]) t)) _⦋0⦌,
      SSet.mapπ₀ (pullbackFibreMap e.left (Over.w e) _) (π₀.mk v) =
        π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cG t)) →
      π₀.mk v = π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cM t)))
    [hfib : Subsingleton (π₀ (pullback (mapOver.precomp ι₁ h₁ M.hom)
      (SSet.const (X := Δ[0]) (sectionCylinderPoint cM (SSet.const (X := Δ[0]) t)))))]
    (v v' : (pullback M.hom (SSet.const (X := Δ[0]) s)) _⦋0⦌)
    (hv : SSet.mapπ₀ (pullbackFibreMap e.left (Over.w e) _) (π₀.mk v) =
      π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cG s)))
    (hv' : SSet.mapπ₀ (pullbackFibreMap e.left (Over.w e) _) (π₀.mk v') =
      π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cG s))) :
    π₀.mk v = π₀.mk v' := by
  have := hM.kanComplex_mapOver K
  have := hM.kanComplex_mapOver (SSet.const t : Δ[0] ⟶ S)
  have := hM.kanComplex_mapOver (SSet.const s : Δ[0] ⟶ S)
  have := hG.kanComplex_mapOver K
  have := hG.kanComplex_mapOver (SSet.const s : Δ[0] ⟶ S)
  let rM₀ := mapOver.precomp ι₀ h₀ M.hom ≫ (pointIso M.hom s).hom
  let rM₁ := mapOver.precomp ι₁ h₁ M.hom ≫ (pointIso M.hom t).hom
  let eK := mapOver.postcomp K e.left (Over.w e)
  have hw : ∀ {W : Over S}, leftFibrations W.hom → Function.Bijective
      (SSet.mapπ₀ (mapOver.precomp ι₀ h₀ W.hom ≫ (pointIso W.hom s).hom)) := fun {W} hW => by
    have := hW.kanComplex_mapOver K
    have := hW.kanComplex_mapOver (SSet.const s : Δ[0] ⟶ S)
    exact (((isEquivalence_iff_isWeakEquivalence _).1
      (isEquivalence_precomp_cylinder_zero hW K h₀)).comp
        (HigherCat.isWeakEquivalence_of_isIso _)).bijective_mapπ₀
  suffices key : ∀ v : (pullback M.hom (SSet.const (X := Δ[0]) s)) _⦋0⦌,
      SSet.mapπ₀ (pullbackFibreMap e.left (Over.w e) _) (π₀.mk v) =
        π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cG s)) →
      π₀.mk v = π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cM s)) from
    (key v hv).trans (key v' hv').symm
  intro v hv
  obtain ⟨u, hu⟩ := (hw hM).2 (π₀.mk v)
  obtain ⟨u, rfl⟩ := π₀.mk_surjective u
  have hsq : ∀ (i : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1]) {r : S _⦋0⦌}
      (hi : i ≫ K = SSet.const r), eK ≫ mapOver.precomp i hi G.hom ≫ (pointIso G.hom r).hom =
        (mapOver.precomp i hi M.hom ≫ (pointIso M.hom r).hom) ≫
          pullbackFibreMap e.left (Over.w e) _ := by
    intro i r hi
    rw [Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [postcomp_precomp, Category.assoc, pointIso_hom_naturality]
  -- the image in the loops is the constant one, also over the end
  have heK : π₀.mk (eK.app _ u) = π₀.mk (sectionCylinderPoint cG K) := by
    refine (hw hG).1 ?_
    rw [← SSet.mapπ₀_mk eK, ← SSet.mapπ₀_comp_apply, hsq, SSet.mapπ₀_comp_apply, hu, hv,
      SSet.mapπ₀_mk, NatTrans.comp_app, ← pointIso_hom_sectionCylinderPoint]
    exact congrArg (fun z => π₀.mk ((pointIso G.hom s).hom.app _ z))
      (precomp_sectionCylinderPoint cG ι₀ h₀).symm
  have hut : π₀.mk (rM₁.app _ u) = π₀.mk (SSet.yonedaEquiv (sectionFibrePoint cM t)) := by
    refine ht _ ?_
    rw [← SSet.mapπ₀_mk rM₁, ← SSet.mapπ₀_comp_apply, ← hsq, SSet.mapπ₀_comp_apply,
      SSet.mapπ₀_mk, heK, SSet.mapπ₀_mk, NatTrans.comp_app, ← pointIso_hom_sectionCylinderPoint]
    exact congrArg (fun z => π₀.mk ((pointIso G.hom t).hom.app _ z))
      (precomp_sectionCylinderPoint cG ι₁ h₁)
  have := hM.fibration_precomp (ι₁ : (Δ[0] : SSet.{u}) ⟶ _ ⊗ Δ[1]) h₁
  let p := mapOver.precomp (ι₁ : (Δ[0] : SSet.{u}) ⟶ _ ⊗ Δ[1]) h₁ M.hom
  have hut' : π₀.mk (p.app _ u) =
      π₀.mk (sectionCylinderPoint cM (SSet.const (X := Δ[0]) t)) := by
    refine (HigherCat.isWeakEquivalence_of_isIso (pointIso M.hom t).hom).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, pointIso_hom_sectionCylinderPoint]
    exact hut
  obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq _ hut'
  obtain ⟨w, hw₁, ⟨d'⟩⟩ := SSet.exists_edge_over_of_fibration p u d
  have hcm : p.app _ (sectionCylinderPoint cM K) =
      sectionCylinderPoint cM (SSet.const (X := Δ[0]) t) := precomp_sectionCylinderPoint cM ι₁ h₁
  have point : ∀ a : (mapOver K M.hom) _⦋0⦌,
      p.app _ a = sectionCylinderPoint cM (SSet.const (X := Δ[0]) t) →
      ∃ b : (pullback p (SSet.const (X := Δ[0])
          (sectionCylinderPoint cM (SSet.const (X := Δ[0]) t)))) _⦋0⦌,
        (pullback.fst p _).app _ b = a := fun a ha =>
    ⟨SSet.yonedaEquiv (pullback.lift (SSet.const a) (𝟙 _)
        (by rw [SSet.const_comp, ha, Category.id_comp])), by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]⟩
  obtain ⟨b, hb⟩ := point w hw₁
  obtain ⟨b₀, hb₀⟩ := point _ hcm
  have huc : π₀.mk u = π₀.mk (sectionCylinderPoint cM K) := by
    rw [π₀.sound d', ← hb, ← hb₀, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [← hu, huc, SSet.mapπ₀_mk, NatTrans.comp_app, ← pointIso_hom_sectionCylinderPoint]
  exact congrArg (fun z => π₀.mk ((pointIso M.hom s).hom.app _ z))
    (precomp_sectionCylinderPoint cM ι₀ h₀)

end SatakeTheory.RankOne.InfinityCat.mappingFibration

end
