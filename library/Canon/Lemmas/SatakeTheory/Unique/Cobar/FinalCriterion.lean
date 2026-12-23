import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TerminalTransformation

/-!
# A criterion for limit cones in the homotopy category

A cone in a quasicategory is a limit cone as soon as the universal family of cones over its
diagram factors through it in the homotopy category of families, by a family of maps of apexes
that is invertible at the cone itself.

## Main result

* `SatakeTheory.isFinalCone_of_factor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Limits SimplicialCategory
open InfinityCat.MapEdge (cls component)

noncomputable section

namespace SatakeTheory

variable {K E : SSet.{u}} {p : K ⟶ E}

/-- The cylinder of a constant family of cones. -/
theorem coneSpaceCylinder_const (Z : SSet.{u}) (c : (coneSpace p) _⦋0⦌) :
    coneSpaceCylinder (SSet.const c : Z ⟶ coneSpace p) = fst K Z ▷ Δ[1] ≫ coneCylinder c := by
  have e : (SSet.const c : Z ⟶ coneSpace p) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm c := by
    rw [SSet.yonedaEquiv_symm_zero, comp_const]
  rw [e, coneSpaceCylinder_comp, coneCylinder, ← comp_whiskerRight_assoc]
  congr 2

/-- **A cone through which the universal family of cones factors is a limit cone.** -/
theorem isFinalCone_of_factor [Quasicategory E] (h : K ⊗ Δ[1] ⟶ E) {x : E _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = p) (f : coneSpace p ⊗ Δ[1] ⟶ E)
    (f₀ : ι₀ ≫ f = pullback.snd _ _) (f₁ : ι₁ ≫ f = SSet.const x)
    (hf : cls (snd K (coneSpace p) ▷ Δ[1] ≫ f)
        (by rw [ι₀_comp_assoc, f₀] : _ = snd K (coneSpace p) ≫ pullback.snd _ _)
        (by rw [ι₁_comp_assoc, f₁, comp_const] : _ = SSet.const x) ≫
      cls (fst K (coneSpace p) ▷ Δ[1] ≫ h) (by rw [ι₀_comp_assoc, h₀, comp_const])
        (by rw [ι₁_comp_assoc, h₁] : _ = fst K (coneSpace p) ≫ p) =
      cls (coneSpaceCylinder (𝟙 (coneSpace p)))
        (by rw [ι₀_coneSpaceCylinder, Category.id_comp]) (ι₁_coneSpaceCylinder _))
    (hx : ∀ c : (coneSpace p) _⦋0⦌, coneCylinder c = h → coneApex c = x →
      InfinityCat.IsInvertibleEdge
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ f)))) :
    IsFinalCone h x := by
  obtain ⟨c, rfl, rfl⟩ := exists_coneCylinder_eq h x h₀ h₁
  have := quasicategory_coneSpace p
  let Z := coneSpace p
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hf
  let R : (K ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] ⟶ E :=
    lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
      (lift (fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _) ≫ squareToTopTriangle) ≫ σ
  have R₀ : ι₀ ≫ R = snd _ _ ≫ f := by
    have e : snd K (Z ⊗ Δ[1]) ≫ f = (α_ K Z Δ[1]).inv ≫ snd K Z ▷ Δ[1] ≫ f := by
      rw [← Category.assoc]
      rfl
    rw [e, ← s₂]
    ext m ⟨k, z, t⟩
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (by decide : ∀ a : Fin 2, (if (0 : Fin 2) = 0 then a.castSucc else (2 : Fin 3)) =
      (2 : Fin 3).succAbove a) (stdSimplex.asOrderHom t l)
  have R₁ : ι₁ ≫ R = fst _ _ ≫ p := by
    have e : fst K (Z ⊗ Δ[1]) ≫ p = K ◁ fst Z Δ[1] ≫ ι₁ ≫ fst K Z ▷ Δ[1] ≫ coneCylinder c := by
      rw [ι₁_comp_assoc, h₁, whiskerLeft_fst_assoc]
    rw [e, ← s₀]
    ext m ⟨k, z, t⟩
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (by decide : ∀ a : Fin 2, (if (1 : Fin 2) = 0 then a.castSucc else (2 : Fin 3)) =
      (0 : Fin 3).succAbove 1) (stdSimplex.asOrderHom t l)
  obtain ⟨H, hH, hHf⟩ := exists_coneSpaceCylinder_eq (p := p) R f R₀ R₁
  refine (isStronglyFinal_iff_isFinalCone c).1 (isStronglyFinal_of_transformation H ?_ ?_ ?_)
  · refine coneSpace_hom_ext ?_ (by rw [Category.assoc, hHf, f₀, Category.id_comp])
    rw [coneSpaceCylinder_comp, hH, ← s₁]
    ext m ⟨⟨k, z⟩, t⟩
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (by decide : ∀ a : Fin 2, (if a = 0 then (0 : Fin 2).castSucc else (2 : Fin 3)) =
      (1 : Fin 3).succAbove a) (stdSimplex.asOrderHom t l)
  · refine coneSpace_hom_ext ?_ ?_
    · rw [coneSpaceCylinder_comp, hH, coneSpaceCylinder_const, ← s₀]
      ext m ⟨⟨k, z⟩, t⟩
      refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
      exact (by decide : ∀ a : Fin 2, (if a = 0 then (1 : Fin 2).castSucc else (2 : Fin 3)) =
        (0 : Fin 3).succAbove a) (stdSimplex.asOrderHom t l)
    · rw [Category.assoc, hHf, f₁, const_comp]
      rfl
  · refine (isInvertibleEdge_iff_edge _).1 (isConservative_coneSpace_apex p _ ?_)
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (hx c rfl rfl)
    exact (congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ φ)) hHf.symm).trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (SSet.yonedaEquiv_comp _ _))

end SatakeTheory

end
