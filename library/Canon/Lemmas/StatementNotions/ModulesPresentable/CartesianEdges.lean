import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianFibration

/-!
# The Cartesian edges of the forgetful map from modules to algebras

An edge of left modules is Cartesian over the algebras exactly when its image among underlying
objects is invertible, and there are enough of them (Lurie, *Higher algebra*, Corollary 4.2.3.2).

## Main results

* `InfinityCat.ModulesPresentable.exists_isCartesianEdge_lift`
* `InfinityCat.ModulesPresentable.isCartesianEdge_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.ModulesPresentable

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- A module over the target of an edge of algebras is the target of a Cartesian edge over it
with invertible image among underlying objects. -/
theorem exists_isCartesianEdge_lift (hr : IsLeftTensored p r)
    (z : (leftModules p r : SSet.{u}) _⦋0⦌) (g : (algebraObjects p : SSet.{u}) _⦋1⦌)
    (hz : (algebraObjects p : SSet.{u}).δ 0 g = (leftModulesToAlgebras p r).app _ z) :
    ∃ e : (leftModules p r : SSet.{u}) _⦋1⦌, (leftModules p r : SSet.{u}).δ 0 e = z ∧
      (leftModulesToAlgebras p r).app _ e = g ∧
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((leftModulesUnderlyingMap p r).app _ e) ∧
      SSet.IsCartesianEdge (leftModulesToAlgebras p r) e := by
  obtain ⟨h, hθ, h₁, hi⟩ := hr.exists_transformation_over (L := Δ[0]) (SSet.const z)
    (snd _ _ ≫ SSet.yonedaEquiv.symm g) (by
      rw [ι₁_snd_assoc, const_comp, const_comp, yonedaEquiv_symm_app_one, hz])
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hr.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨SSet.yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ h), ?_, ?_, ?_⟩
  · rw [δ_zero_yonedaEquiv, NatTrans.comp_app_apply]
    refine Eq.trans ?_ ((congrArg (fun φ => φ.app _ o) h₁).trans (SSet.const_app_vertex _ _))
    exact congrArg (h.app _) (Prod.ext (stdSimplex.obj₀Equiv.injective
      (Subsingleton.elim (α := Fin 1) _ _)) rfl)
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hθ, ← Category.assoc, lift_snd,
      Category.id_comp, Equiv.apply_symm_apply]
  · have hinv : (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((leftModulesUnderlyingMap p r).app _
          (SSet.yonedaEquiv (lift (SSet.const o) (𝟙 Δ[1]) ≫ h))) := by
      have := (isInvertibleEdge_iff_edge _).1 (hi o)
      rwa [← Category.assoc, SSet.yonedaEquiv_comp] at this
    exact ⟨hinv, hr.isCartesianEdge_of_isInvertibleEdge hinv⟩

/-- An edge of modules is Cartesian over the algebras if and only if its image among underlying
objects is invertible. -/
theorem isCartesianEdge_iff (hr : IsLeftTensored p r) (e : (leftModules p r : SSet.{u}) _⦋1⦌) :
    SSet.IsCartesianEdge (leftModulesToAlgebras p r) e ↔
      (tensoredUnderlying p r : SSet.{u}).IsInvertibleEdge
        ((leftModulesUnderlyingMap p r).app _ e) := by
  refine ⟨fun he => ?_, hr.isCartesianEdge_of_isInvertibleEdge⟩
  have : InnerFibration r := hr.innerFibration
  have : InnerFibration p := hr.isDeltaMonoidal.isCoCartesianFibration.1
  have : Quasicategory (algebraObjects p : SSet.{u}) := quasicategory_algebraObjects
  have hθ : InnerFibration (leftModulesToAlgebras p r) := innerFibration_leftModulesToAlgebras
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hr.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre π _
  let θ := leftModulesToAlgebras p r
  obtain ⟨e', htgt, hover, hinv, hcart⟩ := exists_isCartesianEdge_lift hr
    ((leftModules p r : SSet.{u}).δ 0 e) (θ.app _ e) (δ_naturality_apply θ 0 e).symm
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hcart e htgt.symm
    ((algebraObjects p : SSet.{u}).σ 0 (θ.app _ e))
    ((δ_comp_σ_self_apply 0 _).trans hover.symm) (δ_comp_σ_succ_apply 0 _)
  have hd : SSet.IsCartesianEdge θ ((leftModules p r : SSet.{u}).δ 2 σ) :=
    IsCartesianEdge.first_of_triangle hθ σ (hσ₀.symm ▸ hcart) (hσ₁.symm ▸ he)
  have hdeg : θ.app _ ((leftModules p r : SSet.{u}).δ 2 σ) = (algebraObjects p : SSet.{u}).σ 0
      ((algebraObjects p : SSet.{u}).δ 1 (θ.app _ e)) := by
    rw [δ_naturality_apply θ 2 σ, hσ]
    exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _
  have hvert := IsCartesianEdge.isInvertibleEdge_of_degenerate hθ
    (Edge.mk' ((leftModules p r : SSet.{u}).δ 2 σ)) hd hdeg
  let U : SSet.{u} := tensoredUnderlying p r
  let t : U _⦋2⦌ := (leftModulesUnderlyingMap p r).app _ σ
  have h₂ : U.IsInvertibleEdge (U.δ 2 t) := by
    rw [← δ_naturality_apply]
    exact (isInvertibleEdge_iff_edge _).1 (hvert.map (φ := leftModulesUnderlyingMap p r))
  have h₀ : U.IsInvertibleEdge (U.δ 0 t) := by
    rw [← δ_naturality_apply, hσ₀]
    exact hinv
  let d : Edge (U.δ 1 (U.δ 2 t)) (U.δ 0 (U.δ 2 t)) := Edge.mk' (U.δ 2 t)
  let c : Edge (U.δ 0 (U.δ 2 t)) (U.δ 0 (U.δ 0 t)) := Edge.mk (U.δ 0 t)
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).symm rfl
  let l : Edge (U.δ 1 (U.δ 2 t)) (U.δ 0 (U.δ 0 t)) := Edge.mk (U.δ 1 t)
    (δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl t).symm
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) t).symm
  have := (SSet.isInvertibleEdge_iff_isIso_homMk d).1 h₂
  have := (SSet.isInvertibleEdge_iff_isIso_homMk c).1 h₀
  have h : U.IsInvertibleEdge (U.δ 1 t) := by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk l).2 ?_
    rw [← Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := d) (e₁₂ := c)
      (e₀₂ := l) t rfl rfl rfl).toTruncated]
    infer_instance
  rwa [← δ_naturality_apply, hσ₁] at h

end InfinityCat.ModulesPresentable
