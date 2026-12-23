/-
Capping the only boundary circle does not change first homology.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.FirstHomology
import Mathlib.RingTheory.OrzechProperty

/-!
# Capping a surface with one boundary circle

A surface of type `(g, 1, 0)` sits in a closed one of genus `g` as the complement of a disc. The
inclusion is surjective on fundamental groups, hence on first homology, and both first homology
groups are free of rank `2 g`, so it is injective there as well.

## Main results

* `StableMappingClass.surjective_map_of_compl_disc`.
* `StableMappingClass.injective_map_of_compl_disc`.
-/

open CategoryTheory AlgebraicTopology Set Metric

noncomputable section

namespace StableMappingClass

/-- **Capping is surjective on first homology.** -/
theorem surjective_map_of_compl_disc {S Y : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [TopologicalSpace Y] [T2Space Y] [PathConnectedSpace Y] (D : EuclideanSpace ℝ (Fin 2) → Y)
    (hD : Topology.IsOpenEmbedding D) (ι : C(S, Y)) (hι : Topology.IsEmbedding ι)
    (hrange : range ι = (D '' ball 0 1)ᶜ) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  intro y
  obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (coeffEquiv.{0} ℤ) (ι x) y
  obtain ⟨p, hp⟩ := Surface.map_surjective_of_compl_disc D hD ι hι hrange x q.toMul
  exact ⟨_, (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) ι x (Additive.ofMul p)).trans
    (congrArg (fun r => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (ι x) (Additive.ofMul r)) hp)⟩

/-- **Capping is injective on first homology.** -/
theorem injective_map_of_compl_disc {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    {g : ℕ} (hS : Surface.IsOfType S g 1 0) (hY : Surface.IsOfType Y g 0 0)
    (D : EuclideanSpace ℝ (Fin 2) → Y) (hD : Topology.IsOpenEmbedding D) (ι : C(S, Y))
    (hι : Topology.IsEmbedding ι) (hrange : range ι = (D '' ball 0 1)ᶜ) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom := by
  have := hY.t2Space
  have := hS.pathConnectedSpace
  have := hY.pathConnectedSpace
  obtain ⟨x⟩ := hS.nonempty
  obtain ⟨a⟩ := hS.nonempty_addEquiv_abelianization (m := 0) x
  obtain ⟨b⟩ := hY.nonempty_addEquiv_abelianization_of_closed (ι x)
  let eS := (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x).symm.trans a
  let eY := (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) (ι x)).symm.trans b
  let P := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)).hom
  let f : (Fin (2 * g) → ℤ) →+ (Fin (2 * g) → ℤ) :=
    eY.toAddMonoidHom.comp (P.toAddMonoidHom.comp eS.symm.toAddMonoidHom)
  have hf : Function.Surjective f := eY.surjective.comp
    ((surjective_map_of_compl_disc D hD ι hι hrange).comp eS.symm.surjective)
  have hinj := OrzechProperty.injective_of_surjective_endomorphism f.toIntLinearMap hf
  intro y z hyz
  refine eS.injective (hinj ?_)
  exact congrArg eY (((congrArg P (eS.symm_apply_apply y)).trans hyz).trans
    (congrArg P (eS.symm_apply_apply z)).symm)

end StableMappingClass
