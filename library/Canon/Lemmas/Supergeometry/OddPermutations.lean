import Canon.Lemmas.Supergeometry.OddBordisms
import Canon.Lemmas.Supergeometry.OddIsometryGluing
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Permutations of equal components of a bordism

## Main results

* `Supermanifold.EuclideanBordism.exists_hom_of_locallyConstant`: a locally constant permutation of
  equal components is a morphism of bordisms.
* `Supermanifold.EuclideanBordism.exists_exchange`: one morphism can exchange two components over a
  part of the parameters and fix them elsewhere.
-/

open TopologicalSpace Set Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.EuclideanBordism

open OddFamily (lineIsometry Isometry.existsUnique_of_cover)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {S : Supermanifold.{u}}

/-- A locally constant permutation of equal components is a morphism of bordisms. -/
theorem exists_hom_of_locallyConstant (P : OddPath I X S) {k : ℕ}
    (σ : LocallyConstant S.space (Equiv.Perm (Fin k))) :
    ∃ h : copies (fun _ : Fin k => P) ⟶ copies fun _ => P,
      ∀ i t, h.map ((copiesIncl _ i).map t) = (copiesIncl _ (σ t i)).map t := by
  let B : EuclideanBordism I X S := copies fun _ : Fin k => P
  let O (π : ULift.{u} (Equiv.Perm (Fin k))) : Opens S.space :=
    ⟨σ ⁻¹' {π.down}, σ.isLocallyConstant.isOpen_fiber _⟩
  have hO (t) : ∃ π, t ∈ O π := ⟨⟨σ t⟩, rfl⟩
  have key (i : Fin k) := Isometry.existsUnique_of_cover hO (.id S)
    (fun π => (copiesIncl (fun _ : Fin k => P) (π.down i)).comp (lineIsometry (S.incl (O π)) 1))
    fun π π' => by
      by_cases hπ : π = π'
      · subst hπ
        rfl
      · have : IsEmpty (oddLine (S.sub (O π ⊓ O π'))).space :=
          ⟨fun x => hπ (ULift.ext _ _ (x.2.1.symm.trans x.2.2))⟩
        exact Subsingleton.elim _ _
  choose e he using fun i => (key i).exists
  have he' (i : Fin k) (t : S.space) : (e i).map t = (copiesIncl (fun _ => P) (σ t i)).map t :=
    congrArg (fun k : Supermanifold.Hom (oddLine (S.sub (O ⟨σ t⟩))) B.total => k ⟨t, rfl⟩)
      (he i ⟨σ t⟩)
  let φ : B.Frame S k := ⟨⟨.id S, e⟩, by
    rintro t ⟨j, y⟩ rfl
    refine ⟨(σ y).symm j, (he' _ y).trans (congrArg (Sigma.mk · y) ((σ y).apply_symm_apply j)),
      fun i hi => (σ y).injective ?_⟩
    exact (congrArg Sigma.fst ((he' i y).symm.trans hi)).trans ((σ y).apply_symm_apply j).symm⟩
  refine ⟨ofFrame φ fun i => SheafMap.ext_of_cover (a := fun π => (oddLine S).incl (O π))
    (fun π => isOpenEmbeddingOn_incl _) (fun t => (hO t).imp fun π h => ⟨⟨t, h⟩, rfl⟩)
    fun π => ?_, he'⟩
  rw [incl_oddLine]
  exact congrArg B.toTarget.comp (he i π)

/-- A morphism can exchange two equal components over a part of the parameters and fix them
elsewhere. -/
theorem exists_exchange (P : OddPath I X S) (V : Clopens S.space) :
    ∃ h : copies (fun _ : Fin 2 => P) ⟶ copies fun _ => P,
      (∀ t ∈ V, ∀ i, h.map ((copiesIncl _ i).map t) = (copiesIncl _ (Equiv.swap 0 1 i)).map t) ∧
        ∀ t ∉ V, ∀ i, h.map ((copiesIncl _ i).map t) = (copiesIncl _ i).map t := by
  classical
  let c := LocallyConstant.ofIsClopen V.isClopen
  obtain ⟨h, hh⟩ := exists_hom_of_locallyConstant P (c.map ![Equiv.swap (0 : Fin 2) 1, 1])
  refine ⟨h, fun t ht i => (hh i t).trans ?_, fun t ht i => (hh i t).trans ?_⟩
  · rw [LocallyConstant.map_apply, Function.comp_apply, show c t = 0 from if_pos ht]
    rfl
  · rw [LocallyConstant.map_apply, Function.comp_apply, show c t = 1 from if_neg ht]
    rfl

end Supermanifold.EuclideanBordism

end
