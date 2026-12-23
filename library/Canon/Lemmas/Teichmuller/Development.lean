/-
Developing maps on the simplest covering spaces: the space itself, the empty space, and two
copies of the space.
-/
import Canon.Lemmas.Teichmuller.Moebius
import Canon.Teichmuller.Uniformization
import Mathlib.Logic.Equiv.Bool

/-!
# Developing maps on trivial covering spaces

A developing map (`Teichmuller.IsDevelopment`) lives on a covering space of a surface whose
covering transformations exchange the points of each fibre.  This file treats three covering
spaces that need no covering space theory.

* The space itself, with the identity as projection: every continuous injective map to the
  upper half-plane is a developing map (`Teichmuller.isDevelopment_id_of_injective`).
* The empty space: its only map is a covering map onto nothing, and a developing map
  (`Teichmuller.isCoveringMap_of_isEmpty`, `Teichmuller.isDevelopment_of_isEmpty`).
* Two copies of the space, `S × Bool` with the first projection
  (`Teichmuller.isCoveringMap_fst_bool`): a developing map on `S` gives one on the two copies
  when the second copy is developed through a Möbius transformation `R` of order two, the
  holonomy of the exchange of the two copies (`Teichmuller.IsDevelopment.twistedDouble`).
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- A continuous injective map from a space to the upper half-plane is a developing map on the
space itself, seen as its own covering space. -/
theorem isDevelopment_id_of_injective {dev : S → ℍ} (hc : Continuous dev)
    (hinj : Function.Injective dev) : IsDevelopment (id : S → S) dev :=
  ⟨isCoveringMap_id, hc, fun _ => ⟨Set.univ, Filter.univ_mem, hinj.injOn⟩, fun _ _ hab =>
    ⟨Homeomorph.refl S, 1, hab, fun _ => rfl, fun _ => (one_smul _ _).symm⟩⟩

/-- A map from the empty space is a covering map: every fibre is empty. -/
theorem isCoveringMap_of_isEmpty [IsEmpty X] (π : X → S) : IsCoveringMap π := by
  refine IsCoveringMap.mk _ (fun _ => PEmpty.{1}) (fun _ =>
    { toOpenPartialHomeomorph :=
        (Homeomorph.empty : X ≃ₜ S × PEmpty.{1}).toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := Set.ext fun p => p.2.elim
      proj_toFun := fun p _ => isEmptyElim p }) fun x => Set.mem_univ x

/-- A map from the empty space is a developing map, over any projection: there is nothing to
develop. -/
theorem isDevelopment_of_isEmpty [IsEmpty X] (π : X → S) (dev : X → ℍ) : IsDevelopment π dev :=
  ⟨isCoveringMap_of_isEmpty π, continuous_of_discreteTopology, fun a => isEmptyElim a,
    fun a => isEmptyElim a⟩

/-- The first projection of the product of a space with a space of two points is a covering map
with two sheets. -/
theorem isCoveringMap_fst_bool : IsCoveringMap (Prod.fst : S × Bool → S) := by
  refine IsCoveringMap.mk _ (fun _ => Bool) (fun _ =>
    { toOpenPartialHomeomorph := (Homeomorph.refl (S × Bool)).toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by
        ext p
        simp
      proj_toFun := fun p _ => rfl }) fun x => Set.mem_univ x

/-- **Two sheets, the second one developed through a Möbius transformation of order two.**  Let
`dev` be a developing map on the space `S` itself and let `R` be a matrix of `SL(2, ℝ)` whose
Möbius transformation is an involution.  On the covering space `S × Bool`, two copies of `S`
with the first projection, the map that develops the copy `false` by `dev` and the copy `true`
by `R • dev` is a developing map: the covering transformation that exchanges the two copies has
holonomy `R`. -/
theorem IsDevelopment.twistedDouble {dev : S → ℍ} (h : IsDevelopment (id : S → S) dev)
    (R : SL(2, ℝ)) (hR : ∀ z : ℍ, R • R • z = z) :
    IsDevelopment (Prod.fst : S × Bool → S) (fun p => if p.2 then R • dev p.1 else dev p.1) := by
  obtain ⟨-, hc, hinj, -⟩ := h
  refine ⟨isCoveringMap_fst_bool, ?_, fun a => ?_, fun a b hab => ?_⟩
  · refine continuous_prod_of_discrete_right.2 fun b => ?_
    cases b
    · simpa using hc
    · simpa [Function.comp_def] using (continuous_const_smul R).comp hc
  · obtain ⟨U, hU, hUinj⟩ := hinj a.1
    refine ⟨U ×ˢ {a.2}, prod_mem_nhds hU (mem_nhds_discrete.2 rfl), fun p hp q hq hpq => ?_⟩
    have hpq2 : p.2 = q.2 := hp.2.trans hq.2.symm
    refine Prod.ext (hUinj hp.1 hq.1 ?_) hpq2
    simp only [hpq2] at hpq
    split_ifs at hpq
    · exact smul_left_cancel R hpq
    · exact hpq
  · by_cases hab2 : a.2 = b.2
    · exact ⟨Homeomorph.refl _, 1, Prod.ext hab hab2, fun c => rfl, fun c => (one_smul _ _).symm⟩
    · refine ⟨(Homeomorph.refl S).prodCongr (Equiv.toHomeomorphOfDiscrete Equiv.boolNot), R,
        Prod.ext hab ?_, fun c => rfl, fun c => ?_⟩
      · change (!a.2) = b.2
        revert hab2
        cases a.2 <;> cases b.2 <;> simp
      · obtain ⟨s, b⟩ := c
        cases b
        · show (if (!false) = true then R • dev s else dev s) = R • dev s
          simp
        · show (if (!true) = true then R • dev s else dev s) = R • R • dev s
          simp [hR]

end Teichmuller
