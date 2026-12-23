/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.UniversalColours

/-!
# Right adjoints over a base of compositions

The right adjoints over a base of two functors, one after the other, are right adjoint to their
composition.  So the right adjoints of the two sides of a commutative square agree.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.CoarseFunctor.equivalent_rightAdjoint_comp`: right adjoints of a composition.
* `SatakeTheory.CoarseFunctor.equivalent_comp_rightAdjoint`: right adjoints of the sides of a square.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.SegalFibration (mapHo homotopyHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

variable {B : SSet.{u}} {M N P : SSet.QCat.{u}} {m : M.obj ⟶ B} {n : N.obj ⟶ B} {p : P.obj ⟶ B}
  {F : M ⟶ N} {G : N ⟶ M} {adj : InfinityCat.Adjunction F G}
  {J : N ⟶ P} {K : P ⟶ N} {adjJ : InfinityCat.Adjunction J K}

/-- The composition of two functors with right adjoints over a base has one. -/
theorem exists_rightAdjoint_comp [Quasicategory B] [InnerFibration n] (h : adj.IsOver m n)
    (hJ : adjJ.IsOver n p) (hm : IsCoCartesianFibration m) (hp : IsCoCartesianFibration p)
    (hF : ∀ e, IsCoCartesianEdge m e → IsCoCartesianEdge p ((F.hom ≫ J.hom).app _ e)) :
    ∃ (R : P ⟶ M) (A : InfinityCat.Adjunction (F ≫ J) R), A.IsOver m p := by
  have := hm.1
  have := hp.1
  have e : (F ≫ J).hom ≫ p = m := (Category.assoc _ _ _).trans ((congrArg _ hJ.1).trans h.1)
  obtain ⟨R, A, hA⟩ := exists_adjunction_isOver_of_fibres (r := p) (ρ := 𝟙 B) (F ≫ J)
    (Category.comp_id p) e (e ▸ isIsofibration_of_isCoCartesianFibration hm) hm hp hF fun s => by
      obtain ⟨a⟩ := h.exists_fibreAdjunction s
      obtain ⟨b⟩ := hJ.exists_fibreAdjunction s
      obtain ⟨c⟩ := a.nonempty_comp b
      refine ⟨inferInstance, inferInstance, _, c, fun y => ?_⟩
      obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1
        (MapEdge.component c.counit c.ι₀_counit c.ι₁_counit y).edge.2
      exact isInvertibleEdge_of_edge_eq (f := Edge.id s)
        ((congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => B.map r.op s) (Subsingleton.elim _ _)).trans hf)
        (isInvertibleEdge_id s)
  exact ⟨R, A, e ▸ hA⟩

/-- Right adjoints over a base of a composition are compositions of right adjoints. -/
theorem equivalent_rightAdjoint_comp [InnerFibration m] [InnerFibration n] [InnerFibration p]
    (h : adj.IsOver m n) (hJ : adjJ.IsOver n p) {R : P ⟶ M}
    {A : InfinityCat.Adjunction (F ≫ J) R} (hA : A.IsOver m p) :
    AreNaturallyEquivalentOver m R.hom (K.hom ≫ G.hom) := by
  have hτ : (F.hom ▷ Δ[1] ≫ adjJ.unit) ≫ n = fst _ _ ≫ m := by
    rw [Category.assoc, hJ.2.2.1, whiskerRight_fst_assoc, h.1]
  have key := equivalent_adjoint_of_bijective hA h hJ.2.1 (τ := F.hom ▷ Δ[1] ≫ adjJ.unit)
    (by rw [ι₀_comp_assoc, adjJ.ι₀_unit, Category.comp_id]) (by
      rw [ι₁_comp_assoc, adjJ.ι₁_unit]
      exact (Category.assoc _ _ _).symm) hτ (𝟙 P.obj) fun k s z _ v u₀ u₁ => ?_
  · simpa using key
  obtain ⟨a, ha, -⟩ := hJ.exists_fibreAdjunction_unit s
  have e : fibreTransformation _ hτ s = fibreMap F.hom h.1 s ▷ Δ[1] ≫ a.unit := by
    rw [← cancel_mono (fibre n s).ι, fibreTransformation_ι, Category.assoc, ha,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    exact congrArg (fun f => f ▷ Δ[1] ≫ _) (Subcomplex.lift_ι _ _).symm
  have key := (a.homotopyCategoryAdjunction.homEquiv
    (HomotopyCategory.mk ((fibreMap F.hom h.1 s).app _ v)) (HomotopyCategory.mk z)).bijective
  refine (iff_of_eq (congrArg Function.Bijective (funext fun g => ?_))).1 key
  refine (a.homotopyCategoryAdjunction.homEquiv_unit _ _ _).trans (congrArg₂ (· ≫ ·) ?_ rfl)
  exact (congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ((congrArg (fun h =>
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)) e).trans
        (HoCat.component_whiskerRight a.unit _ v)))).symm

/-- **Right adjoints over a base of the two sides of a commutative square** are equivalent. -/
theorem equivalent_comp_rightAdjoint [Quasicategory B] {N' : SSet.QCat.{u}} {n' : N'.obj ⟶ B}
    [InnerFibration n] [InnerFibration n'] (hm : IsCoCartesianFibration m)
    (hp : IsCoCartesianFibration p) (h : adj.IsOver m n) (hJ : adjJ.IsOver n p)
    {F' : M ⟶ N'} {G' : N' ⟶ M} {adj' : InfinityCat.Adjunction F' G'} (h' : adj'.IsOver m n')
    {J' : N' ⟶ P} {K' : P ⟶ N'} {adjJ' : InfinityCat.Adjunction J' K'} (hJ' : adjJ'.IsOver n' p)
    (hF : ∀ e, IsCoCartesianEdge m e → IsCoCartesianEdge p ((F.hom ≫ J.hom).app _ e))
    (e : AreNaturallyEquivalentOver p (F.hom ≫ J.hom) (F'.hom ≫ J'.hom)) :
    AreNaturallyEquivalentOver m (K.hom ≫ G.hom) (K'.hom ≫ G'.hom) := by
  have := hm.1
  have := hp.1
  have := M.property
  have := P.property
  obtain ⟨R, A, hA⟩ := exists_rightAdjoint_comp h hJ hm hp hF
  obtain ⟨R', A', hA'⟩ := exists_rightAdjoint_comp h' hJ' hm hp fun a ha =>
    (e.isCoCartesianEdge_app_iff hp a).1 (hF a ha)
  have := LanglandsSpectral.areNaturallyEquivalentOver_symm e
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans
    (LanglandsSpectral.areNaturallyEquivalentOver_symm (equivalent_rightAdjoint_comp h hJ hA))
    (LanglandsSpectral.areNaturallyEquivalentOver_trans (equivalent_rightAdjoint hA hA' this)
      (equivalent_rightAdjoint_comp h' hJ' hA'))

end SatakeTheory.CoarseFunctor

end
