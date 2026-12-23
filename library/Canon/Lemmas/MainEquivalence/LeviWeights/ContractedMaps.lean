import Canon.Lemmas.MainEquivalence.Action.KernelReduction

/-!
# Maps that a contraction fixes

Let a space `L` contract onto a subspace.  So there are an exact functor `H` from sheaves on `L` to
sheaves on the product with the parameters, with the identity as value at the parameter one, and the
pullback `P` along the projection.  If `H` and `P` agree on `G`, a map from `G` to `N` vanishes if
the direct image `R` of `H N` does.  If they agree on `G'` as well and all maps on the product are
constant, a map from `G` to `G'` is determined by its restriction `S` to the subspace.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_directImage`: maps that vanish.
* `SatakeTheory.MainEquivalence.eq_zero_of_restriction`: maps that are determined by restriction.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [HasShift C ℤ]
  [HasShift D ℤ] {P H : C ⥤ D} [P.CommShift ℤ] [H.CommShift ℤ] [H.Faithful] {G G' : C}
  (i : H.obj G ≅ P.obj G)

/-- Functors that agree on an object agree on its shifts. -/
def isoShift (n : ℤ) : H.obj (G⟦n⟧) ≅ P.obj (G⟦n⟧) :=
  (H.commShiftIso n).app G ≪≫ (shiftFunctor D n).mapIso i ≪≫ ((P.commShiftIso n).app G).symm

section

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

include i in
/-- Maps to an object that is built from objects without direct images vanish. -/
theorem eq_zero_of_directImage [H.IsTriangulated] {R : D ⥤ C} (adj : P ⊣ R) [R.CommShift ℤ]
    [R.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] {J : Type w} {E : J → C}
    (hE : ∀ j, IsZero (R.obj (H.obj (E j)))) {N : C} (hN : localizing E N) {n : ℤ} (f : G⟦n⟧ ⟶ N) :
    f = 0 := by
  have hN' : IsZero (R.obj (H.obj N)) :=
    have := isLocalizing_kernel.{w} (H ⋙ R)
    localizing_le E (H ⋙ R).kernel hE _ hN
  refine H.map_injective ((cancel_epi (isoShift i n).inv).1 ?_)
  exact (adj.homEquiv _ _).injective (hN'.eq_of_tgt _ _)

end

variable {B : Type*} [Category* B] [HasZeroMorphisms B] [P.Full]

include i in
/-- Maps between objects on which the two functors agree are determined by their restrictions. -/
theorem eq_zero_of_restriction (i' : H.obj G' ≅ P.obj G') {e : D ⥤ C} (hP : P ⋙ e ≅ 𝟭 C) {S : C ⥤ B}
    {T : B ⥤ C} [T.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [P.PreservesZeroMorphisms]
    (hH : H ⋙ e ≅ S ⋙ T) {n : ℤ} (f : G⟦n⟧ ⟶ G') (hf : S.map f = 0) : f = 0 := by
  obtain ⟨g, hg⟩ := P.map_surjective ((isoShift i n).inv ≫ H.map f ≫ i'.hom)
  have h₁ : e.map (H.map f) = 0 := by
    rw [← cancel_mono (hH.hom.app _), zero_comp]
    refine (hH.hom.naturality f).trans ?_
    rw [Functor.comp_map, hf, T.map_zero, comp_zero]
  have h₂ : g = 0 := by
    rw [← cancel_epi (hP.hom.app _), comp_zero]
    refine (hP.hom.naturality g).symm.trans ?_
    rw [Functor.comp_map, hg, e.map_comp, e.map_comp, h₁, zero_comp, comp_zero, zero_comp]
  refine H.map_injective ((cancel_epi (isoShift i n).inv).1 ((cancel_mono i'.hom).1 ?_))
  rw [Category.assoc, ← hg, h₂, P.map_zero, H.map_zero, comp_zero, zero_comp]

end SatakeTheory.MainEquivalence
