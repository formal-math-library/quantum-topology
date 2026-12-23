import Canon.Lemmas.MainEquivalence.Action.KernelReduction
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LeviImages
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.GeneratedProducts

/-!
# Sheaves whose products have no pushforwards

Let the sheaves on `Z` be those on a product of two perfect Artin stacks `W` and `T`.  A sheaf on
`Z` vanishes as soon as the pushforwards to `T` of its products with the inverse images of
generators from `W` vanish.

## Main results

* `MainEquivalence.isZero_of_pushforwards`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor
open Limits (IsZero)
open SatakeTheory.MainEquivalence (preservesCoproducts_of_underlyingPullback)
open CategoryTheory.Triangulated (isLocalizing_kernel)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W T Z : Prestack k}

/-- **Sheaves whose products have no pushforwards vanish**: if the sheaves on `Z` are those on a
product, the products with the inverse images of generators from one factor suffice. -/
theorem isZero_of_pushforwards (hZ : IsPerfectArtinStack Z) (hW : IsPerfectArtinStack W)
    (hT : IsPerfectArtinStack T) {q : Z ⟶ W} {p : Z ⟶ T}
    (h : InfinityCat.IsEquivalence (underlyingPullback (prod.lift q p)))
    {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh W))}
    (hS : ∀ A, S.localizingClosure.{u} A)
    {R : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh T)}
    (adj : hoPull p ⊣ R) {C : StableHomotopy (isStableCategory_qcoh Z)}
    (hC : ∀ A M, S A → sheafClass M.as.as =
      pullbackClass q (sheafClass A.as.as) * sheafClass C.as.as → IsZero (R.obj M)) : IsZero C := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh W)
    (isCocomplete_qcoh W)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh T)
    (hD := isStableCategory_qcoh Z) (preservesSmallColimits_underlyingPullback_field p)
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  have := preservesCoproducts_of_underlyingPullback hZ hT p adj
  have hR : R.kernel.IsLocalizing.{u} := isLocalizing_kernel R
  obtain ⟨ι, G, hG, hG'⟩ :=
    exists_localizingClosure (hasCompactGenerators_of_isPerfectArtinStack hW)
  refine (IsZero.iff_id_eq_zero _).2 (eq_zero_of_localizingClosure.{u} ?_
    (localizingClosure_exteriorProducts (S' := ⊤) hG' (fun B _ _ h => h B trivial) hW hT h C) _)
  rintro M ⟨_, B, ⟨i, rfl⟩, -, hM⟩ n f
  obtain ⟨o, o', ⟨_⟩, ho⟩ := (factorsFiniteSums_iff_mem_dualisableClasses hW).1 (hG i)
  let F := LanglandsSpectral.colourPullback q
  let _ : ExactPairing (F.obj o) (F.obj o') := Functor.Monoidal.mapExactPairing F o o'
  obtain ⟨a⟩ := nonempty_adjunction_tensorClass (F.obj o) (F.obj o')
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback, ho] at a
  obtain ⟨A, hA⟩ := exists_sheafClass_eq (toSkeleton o')
  obtain ⟨N, hN⟩ := exists_sheafClass_eq (pullbackClass q (toSkeleton o') * sheafClass C.as.as)
  obtain ⟨j⟩ := Tori.nonempty_tensorClass_obj_iso (hN.trans (mul_comm _ _))
  have h₀ : IsZero (R.obj ((Tori.tensorClass (pullbackClass q (toSkeleton o'))).obj C)) :=
    IsZero.of_iso (prop_of_inverseImages hS R.kernel hC (A := hoObj A) (M := hoObj N)
      (hN.trans (congrArg (pullbackClass q · * _) hA.symm))) (R.mapIso j)
  obtain ⟨l⟩ := Tori.nonempty_tensorClass_obj_iso (a := (underlyingPullback p).app _ B.as.as)
    (x := M.as.as) (hM.trans ((mul_comm _ _).trans
      (congrArg (· * _) (pullbackClass_sheafClass p B.as.as))))
  obtain ⟨U, hU, hc⟩ := exists_tensorClass_eq_map (pullbackClass q (sheafClass (G i).as.as))
  rw [hc] at a l
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Z) hU
  let Φ := hoPull p ⋙ StableHomotopy.map (isStableCategory_qcoh Z) (isStableCategory_qcoh Z) U
  let e : Φ.obj (B⟦n⟧) ≅ M⟦n⟧ := (Φ.commShiftIso n).app B ≪≫ (shiftFunctor _ n).mapIso l
  exact (cancel_epi e.hom).1 (((adj.comp a).homEquiv _ _).injective (h₀.eq_of_tgt _ _))

end MainEquivalence
