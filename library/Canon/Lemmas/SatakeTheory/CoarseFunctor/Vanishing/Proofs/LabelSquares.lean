import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Layout
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.TupleProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# Squares of tuples for a decomposition of the labels

Let a finite set of labels be the disjoint union of two others.  Then tuples of points of a curve
with these labels are pairs of tuples, and points of a prestack `B` with such a tuple are pairs of
points with tuples over the same point of `B`, all in de Rham prestacks.

## Main results

* `SatakeTheory.CoarseFunctor.isPullback_tuplesDiagonal_of_bijective`: the tuples.
* `SatakeTheory.CoarseFunctor.isPullback_bundlePart`: points with a tuple are pairs.
* `SatakeTheory.CoarseFunctor.isPullback_tuplePart_of_bijective`: the points with tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory ClassicalLanglands SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Tuples

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {ι κ τ : Type u}
  {φ : ι → τ} {ψ : κ → τ}

/-- **Tuples are pairs of tuples** for each decomposition of their labels. -/
theorem isPullback_tuplesDiagonal_of_bijective (h : Function.Bijective (Sum.elim φ ψ)) :
    IsPullback (Hom.points (tuplesDiagonal X φ)) (Hom.points (tuplesDiagonal X ψ))
      (tuplesDeRham X ι).proj (tuplesDeRham X κ).proj := by
  let e := Equiv.ofBijective _ h
  refine Tori.isPullback_elementsOverMap _ _ _ fun c => ⟨fun x y hxy => ?_, fun p => ?_⟩
  · refine ULift.ext _ _ (funext fun i => ?_)
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · exact congrFun (congrArg (fun z => z.1.down) hxy) i
    · exact congrFun (congrArg (fun z => z.2.down) hxy) i
  · refine ⟨ULift.up (Sum.elim p.1.down p.2.down ∘ e.symm), Prod.ext ?_ ?_⟩
    · exact ULift.ext _ _ (funext fun i => congrArg (Sum.elim p.1.down p.2.down)
        (e.symm_apply_apply (Sum.inl i)))
    · exact ULift.ext _ _ (funext fun i => congrArg (Sum.elim p.1.down p.2.down)
        (e.symm_apply_apply (Sum.inr i)))

end Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (B : ClassicalPrestack k)
  {ι κ τ : Type u} {φ : ι → τ} {ψ : κ → τ}

/-- Points with a tuple are pairs of a point and a tuple. -/
theorem isPullback_bundlePart : IsPullback (Hom.points (bundlePart X B ι))
    (Hom.points (tuplePart (X := X) B ι)) B.deRham.proj (tuplesDeRham X ι).proj := by
  let u := prod.lift (bundlePart X B ι) (tuplePart B ι)
  have : IsIso u := isIso_lift_bundlePart X B ι
  have : IsIso (Hom.points u) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map u))
  have h₁ : Hom.points u ≫ Hom.points (prod.fst B.deRham (tuplesDeRham X ι)) =
      Hom.points (bundlePart X B ι) := congrArg (fun f : _ ⟶ _ => Hom.points f) (prod.lift_fst _ _)
  have h₂ : Hom.points u ≫ Hom.points (prod.snd B.deRham (tuplesDeRham X ι)) =
      Hom.points (tuplePart B ι) := congrArg (fun f : _ ⟶ _ => Hom.points f) (prod.lift_snd _ _)
  exact (isPullback_points_prodFst B.deRham (tuplesDeRham X ι)).of_iso (asIso (Hom.points u)).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← h₁]) (by simp [← h₂]) (by simp) (by simp)

/-- **Points with a tuple are pairs of a tuple and a point with a tuple**, for each decomposition of
the labels. -/
theorem isPullback_tuplePart_of_bijective (h : Function.Bijective (Sum.elim φ ψ)) :
    IsPullback (Hom.points (tuplePart (X := X) B τ ≫ tuplesDiagonal X φ))
      (Hom.points (ClassicalPrestack.deRhamMap (bundleRelabel (X := X) B ψ)))
      (tuplesDeRham X ι).proj (B.prod (pointsStack X κ)).deRham.proj := by
  have h₁ := isPullback_points_of_bases (isPullback_bundlePart (X := X) (ι := κ) B).flip
    (isPullback_bundlePart (X := X) (ι := τ) B).flip (bundleRelabel_tuplePart B ψ)
    (bundleRelabel_bundlePart B ψ)
  have h₂ := h₁.flip.paste_horiz (isPullback_tuplesDiagonal_of_bijective X h)
  rw [Hom.points_proj] at h₂
  exact h₂

end SatakeTheory.CoarseFunctor

end
