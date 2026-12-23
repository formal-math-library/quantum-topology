import Canon.LanglandsStatement.RanPrestack

/-!
# Products of tuples of points

The tuples of points of a curve labelled by a disjoint union are the pairs of tuples, also on de
Rham prestacks.

## Main results

* `SatakeTheory.Tori.isPullback_tuplesDiagonal`: the product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

/-- The elements of a product of functors are the fibre product of the elements. -/
theorem isPullback_elementsOverMap {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}}
    (r : S ⟶ nerve B) {F G H : B ⥤ Type (u + 1)} (a : F ⟶ G) (b : F ⟶ H)
    (h : ∀ c, Function.Bijective fun x : F.obj c => (a.app c x, b.app c x)) :
    IsPullback (elementsOverMap r a).left (elementsOverMap r b).left (nerveElements r G).hom
      (nerveElements r H).hom := by
  have w : (elementsOverMap r a).left ≫ (nerveElements r G).hom =
      (elementsOverMap r b).left ≫ (nerveElements r H).hom :=
    (Over.w (elementsOverMap r a)).trans (Over.w (elementsOverMap r b)).symm
  refine IsPullback.of_forall_isPullback_app fun ⟨n⟩ => (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w _, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk r x
    obtain ⟨τ, y, rfl⟩ := exists_elementsOverMk r y
    obtain ⟨h₁, h₂⟩ := hxy
    have h₁' := (elementsOverMap_mk r a σ x).symm.trans (h₁.trans (elementsOverMap_mk r a τ y))
    have h₂' := (elementsOverMap_mk r b σ x).symm.trans (h₂.trans (elementsOverMap_mk r b τ y))
    obtain rfl : σ = τ := (fst_elementsOverMk r σ _).symm.trans
      ((congrArg ((pullback.fst r _).app (op n)) h₁').trans (fst_elementsOverMk r τ _))
    exact congrArg (elementsOverMk r F σ) ((h _).1
      (Prod.ext (elementsOverMk_injective r h₁') (elementsOverMk_injective r h₂')))
  · obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk r x
    obtain ⟨τ, y, rfl⟩ := exists_elementsOverMk r y
    obtain rfl : σ = τ :=
      (fst_elementsOverMk r σ x).symm.trans (hxy.trans (fst_elementsOverMk r τ y))
    obtain ⟨z, hz⟩ := (h _).2 (x, y)
    exact ⟨elementsOverMk r F σ z,
      (elementsOverMap_mk r a σ z).trans (congrArg (elementsOverMk r G σ) (congrArg Prod.fst hz)),
      (elementsOverMap_mk r b σ z).trans (congrArg (elementsOverMk r H σ) (congrArg Prod.snd hz))⟩

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (ι κ : Type u)

/-- **Tuples labelled by a disjoint union are pairs of tuples.** -/
theorem isPullback_tuplesDiagonal :
    IsPullback (Prestack.Hom.points (tuplesDiagonal X (Sum.inl : ι → ι ⊕ κ)))
      (Prestack.Hom.points (tuplesDiagonal X (Sum.inr : κ → ι ⊕ κ))) (tuplesDeRham X ι).proj
      (tuplesDeRham X κ).proj := by
  refine isPullback_elementsOverMap _ _ _ fun c => ⟨fun x y hxy => ?_, fun p => ?_⟩
  · refine ULift.ext _ _ (funext fun i => ?_)
    rcases i with i | i
    · exact congrFun (congrArg (fun z => z.1.down) hxy) i
    · exact congrFun (congrArg (fun z => z.2.down) hxy) i
  · exact ⟨ULift.up (Sum.elim p.1.down p.2.down), rfl⟩

end SatakeTheory.Tori
