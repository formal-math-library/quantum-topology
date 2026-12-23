import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ClassTorusStep
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint

/-!
# Products with a kernel, at a point

Let `S = A × L`, and let an arrow on `A × (L × W)` go from a sheaf on `A × W` to the product of a
sheaf on `S × W` with the inverse image of a kernel on `L × V`, along a map `W ⟶ V`.  At a point of
`W` this is an arrow of sheaves on `S`.

## Main definitions

* `SatakeTheory.MainEquivalence.kernelAt`: the value of an arrow to a product with a kernel.
* `SatakeTheory.MainEquivalence.valueOver`: the value of an arrow to a sheaf from `S`.

## Main results

* `SatakeTheory.MainEquivalence.factorsAt_overFactors`: the points of `A × (L × W)` over a point of
  `W`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral Functor.OplaxMonoidal
open SatakeTheory.CoarseFunctor (atPoint)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {A L S V W : Prestack k} (p : S ⟶ A) (b : S ⟶ L) (τ : point k ⟶ W)

/-- The points of `A × (L × W)` over a point of `W`. -/
def factorsAt : S ⟶ prod A (prod L W) :=
  prod.lift p (prod.lift b (toPoint S ≫ τ))

variable {b τ} in
theorem comp_atPoint : b ≫ atPoint L τ = prod.lift b (toPoint S ≫ τ) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, atPoint, prod.lift_fst, prod.lift_fst, Category.comp_id]
  · rw [Category.assoc, atPoint, prod.lift_snd, prod.lift_snd, ← Category.assoc,
      toPoint_ext (b ≫ toPoint L) (toPoint S)]

theorem factorsAt_comp : factorsAt p b τ ≫ prod.map (𝟙 A) (prod.snd L W) = p ≫ atPoint A τ := by
  rw [comp_atPoint, factorsAt, prod.lift_map, Category.comp_id, prod.lift_snd]

theorem factorsAt_kernel (f : W ⟶ V) :
    factorsAt p b τ ≫ prod.map (𝟙 A) (prod.map (𝟙 L) f) ≫ prod.snd A (prod L V) =
      b ≫ atPoint L (τ ≫ f) := by
  rw [comp_atPoint, factorsAt, ← Category.assoc, prod.lift_map, prod.lift_snd, prod.lift_map,
    Category.comp_id, Category.assoc]

theorem factorsAt_overFactors [IsIso (prod.lift p b)] :
    factorsAt p b τ ≫ overFactors p b W = atPoint S τ := by
  refine prod_hom_ext (p := p) (b := b) ?_ ?_ ?_
  · rw [Category.assoc, overFactors_fst, factorsAt, prod.lift_fst, atPoint, ← Category.assoc,
      prod.lift_fst, Category.id_comp]
  · rw [Category.assoc, overFactors_fst', factorsAt, ← Category.assoc, prod.lift_snd,
      prod.lift_fst, atPoint, ← Category.assoc, prod.lift_fst, Category.id_comp]
  · rw [Category.assoc, overFactors_snd, factorsAt, ← Category.assoc, prod.lift_snd,
      prod.lift_snd, atPoint, prod.lift_snd]

end Points

variable {k : Type u} [Field k] [CharZero k] {A L S V W : Prestack k} {p : S ⟶ A} {b : S ⟶ L}
  [IsIso (prod.lift p b)] {K : sheafColours (prod L V)} {f : W ⟶ V}

/-- **The value at a point** of `W` of an arrow from a sheaf on `A × W` to the product of a sheaf on
`S × W` with a kernel. -/
def kernelAt (τ : point k ⟶ W) {R : sheafColours (prod A W)} {C : sheafColours (prod S W)}
    (φ : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R ⟶
      (colourPullback (overFactors p b W)).obj C ⊗
        (colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj
          ((colourPullback (prod.snd A (prod L V))).obj K)) :
    (colourPullback p).obj ((colourPullback (atPoint A τ)).obj R) ⟶
      (colourPullback (atPoint S τ)).obj C ⊗
        (colourPullback b).obj ((colourPullback (atPoint L (τ ≫ f))).obj K) :=
  eqToHom (colourPullback_obj_eq (factorsAt_comp p b τ).symm R) ≫
    (colourPullback (factorsAt p b τ)).map φ ≫ δ (colourPullback (factorsAt p b τ)) _ _ ≫
      (eqToHom (Functor.congr_obj (colourPullback_of_comp (factorsAt_overFactors p b τ)) C) ⊗ₘ
        eqToHom ((congrArg (colourPullback (factorsAt p b τ)).obj
          (Functor.congr_obj (colourPullback_of_comp rfl) K)).trans
            (colourPullback_obj_eq (factorsAt_kernel p b τ f) K)))

theorem pullback_atPoint_fst (τ : point k ⟶ W) (N : qcohHo.obj (op S)) :
    (sheafPullback (atPoint S τ)).obj ((sheafPullback (prod.fst S W)).obj N) = N := by
  have h : atPoint S τ ≫ prod.fst S W = 𝟙 S := prod.lift_fst _ _
  exact Functor.congr_obj ((sheafPullback_of_comp h).trans (sheafPullback_id S)) N

/-- The value at a point of `W` of an arrow to a sheaf from `S`. -/
def valueOver (τ : point k ⟶ W) {C : qcohHo.obj (op (prod S W))} {N : qcohHo.obj (op S)}
    (x : C ⟶ (sheafPullback (prod.fst S W)).obj N) :
    (toSheafColours S).obj ((sheafPullback (atPoint S τ)).obj C) ⟶ (toSheafColours S).obj N :=
  (toSheafColours S).map ((sheafPullback (atPoint S τ)).map x ≫ eqToHom (pullback_atPoint_fst τ N))

end SatakeTheory.MainEquivalence

end
