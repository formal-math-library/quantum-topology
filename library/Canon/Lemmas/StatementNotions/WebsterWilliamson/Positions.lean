import Canon.StatementNotions.WebsterWilliamson.WeightPieces

/-!
# The positions of the weight pieces

The complex of the weight pieces of a list of closed sets with signs is zero outside the positions
from minus the number of signs `true` to the number of signs `false`.

## Main results

* `WebsterWilliamson.FrobeniusSheaf.isZero_localComplex`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

theorem isZero_coneFunctor {C D : Type*} [Category* C] [Category* D] [Preadditive D]
    [HasBinaryBiproducts D] {F G : C ⥤ CochainComplex D ℤ} (φ : F ⟶ G) (E : C) (p : ℤ)
    (hF : IsZero ((F.obj E).X (p + 1))) (hG : IsZero ((G.obj E).X p)) :
    IsZero (((coneFunctor φ).obj E).X p) :=
  (CochainComplex.mappingCone.isZero_X_iff (φ.app E) p).2 ⟨hF, hG⟩

namespace FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

/-- The complex of the weight pieces is zero outside the positions from minus the number of signs
`true` to the number of signs `false`. -/
theorem isZero_localComplex {X : TopCat.{0}} {φ : X ⟶ X} (L : List (InvariantClosed φ × Bool))
    (E : DerivedCategory.Plus (FrobeniusSheaf φ)) {p : ℤ}
    (hp : p < -(L.countP (·.2) : ℤ) ∨ (L.countP (!·.2) : ℤ) < p) :
    IsZero (((localComplex L).obj E).X p) := by
  induction L generalizing E p with
  | nil => exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp at hp; lia)
  | cons x L ih =>
    obtain ⟨Z, _ | _⟩ := x
    · exact isZero_coneFunctor
        (Functor.whiskerRight (derivedMap (restriction Z.toSet)) (localComplex L)) E (p + -1)
        (ih _ (by simp at hp ⊢; lia)) (ih _ (by simp at hp ⊢; lia))
    · exact isZero_coneFunctor _ E p (ih _ (by simp at hp ⊢; lia)) (ih _ (by simp at hp ⊢; lia))

end FrobeniusSheaf

/-- The letters of a word keep their signs. -/
theorem countP_ofFn_get {A B : Type*} (w : List (A × Bool)) (f : Fin w.length → B)
    (p : Bool → Bool) :
    (List.ofFn fun a ↦ (f a, (w.get a).2)).countP (fun x ↦ p x.2) = w.countP fun x ↦ p x.2 := by
  have h : (List.ofFn fun a ↦ (f a, (w.get a).2)).map Prod.snd = w.map Prod.snd := by
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get w, List.map_ofFn]
    rfl
  have h' := congrArg (List.countP p) h
  rwa [List.countP_map, List.countP_map] at h'

end WebsterWilliamson
