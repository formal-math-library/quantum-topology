/-
The standard one-manifold of a concatenated sequence.
-/
import Canon.Bordism.OpenClosed.Symmetric

/-!
# Standard one-manifolds and concatenation

The standard one-manifold of a concatenation is, canonically, the disjoint union of the standard
one-manifolds, compatibly with associativity and units.

## Main definitions

* `CompactOrientedCurve.ofSeqTensorIso a b`: the isomorphism `ofSeq a ⊗ ofSeq b ≅ ofSeq (a ++ b)`.

## Main results

* `CompactOrientedCurve.ofSeqTensorIso_assoc`, `CompactOrientedCurve.ofSeqTensorIso_nil_right`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CompactOrientedCurve

/-- The canonical isomorphism `ofSeq a ⊗ ofSeq b ≅ ofSeq (a ++ b)`. -/
def ofSeqTensorIso : ∀ a b : List (Fin 2), ofSeq a ⊗ ofSeq b ≅ ofSeq (a ++ b)
  | [], b => λ_ (ofSeq b)
  | x :: a, b => α_ (ofFin x) (ofSeq a) (ofSeq b) ≪≫ whiskerLeftIso _ (ofSeqTensorIso a b)

/-- For a first sequence `x :: a` the isomorphism is that of `a`, whiskered with the first
component. -/
theorem ofSeqTensorIso_cons (x : Fin 2) (a b : List (Fin 2)) :
    (ofSeqTensorIso (x :: a) b).hom =
      (α_ (ofFin x) (ofSeq a) (ofSeq b)).hom ≫ ofFin x ◁ (ofSeqTensorIso a b).hom := rfl

/-- The canonical isomorphisms respect associativity. -/
theorem ofSeqTensorIso_assoc : ∀ a b c : List (Fin 2),
    (ofSeqTensorIso a b).hom ▷ ofSeq c ≫ (ofSeqTensorIso (a ++ b) c).hom ≫
        eqToHom (congrArg ofSeq (List.append_assoc a b c)) =
      (α_ (ofSeq a) (ofSeq b) (ofSeq c)).hom ≫ ofSeq a ◁ (ofSeqTensorIso b c).hom ≫
        (ofSeqTensorIso a (b ++ c)).hom
  | [], b, c => by
    show (λ_ (ofSeq b)).hom ▷ ofSeq c ≫ (ofSeqTensorIso b c).hom ≫ 𝟙 _ =
      (α_ (𝟙_ CompactOrientedCurve) (ofSeq b) (ofSeq c)).hom ≫
        𝟙_ CompactOrientedCurve ◁ (ofSeqTensorIso b c).hom ≫ (λ_ (ofSeq (b ++ c))).hom
    simp
  | x :: a, b, c => by
    show ((α_ (ofFin x) (ofSeq a) (ofSeq b)).hom ≫ ofFin x ◁ (ofSeqTensorIso a b).hom) ▷ ofSeq c ≫
        ((α_ (ofFin x) (ofSeq (a ++ b)) (ofSeq c)).hom ≫
          ofFin x ◁ (ofSeqTensorIso (a ++ b) c).hom) ≫
        eqToHom (congrArg (fun l => ofFin x ⊗ ofSeq l) (List.append_assoc a b c)) =
      (α_ (ofFin x ⊗ ofSeq a) (ofSeq b) (ofSeq c)).hom ≫
        (ofFin x ⊗ ofSeq a) ◁ (ofSeqTensorIso b c).hom ≫
        (α_ (ofFin x) (ofSeq a) (ofSeq (b ++ c))).hom ≫
          ofFin x ◁ (ofSeqTensorIso a (b ++ c)).hom
    rw [← whiskerLeft_eqToHom (ofFin x) (congrArg ofSeq (List.append_assoc a b c))]
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp]
    rw [ofSeqTensorIso_assoc a b c]
    monoidal

/-- With the empty sequence on the right the canonical isomorphism is the right unitor. -/
theorem ofSeqTensorIso_nil_right : ∀ a : List (Fin 2),
    (ofSeqTensorIso a []).hom ≫ eqToHom (congrArg ofSeq (List.append_nil a)) = (ρ_ (ofSeq a)).hom
  | [] => by
    show (λ_ (𝟙_ CompactOrientedCurve)).hom ≫ 𝟙 _ = (ρ_ (𝟙_ CompactOrientedCurve)).hom
    rw [Category.comp_id]
    monoidal
  | x :: a => by
    have key : ∀ (f : ofSeq a ⊗ 𝟙_ CompactOrientedCurve ⟶ ofSeq (a ++ [])),
        f ≫ eqToHom (congrArg ofSeq (List.append_nil a)) = (ρ_ (ofSeq a)).hom →
        ((α_ (ofFin x) (ofSeq a) (𝟙_ CompactOrientedCurve)).hom ≫ ofFin x ◁ f) ≫
            eqToHom (congrArg (fun l => ofFin x ⊗ ofSeq l) (List.append_nil a)) =
          (ρ_ (ofFin x ⊗ ofSeq a)).hom := fun f hf => by
      rw [← whiskerLeft_eqToHom (ofFin x) (congrArg ofSeq (List.append_nil a)), Category.assoc,
        ← whiskerLeft_comp, hf]
      simp
    exact key _ (ofSeqTensorIso_nil_right a)

end CompactOrientedCurve
