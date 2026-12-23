/-
Inserted states follow the replacement of the surface they are inserted from.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionPieces
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.UnionReplacement

/-!
# Insertions and replacements

Two surfaces are joined from a surface each and one kept piece, and the joined surfaces differ by
a replacement of the surfaces they come from.  When the insertions carry the map of the
replacement of the disjoint unions to that of the joined surfaces, a state inserted with a state
of the piece is carried to the image of the first state inserted with the same state of the piece.

## Main results

* `TuraevViro.Excision.IsInsertion.partialMap_insertPiece`: this rule.
-/

universe s w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex RelativeComplex
open ShortProofs.TuraevViro (IsDisjointUnion)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₀ n₀' n n' n₁ n₁' n₂ mW mM mM₀ : ℕ} {ι₀ ι Q : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₀' : PreAbstractSimplicialComplex (Fin n₀')} {P₀' : Set (Fin 3 → Fin n₀')}
  {v₀' : ι₀ → Fin n₀'}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : Q → Fin n₁}
  {K₁' : PreAbstractSimplicialComplex (Fin n₁')} {P₁' : Set (Fin 3 → Fin n₁')}
  {v₁' : Q → Fin n₁'}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)}
  {v₂ : ι ⊕ Q → Fin n₂}
  {U : DiscClosure K₀ P₀ v₀} {U' : DiscClosure K₀' P₀' v₀'}
  {T : DiscClosure K P v} {T' : DiscClosure K' P' v'}
  {S : DiscClosure K₁ P₁ v₁} {S' : DiscClosure K₁' P₁' v₁'} {R : DiscClosure K₂ P₂ v₂}
  {i₁ : Fin n₁ → Fin n₀} {i₂ : Fin n₂ → Fin n₀} {i₁' : Fin n₁' → Fin n₀'}
  {i₂' : Fin n₂ → Fin n₀'} {j₁ : Q → ι₀} {j₂ : ι ⊕ Q → ι₀}
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex S S' LW QW}
  {e : Fin n₁ → Fin n} {e' : Fin n₁' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM} {M : PreAbstractSimplicialComplex (Fin mM)}
  {q₀ : Fin n₀ → Fin mM₀} {q₀' : Fin n₀' → Fin mM₀} {g₀ : Fin mW → Fin mM₀}
  {M₀ : PreAbstractSimplicialComplex (Fin mM₀)}

/-- The map of a replacement at equal colours. -/
theorem IsReplacement.partialMap_spaceCast (hrep : IsReplacement W T T' M e e' q q' g)
    {Y Y' : ι → Center C} (h : Y = Y') (x : T.space k Y) :
    hrep.partialMap k Y' r D (spaceCast k T h x) =
      spaceCast k T' h (hrep.partialMap k Y r D x) := by
  subst h
  rfl

/-- The map of a relative complex at equal colours. -/
theorem map_spaceCast (W : RelativeComplex S S' LW QW) {X X' : Q → Center C} (h : X = X')
    (x : S.space k X) :
    W.map k X' r D (spaceCast k S h x) = spaceCast k S' h (W.map k X r D x) := by
  subst h
  rfl

variable [Fintype Q]
  {ins : ∀ Y : ι₀ → Center C, (∀ q, Y (j₂ (Sum.inr q)) ⊗ Y (j₁ q) ⟶ 𝟙_ (Center C)) →
    (U.space k Y →ₗ[k] T.space k (Y ∘ fun c => j₂ (Sum.inl c)))}
  {ins' : ∀ Y : ι₀ → Center C, (∀ q, Y (j₂ (Sum.inr q)) ⊗ Y (j₁ q) ⟶ 𝟙_ (Center C)) →
    (U'.space k Y →ₗ[k] T'.space k (Y ∘ fun c => j₂ (Sum.inl c)))}
  (h : IsInsertion.{s} k ⟨r.1, r.2.1⟩ U T j₁ (fun q => j₂ (Sum.inr q))
    (fun c => j₂ (Sum.inl c)) ins)
  (h' : IsInsertion.{s} k ⟨r.1, r.2.1⟩ U' T' j₁ (fun q => j₂ (Sum.inr q))
    (fun c => j₂ (Sum.inl c)) ins')
  (hU : IsDisjointUnion U S R i₁ i₂ j₁ j₂) (hU' : IsDisjointUnion U' S' R i₁' i₂' j₁ j₂)
  (hrep : IsReplacement W T T' M e e' q q' g) (h₀ : IsReplacement W U U' M₀ i₁ i₁' q₀ q₀' g₀)

/-- **An inserted state follows the replacement** of the surface it comes from, the state of the
kept piece staying. -/
theorem IsInsertion.partialMap_insertPiece
    (hsq : ∀ Z π, hrep.partialMap k (Z ∘ fun c => j₂ (Sum.inl c)) r D ∘ₗ ins Z π =
      ins' Z π ∘ₗ h₀.partialMap k Z r D)
    (hkept : ∀ x, q₀ (i₂ x) = q₀' (i₂' x)) {X : Q → Center C} {Y : ι → Center C}
    {Z : Q → Center C} (π : ∀ q, Z q ⊗ X q ⟶ 𝟙_ (Center C))
    {a : LinearMap.range (S.projector k X ⟨r.1, r.2.1⟩)}
    {b : LinearMap.range (S'.projector k X ⟨r.1, r.2.1⟩)} (hab : W.map k X r D a.1 = b.1)
    (c : LinearMap.range (R.projector k (Sum.elim Y Z) ⟨r.1, r.2.1⟩)) :
    hrep.partialMap k Y r D (h.insertPiece k ⟨r.1, r.2.1⟩ hU π a c).1 =
      (h'.insertPiece k ⟨r.1, r.2.1⟩ hU' π b c).1 := by
  refine (hrep.partialMap_spaceCast k r D _ _).trans (congrArg (spaceCast k T' _) ?_)
  refine (LinearMap.congr_fun (hsq _ _) _).trans (congrArg (ins' _ _) ?_)
  refine (LinearMap.congr_fun (h₀.partialMap_comp_spaceUnion k hU hU' hkept _ r D) _).trans ?_
  refine (congrArg (hU'.spaceUnion k _) (TensorProduct.map_tmul _ _ _ _)).trans ?_
  exact congrArg (fun t => hU'.spaceUnion k _ (t ⊗ₜ[k] _))
    ((map_spaceCast k r D W _ _).trans (congrArg (spaceCast k S' _) hab))

end TuraevViro.Excision
