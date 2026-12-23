/-
The map of state spaces of a band between two discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandSquare
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandErasure

/-!
# The map of a band

A band between two discs of a surface gives a map of state spaces: the insertion of the tube,
followed by the inverse of merging the band.  It commutes with the maps of replacements that
correspond along the band.

## Main definitions

* `TuraevViro.Excision.IsBandGluing.mergeEquiv`: the merging of the band on states.
* `TuraevViro.Excision.IsBandGluing.bandMap`: the map of the band.

## Main results

* `TuraevViro.Excision.IsBandSquare.partialMap_comp_bandMap`: **the square of a band.**
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
  RelativeComplex
open StringNet (boundaryWord discLabelIncl)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {j : ι → ι₀} {emb : α → K.Dart} {cell : J → K.OrdTriangle}
  {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}

namespace IsBandGluing

variable (hT : IsBandGluing Pl U T a b j emb cell ιD keep em) (hs : Pl.spokes ≠ [])
  (Y₀ : ι₀ → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The merging of the band on states. -/
def mergeEquiv :=
  (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := T.colours (Y₀ ∘ j))
    (base' := tubeBase U.toMap U.base hT.ne)
    (o' := tubeOrientation U.base U.orientation hT.ne)
    (Y' := tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) hT.isBand hs hT.isMerged
    hT.orientation_eq (fun _ _ => rfl) (if_pos rfl) (hT.colours_keep Y₀)).choose

/-- The merging commutes with the cylinder operators. -/
theorem mergeEquiv_comp_cylinderOperator :
    (hT.mergeEquiv k hs Y₀ r).toLinearMap ∘ₗ
        cylinderOperator k T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) r =
      cylinderOperator k (tubeMap U.toMap U.base hT.ne) (tubeOrientation U.base U.orientation hT.ne)
          (tubeBase U.toMap U.base hT.ne) (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) r ∘ₗ
        (hT.mergeEquiv k hs Y₀ r).toLinearMap :=
  (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := T.colours (Y₀ ∘ j))
    (base' := tubeBase U.toMap U.base hT.ne)
    (o' := tubeOrientation U.base U.orientation hT.ne)
    (Y' := tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) hT.isBand hs hT.isMerged
    hT.orientation_eq (fun _ _ => rfl) (if_pos rfl) (hT.colours_keep Y₀)).choose_spec.1

variable (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C))

/-- The map of the band: the tube, followed by the inverse of merging the band. -/
def bandMap : U.space k Y₀ →ₗ[k] T.space k (Y₀ ∘ j) :=
  (hT.mergeEquiv k hs Y₀ r).symm.toLinearMap ∘ₗ
    tubeInsertion k U.orientation hT.ne (U.colours Y₀) rfl rfl π r.1

end IsBandGluing

variable {n₀' n' nS nS' nR₀ nR mW mM₀ mM : ℕ} {ι' : Type}
  {K₀' : PreAbstractSimplicialComplex (Fin n₀')} {P₀' : Set (Fin 3 → Fin n₀')}
  {v₀' : ι₀ → Fin n₀'}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)} {vS : ι' → Fin nS}
  {KS' : PreAbstractSimplicialComplex (Fin nS')} {PS' : Set (Fin 3 → Fin nS')}
  {vS' : ι' → Fin nS'} {KR₀ : PreAbstractSimplicialComplex (Fin nR₀)}
  {KR : PreAbstractSimplicialComplex (Fin nR)}
  {U' : DiscClosure K₀' P₀' v₀'} {T' : DiscClosure K' P' v'}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {W : RelativeComplex S S' LW QW}
  {M₀ : PreAbstractSimplicialComplex (Fin mM₀)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {e₀ : Fin nS → Fin n₀} {e₀' : Fin nS' → Fin n₀'} {q₀ : Fin n₀ → Fin mM₀}
  {q₀' : Fin n₀' → Fin mM₀} {g₀ : Fin mW → Fin mM₀}
  {e : Fin nS → Fin n} {e' : Fin nS' → Fin n'} {q : Fin n → Fin mM} {q' : Fin n' → Fin mM}
  {g : Fin mW → Fin mM} {iR₀ : Fin nR₀ → Fin n₀} {iR₀' : Fin nR₀ → Fin n₀'}
  {iR : Fin nR → Fin n} {iR' : Fin nR → Fin n'}
  {h₀ : IsReplacement W U U' M₀ e₀ e₀' q₀ q₀' g₀} {hk₀ : IsKeptPart h₀ KR₀ iR₀ iR₀'}
  {h : IsReplacement W T T' M e e' q q' g} {hk : IsKeptPart h KR iR iR'}
  {emb' : α → K'.Dart} {cellR : J → KR.OrdTriangle} {ιD' : K₀'.Dart ⊕ Bool → K'.Dart}
  {keep' : {f : K₀'.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K'.OrdTriangle ⊕ ι}
  {em' : K₀'.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge} {pE : M₀.OrdEdge → M.OrdEdge}

/-- **The square of a band:** the maps of the bands intertwine the maps of the replacements. -/
theorem IsBandSquare.partialMap_comp_bandMap
    (hsq : IsBandSquare h₀ hk₀ h hk Pl a b j emb emb' cellR ιD ιD' keep keep' em em' pE)
    (hs : Pl.spokes ≠ []) (Y₀ : ι₀ → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)) :
    h.partialMap k (Y₀ ∘ j) r D ∘ₗ hsq.left.bandMap k hs Y₀ ⟨r.1, r.2.1⟩ π =
      hsq.right.bandMap k hs Y₀ ⟨r.1, r.2.1⟩ π ∘ₗ h₀.partialMap k Y₀ r D := by
  refine hsq.partialMap_comp_eq k Y₀ π r.1 r D
    (hsq.left.mergeEquiv k hs Y₀ ⟨r.1, r.2.1⟩).toLinearMap
    (hsq.right.mergeEquiv k hs Y₀ ⟨r.1, r.2.1⟩).toLinearMap (fun m ψ => ?_) (fun m ψ => ?_)
    (LinearEquiv.injective _) _ _ ?_ ?_
  · exact (MergePlan.exists_mergeEquiv k ⟨r.1, r.2.1⟩ (base := T.base)
      (Y := T.colours (Y₀ ∘ j)) (base' := tubeBase U.toMap U.base hsq.left.ne)
      (o' := tubeOrientation U.base U.orientation hsq.left.ne)
      (Y' := tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) hsq.left.isBand hs
      hsq.left.isMerged hsq.left.orientation_eq (fun _ _ => rfl) (if_pos rfl)
      (hsq.left.colours_keep Y₀)).choose_spec.2 m ψ
  · exact (MergePlan.exists_mergeEquiv k ⟨r.1, r.2.1⟩ (base := T'.base)
      (Y := T'.colours (Y₀ ∘ j)) (base' := tubeBase U'.toMap U'.base hsq.right.ne)
      (o' := tubeOrientation U'.base U'.orientation hsq.right.ne)
      (Y' := tubeColours (Sum.inr a) (Sum.inr b) (U'.colours Y₀)) hsq.right.isBand hs
      hsq.right.isMerged hsq.right.orientation_eq (fun _ _ => rfl) (if_pos rfl)
      (hsq.right.colours_keep Y₀)).choose_spec.2 m ψ
  · exact LinearMap.ext fun _ => LinearEquiv.apply_symm_apply _ _
  · exact LinearMap.ext fun _ => LinearEquiv.apply_symm_apply _ _

end TuraevViro.Excision
