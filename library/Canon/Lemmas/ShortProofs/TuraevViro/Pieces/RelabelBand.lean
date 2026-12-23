/-
Bands between discs and relabellings of the surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelMerge
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTube

/-!
# Bands of relabelled surfaces

Relabellings of the surfaces before and after a band that carry the band to one with the same
plan, keeping the orientations of its edges, commute with the maps of the two bands; the cells
away from the band are relabelled arbitrarily.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.IsBandRelabelling`: the conditions on the band.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsBandRelabelling.relabel_comp_bandMap`: **relabelling
  commutes with the map of a band.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision
open scoped TensorProduct

variable {n₀ n₀' n n' : ℕ} {ι₀ ι₀' ι ι' α J : Type}
  {K₀ : PreAbstractSimplicialComplex (Fin n₀)} {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀}
  {K₀' : PreAbstractSimplicialComplex (Fin n₀')} {P₀' : Set (Fin 3 → Fin n₀')}
  {v₀' : ι₀' → Fin n₀'} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
  {U : DiscClosure K₀ P₀ v₀} {U' : DiscClosure K₀' P₀' v₀'} {T : DiscClosure K P v}
  {T' : DiscClosure K' P' v'} {σ₀ : Fin n₀ ≃ Fin n₀'} {e₀ : ι₀ ≃ ι₀'} {σ : Fin n ≃ Fin n'}
  {e : ι ≃ ι'}

/-- Relabellings of the surfaces before and after a band carry the band to another one. -/
structure IsBandRelabelling (h₀ : IsRelabelling U U' σ₀ e₀) (h : IsRelabelling T T' σ e)
    (a b : ι₀) (a' b' : ι₀') (j : ι → ι₀) (j' : ι' → ι₀') (emb : α → K.Dart) (emb' : α → K'.Dart)
    (ιD : K₀.Dart ⊕ Bool → K.Dart) (ιD' : K₀'.Dart ⊕ Bool → K'.Dart) : Prop where
  left : e₀ a = a'
  right : e₀ b = b'
  disc : ∀ c, j' (e c) = e₀ (j c)
  band : ∀ x, emb' x = h.cells.dart (emb x)
  dart : ∀ z, ιD' (Sum.map h₀.cells.dart id z) = h.cells.dart (ιD z)
  orientation : ∀ x, T.orientation.1 (emb x) = T'.orientation.1 (emb' x)

variable {h₀ : IsRelabelling U U' σ₀ e₀} {h : IsRelabelling T T' σ e} {word : J → List α}
  {L : List α} {Pl : MergePlan word L} {a b : ι₀} {a' b' : ι₀'} {j : ι → ι₀} {j' : ι' → ι₀'}
  {emb : α → K.Dart} {emb' : α → K'.Dart} {cell : J → K.OrdTriangle}
  {cell' : J → K'.OrdTriangle} {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {ιD' : K₀'.Dart ⊕ Bool → K'.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {keep' : {f : K₀'.OrdTriangle ⊕ ι₀' // f ≠ Sum.inr b'} → K'.OrdTriangle ⊕ ι'}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge} {em' : K₀'.OrdEdge ⊕ PUnit.{1} → K'.OrdEdge}
  (hA : IsBandRelabelling h₀ h a b a' b' j j' emb emb' ιD ιD')
  (hT : IsBandGluing Pl U T a b j emb cell ιD keep em)
  (hT' : IsBandGluing Pl U' T' a' b' j' emb' cell' ιD' keep' em')

include hA in
/-- The colours of the discs left correspond. -/
theorem IsBandRelabelling.colours_comp {C : Type u} (Y₀ : ι₀' → C) :
    (Y₀ ∘ e₀) ∘ j = (Y₀ ∘ j') ∘ e :=
  funext fun c => congrArg Y₀ (hA.disc c).symm

include hA hT hT' in
/-- The orientations agree along the two discs joined. -/
theorem IsBandRelabelling.orientation_disc (d : K₀.Dart)
    (hd : U.face d = Sum.inr a ∨ U.face d = Sum.inr b) :
    U.orientation.1 d = U'.orientation.1 (h₀.cells.dart d) := by
  have hmem : Sum.inl d ∈ walk (tubeMap U.toMap U.base hT.ne)
      ((tubeBase U.toMap U.base hT.ne).1 ⟨Sum.inr a, hT.ne⟩) := by
    show Sum.inl d ∈ walk (tubeMap U.toMap U.base hT.ne) (Sum.inl (U.base.1 (Sum.inr a)))
    rw [walk_tubeMap]
    rcases hd with hd | hd
    · exact List.mem_append_left _ (List.mem_map_of_mem
        ((mem_walk_iff U.toMap _ _).2 (hd.trans (U.base.2 _).symm)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map_of_mem ((mem_walk_iff U.toMap _ _).2 (hd.trans (U.base.2 _).symm)))))
  have hι := List.mem_map_of_mem (f := ιD) hmem
  rw [hT.isMerged.walk_merged] at hι
  obtain ⟨x, -, hx⟩ := List.mem_map.1 hι
  refine (hT.orientation_eq (Sum.inl d)).trans ?_
  rw [← hx, hA.orientation x, hA.band, hx, ← hA.dart]
  exact (hT'.orientation_eq _).symm

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- The relabelling after equal colours is the relabelling. -/
theorem IsRelabelling.relabel_spaceCast {Y : ι → Center C} {Y' : ι' → Center C} (hY : Y = Y' ∘ e)
    (hc : ∀ f, T.colours Y f = T'.colours Y' (h.cells.face f))
    (hbs : ∀ f, T.colours Y f ≠ none → h.cells.dart (T.base.1 f) = T'.base.1 (h.cells.face f))
    (x : T.space k Y) :
    h.relabel k Y' r (spaceCast k T hY x) = h.cells.state k hc hbs r x := by
  subst hY
  rfl

include hA in
/-- **Relabelling commutes with the map of a band.** -/
theorem IsBandRelabelling.relabel_comp_bandMap (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hs : Pl.spokes ≠ []) (Y₀ : ι₀' → Center C) (π : Y₀ b' ⊗ Y₀ a' ⟶ 𝟙_ (Center C)) :
    hT'.bandMap k hs Y₀ r π ∘ₗ (h₀.relabel k Y₀ r).toLinearMap =
      (h.relabel k (Y₀ ∘ j') r).toLinearMap ∘ₗ spaceCast k T (hA.colours_comp Y₀) ∘ₗ
        hT.bandMap k hs (Y₀ ∘ e₀) r
          (castPairing (congrArg Y₀ hA.left) (congrArg Y₀ hA.right) π) := by
  obtain rfl := hA.left
  obtain rfl := hA.right
  obtain rfl : emb' = h.cells.dart ∘ emb := funext hA.band
  have hπ : castPairing (y₁ := (Y₀ ∘ e₀) a) (y₂ := (Y₀ ∘ e₀) b) rfl rfl π = π := by
    simp [castPairing]
  refine LinearMap.ext fun x => ?_
  have hbf : h₀.cells.dart (U.base.1 (Sum.inr a)) = U'.base.1 (Sum.inr (e₀ a)) :=
    Subtype.ext (h₀.discBase a).symm
  have hbg : h₀.cells.dart (U.base.1 (Sum.inr b)) = U'.base.1 (Sum.inr (e₀ b)) :=
    Subtype.ext (h₀.discBase b).symm
  let R' := h₀.cells.tube hT.ne hT'.ne hbf hbg
  have htube := LinearMap.congr_fun (h₀.cells.state_comp_tubeInsertion k hT.ne hT'.ne hbf hbg
    (h₀.colours_face Y₀) (h₀.base_face Y₀) (hf := rfl) (hg := rfl) (hf₂ := rfl) (hg₂ := rfl) π
    (hA.orientation_disc hT hT') r hr) x
  have hc : ∀ f, T.colours ((Y₀ ∘ e₀) ∘ j) f = T'.colours (Y₀ ∘ j') (h.cells.face f) :=
    fun f => (congrArg (T.colours · f) (hA.colours_comp Y₀)).trans (h.colours_face (Y₀ ∘ j') f)
  have hbs : ∀ f, T.colours ((Y₀ ∘ e₀) ∘ j) f ≠ none →
      h.cells.dart (T.base.1 f) = T'.base.1 (h.cells.face f) := fun f hf =>
    h.base_face (Y₀ ∘ j') f (by rwa [← hA.colours_comp Y₀])
  have hmerge := CellRelabel.state_merge (R := h.cells) (R' := R') hT.isBand hT.isMerged
    hT'.isBand hT'.isMerged hA.dart
    (h₀.cells.tube_face_left hT.ne hT'.ne hbf hbg) k hT.orientation_eq hT'.orientation_eq
    hA.orientation (Y := T.colours ((Y₀ ∘ e₀) ∘ j)) (Y₂ := T'.colours (Y₀ ∘ j')) hc hbs
    (h₀.cells.tube_colours hT.ne hT'.ne hbf hbg (h₀.colours_face Y₀))
    (h₀.cells.tube_base hT.ne hT'.ne hbf hbg (h₀.base_face Y₀)) (if_pos rfl) (if_pos rfl)
    (hT.colours_keep (Y₀ ∘ e₀)) (hT'.colours_keep Y₀) r hr
    (hT.mergeEquiv k hs (Y₀ ∘ e₀) r).toLinearMap
    (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := T.colours ((Y₀ ∘ e₀) ∘ j))
      (base' := tubeBase U.toMap U.base hT.ne) hT.isBand hs hT.isMerged hT.orientation_eq
      (fun _ _ => rfl) (if_pos rfl) (hT.colours_keep (Y₀ ∘ e₀))).choose_spec.2
    (hT'.mergeEquiv k hs Y₀ r).toLinearMap
    (MergePlan.exists_mergeEquiv k r (base := T'.base) (Y := T'.colours (Y₀ ∘ j'))
      (base' := tubeBase U'.toMap U'.base hT'.ne) hT'.isBand hs hT'.isMerged hT'.orientation_eq
      (fun _ _ => rfl) (if_pos rfl) (hT'.colours_keep Y₀)).choose_spec.2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, IsBandGluing.bandMap]
  rw [h.relabel_spaceCast k r _ hc hbs, hπ, LinearEquiv.symm_apply_eq]
  refine Eq.trans ?_ (LinearMap.congr_fun hmerge _)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at htube ⊢
  exact htube.symm

end ShortProofs.TuraevViroExtended.Pieces
