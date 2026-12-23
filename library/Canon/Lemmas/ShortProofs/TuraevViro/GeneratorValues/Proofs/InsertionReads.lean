/-
The functionals of bands on banded surfaces after the insertion of the bands of the circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.GluedBandReads
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedAssoc

/-!
# Bands of banded surfaces read before the insertion

A band of a banded surface whose spine meets the band of the last circle put in only in its cut
has a band of the same shape on the tube between the two parts that this circle joins.  On the
insertion of the states its functional is that of the graph with the tube over the two graphs.

## Main results

* `exists_band_tube_stageBand`: one band between two stages.
* `exists_band_tube_step`: one step of stages, the discs of the upper stage renamed.
* `exists_band_tube_insertion`: the last circle put in.
* `exists_band_tube_insertion_one`: **one circle between two parts.**
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (IsDisjointUnion CellEmbedding)
open ShortProofs.TuraevViroExtended.Pieces
open _root_.TuraevViro _root_.TuraevViro.Excision _root_.TuraevViro.Surfaces
open PreAbstractSimplicialComplex Function
open scoped TensorProduct

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {Rm : Type} [Finite Rm] {κ : Type*} [Fintype κ] {S : BandShape C Rm κ}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- A band at equal colours. -/
theorem exists_band_spaceCast {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {T : DiscClosure K P v} {Y Y' : ι → Center C}
    (e : Y = Y') {Γ : Set K.OrdEdge} {j : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours Y') Γ j disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base) :
    ∃ (h₁ : IsBandIn S T.toMap T.orientation T.base (T.colours Y) Γ j disc)
      (hs₁ : h₁.cutRim.IsCutSphere k C T.orientation T.base),
      ∀ g θ w (z : T.space k Y), h.bandFunctional hs g θ r.1 w (spaceCast k T e z) =
        h₁.bandFunctional hs₁ g θ r.1 w z := by
  subst e
  exact ⟨h, hs, fun _ _ _ _ => rfl⟩

omit [IsSpherical C] in
/-- States side by side carried back along a renaming of the discs of the union. -/
theorem relabel_symm_spaceUnion_discs [IsSpherical C] {n n₁ n₂ : ℕ} {ι ι' ι₁ ι₂ : Type}
    {K K' : PreAbstractSimplicialComplex (Fin n)} {P P' : Set (Fin 3 → Fin n)}
    {v : ι → Fin n} {v' : ι' → Fin n}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
    {W : DiscClosure K P v} {W' : DiscClosure K' P' v'} {U₁ : DiscClosure K₁ P₁ v₁}
    {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι}
    {j₂ : ι₂ → ι} {j₁' : ι₁ → ι'} {j₂' : ι₂ → ι'} {e : ι ≃ ι'}
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (R : IsRelabelling W W' (Equiv.refl _) e)
    (h : IsDisjointUnion W U₁ U₂ i₁ i₂ j₁ j₂) (h' : IsDisjointUnion W' U₁ U₂ i₁ i₂ j₁' j₂')
    (he₁ : ∀ c, e (j₁ c) = j₁' c) (he₂ : ∀ c, e (j₂ c) = j₂' c) (Y : ι' → Center C)
    (x : U₁.space k (Y ∘ j₁')) (y : U₂.space k (Y ∘ j₂')) :
    (R.relabel k Y r).symm (h'.spaceUnion k Y (x ⊗ₜ y)) =
      h.spaceUnion k (Y ∘ e)
        (spaceCast k U₁ (funext fun c => congrArg Y (he₁ c).symm) x ⊗ₜ
          spaceCast k U₂ (funext fun c => congrArg Y (he₂ c).symm) y) := by
  have R₁ : IsRelabelling U₁ U₁ (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq U₁ U₁ rfl rfl _ fun _ => rfl
  have R₂ : IsRelabelling U₂ U₂ (Equiv.refl _) (Equiv.refl _) :=
    IsRelabelling.of_marked_eq U₂ U₂ rfl rfl _ fun _ => rfl
  refine (relabel_symm_spaceUnion k r h h' (fun _ => rfl) (fun _ => rfl) he₁ he₂ R R₁ R₂ hr Y
    x y).trans ?_
  exact congrArg₂
    (fun a b => h.spaceUnion k (Y ∘ e)
      (spaceCast k U₁ (funext fun c => congrArg Y (he₁ c).symm) a ⊗ₜ
        spaceCast k U₂ (funext fun c => congrArg Y (he₂ c).symm) b))
    ((LinearEquiv.symm_apply_eq _).2 (R₁.relabel_refl_discs k (Y ∘ j₁') r hr x).symm)
    ((LinearEquiv.symm_apply_eq _).2 (R₂.relabel_refl_discs k (Y ∘ j₂') r hr y).symm)

section Stage

variable {n n₁ n₂ : ℕ} {ι₀ ι' ι ι₁ ι₂ α I : Type} {word : I → List α} {L : List α}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {v₀ : ι' → Fin n}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι'} {j₂ : ι₂ → ι'} {dU : ι' → ι₀} {dT : ι → ι₀}
  {left right : ι₀} {side : α → Fin n × Fin n} {cut : Fin n × Fin n} {Γ : Set K.OrdEdge}
  {jT : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι} {a₁ : ι₁} {b₂ : ι₂}

/-- **A band between two stages**: a band of the upper one on the tube between two parts of the
lower one. -/
theorem exists_band_tube_stageBand (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (A : StageBand Pl U T dU dT left right side cut) (hsp : Pl.spokes ≠ [])
    (hdU : Injective dU) (hV : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂) (ha : dU (j₁ a₁) = left)
    (hb : dU (j₂ b₂) = right) (Y : ι₀ → Center C)
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ dT)) Γ jT disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (b₀ : Rm)
    (hΓ : ∀ d : K.Dart, T.toMap.edge d ∈ Γ →
      ({d.1.1, d.1.2} : Finset (Fin n)) ∈ K₀.faces ∨ d.1 = cut ∨ d.1 = cut.swap)
    {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C} (hY₁ : Y₁ = (Y ∘ dU) ∘ j₁)
    (hY₂ : Y₂ = (Y ∘ dU) ∘ j₂) (π : Y right ⊗ Y left ⟶ 𝟙_ (Center C)) :
    ∃ (Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1}))
      (j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool)
      (disc' : κ → {f : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) //
        f ≠ Sum.inr (Sum.inr b₂)})
      (h' : IsBandIn S (tubeMap (sumMap U₁.toMap U₂.toMap) ⟨sumBase U₁.base.1 U₂.base.1,
          face_sumBase U₁.base.2 U₂.base.2⟩
          (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)))
        (tubeOrientation _ (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr)
        (tubeBase _ _ Sum.inl_ne_inr)
        (tubeColours (Sum.inl (Sum.inr a₁)) (Sum.inr (Sum.inr b₂))
          (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂))) Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ (z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool) (d : K.Dart),
        d.1 = Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
          (fun e => bif e then cut.swap else cut) z →
        (Sum.map (Sum.map U₁.toMap.edge U₂.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
          T.toMap.edge d ∈ Γ)) ∧
        (∀ i, (jT i).1 =
          Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
            (fun e => bif e then cut.swap else cut) (j' i)) ∧
        ∀ g θ w (x₁ : U₁.space k Y₁) (x₂ : U₂.space k Y₂),
          h.bandFunctional hs g θ r.1 w (A.map k r hsp Y π
              (hV.spaceUnion k (Y ∘ dU) (spaceCast k U₁ hY₁ x₁ ⊗ₜ spaceCast k U₂ hY₂ x₂))) =
            h'.bandNet hs' g θ r w
              (tubeNet (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr
                (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂)) k rfl rfl
                (castPairing ((congrFun hY₁ a₁).trans (congrArg Y ha))
                  ((congrFun hY₂ b₂).trans (congrArg Y hb)) π) r
                (netUnion (isUnion_sumMap U₁.orientation U₂.orientation U₁.base.1 U₂.base.1)
                  (Y := leftDualColours (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂)))
                  (fun _ => rfl) (fun _ => rfl) k
                  (stateNetEquiv k U₁.toMap U₁.orientation U₁.base (U₁.colours Y₁) r x₁)
                  (stateNetEquiv k U₂.toMap U₂.orientation U₂.base (U₂.colours Y₂) r x₂))) := by
  subst hY₁ hY₂
  obtain ⟨a, b, jD, emb, tri, c, hcl, hfa, hfb, hd, hside, hc⟩ := A
  obtain rfl : a = j₁ a₁ := hdU (hfa.trans ha.symm)
  obtain rfl : b = j₂ b₂ := hdU (hfb.trans hb.symm)
  obtain ⟨h₁, hs₁, hcast⟩ := exists_band_spaceCast r (congrArg (Y ∘ ·) hd) h hs
  have hT := hcl.isBandGluing
  have hspoke : ∀ p ∈ Pl.spokes, T.toMap.edge (emb p.1) ∉ Γ := by
    intro p hp he
    have hrange : emb p.1 ∉ Set.range hcl.dartMap := by
      rw [hcl.isMerged.range_eq]
      exact fun hx => (hx p hp).1 rfl
    rcases hΓ _ he with hf | hf | hf
    · exact hrange ⟨Sum.inl ⟨(emb p.1).1, (emb p.1).2.1, hf⟩, Subtype.ext rfl⟩
    · exact hrange ⟨Sum.inr false, Subtype.ext (hc.trans hf.symm)⟩
    · exact hrange ⟨Sum.inr true,
        Subtype.ext ((congrArg Prod.swap hc).trans hf.symm)⟩
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval⟩ := exists_band_tube_union r hr hT hsp hV
    (Y ∘ dU) h₁ hs₁ b₀ hspoke (castPairing (congrArg Y hfa) (congrArg Y hfb) π)
  have hpair : ∀ z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool,
      (hcl.dartMap (Sum.map (Sum.elim hV.left.mapDart hV.right.mapDart) id z)).1 =
        Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
          (fun e => bif e then cut.swap else cut) z := by
    rintro ((x | x) | (_ | _))
    exacts [rfl, rfl, hc, congrArg Prod.swap hc]
  refine ⟨Γ', j', disc', h', hs', fun z d hd' => ?_, fun i => ?_, fun g θ w x₁ x₂ => ?_⟩
  · rw [Subtype.ext (hd'.trans (hpair z).symm)]
    exact hΓ' z
  · rw [← hj' i]
    exact hpair (j' i)
  refine (hcast g θ w _).trans ?_
  exact hval g θ w x₁ x₂

end Stage

section Stages

variable {n n₁ n₂ : ℕ} {ι₀ J ι ι₁ ι₂ : Type} [DecidableEq J] {α I : J → Type}
  {word : ∀ j, I j → List (α j)} {L : ∀ j, List (α j)} {Pl : ∀ j, MergePlan (word j) (L j)}
  (B : BandStages n ι₀ Pl) {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {T : DiscClosure K P v}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {a₁ : ι₁} {b₂ : ι₂} {Γ : Set K.OrdEdge} {jT : Rm → K.Dart}
  {disc : κ → K.OrdTriangle ⊕ ι}

/-- **A step of stages before a renaming of the discs**: a band of the renamed upper stage on the
tube between two parts of the lower one. -/
theorem exists_band_tube_step (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) {S₀ S₁ : Finset J}
    {j₀ : J} (hj₀ : j₀ ∉ S₀) (hS₁ : S₁ = insert j₀ S₀) {e : B.Disc S₁ ≃ ι}
    (hR : IsRelabelling (B.closure S₁) T (Equiv.refl _) e) {j₁ : ι₁ → B.Disc S₀}
    {j₂ : ι₂ → B.Disc S₀} (hV : IsDisjointUnion (B.closure S₀) U₁ U₂ i₁ i₂ j₁ j₂)
    (ha : B.disc S₀ (j₁ a₁) = B.left j₀) (hb : B.disc S₀ (j₂ b₂) = B.right j₀)
    (Y : ι₀ → Center C) (π : ∀ j, Y (B.right j) ⊗ Y (B.left j) ⟶ 𝟙_ (Center C))
    {Z : ι → Center C} (hZ : Y ∘ B.disc S₁ = Z ∘ e)
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours Z) Γ jT disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (b₀ : Rm)
    (hΓ : ∀ d : K.Dart, T.toMap.edge d ∈ Γ →
      ({d.1.1, d.1.2} : Finset (Fin n)) ∈ (B.complex S₀).faces ∨ d.1 = B.cut j₀ ∨
        d.1 = (B.cut j₀).swap)
    {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C} (hY₁ : Y₁ = (Y ∘ B.disc S₀) ∘ j₁)
    (hY₂ : Y₂ = (Y ∘ B.disc S₀) ∘ j₂) :
    ∃ (Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1}))
      (j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool)
      (disc' : κ → {f : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) //
        f ≠ Sum.inr (Sum.inr b₂)})
      (h' : IsBandIn S (tubeMap (sumMap U₁.toMap U₂.toMap) ⟨sumBase U₁.base.1 U₂.base.1,
          face_sumBase U₁.base.2 U₂.base.2⟩
          (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)))
        (tubeOrientation _ (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr)
        (tubeBase _ _ Sum.inl_ne_inr)
        (tubeColours (Sum.inl (Sum.inr a₁)) (Sum.inr (Sum.inr b₂))
          (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂))) Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ (z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool) (d : K.Dart),
        d.1 = Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
          (fun e => bif e then (B.cut j₀).swap else B.cut j₀) z →
        (Sum.map (Sum.map U₁.toMap.edge U₂.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
          T.toMap.edge d ∈ Γ)) ∧
        (∀ i, (jT i).1 =
          Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
            (fun e => bif e then (B.cut j₀).swap else B.cut j₀) (j' i)) ∧
        ∀ g θ w (x₁ : U₁.space k Y₁) (x₂ : U₂.space k Y₂),
          h.bandFunctional hs g θ r.1 w (hR.relabel k Z r (spaceCast k _ hZ
              (B.step k r Y π j₀ hj₀ hS₁
                (hV.spaceUnion k _ (spaceCast k U₁ hY₁ x₁ ⊗ₜ spaceCast k U₂ hY₂ x₂))))) =
            h'.bandNet hs' g θ r w
              (tubeNet (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr
                (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂)) k rfl rfl
                (castPairing ((congrFun hY₁ a₁).trans (congrArg Y ha))
                  ((congrFun hY₂ b₂).trans (congrArg Y hb)) (π j₀)) r
                (netUnion (isUnion_sumMap U₁.orientation U₂.orientation U₁.base.1 U₂.base.1)
                  (Y := leftDualColours (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂)))
                  (fun _ => rfl) (fun _ => rfl) k
                  (stateNetEquiv k U₁.toMap U₁.orientation U₁.base (U₁.colours Y₁) r x₁)
                  (stateNetEquiv k U₂.toMap U₂.orientation U₂.base (U₂.colours Y₂) r x₂))) := by
  obtain ⟨jR, discR, hu, hsu, hju, -, hval₁⟩ := h.exists_pullback_state
    (o := (B.closure S₁).orientation) (base := (B.closure S₁).base) hR.cells r hr
    (hR.colours_face Z) (fun _ => rfl) (hR.base_face Z) hs
    (b₀ := b₀) (fun e => (jT b₀).2.1 e)
  obtain ⟨hc, hsc, hcast⟩ := exists_band_spaceCast r hZ hu hsu
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval⟩ := exists_band_tube_stageBand r hr
    (B.nonempty_band j₀ hj₀ hS₁).some (B.spokes_ne j₀) (B.injective_disc S₀) hV ha hb Y hc hsc b₀
    (fun d hd => hΓ (hR.cells.dart d) ((hR.cells.map_edge d) ▸ hd)) hY₁ hY₂ (π j₀)
  refine ⟨Γ', j', disc', h', hs', fun z d hd => ?_, fun i => ?_, fun g θ w x₁ x₂ => ?_⟩
  · obtain ⟨d, rfl⟩ := hR.cells.dart.surjective d
    refine (hΓ' z d hd).trans (Iff.of_eq ?_)
    exact congrArg (· ∈ Γ) (hR.cells.map_edge d)
  · exact (congrArg Subtype.val (hju i)).symm.trans (hj' i)
  exact ((hval₁ g θ w _).trans (hcast g θ w _)).trans (hval g θ w x₁ x₂)

end Stages

section Banded

variable {n n₁ n₂ N : ℕ} {J ι ι₁ ι₂ : Type} [DecidableEq J] [Fintype J]
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₀ : PreAbstractSimplicialComplex (Fin n)} {P₀ : Set (Fin 3 → Fin n)} {gA gR : Fin N → Fin n}
  {col : Fin N → J} {nxt : Equiv.Perm (Fin N)} (hI : IsBanded K P K₀ P₀ gA gR col nxt)
  {v : ι → Fin n} {mk : J → Fin N} (hmk : ∀ j, col (mk j) = j) (T : DiscClosure K P v)
  (U : DiscClosure (bandComplex K K₀ gA gR col ∅) (bandOrientation K P K₀ gA gR col ∅)
    (bandMarked v gA gR mk ∅))
  (sh : J → LadderShape) (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {a₁ : ι₁} {b₂ : ι₂}
  (Y : ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool → Center C)
  (π : ∀ j : J, Y (rimDisc j false) ⊗ Y (rimDisc j true) ⟶ 𝟙_ (Center C))
  {Γ : Set K.OrdEdge} {jT : Rm → K.Dart} {disc : κ → K.OrdTriangle ⊕ ι}

/-- **The last circle put in**: a band of a banded surface on the tube between the two parts of
the stage before, when the bands before give two states side by side. -/
theorem exists_band_tube_insertion (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (j₀ : J)
    (S₀ : Finset J) (hj₀ : j₀ ∉ S₀) (huniv : Finset.univ = insert j₀ S₀)
    {j₁ : ι₁ → ι ⊕ {j : J // j ∉ (S₀ : Set J)} × Bool}
    {j₂ : ι₂ → ι ⊕ {j : J // j ∉ (S₀ : Set J)} × Bool}
    (hV : IsDisjointUnion ((hI.stages hmk T sh o hsh).closure S₀) U₁ U₂ i₁ i₂ j₁ j₂)
    (ha : circleDisc (S₀ : Set J) (j₁ a₁) = rimDisc j₀ true)
    (hb : circleDisc (S₀ : Set J) (j₂ b₂) = rimDisc j₀ false)
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ jT disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (b₀ : Rm)
    (hΓ : ∀ d : K.Dart, T.toMap.edge d ∈ Γ →
      ({d.1.1, d.1.2} : Finset (Fin n)) ∈ (bandComplex K K₀ gA gR col (S₀ : Set J)).faces ∨
        d.1 = (gA (mk j₀), gR (mk j₀)) ∨ d.1 = (gR (mk j₀), gA (mk j₀)))
    {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C}
    (hY₁ : Y₁ = (Y ∘ circleDisc (S₀ : Set J)) ∘ j₁)
    (hY₂ : Y₂ = (Y ∘ circleDisc (S₀ : Set J)) ∘ j₂) :
    ∃ (Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1}))
      (j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool)
      (disc' : κ → {f : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) //
        f ≠ Sum.inr (Sum.inr b₂)})
      (h' : IsBandIn S (tubeMap (sumMap U₁.toMap U₂.toMap) ⟨sumBase U₁.base.1 U₂.base.1,
          face_sumBase U₁.base.2 U₂.base.2⟩
          (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)))
        (tubeOrientation _ (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr)
        (tubeBase _ _ Sum.inl_ne_inr)
        (tubeColours (Sum.inl (Sum.inr a₁)) (Sum.inr (Sum.inr b₂))
          (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂))) Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ (z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool) (d : K.Dart),
        d.1 = Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
          (fun e => bif e then (gR (mk j₀), gA (mk j₀)) else (gA (mk j₀), gR (mk j₀))) z →
        (Sum.map (Sum.map U₁.toMap.edge U₂.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
          T.toMap.edge d ∈ Γ)) ∧
        (∀ i, (jT i).1 =
          Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
            (fun e => bif e then (gR (mk j₀), gA (mk j₀)) else (gA (mk j₀), gR (mk j₀))) (j' i)) ∧
        ∀ g θ w (x : U.space k Y) (x₁ : U₁.space k Y₁) (x₂ : U₂.space k Y₂),
          (hI.stages hmk T sh o hsh).family k r Y π S₀
              (((hI.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).symm x) =
            hV.spaceUnion k _ (spaceCast k U₁ hY₁ x₁ ⊗ₜ spaceCast k U₂ hY₂ x₂) →
          h.bandFunctional hs g θ r.1 w (hI.insertion k r hmk T U sh o hsh Y π x) =
            h'.bandNet hs' g θ r w
              (tubeNet (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr
                (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂)) k rfl rfl
                (castPairing ((congrFun hY₁ a₁).trans (congrArg Y ha))
                  ((congrFun hY₂ b₂).trans (congrArg Y hb)) (π j₀)) r
                (netUnion (isUnion_sumMap U₁.orientation U₂.orientation U₁.base.1 U₂.base.1)
                  (Y := leftDualColours (Sum.elim (U₁.colours Y₁) (U₂.colours Y₂)))
                  (fun _ => rfl) (fun _ => rfl) k
                  (stateNetEquiv k U₁.toMap U₁.orientation U₁.base (U₁.colours Y₁) r x₁)
                  (stateNetEquiv k U₂.toMap U₂.orientation U₂.base (U₂.colours Y₂) r x₂))) := by
  classical
  have : IsEmpty ({j : J // j ∉ ((Finset.univ : Finset J) : Set J)} × Bool) :=
    ⟨fun x => x.1.2 (by simp)⟩
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval⟩ := exists_band_tube_step r
    (hI.stages hmk T sh o hsh) hr hj₀ huniv (hI.isRelabelling_univ T _) hV ha hb Y π
    (hI.colours_univ hmk T sh o hsh Y) h hs b₀ hΓ hY₁ hY₂
  refine ⟨Γ', j', disc', h', hs', hΓ', hj', fun g θ w x x₁ x₂ hx => ?_⟩
  refine Eq.trans (congrArg (h.bandFunctional hs g θ r.1 w) ?_) (hval g θ w x₁ x₂)
  have hstep := LinearMap.congr_fun
    (((hI.stages hmk T sh o hsh).isStepFamily_family k r Y π).step_comp j₀ hj₀ huniv)
    (((hI.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).symm x)
  -- the maps of the stages are compared as they stand
  simp only [IsBanded.insertion, LinearMap.comp_apply, LinearEquiv.coe_coe] at hstep ⊢
  generalize @IsRelabelling.relabel.{w, v, u} = rel at hstep hx ⊢
  generalize @BandStages.family.{w, v, u} = fam at hstep hx ⊢
  generalize @BandStages.step.{w, v, u} = stp at hstep ⊢
  generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at hx ⊢
  exact congrArg _ (congrArg _ (hstep.trans
    ((LinearMap.comp_apply _ _ _).trans (congrArg _ hx))))

/-- **One circle between two parts**: a band of the glued surface on the tube between them, whose
functional on the insertion of two states side by side is that of the graph with the tube over
their graphs side by side. -/
theorem exists_band_tube_insertion_one (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (j₀ : J)
    (hall : ∀ j, j = j₀) {j₁ : ι₁ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
    {j₂ : ι₂ → ι ⊕ {j : J // j ∉ (∅ : Set J)} × Bool}
    (hU : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂) (ha : j₁ a₁ = rimDisc j₀ true)
    (hb : j₂ b₂ = rimDisc j₀ false)
    (h : IsBandIn S T.toMap T.orientation T.base (T.colours (Y ∘ Sum.inl)) Γ jT disc)
    (hs : h.cutRim.IsCutSphere k C T.orientation T.base) (b₀ : Rm)
    (hΓ : ∀ d : K.Dart, T.toMap.edge d ∈ Γ → ({d.1.1, d.1.2} : Finset (Fin n)) ∈ K₀.faces ∨
      d.1 = (gA (mk j₀), gR (mk j₀)) ∨ d.1 = (gR (mk j₀), gA (mk j₀))) :
    ∃ (Γ' : Set ((K₁.OrdEdge ⊕ K₂.OrdEdge) ⊕ PUnit.{1}))
      (j' : Rm → (K₁.Dart ⊕ K₂.Dart) ⊕ Bool)
      (disc' : κ → {f : (K₁.OrdTriangle ⊕ ι₁) ⊕ (K₂.OrdTriangle ⊕ ι₂) //
        f ≠ Sum.inr (Sum.inr b₂)})
      (h' : IsBandIn S (tubeMap (sumMap U₁.toMap U₂.toMap) ⟨sumBase U₁.base.1 U₂.base.1,
          face_sumBase U₁.base.2 U₂.base.2⟩
          (Sum.inl_ne_inr (a := Sum.inr a₁) (b := Sum.inr b₂)))
        (tubeOrientation _ (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr)
        (tubeBase _ _ Sum.inl_ne_inr)
        (tubeColours (Sum.inl (Sum.inr a₁)) (Sum.inr (Sum.inr b₂))
          (Sum.elim (U₁.colours (Y ∘ j₁)) (U₂.colours (Y ∘ j₂)))) Γ' j' disc')
      (hs' : h'.cutRim.IsCutSphere k C _ _),
      (∀ (z : (K₁.Dart ⊕ K₂.Dart) ⊕ Bool) (d : K.Dart),
        d.1 = Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
          (fun e => bif e then (gR (mk j₀), gA (mk j₀)) else (gA (mk j₀), gR (mk j₀))) z →
        (Sum.map (Sum.map U₁.toMap.edge U₂.toMap.edge) (fun _ => PUnit.unit) z ∈ Γ' ↔
          T.toMap.edge d ∈ Γ)) ∧
        (∀ i, (jT i).1 =
          Sum.elim (Sum.elim (fun x => (i₁ x.1.1, i₁ x.1.2)) fun x => (i₂ x.1.1, i₂ x.1.2))
            (fun e => bif e then (gR (mk j₀), gA (mk j₀)) else (gA (mk j₀), gR (mk j₀))) (j' i)) ∧
        ∀ g θ w (x₁ : U₁.space k (Y ∘ j₁)) (x₂ : U₂.space k (Y ∘ j₂)),
          h.bandFunctional hs g θ r.1 w
              (hI.insertion k r hmk T U sh o hsh Y π (hU.spaceUnion k Y (x₁ ⊗ₜ x₂))) =
            h'.bandNet hs' g θ r w
              (tubeNet (sumOrientation U₁.orientation U₂.orientation) Sum.inl_ne_inr
                (Sum.elim (U₁.colours (Y ∘ j₁)) (U₂.colours (Y ∘ j₂))) k rfl rfl
                (castPairing (congrArg Y ha) (congrArg Y hb) (π j₀)) r
                (netUnion (isUnion_sumMap U₁.orientation U₂.orientation U₁.base.1 U₂.base.1)
                (Y := leftDualColours (Sum.elim (U₁.colours (Y ∘ j₁)) (U₂.colours (Y ∘ j₂))))
                (fun _ => rfl) (fun _ => rfl) k
                (stateNetEquiv k U₁.toMap U₁.orientation U₁.base (U₁.colours (Y ∘ j₁)) r x₁)
                (stateNetEquiv k U₂.toMap U₂.orientation U₂.base (U₂.colours (Y ∘ j₂)) r x₂))) := by
  classical
  let e := Equiv.ofBijective _ (hI.bijective_disc_empty hmk T sh o hsh)
  have hKe : bandComplex K K₀ gA gR col ((∅ : Finset J) : Set J) = bandComplex K K₀ gA gR col ∅ :=
    congrArg (bandComplex K K₀ gA gR col) Finset.coe_empty
  have hPe : bandOrientation K P K₀ gA gR col ((∅ : Finset J) : Set J) =
      bandOrientation K P K₀ gA gR col ∅ :=
    congrArg (bandOrientation K P K₀ gA gR col) Finset.coe_empty
  have R' : IsRelabelling U ((hI.stages hmk T sh o hsh).closure ∅) (Equiv.refl _) e.symm :=
    IsRelabelling.of_marked_eq U _ hKe hPe _ fun a => by
      obtain ⟨c, rfl⟩ := e.surjective a
      rw [e.symm_apply_apply]
      rcases c with c | c <;> rfl
  have hV := Surfaces.isDisjointUnion_rename hU R' hKe hPe
  have hj₁ : ∀ c, circleDisc ((∅ : Finset J) : Set J) ((e.symm ∘ j₁) c) = j₁ c :=
    fun c => e.apply_symm_apply (j₁ c)
  have hj₂ : ∀ c, circleDisc ((∅ : Finset J) : Set J) ((e.symm ∘ j₂) c) = j₂ c :=
    fun c => e.apply_symm_apply (j₂ c)
  obtain ⟨Γ', j', disc', h', hs', hΓ', hj', hval⟩ := exists_band_tube_insertion r hI hmk T U sh o
    hsh Y π hr j₀ ∅ (Finset.notMem_empty j₀)
    (Finset.ext fun j => by simp [hall j]) hV ((hj₁ a₁).trans ha) ((hj₂ b₂).trans hb) h hs b₀
    (fun d hd => (hΓ d hd).imp_left fun hf => ⟨d.2.2, Or.inl hf⟩)
    (Y₁ := Y ∘ j₁) (Y₂ := Y ∘ j₂) (funext fun c => (congrArg Y (hj₁ c)).symm)
    (funext fun c => (congrArg Y (hj₂ c)).symm)
  refine ⟨Γ', j', disc', h', hs', hΓ', hj', fun g θ w x₁ x₂ => ?_⟩
  have key := relabel_symm_spaceUnion_discs r hr (hI.isRelabelling_empty hmk T U sh o hsh) hV hU hj₁
    hj₂ Y x₁ x₂
  have hempty := LinearMap.congr_fun ((hI.stages hmk T sh o hsh).isStepFamily_family k r Y π).empty
    (((hI.isRelabelling_empty hmk T U sh o hsh).relabel k Y r).symm
      (hU.spaceUnion k Y (x₁ ⊗ₜ x₂)))
  specialize hval g θ w (hU.spaceUnion k Y (x₁ ⊗ₜ x₂)) x₁ x₂
  -- the maps of the stages are compared as they stand
  generalize @IsRelabelling.relabel.{w, v, u} = rel at hempty key hval ⊢
  generalize @IsDisjointUnion.spaceUnion.{w, v, u} = su at hempty key hval ⊢
  generalize @BandStages.family.{w, v, u} = fam at hempty hval ⊢
  generalize @IsBanded.insertion.{w, v, u} = ins at hval ⊢
  exact hval (hempty.trans ((LinearMap.id_apply _).trans key))

end Banded

end ShortProofs.TuraevViroExtended

end
