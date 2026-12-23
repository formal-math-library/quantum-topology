/-
The coordinates of the states of a relabelled surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.PartSwap
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberInsert

/-!
# Coordinates under a relabelling

A coordinate of a relabelled vector combines the coordinates of the vector with the pairings of
the old and new dual bases.  The discs of the two surfaces have the same words when their sides
keep their directions.

## Main results

* `Pieces.IsRelabelling.discSides_relabel`: the words of the discs.
* `Pieces.IsRelabelling.stateExtract_comp_relabel`: the coordinates.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.Excision
open ShortProofs.TuraevViro (CellEmbedding DiscClosureStates.stateExtract_incl_of_ne)
open scoped TensorProduct

namespace ShortProofs.TuraevViroExtended.Pieces.IsRelabelling

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {n n' m m' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {T : DiscClosure K P v}
  {T' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} (h : IsRelabelling T T' σ (Equiv.refl ι))
  {M : PreAbstractSimplicialComplex (Fin m)} (ℓ : M.OrdEdge → SimpleClass C) (f : Fin m ≃ Fin m')
  {g : Fin n → Fin m} (hg : StrictMono g) {g' : Fin n' → Fin m'} (hg' : StrictMono g')
  (hσ : ∀ a, g' (σ a) = f (g a)) {l : K.OrdEdge → SimpleClass C}
  (hl : ∀ e : K.OrdEdge, l e = edgeLabels k ℓ (g e.1.1) (g e.1.2))
  {L : K'.OrdEdge → SimpleClass C}
  (hL' : ∀ e : K'.OrdEdge, L e = renumberLabels k f (edgeLabels k ℓ) (g' e.1.1) (g' e.1.2))
  (Y : ι → Center C)
  (hdisc : ∀ j, ∀ d ∈ walk T.toMap (T.base.1 (Sum.inr j)),
    (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1))

include h hg hσ hl hL' hdisc in
omit [IsAlgClosed k] [IsSpherical C] [PivotalCategoryB C] in
/-- **The discs have the same words** when their sides keep their directions. -/
theorem discSides_relabel (a : ι) : T.discSides Y l a = T'.discSides Y L a := by
  have hL := h.reverseLabel_eq k ℓ f hg hσ hl hL'
  have hlab := fun e => congrArg (fun i : SimpleClass C => i.out) (hL e)
  have hleg : ∀ d ∈ walk T.toMap (T.base.1 (Sum.inr a)),
      leg T.toMap T.orientation (fun e => (l e).out) d =
        leg T.toMap (h.cells.pullOrientation T'.orientation)
          (fun e => (reverseLabel k T.toMap T.orientation
            (h.cells.pullOrientation T'.orientation) l e).out) d := by
    intro d hd
    have ho : T.orientation.1 d = (h.cells.pullOrientation T'.orientation).1 d :=
      decide_eq_decide.2 (hdisc a d hd)
    have hA : agree T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
        (T.toMap.edge d) = true := by
      rw [← beq_eq_agree]
      exact beq_iff_eq.2 ho
    simp only [leg, reverseLabel_of_agree k _ _ _ l hA, ho]
  have hword : boundaryWord T.toMap T.orientation T.base.1 (fun e => (l e).out) (Sum.inr a) =
      boundaryWord T.toMap (h.cells.pullOrientation T'.orientation)
        (h.cells.pullBase T'.base).1
        (fun e => (reverseLabel k T.toMap T.orientation
          (h.cells.pullOrientation T'.orientation) l e).out) (Sum.inr a) := by
    show listObj _ (walk T.toMap _) = listObj _ (walk T.toMap _)
    rw [show (h.cells.pullBase T'.base).1 (Sum.inr a) = T.base.1 (Sum.inr a) from
      (h.cells.base_eq_pullBase (h.base_face Y) (Sum.inr a) (fun e => by cases e)).symm]
    exact listObj_congr hleg
  show discWord _ _ = discWord _ _
  rw [hword, (h.cells.embedding T'.orientation T'.base).boundaryWord_eq
    (X := fun e => (L e).out) hlab (Sum.inr a)]
  show discWord (T.colours (Y ∘ Equiv.refl ι) (Sum.inr a))
    (boundaryWord T'.toMap T'.orientation T'.base.1 (fun e => (L e).out)
      (h.cells.face (Sum.inr a))) = _
  rw [h.colours_face Y (Sum.inr a), h.cells_face_inr a]
  rfl

variable [Fintype (SimpleClass C)] [Fintype K.OrdTriangle] [Fintype K'.OrdTriangle]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)

open Classical in
include hg hg' hσ hl hL' hdisc hr in
/-- **The coordinates of a relabelled vector.** -/
theorem stateExtract_comp_relabel (hd : ∀ a, T.discSides Y l a = T'.discSides Y L a)
    (τ' : ∀ t', DiscClosure.State k L t') :
    T'.stateExtract k Y L τ' ∘ₗ (h.relabel k Y r).toLinearMap =
      ∑ τ : ∀ t, DiscClosure.State k l t,
        (∏ t, relabelCoeff k (P := P) ℓ f hg (L := L) t (τ t) (τ' (h.tri t))) •
          discTransport k hd ∘ₗ T.stateExtract k Y l τ := by
  classical
  refine ext_insertAt k T Y fun x => ?_
  obtain ⟨l₂, τ₂⟩ := x
  by_cases hl₂ : l₂ = l
  · subst hl₂
    show T'.stateExtract k Y L τ' ∘ₗ ((h.relabel k Y r).toLinearMap ∘ₗ T.stateInsert k Y l₂ τ₂) =
      (∑ τ : ∀ t, DiscClosure.State k l₂ t, (∏ t, relabelCoeff k (P := P) ℓ f hg (L := L) t (τ t)
        (τ' (h.tri t))) • discTransport k hd ∘ₗ T.stateExtract k Y l₂ τ) ∘ₗ
          T.stateInsert k Y l₂ τ₂
    rw [h.relabel_stateInsert k ℓ f hg hg' hσ hl hL' Y r hr hdisc hd τ₂]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    have hT : ∀ τ, T.stateExtract k Y l₂ τ (T.stateInsert k Y l₂ τ₂ z) =
        if τ₂ = τ then z else 0 := fun τ => by
      rw [← LinearMap.comp_apply, DiscClosure.stateExtract_comp_stateInsert_self]
      split_ifs <;> rfl
    have hT' : ∀ τ, T'.stateExtract k Y L τ' (T'.stateInsert k Y L τ (discTransport k hd z)) =
        if τ = τ' then discTransport k hd z else 0 := fun τ => by
      rw [← LinearMap.comp_apply, DiscClosure.stateExtract_comp_stateInsert_self]
      split_ifs <;> rfl
    simp only [hT, hT', apply_ite (discTransport k hd), map_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    have h0 : ∀ τ, T.stateExtract k Y l τ
        (insertAt k T Y ⟨l₂, τ₂⟩ (PiTensorProduct.tprod k u)) = 0 := fun τ =>
      LinearMap.congr_fun (T.stateExtract_comp_stateInsert_of_ne k Y hl₂ τ₂ τ) _
    simp only [h0, map_zero, smul_zero, Finset.sum_const_zero]
    set L₂ : K'.OrdEdge → SimpleClass C := fun e' => reverseLabel k T.toMap T.orientation
      (h.cells.pullOrientation T'.orientation) l₂ (h.cells.edge.symm e') with hL₂
    have hLe : ∀ e, reverseLabel k T.toMap T.orientation (h.cells.pullOrientation T'.orientation)
        l₂ e = L₂ (h.cells.edge e) := fun e => by
      rw [hL₂]
      simp
    have hne : L₂ ≠ L := fun e => hl₂ <|
      (reverseLabelEquiv k T.toMap T.orientation (h.cells.pullOrientation T'.orientation)).injective
        (funext fun a => (hLe a).trans ((congrFun e _).trans
          (h.reverseLabel_eq k ℓ f hg hσ hl hL' a).symm))
    let ψ := stateFamily k T Y ⟨l₂, τ₂⟩ u
    let g₂ := outIso k T.orientation (h.cells.pullOrientation T'.orientation) l₂
    let x := Equiv.piCongrLeft
      (fun c => 𝟙_ C ⟶ discWord (T'.colours Y c)
        (boundaryWord T'.toMap T'.orientation T'.base.1 (fun e => (L₂ e).out) c))
      h.cells.face fun c =>
        h.cells.vertexImage k (h.colours_face Y) (h.base_face Y) hLe g₂ c (ψ c)
    have hins : insertAt k T Y ⟨l₂, τ₂⟩ (PiTensorProduct.tprod k u) =
        discLabelIncl k T.toMap T.orientation T.base (T.colours Y) l₂
          (PiTensorProduct.tprod k ψ) := insertAt_tprod k T Y ⟨l₂, τ₂⟩ u
    refine (congrArg (T'.stateExtract k Y L τ') ((congrArg (h.relabel k Y r) hins).trans
      (h.relabel_tprod k Y r hr hLe g₂ ψ x fun c =>
        Equiv.piCongrLeft_apply_apply _ _ _ c))).trans ?_
    exact DiscClosureStates.stateExtract_incl_of_ne k T' Y L τ' hne _

end ShortProofs.TuraevViroExtended.Pieces.IsRelabelling
