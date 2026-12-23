/-
The diagram of the word of a drawing.
-/
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.DrawnLanes

/-!
# The word of a drawing as a diagram

Between the rows of signed colours at the places of the slots the lanes of a word form a diagram,
whose value is the braid of the word.

## Main definitions

* `ShortProofs.SurgeryHQFT.drawnSlotsIso`: a row at the places of the slots as a product.

## Main results

* `ShortProofs.SurgeryHQFT.exists_wordDiagram`: the diagram.
-/

open CategoryTheory MonoidalCategory RibbonGraphB FieldTheoryResults.Orbifold
open LatticeConjectures.Skein.LabelledLanes
open Braid (strandPerm)

universe w v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n : ℕ} {A : Type u} [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A]

omit [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A] in
/-- Rows of families with the same signed colours are equal. -/
theorem labelRow_slotRow_eq {ι : Type w} (pt : ι → A × Bool) : ∀ {n : ℕ} (f : Fin n → ι)
    {ι' : Type} (pt' : ι' → A × Bool) (f' : Fin n → ι'), (∀ s, pt (f s) = pt' (f' s)) →
      labelRow pt (slotRow f) = labelRow pt' (slotRow f')
  | 0, _, _, _, _, _ => rfl
  | _ + 1, f, _, pt', f', h => by
    change (FreeMonoidalCategory.of (pt (f 0))).tensor (labelRow pt (slotRow fun s => f s.succ)) =
      (FreeMonoidalCategory.of (pt' (f' 0))).tensor
        (labelRow pt' (slotRow fun s => f' s.succ))
    rw [h 0, labelRow_slotRow_eq pt _ pt' _ fun s => h s.succ]

/-- The objects of a row at the places of the slots, in their order. -/
theorem map_ptObj_drawnRow (a : Fin n → A × Bool) :
    (drawnRow a).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow a (slotRow fun s : Fin n => s)) := by
  rw [endObjs_labelRow, labels_slotRow, ← Boundary.eq_pointList _
    (l := List.ofFn fun j : Fin n =>
      (drawnPlace n ((j : ℕ) : ℂ), ((1 : ℝ), (0 : ℝ)), (a j).1, (a j).2))
    (List.pairwise_ofFn.2 fun _ _ hij => Or.inl (strictMono_drawnPlace_slot hij))
    fun p => by simp [drawnRow, List.mem_ofFn], List.map_ofFn, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [Function.comp_apply, Boundary.ptObj]
  rcases a j with ⟨Z, _ | _⟩ <;> rfl

omit [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A] in
/-- A row at the places of the slots is centred. -/
theorem drawnRow_isCentred (a : Fin n → A × Bool) : (drawnRow a).IsCentred := by
  rintro _ ⟨j, rfl⟩
  exact ⟨by simp [drawnPlace], rfl⟩

/-- **A row at the places of the slots evaluates to the product at the slots.** -/
def drawnSlotsIso (a : Fin n → A × Bool) :
    (drawnRow a).evalObj ≅ slotsObj fun s => RibbonDiagramB.signedObj (a s) :=
  rowComparison _ _ (map_ptObj_drawnRow a) ≪≫ eqToIso (labelObj_slotRow a fun s => s)

variable [Preadditive A] [MonoidalPreadditive A] [BraidedCategory A] {θ : 𝟭 A ≅ 𝟭 A}
  {W : List (Fin (n - 1) × Bool)} {ψ : ℝ → ℝ}

/-- **The diagram of the word**, with the braid of the word as value. -/
theorem exists_wordDiagram (hθ : TensorCat.IsRibbon θ) (h : IsDrawnDepth W.length ψ)
    (a : Fin n → A × Bool) :
    ∃ D : Diagram (drawnRow fun s => a ((strandPerm W).symm s)) (drawnRow a),
      D.figure = ((drawnLanes W ψ h).tracks (fun i => (a i).1) fun i => (a i).2).figure ∧
      D.presentedVal hθ (drawnRow_isCentred _) (drawnRow_isCentred a) =
        (drawnSlotsIso fun s => a ((strandPerm W).symm s)).hom ≫
          slotBraid W (fun s => RibbonDiagramB.signedObj (a s)) ≫ (drawnSlotsIso a).inv := by
  set L := drawnLanes W ψ h
  have h₀ : (drawnRow fun s => a ((strandPerm W).symm s)).pts =
      ((labelTracks a L id).boundary 0).pts := by
    refine ((strandPerm W).surjective.range_comp fun j : Fin n =>
      (drawnPlace n ((j : ℕ) : ℂ), ((1 : ℝ), (0 : ℝ)), (a ((strandPerm W).symm j)).1,
        (a ((strandPerm W).symm j)).2)).symm.trans ?_
    simp only [MovingPoints.boundary, Lanes.tracks, id_eq, Function.comp_def, L, drawnLanes_pos,
      h.strand_zero, Equiv.symm_apply_apply]
  have h₁ : (drawnRow a).pts = ((labelTracks a L id).boundary 1).pts := by
    simp only [drawnRow, MovingPoints.boundary, Lanes.tracks, id_eq, L, drawnLanes_pos,
      h.strand_one]
  obtain ⟨D, hD⟩ := (labelTracks a L id).exists_diagram _ _ h₀ h₁
  refine ⟨D, hD, ?_⟩
  have hrow : labelRow a (slotRow fun s => (strandPerm W).symm s) =
      labelRow (fun s => a ((strandPerm W).symm s)) (slotRow fun s : Fin n => s) :=
    labelRow_slotRow_eq _ _ _ _ fun _ => rfl
  rw [presentedVal_eq_labelVal a hθ L id (hasLabels_drawnLanes_zero h id)
    (hasLabels_drawnLanes_one h id) (drawnRow_isCentred _) (drawnRow_isCentred a) h₀ h₁
    ((map_ptObj_drawnRow _).trans (congrArg RibbonDiagramB.endObjs hrow).symm)
    (map_ptObj_drawnRow a) hD, labelVal_drawnLanes hθ a h id Function.injective_id]
  have key : ∀ {X : Boundary A} {R R' : FreeMonoidalCategory (A × Bool)} (e : R = R')
      (h₂ : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
      (h₃ : X.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R'),
      (rowComparison X R h₂).hom =
        (rowComparison X R' h₃).hom ≫ eqToHom (congrArg RibbonDiagramB.obj e).symm := by
    intro X R R' e h₂ h₃
    subst e
    simp
  refine (congrArg (· ≫ _) (key hrow _ (map_ptObj_drawnRow _))).trans ?_
  simp only [drawnSlotsIso, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc]
  rfl

end ShortProofs.SurgeryHQFT

end
