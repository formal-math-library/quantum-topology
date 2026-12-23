import Canon.Lemmas.StatementNotions.Supercohomology.EvenCellScale
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Value

/-!
# The cocycles of multiples of even cells

If the associators of even cells are multiplied by scalars, the phases of their cocycle are
multiplied by the coboundary of these scalars.

## Main results

* `StatementNotions.EvenCells.phase_cocycle_scale`: this statement.
-/

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs LineWords
open FurtherProofs.MultifusionClassification (pathCat pathCatFst isEquivalence_fstFun)
open ShortProofs.HigherFusion.WittVertices
open ComplementaryLemmas.SuperFusion (smallSuper)

/-- The scalar of a multiple. -/
theorem LineWords.HasScalar.smul {C : Type} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion ℂ C] [BraidedCategory C]
    {G : EmergentFermions.FermionLines (PositiveWord C)} {f g : pt C ⟶ pt C} {η : f ⟶ g}
    {bs cs : List (ZMod 2)} {z : ℂ} (h : HasScalar G (Cells.cell η) bs cs z) (hg : g = lines G cs)
    (r : ℂ) : HasScalar G (Cells.cell (r • η)) bs cs (z * r) := by
  subst hg
  have h' : HasScalar G (Cells.cell (r • 𝟙 (lines G cs))) cs cs r := by
    refine ⟨rfl, ?_⟩
    rw [sumCell, scalar, ← Cells.cell_comp, ← Cells.cell_comp, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  refine (h.mul h').of_eq ?_
  rw [← Cells.cell_comp, Linear.comp_smul, Category.comp_id]

variable {ι : Type}

namespace WordCells

variable {c : WordCells ι} {B : ι → ι → ι → ZMod 2} (h : c.IsLine B)
include h

/-- The phases of multiples. -/
theorem IsLine.phase_scale (r : ι → ι → ι → ι → ℂˣ) (h' : IsLine (c.scale r) B) :
    h'.phase = h.phase * r :=
  h'.phase_eq_of_hasPhases ⟨h.hasPhases.mul_eq, fun a b d e =>
    ((h.hasPhases.assoc a b d e).smul
      ((Strict.id_comp (B := positiveTwoCat (smallSuper ℂ).carrier ℂ) (b := pt _) _).trans
        (congrArg₂ (fun f g : pt (smallSuper ℂ).carrier ⟶ pt _ => f ≫ g) (h.hasPhases.mul_eq b d e)
          (congrArg₂ (fun f g : pt (smallSuper ℂ).carrier ⟶ pt _ => f ≫ g)
            (h.hasPhases.mul_eq a b e) (eq_lines_singleton rfl)))) (r a b d e)).of_eq rfl⟩

end WordCells

namespace EvenCells

variable {X : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} {s t : ι} (c : EvenCells X superLines.line)
  (r : ι → ι → ι → ι → ℂˣ)

/-- The even cells of words of a multiple. -/
theorem words_scale (N : VertexNames X t (smallObj ℂ)) (hX : (X.central.fn t).IsEquivalence)
    (M : VertexNames X s (smallObj ℂ)) (hM : (X.central.fn s).IsEquivalence) :
    (c.scale r).words M hM =
      ((c.words N hX).scale r).atVertex ((lettersAt s).lines superLines.line) := by
  have hP : ((pathCat X fun a => c.obj a t).central.fn s).IsEquivalence :=
    (isEquivalence_central_iff (pathCatFst X _) ((isEquivalence_endMap_iff _ s).2
      (isEquivalence_fstFun (c.isEquivalence_left s t t).1 _ _))).2 hM
  have h₁ := ((c.lift (N.lines _)).scale r).words_map (M.square N _) hP (pathCatFst X _) hM
  have h₂ := ((c.lift (N.lines _)).scale r).words_map (M.square N _) hP (c.toVertex t) hX
  rw [scale_map, lift_map_fst, VertexNames.square_fst] at h₁
  rw [scale_map, toVertex, VertexNames.square_snd] at h₂
  refine h₁.trans (h₂.symm.trans ?_)
  have h : (lettersAt s).map (CentralCat.reindexHom (fun _ : ι => 0) N.frame) =
      N.reindex (fun _ => t) s := congrArg (VertexNames.reindex (fun _ => 0) s) N.letters_map_frame
  have h' := ((c.words N hX).scale r).words_map (lettersAt s) (isEquivalence_superWords ℂ)
    (CentralCat.reindexHom (fun _ : ι => 0) N.frame) hX
  rw [scale_map, words_map_frame, h] at h'
  exact h'.trans (words_words _)

/-- **Multiples change the phases by a coboundary.** -/
theorem phase_cocycle_scale (hX : ∀ t, (X.central.fn t).IsEquivalence) (a b d e t : ι) :
    ((c.scale r).cocycle hX).phase a b d e t = (c.cocycle hX).phase a b d e t *
      (r a b d e * r a b e t * r b d e t / (r a b d t * r a d e t)) := by
  have h := c.isLine_words hX t
  have hr : WordCells.IsLine ((c.words (.values X t) (hX t)).scale r) fun a b d =>
    c.parity a b d t := h
  have hs := (c.scale r).isLine_words hX t
  have e₁ := c.words_scale r (.values X t) (hX t) (.values X t) (hX t)
  have e₃ : ((c.words (.values X t) (hX t)).scale r).parity = c.parity := c.parity_words _ _
  have h' : WordCells.IsLine (((c.words (.values X t) (hX t)).scale r).atVertex
      (WordCells.lineNames t))
        fun a b d => ((c.words (.values X t) (hX t)).scale r).parity a b d t := by
    rw [← e₁, e₃]
    exact hs
  have e₂ := hs.phase_congr h' e₁ (by
    rw [e₃]
    rfl)
  refine (congrFun₂ (congrFun₂ e₂ a b) d e).trans ((hr.phase_atVertex h' a b d e).trans ?_)
  rw [h.phase_scale r hr]
  refine Eq.trans ?_ (congrArg (· * _) (c.phaseAt_eq hX t t a b d e)).symm
  rw [e₃]
  simp only [phaseAt, Pi.mul_apply, div_eq_mul_inv, mul_inv]
  ac_rfl

end EvenCells

end StatementNotions
