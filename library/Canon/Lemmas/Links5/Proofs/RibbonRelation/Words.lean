/-
Diagrams shown between nested rows are exchanged for words of slices.
-/
import Canon.Lemmas.Links5.Proofs.RibbonRelation.DrawnColumn
import Canon.Lemmas.Links5.Proofs.RibbonRelation.Exchange
import Canon.Lemmas.Links5.Proofs.RibbonRelation.FlatRows
import Canon.Lemmas.Links5.Proofs.RibbonRelation.HeightScale
import Canon.Lemmas.Links5.Proofs.RibbonRelation.Rows
import Canon.Lemmas.Links5.Proofs.RibbonRelation.RowsWord
import Canon.Lemmas.Links5.Proofs.RibbonRelation.Stacks

/-!
# Exchanging a diagram for words

A closed graph that shows a diagram between vertical ribbons in a slab can be changed in the slab so
that it shows there a picture of the expression of any given word.  The graphs obtained for several
words agree, up to isotopy, with drawings of the words in one cube and are equal outside it.

## Main results

* `Links5.RibbonRelation.exists_words_of_showsFigure`
-/

universe u v w

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture SpacePicture IsDrawing GraphAgreesWith closedBox
  columnBox columnBox_subset)
open RibbonSkein.OtherBridge
open RibbonDiagramB.OtherBridge (nest BracketedColour forgetWord rowsExpression Draws stackFigure)
open RibbonGraphB (Diagram Figure)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {a b : ℝ} {s t : List (TangleEnd V)}
  {D : Diagram (RibbonDiagramB.boundary (nest s)) (RibbonDiagramB.boundary (nest t))}

/-- A diagram between vertical ribbons has straight rows and keeps off the sides. -/
theorem rows_of_showsFigure (hφ : IsPositiveEmbedding o φ)
    (hT : ShowsFigure φ (-(1 + 1 / 3)) (1 + 1 / 3) T
      (stackFigure (RibbonDiagramB.id (nest s)).figure
        (stackFigure D.figure (RibbonDiagramB.id (nest t)).figure)))
    (hc : CouponsShown φ T (columnBox (-(1 + 1 / 3)) (1 + 1 / 3))) :
    IsNestRow φ T s (-(1 + 1 / 3)) 0 ∧ IsNestRow φ T t (2 / 3) (1 + 1 / 3) ∧
      KeepsOffSides φ (1 / 3) T.1 := by
  obtain ⟨Ds, hDs⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.id (nest s))
  obtain ⟨Dt, hDt⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.id (nest t))
  rw [← hDs, ← hDt] at hT
  obtain ⟨h₁, h₂, h₃⟩ := showsFigure_of_stack_three (m := 0) (q := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) hT
  have hs : IsNestRow φ T s (-(1 + 1 / 3)) 0 :=
    isNestRow_of_showsFigure (by norm_num) (by rw [hDs] at h₁; exact h₁)
  have ht : IsNestRow φ T t (2 / 3) (1 + 1 / 3) :=
    isNestRow_of_showsFigure (by norm_num) (by rw [hDt] at h₃; exact h₃)
  refine ⟨hs, ht, fun z hz ⟨d, ⟨e, u, hu, r, hr, hd⟩, hdz⟩ => ?_, fun c => ?_⟩
  · have hq : z ∈ strandSet φ T := mem_iUnion.2 ⟨e, u, hu, by rw [← hdz, hd]; rfl⟩
    rcases le_or_gt (z 1) 0 with h | h
    · exact abs_lt_of_showsFigure hφ h₁ hq ⟨hz.1, hz.2.1, hz.2.2.1, h⟩
    rcases le_or_gt (z 1) (2 / 3) with h' | h'
    · exact abs_lt_of_showsFigure hφ h₂ hq ⟨hz.1, hz.2.1, h.le, h'⟩
    · exact abs_lt_of_showsFigure hφ h₃ hq ⟨hz.1, hz.2.1, h'.le, hz.2.2.2⟩
  · have hno : ∀ {l : List (TangleEnd V)} {a b : ℝ}, IsNestRow φ T l a b →
        CouponsShown φ T (columnBox a b) → ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ z ∈ columnBox a b,
          φ z ≠ T.1.coupon c p := fun hl hc p hp z hz hzp => by
      obtain ⟨c', ⟨hc', -⟩, p', rfl⟩ := hc.exists_coupon hφ.1.injective
        (mem_iUnion.2 ⟨c, p, hp, hzp.symm⟩) hz
      exact hl.coupon_notMem hc' p' hz
    refine or_iff_not_imp_right.2 fun hne => ?_
    push Not at hne
    obtain ⟨p, hp, z, hz, hzp⟩ := hne
    have h0 : 0 < z 1 := not_le.1 fun h => hno hs (hc.mono (columnBox_subset le_rfl (by norm_num)))
      p hp z ⟨hz.1, hz.2.1, hz.2.2.1, h⟩ hzp
    have h1 : z 1 < 2 / 3 := not_le.1 fun h => hno ht
      (hc.mono (columnBox_subset (by norm_num) le_rfl)) p hp z ⟨hz.1, hz.2.1, h, hz.2.2.2⟩ hzp
    have hin : {z : EuclideanSpace ℝ (Fin 3) | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo 0 (2 / 3)} ⊆
        {z | ∀ k, |z k| < 1} := fun z hz k => by
      have h1 : |z 1| < 1 := abs_lt.2 ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
      fin_cases k
      exacts [hz.1, h1, hz.2.1]
    exact fun p' hp' => image_mono hin (coupon_inner_of_showsFigure hφ.1.injective (by norm_num) h₂
      (hc.mono (columnBox_subset (by norm_num) (by norm_num))) c
        ⟨p, hp, z, ⟨hz.1, hz.2.1, h0.le, h1.le⟩, hzp⟩ p' hp')

variable [T2Space M] [BraidedCategory V] [Canon.RibbonCategory V]

/-- The exchange in the standard slab round a cube. -/
theorem exists_words_of_rows (hφ : IsPositiveEmbedding o φ)
    (hs : IsNestRow φ T s (-(1 + 1 / 3)) 0) (ht : IsNestRow φ T t (2 / 3) (1 + 1 / 3))
    (hk : KeepsOffSides φ (1 / 3) T.1)
    (hc : CouponsShown φ T (columnBox (-(1 + 1 / 3)) (1 + 1 / 3))) :
    ∃ K : RibbonPicture V (CouponColour V) I M, ∀ w : SlicedTangle V (BracketedColour V) s t,
      ∃ (P : SpacePicture V (CouponColour V))
        (R R' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M),
        IsDrawing P (forgetWord w) ∧ GraphAgreesWith φ K P R ∧ R.IsIsotopic R' ∧
        (RibbonPicture.ofGraph R'.1).restrict (φ '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3))ᶜ =
          (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3))ᶜ ∧
        CouponsShown φ R' (columnBox (-(1 + 1 / 3)) (1 + 1 / 3)) ∧
        ∃ F : Figure V, Draws F (rowsExpression w.slices w.isPath) ∧
          ShowsFigure φ (-(1 + 1 / 3)) (1 + 1 / 3) R' F := by
  obtain ⟨T₂, hout, hk₂, hs₂, ht₂, hrow, hrow'⟩ := exists_flatRows hφ hs ht hc hk
  refine ⟨(RibbonPicture.ofGraph T₂.1).restrict (φ '' closedBox)ᶜ, fun w => ?_⟩
  obtain ⟨P, R, hP, hR, hkR, hoff⟩ := exists_exchange hφ (by norm_num) (by norm_num) hk₂ hrow hrow'
    (forgetWord w)
  have hrowR : ∀ {l : List (TangleEnd V)} {a b : ℝ}, IsNestRow φ T₂ l a b →
      (∀ y ∈ Icc a b, 1 ≤ |y|) → IsNestRow φ R l a b := fun h hy => by
    have hdis : ∀ z ∈ columnBox _ _, z ∉ {z : EuclideanSpace ℝ (Fin 3) | ∀ k, |z k| < 1} :=
      fun z hz hz' => (hy _ hz.2.2).not_gt (hz' 1)
    exact h.congr (restrict_spacePicture_eq_of_restrict_eq hφ hoff
      (fun q hq hq' => absurd hq' (hdis q hq)) (fun c ⟨_, p, hp⟩ => ⟨p, hdis _ hp⟩)
      fun c ⟨_, p, hp⟩ => ⟨p, hdis _ hp⟩)
  have hcol := isColumnWord_of_agreesWith hφ (by norm_num) hP hR hkR
    (hrowR (hs₂.mono le_rfl (by norm_num)) fun y hy => by
      rw [abs_of_nonpos (by linarith [hy.2])]
      linarith [hy.2])
    (hrowR (ht₂.mono (by norm_num) le_rfl) fun y hy => by
      rw [abs_of_nonneg (by linarith [hy.1])]
      exact hy.1)
  have hcR : CouponsShown φ R (columnBox (-(1 + 1 / 3)) (1 + 1 / 3)) := fun c p hp hm p' hp' =>
    image_subset_range _ _ (hcol.coupon c ⟨p, hp, hm⟩ p' hp')
  obtain ⟨R₁, η, hη, h₁, hword⟩ := hcol.exists_straightWord hφ
  have h₁' : IsMovedIn φ (columnBox (-(1 + 1 / 3)) (1 + 1 / 3)) R R₁ :=
    h₁.mono (columnBox_subset (by linarith) (by linarith))
  obtain ⟨R₂, h₂, F, hF, hshow⟩ := exists_showsFigure_rows hφ w.slices w.isPath (by norm_num) hword
    (h₁'.couponsShown hcR)
  have h := h₁'.trans h₂
  refine ⟨P, R, R₂, hP, hR, h.1, ?_, h.couponsShown hcR, F, hF, hshow⟩
  have hin : {z : EuclideanSpace ℝ (Fin 3) | ∀ k, |z k| < 1} ⊆
      columnBox (-(1 + 1 / 3)) (1 + 1 / 3) := fun z hz =>
    ⟨(hz 0).le, (hz 2).le, abs_le.1 ((hz 1).le.trans (by norm_num))⟩
  rw [h.2, ← hout, ← RibbonPicture.restrict_restrict _ (compl_subset_compl.2 (image_mono hin)),
    hoff, RibbonPicture.restrict_restrict _ (compl_subset_compl.2 (image_mono hin))]

/-- **A diagram between nested rows can be exchanged for words**, changing the graph only in the
slab. -/
theorem exists_words_of_showsFigure (hφ : IsPositiveEmbedding o φ) (hab : a < b)
    (hT : ShowsFigure φ a b T (stackFigure (RibbonDiagramB.id (nest s)).figure
      (stackFigure D.figure (RibbonDiagramB.id (nest t)).figure)))
    (hc : CouponsShown φ T (columnBox a b))
    {n : ℕ} (w : Fin n → SlicedTangle V (BracketedColour V) s t) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (K : RibbonPicture V (CouponColour V) I M)
      (P : Fin n → SpacePicture V (CouponColour V))
      (R R' : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M),
      IsPositiveEmbedding o ψ ∧
      ∀ i, IsDrawing (P i) (forgetWord (w i)) ∧ GraphAgreesWith ψ K (P i) (R i) ∧
        (R i).IsIsotopic (R' i) ∧
        (RibbonPicture.ofGraph (R' i).1).restrict (φ '' columnBox a b)ᶜ =
          (RibbonPicture.ofGraph T.1).restrict (φ '' columnBox a b)ᶜ ∧
        CouponsShown φ (R' i) (columnBox a b) ∧
        ∃ F : Figure V, Draws F (rowsExpression (w i).slices (w i).isPath) ∧
          ShowsFigure φ a b (R' i) F := by
  set κ := 3 * (b - a) / 8 with hκ'
  set c := (a + b) / 2 with hc'
  have hκ : 0 < κ := by simp only [hκ']; linarith
  have ha : κ * (-(1 + 1 / 3)) + c = a := by simp only [hκ', hc']; ring
  have hb : κ * (1 + 1 / 3) + c = b := by simp only [hκ', hc']; ring
  have hψ : IsPositiveEmbedding o (φ ∘ heightScale κ c) :=
    isPositiveEmbedding_comp_heightScale hφ hκ
  have himg : (φ ∘ heightScale κ c) '' columnBox (-(1 + 1 / 3)) (1 + 1 / 3) =
      φ '' columnBox a b := by
    rw [image_comp, image_heightScale_columnBox hκ ha hb]
  have hback : (φ ∘ heightScale κ c) ∘ heightScale κ⁻¹ (-κ⁻¹ * c) = φ :=
    funext fun z => congrArg φ (heightScale_inv hκ z)
  have hcT : CouponsShown (φ ∘ heightScale κ c) T (columnBox (-(1 + 1 / 3)) (1 + 1 / 3)) :=
    fun k p hp hm p' hp' => by
      obtain ⟨z, hz⟩ := hc k p hp (himg ▸ hm) p' hp'
      exact ⟨_, (congrFun hback z).trans hz⟩
  obtain ⟨hs, ht, hk⟩ := rows_of_showsFigure hψ (showsFigure_comp_heightScale hφ hκ ha hb hT) hcT
  obtain ⟨K, h⟩ := exists_words_of_rows hψ hs ht hk hcT
  choose P R R' hP hR hiso hout hcR F hF hshow using fun i => h (w i)
  refine ⟨_, K, P, R, R', hψ, fun i => ⟨hP i, hR i, hiso i, himg ▸ hout i, fun k p hp hm p' hp' =>
    range_comp_subset_range _ _ (hcR i k p hp (himg.symm ▸ hm) p' hp'), F i, hF i, ?_⟩⟩
  have := showsFigure_comp_heightScale hψ (inv_pos.2 hκ) (c := -κ⁻¹ * c) (a' := a) (b' := b)
    (by rw [← ha]; field_simp; ring) (by rw [← hb]; field_simp; ring) (hshow i)
  rwa [hback] at this

end Links5.RibbonRelation

end
