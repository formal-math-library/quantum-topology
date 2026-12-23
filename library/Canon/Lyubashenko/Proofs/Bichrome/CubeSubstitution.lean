import Canon.Bridge.Proofs.CGP.State.Recolour.StraightRow
import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Lyubashenko.Proofs.Bichrome.CouponLinear
import Canon.Lyubashenko.Proofs.Bichrome.Invariance
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder

/-!
# Parts of drawings that may be replaced by coupons

In the word of an admissible drawing a middle with blue ends and without red minima may be
replaced by the coupon of its evaluation, and loops off a region do not show in it.

## Main results

* `Lyubashenko.Bichrome.value_middle_eq_coupon`: a blue middle is the coupon of its evaluation.
* `Lyubashenko.Bichrome.restrict_withLoops`: loops off a region do not show in it.
* `Lyubashenko.Bichrome.isStraightRow_withLoops`: straight rows off the loops stay straight.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **A blue middle is the coupon of its evaluation**, beside a colour in the ideal. -/
theorem value_middle_eq_coupon (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b a : List (Sl C)} {l r s u : List (TangleEnd C)} (d : SlicedTangle C (Box C) s u)
    (hsu : ∀ e ∈ s ++ u, ¬ red e.1) (hcup : ∀ x ∈ d.slices, ∀ c, x.gen = .cup c → ¬ red c.1)
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (u ++ r)) a [])
    (h : IsAdmissible red I (b ++ (d.slices.map (Slice.whisker · l r) ++ a)))
    (hP : (∃ e ∈ s ++ u, I e.1) ∨ d.slices = [] ∨
      ∃ f : Box C s u, d.slices = [(⟨[], .coupon f, []⟩ : Sl C)]) :
    value j α red t (b ++ (d.slices.map (Slice.whisker · l r) ++ a)) =
      value j α red t (b ++ (⟨l, .coupon (d.eval id Contraction.boxMap : Box C s u), r⟩ :: a)) := by
  obtain ⟨hs, e, he, heI⟩ := h
  obtain ⟨sb, sma⟩ := isSeparated_append.1 hs
  obtain ⟨sm, sa⟩ := isSeparated_append.1 sma
  set f₀ : Box C s u := d.eval id Contraction.boxMap
  have hm := d.isPath.whisker l r
  have hm' : IsPath (l ++ (s ++ r)) [(⟨l, .coupon f₀, r⟩ : Sl C)] (l ++ (u ++ r)) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have sm' : IsSeparated red [(⟨l, .coupon f₀, r⟩ : Sl C)] := isSeparated_coupon _ hsu
  have hrel : ∀ a', IsPath (l ++ (u ++ r)) a' [] → IsSeparated red a' →
      RelatedMiddles j α red (l ++ (s ++ r)) (d.slices.map (Slice.whisker · l r))
        [(⟨l, .coupon f₀, r⟩ : Sl C)] a' := by
    intro a' ha' sa'
    have hw : IsPath s [(⟨[], .coupon f₀, []⟩ : Sl C)] u := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    suffices h : RelatedMiddles j α red (l ++ (s ++ r)) (d.slices.map (Slice.whisker · l r))
        ([(⟨[], .coupon f₀, []⟩ : Sl C)].map (Slice.whisker · l r)) a' by
      simpa [Slice.whisker] using h
    refine relatedMiddles_of_same d.isPath hw l r ha' sm
      (by simpa [Slice.whisker] using sm') sa' fun s' hs' => ?_
    obtain rfl := hs'.eq_of_blue fun e he => hsu e (List.mem_append_left u he)
    refine ⟨u, d.slices, [(⟨[], .coupon f₀, []⟩ : Sl C)], alike_self hcup,
      .cons (.lowered rfl rfl rfl) .nil, d.isPath, hw, s', u, d.isPath, hw, ?_⟩
    have h₁ : (SlicedTangle.couponDiagram f₀).slices = [(⟨[], .coupon f₀, []⟩ : Sl C)] := by
      simp [ofGenerator]
    refine Eq.trans ?_
      (evalPath_heq_eq id Contraction.boxMap h₁ (SlicedTangle.couponDiagram f₀).isPath)
    show f₀ = (SlicedTangle.couponDiagram f₀).eval id Contraction.boxMap
    rw [SlicedTangle.eval_couponDiagram]
    rfl
  have hrel₀ := hrel a ha sa
  -- a colour in the ideal at the ends of the middle, or outside
  have low : ∀ {m : List (Sl C)}, IsPath (l ++ (s ++ r)) m (l ++ (u ++ r)) → ∀ z ∈ u,
      I z.1 → ∃ z' ∈ (nf red (b ++ m)).ends, I z'.1 := by
    intro m hm z hz hzI
    rcases exists_mem_ends (red := red) (hb.append hm) (a := z) (by simp [hz])
      (hsu z (List.mem_append_right s hz)) with ⟨z', hz', -⟩ | ⟨z', hz', h'⟩
    · exact absurd hz' List.not_mem_nil
    · exact ⟨z', hz', h'.symm ▸ hzI⟩
  have below : ∀ z ∈ s, I z.1 → ∃ z' ∈ (nf red b).ends, I z'.1 := by
    intro z hz hzI
    rcases exists_mem_ends (red := red) hb (a := z) (by simp [hz])
      (hsu z (List.mem_append_left u hz)) with ⟨z', hz', -⟩ | ⟨z', hz', h'⟩
    · exact absurd hz' List.not_mem_nil
    · exact ⟨z', hz', h'.symm ▸ hzI⟩
  have outside : (∃ z ∈ (nf red b).ends ++ (nf red a).ends, I z.1) ∨ ∃ z ∈ u, I z.1 := by
    have at_su : ∀ z ∈ s ++ u, I z.1 →
        (∃ z ∈ (nf red b).ends ++ (nf red a).ends, I z.1) ∨ ∃ z ∈ u, I z.1 := fun z hz hzI =>
      (List.mem_append.1 hz).elim
        (fun hz => let ⟨z', hz', hI'⟩ := below z hz hzI
          .inl ⟨z', List.mem_append_left _ hz', hI'⟩)
        fun hz => .inr ⟨z, hz, hzI⟩
    simp only [nf_append, Normal.below, List.mem_append] at he
    rcases he with he | he | he
    · exact .inl ⟨e, List.mem_append_left _ he, heI⟩
    · rcases hP with ⟨z, hz, hzI⟩ | hd | ⟨f, hd⟩
      · exact at_su z hz hzI
      · simp [hd, nf] at he
      · have en : (nf red (d.slices.map (Slice.whisker · l r))).ends = dualEnds s ++ u := by
          have el := low_of_keep_none (red := red) (x := (⟨l, .coupon f, r⟩ : Sl C)) rfl
          simp [hd, nf_singleton, el, block, Generator.src, Generator.tgt, Slice.whisker]
        rw [en] at he
        simp only [List.mem_append, dualEnds, List.mem_reverse, List.mem_map] at he
        rcases he with ⟨z, hz, rfl⟩ | he
        · exact at_su z (List.mem_append_left u hz) heI
        · exact at_su e (List.mem_append_right s he) heI
    · exact .inl ⟨e, List.mem_append_right _ he, heI⟩
  rcases outside with ⟨z, hz, hzI⟩ | ⟨z, hz, hzI⟩
  · exact value_eq_of_related hj hI ht hb hm hm' ha sb sm sm' sa hrel₀ hz hzI
  · obtain ⟨p, q, hpq⟩ := List.append_of_mem (show z ∈ l ++ (u ++ r) by simp [hz])
    have hblue : ¬ red z.1 := hsu z (List.mem_append_right s hz)
    obtain ⟨d₁, hd₁, hdI₁⟩ := low hm z hz hzI
    obtain ⟨d₂, hd₂, hdI₂⟩ := low hm' z hz hzI
    have e₁ := value_insert_id (α := α) hj hI ht (hpq ▸ hb.append hm) (hpq ▸ ha)
      (isSeparated_append.2 ⟨sb, sm⟩) sa hblue (List.mem_append_left _ hd₁) hdI₁
    have e₂ := value_insert_id (α := α) hj hI ht (hpq ▸ hb.append hm') (hpq ▸ ha)
      (isSeparated_append.2 ⟨sb, sm'⟩) sa hblue (List.mem_append_left _ hd₂) hdI₂
    have sa' : IsSeparated red (idSlice p q z :: a) :=
      isSeparated_append.2 ⟨isSeparated_idSlice p q hblue, sa⟩
    have pa : IsPath (l ++ (u ++ r)) (idSlice p q z :: a) [] := by
      rw [hpq]
      exact (isPath_idSlice p q z).append (hpq ▸ ha)
    have e₃ := value_eq_of_related hj hI ht hb hm hm' pa sb sm sm' sa' (hrel _ pa sa')
      (c := z) (List.mem_append_right _ (by
        rw [nf, low_of_keep_none (x := idSlice p q z) rfl]
        simp [Normal.below, block, idSlice, Generator.tgt])) hzI
    simp only [List.append_assoc] at e₁ e₂
    exact e₁.trans (e₃.trans e₂.symm)

end Word

section RedLoops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Loops off a region do not show in it. -/
theorem restrict_withLoops (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : Fin L.numComponents → C)
    (hd : Disjoint L.image G.1.image) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : Disjoint L.image U) :
    (RibbonPicture.ofGraph (RibbonValue.withLoops G L c hd).1).restrict U =
      (RibbonPicture.ofGraph G.1).restrict U := by
  have hA : (L.toRibbonGraph (Coupon := CouponColour C) c).1.image = L.image :=
    FramedLink.image_toRibbonGraph ..
  have hoff : ∀ y ∈ (RibbonPicture.ofGraph
      (L.toRibbonGraph (Coupon := CouponColour C) c).1).points, y ∉ U := by
    intro y hy
    rw [RibbonPicture.points_ofGraph, hA] at hy
    exact Set.disjoint_left.1 hU hy
  show (RibbonPicture.ofGraph (EmbeddedRibbonGraph.union
    (L.toRibbonGraph (Coupon := CouponColour C) c).1 G.1 (by rwa [hA]))).restrict U = _
  rw [RibbonPicture.ofGraph_union, RibbonPicture.restrict_union]
  refine Prod.ext (Set.union_eq_right.2 fun e he => absurd he.2 (hoff _ (.inl ⟨e, he.1, rfl⟩)))
    (Set.union_eq_right.2 fun e he => ?_)
  obtain ⟨he, q, hq⟩ := he
  exact absurd hq (hoff _ (.inr (Set.mem_iUnion₂.2 ⟨e, he, q, rfl⟩)))

/-- The straight rows of a graph are those of the graph with loops off the column. -/
theorem isStraightRow_withLoops {G : ClosedGraph C}
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {c : Fin L.numComponents → C}
    {hd : Disjoint L.image G.1.image} {l : List (TangleEnd C)} {x : Fin l.length → ℝ} {a b : ℝ}
    (h : IsStraightRow (RibbonPicture.ofGraph G.1) l x a b)
    (hU : Disjoint L.image (columnBox a b)) :
    IsStraightRow (RibbonPicture.ofGraph (RibbonValue.withLoops G L c hd).1) l x a b := by
  have e := restrict_withLoops G L c hd hU
  refine ⟨h.strictMono, h.abs_lt, (congrArg RibbonPicture.coupons e).trans h.coupons,
    fun i y hy => ?_, fun d hd hp => h.straight d ((Set.ext_iff.1
      (congrArg RibbonPicture.ribbons e) d).1 ⟨hd, hp⟩).1 hp⟩
  obtain ⟨d, hd, hdy⟩ := h.covered i y hy
  have hcol : !₂[x i, y, 0] ∈ columnBox a b :=
    ⟨by simpa using (h.abs_lt i).le, by simp, by simpa using hy⟩
  exact ⟨d, ((Set.ext_iff.1 (congrArg RibbonPicture.ribbons e) d).2
    ⟨hd, Set.mem_of_eq_of_mem hdy hcol⟩).1, hdy⟩

end RedLoops

end Lyubashenko.Bichrome

end
