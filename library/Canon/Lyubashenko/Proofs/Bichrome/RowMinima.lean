/-
The minima of a row, and pictures of recoloured loops.
-/
import Canon.Lyubashenko.Proofs.Bichrome.CubeReplace
import Canon.Lyubashenko.Proofs.Bichrome.LoopComponent
import Canon.Lyubashenko.Proofs.Bichrome.LoopDrawing
import Canon.Lyubashenko.Proofs.Bichrome.RedToBlue
import Mathlib.Order.CompletePartialOrder

/-!
# The minima of a row, and pictures of recoloured loops
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Words

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The minima of a row have no coupons. -/
theorem gen_ne_coupon_of_mem_cupsWord : ∀ {S : List (TangleEnd κ)} {y : Slice κ Coupon},
    y ∈ cupsWord S → ∀ {l r : List (TangleEnd κ)} (box : Coupon l r), y.gen ≠ .coupon box
  | a :: S, y, hy, _, _, box => by
    rcases List.mem_cons.1 hy with rfl | hy
    · simp
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact gen_ne_coupon_of_mem_cupsWord hz box

/-- Each end of a row tops one of its minima. -/
theorem exists_tgt_mem_cupsWord : ∀ {S : List (TangleEnd κ)} {a : TangleEnd κ}, a ∈ S →
    ∃ y ∈ cupsWord (Coupon := Coupon) S, a ∈ y.tgt
  | c :: S, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, by simp [Slice.tgt, Generator.tgt]⟩
    · obtain ⟨y, hy, h⟩ := exists_tgt_mem_cupsWord ha
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hy), ?_⟩
      rw [Slice.tgt_whisker]
      simp [h]

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red red' : C → Prop}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

variable {σ : C → C} {c : C}

omit [BraidedCategory C] [Canon.RibbonCategory C] [Preadditive C] in
/-- Above a place that a loop of a colour of its own passes, no minimum of that colour closes an
arc once the place is at the bottom. -/
theorem mate_ne_movedWord {T U : ClosedGraph C} {D : ClosedRibbonGraphDiagram C}
    (hiso : T.IsIsotopic U) (hdraw : IsDrawing (RibbonPicture.ofGraph U.1) D) (hc : red c)
    (i : Fin T.1.numLoops) (hi : T.1.loopColour i = c)
    (huniq : ∀ e, T.1.strandColour e = c → e = Sum.inl i)
    {b a : List (Sl C)} {l s r : List (TangleEnd C)} (hcs : ∃ z ∈ s, z.1 = c)
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (s ++ r)) a []) (sb : IsSeparated red b)
    (sa : IsSeparated red a) (hsl : D.slices = b ++ a) {b' a' : List (Sl C)} {x : Sl C}
    (hx : movedWord b a l s r = b' ++ x :: a') {e : TangleEnd C}
    (hk : keep red x.gen = some (.cup e)) (he : e.1 = c) :
    mate (evs (nf red a').word) x.left.length ≠ x.left.length + 1 := by
  obtain ⟨p₁, p₂, eq⟩ := wordIsotopic_movedWord (s := s) hb ha
  obtain ⟨V, hV⟩ := exists_graph_isDrawing (⟨_, p₁⟩ : ClosedRibbonGraphDiagram C)
  have eq' : Equivalent (⟨_, p₁⟩ : ClosedRibbonGraphDiagram C) D := by
    rwa [show D = ⟨b ++ a, p₂⟩ from SlicedTangle.ext hsl]
  obtain ⟨eL, eE, hcol⟩ := exists_strandEquiv_of_equivalent eq' hV hdraw
  obtain ⟨fL, fE, hcol'⟩ := hiso.exists_strandEquiv
  obtain ⟨i', hi'⟩ : ∃ i', eL i' = fL i := ⟨_, eL.apply_symm_apply _⟩
  have hcV : ∀ q, V.1.strandColour q =
      T.1.strandColour ((Equiv.sumCongr fL fE).symm (Equiv.sumCongr eL eE q)) := fun q => by
    rw [← hcol q, ← hcol' ((Equiv.sumCongr fL fE).symm _), Equiv.apply_symm_apply]
  have hu : ∀ q, V.1.strandColour q = c → q = Sum.inl i' := fun q hq => by
    have h' := huniq _ (hcV q ▸ hq)
    rw [Equiv.symm_apply_eq] at h'
    refine (Equiv.sumCongr eL eE).injective (h'.trans ?_)
    simp [hi']
  have hi'' : V.1.loopColour i' = c := by
    refine (hcV (.inl i')).trans ?_
    simpa [hi', EmbeddedRibbonGraph.strandColour] using hi
  refine mate_ne_of_loopColour (red := red) hV hc i' hi'' hu (fun m z hz hzc => ?_) ?_
    (b := cupsWord (dualEnds s) ++ b') (a := a') (x := x) (by simp [hx]) hk he ?_
  · obtain ⟨q, hq⟩ := V.1.exists_edgeColour_eq m hz
    exact Sum.inl_ne_inr (hu (.inr q) (hq.trans hzc)).symm
  · show IsSeparated red (cupsWord (dualEnds s) ++ movedWord b a l s r)
    rw [isSeparated_iff] at sb sa ⊢
    intro z hz
    simp only [movedWord, List.mem_append] at hz
    rcases hz with hz | hz | hz | hz
    · intro _ _ box hg
      exact absurd hg (gen_ne_coupon_of_mem_cupsWord hz box)
    · exact ((couponsBlue_map_whisker _ _).2 sb) z hz
    · intro _ _ box hg
      exact absurd hg (gen_ne_coupon_of_mem_map_liftNoCoupon
        (map_liftNoCoupon_carryWord (Coupon := Box C) l s r (dualEnds s ++ s) s ▸ hz) box)
    · exact sa z hz
  · obtain ⟨z, hz, rfl⟩ := hcs
    obtain ⟨y, hy, hw⟩ := exists_tgt_mem_cupsWord (Coupon := Box C)
      (S := dualEnds s) (a := z.flip) (List.mem_reverse.2 (List.mem_map_of_mem hz))
    exact ⟨y, List.mem_append_left _ hy, z.flip, hw, rfl⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The picture of recoloured loops. -/
theorem mapColours_toRibbonGraph (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (col : Fin L.numComponents → C) (g : C → C) :
    (RibbonPicture.ofGraph (L.toRibbonGraph (Coupon := CouponColour C) col).1).mapColours g
        (substituteBox g) =
      RibbonPicture.ofGraph (L.toRibbonGraph (Coupon := CouponColour C) (g ∘ col)).1 := by
  rw [← RibbonPicture.ofGraph_substitute]
  refine Prod.ext (Set.ext fun q => ⟨?_, ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
  all_goals first
    | (rintro ⟨i | i, u, hu, r, hr, rfl⟩
       · exact ⟨.inl i, u, hu, r, hr, rfl⟩
       · exact i.elim0)
    | (rintro ⟨m, -⟩
       exact m.elim0)

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The picture of a graph with recoloured loops. -/
theorem mapColours_withLoops (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (col : Fin L.numComponents → C) (g : C → C)
    (hd : Disjoint L.image G.1.image) :
    (RibbonPicture.ofGraph (RibbonValue.withLoops G L col hd).1).mapColours g (substituteBox g) =
      (RibbonPicture.ofGraph (L.toRibbonGraph (Coupon := CouponColour C) (g ∘ col)).1).union
        ((RibbonPicture.ofGraph G.1).mapColours g (substituteBox g)) := by
  rw [← mapColours_toRibbonGraph, ← RibbonPicture.mapColours_union,
    ← RibbonPicture.ofGraph_union _ _ (by rwa [FramedLink.image_toRibbonGraph])]
  rfl

end Lyubashenko.Bichrome

end
