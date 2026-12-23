import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lyubashenko.Proofs.Bichrome.CircleValue
import Canon.Lyubashenko.Proofs.Bichrome.CutValue
import Canon.Lyubashenko.Proofs.Bichrome.PathCoupon

/-!
# The coupon that takes the place of a red loop

The element put in for a closed red loop lifts along the leg of a colour whose leg is an
epimorphism, beside a projective strand.  Bent up on the left, the lift is an endomorphism of
the strand of that colour and the projective one; it depends on these two strands alone.

## Main results

* `Lyubashenko.Bichrome.exists_tradeCoupon`: the lift and the coupon.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- The leg beside a strand is an epimorphism. -/
theorem epi_evalPath_legS (G : C) [Epi (j G)] (o : Bool) (p : TangleEnd C)
    (h : IsPath (pairLine o G G ++ [p]) [legS j [] [p] o G] [(F, true), p]) :
    Epi (evalPath id boxMap _ h) := by
  have := (tensorRightAdjunction (lineObj [p]) ((lineObj [p])ᘁ)).isLeftAdjoint
  have hl : Epi (legBox j o G ▷ lineObj [p]) := by
    have : Epi (legBox j o G) := by
      have h₁ : Epi (j G ≫ (ρ_ F).inv) := epi_comp _ _
      exact epi_comp' (inferInstance : Epi (pairIso o G G).hom) h₁
    exact (tensorRight (lineObj [p])).map_epi _
  have h₀ : Epi (legBox j o G ▷ lineObj [p] ≫
      (tensorListAppendIso (endObject id) [(F, true)] [p]).inv) := epi_comp _ _
  have h₁ : Epi (padEnds id [] [p] (legBox j o G)) := by
    rw [padEnds_nil_left]
    exact epi_comp' inferInstance h₀
  exact epi_comp' inferInstance
    (epi_comp' h₁ (inferInstanceAs (Epi (eqToHom rfl : lineObj [(F, true), p] ⟶ _))))

/-- A zigzag on the left of a coupon from one strand. -/
theorem wordIsotopic_cup_turn {κ : Type u}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    {a b : TangleEnd κ} (hb : a.flip = b) (p : TangleEnd κ) (h : Coupon [p] [a, b, p]) :
    WordIsotopic [p] [a, b, p]
      [⟨[], .cup a, [p]⟩, ⟨[a, b], .coupon h, []⟩, ⟨[a], .cap b, [b, p]⟩]
      [⟨[], .coupon h, []⟩] := by
  subst hb
  have hc : IsPath (Coupon := Coupon) [] [⟨[], .cup a, []⟩] [a, a.flip] := ⟨rfl, rfl⟩
  have hh : IsPath (Coupon := Coupon) [p] [⟨[], .coupon h, []⟩] [a, a.flip, p] := ⟨rfl, rfl⟩
  have hz : IsPath (Coupon := Coupon) [a, a.flip, a, a.flip, p]
      [⟨[a], .cap a.flip, [a.flip, p]⟩] [a, a.flip, p] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have e₁ := ((wordIsotopic_comm hc hh []).cast (s' := [p]) (t' := [a, a.flip, a, a.flip, p])
    rfl rfl).appendRight hz
  have e₂ := ((wordIsotopic_cup_cap_right (Coupon := Coupon) a [] [a.flip, p]).appendLeft hh)
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append, List.append_nil,
    List.cons_append] at e₁ e₂
  exact e₁.trans e₂

/-- **The coupon that takes the place of a red loop.** Beside a projective strand the element put
in is a lift behind the leg of `G`, and the lift is a minimum with a coupon on the two strands. -/
theorem exists_tradeCoupon (G : C) [Epi (j G)] (α : 𝟙_ C ⟶ F) (p : TangleEnd C)
    [Projective (lineObj [p])] (d : Bool) :
    ∃ (h : Box C [p] [(G, !d), (G, d), p]) (f : Box C [(G, d), p] [(G, d), p]),
      Same [(⟨[], .coupon h, []⟩ : Sl C), legS j [] [p] (!d) G] [pointS [] [p] α] ∧
      Same [(⟨[], .cup (G, !d), [p]⟩ : Sl C), ⟨[(G, !d)], .coupon f, []⟩]
        [(⟨[], .coupon h, []⟩ : Sl C)] := by
  let L : List (TangleEnd C) := [(G, !d), (G, d), p]
  have eL : L = pairLine (!d) G G ++ [p] := by simp [L, pairLine_self]
  have pleg₀ : IsPath (pairLine (!d) G G ++ [p]) [legS j [] [p] (!d) G] [(F, true), p] := by
    simp [legS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pleg : IsPath L [legS j [] [p] (!d) G] [(F, true), p] := eL.symm ▸ pleg₀
  have : Epi (evalPath id boxMap _ pleg) := by
    have key : ∀ (M : List (TangleEnd C)), M = pairLine (!d) G G ++ [p] →
        ∀ q : IsPath M [legS j [] [p] (!d) G] [(F, true), p], Epi (evalPath id boxMap _ q) := by
      rintro _ rfl q
      exact epi_evalPath_legS G (!d) p q
    exact key L eL pleg
  have ppt : IsPath [p] [pointS [] [p] α] [(F, true), p] := by
    simp [pointS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  let h : Box C [p] L := Projective.factorThru (evalPath id boxMap _ ppt)
    (evalPath id boxMap _ pleg)
  let W : List (Sl C) := [⟨[(G, d)], .coupon h, []⟩, ⟨[], .cap (G, d), [(G, d), p]⟩]
  have pW : IsPath [(G, d), p] W [(G, d), p] := by
    simp [W, L, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  let f : Box C [(G, d), p] [(G, d), p] := evalPath id boxMap W pW
  have pcup : IsPath [p] [(⟨[], .cup (G, !d), [p]⟩ : Sl C)] [(G, !d), (G, d), p] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have ph : IsPath [p] [(⟨[], .coupon h, []⟩ : Sl C)] L := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine ⟨h, f, ?_, ?_⟩
  · refine ⟨[p], [(F, true), p], ph.append pleg, ppt, ?_⟩
    refine (evalPath_append id boxMap ph pleg (ph.append pleg)).trans ?_
    rw [evalPath_coupon h ph]
    exact Projective.factorThru_comp _ _
  · have pf : IsPath [(G, d), p] [(⟨[], .coupon f, []⟩ : Sl C)] [(G, d), p] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have pf' := pf.whisker [((G, !d) : TangleEnd C)] []
    have pW' := pW.whisker [((G, !d) : TangleEnd C)] []
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil] at pf'
    refine ⟨[p], L, pcup.append pf', ph, ?_⟩
    have eI := wordIsotopic_cup_turn (Coupon := Box C) (a := (G, !d)) (b := (G, d))
      (by simp [TangleEnd.flip]) p h
    obtain ⟨q₁, q₂, eq⟩ := eI
    have e' : evalPath id boxMap _ q₁ = evalPath id boxMap _ q₂ :=
      eval_eq_of_equivalent (respectsCouponMoves (id : C → C) boxMap) eq
    refine Eq.trans ?_ e'
    have hs : ([(⟨[], .cup (G, !d), [p]⟩ : Sl C)] ++ W.map (Slice.whisker · [(G, !d)] [])) =
        [⟨[], .cup (G, !d), [p]⟩, ⟨[(G, !d), (G, d)], .coupon h, []⟩,
          ⟨[(G, !d)], .cap (G, d), [(G, d), p]⟩] := by
      simp [W, Slice.whisker]
    refine Eq.trans ?_ (evalPath_heq_eq id boxMap hs (pcup.append pW')).symm
    rw [evalPath_append id boxMap pcup pW' (pcup.append pW')]
    refine (evalPath_append id boxMap pcup pf' (pcup.append pf')).trans (congrArg (_ ≫ ·) ?_)
    have k₁ := evalPath_whisker id boxMap [((G, !d) : TangleEnd C)] [] pf
      (pf.whisker [((G, !d) : TangleEnd C)] [])
    have k₂ := evalPath_whisker id boxMap [((G, !d) : TangleEnd C)] [] pW pW'
    rw [k₂]
    refine Eq.trans ?_
      (k₁.trans (congrArg (padEnds id [((G, !d) : TangleEnd C)] []) (evalPath_coupon f pf)))
    exact evalPath_heq_eq id boxMap (by simp [Slice.whisker])
      (pf.whisker [((G, !d) : TangleEnd C)] [])

omit [Canon.RibbonCategory C] in
/-- Ends of projective colours give projective lines. -/
theorem projective_lineObj [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
    {p : TangleEnd C} (h : Projective p.1) : Projective (lineObj [p]) :=
  prop_lineObj (I := isProjective C) ModifiedTrace.isIdeal_isProjective List.mem_cons_self h

end Lyubashenko.Bichrome

end
