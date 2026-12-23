/-
Coherent data glued from cut ribbons and the diagrams at their middles.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Glue
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.CutMiddle
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Reduction.Signs

/-!
# Coherent data from cut ribbons

Two colourings of loose data joined by maps with scalar composites give data by pairs: the
pieces of the cut ribbons, each with the sign of its end, and at each middle the diagram with one
coupon fit for the two signs. The glued data are coherent, their coupons are scaled, and in
either colours they are the pieces with expressions of value one at the middles.

## Main definitions

* `StandardForms.SkeinBaseChange.cutPairs`, `cutColouring`: the colours of the pieces.

## Main results

* `StandardForms.SkeinBaseChange.Filling.isPath_of_legs`: glued data without annuli.
* `StandardForms.SkeinBaseChange.exists_coherentCut`: the glued data.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

section Path

open RibbonGraphB.Chain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A B : ι → Boundary C} (F : Filling σ A B) [Finite ι]

/-- When no outer piece is an annulus and every piece in a box ends at a coupon, every chain of
pieces is a path. -/
theorem Filling.isPath_of_legs (houter : ∀ r, F.outer.graph.annular r = false)
    (hinner : ∀ j r, ∃ e c top, (r, e) ∈ (F.inner j).graph.legs c top) (x : F.Piece × Bool) :
    F.matching.IsPath (F.matching.chainOf x) := by
  have hturn : ∀ {y z : F.Piece × Bool}, y.1 = z.1 →
      F.matching.chainOf y = F.matching.chainOf z := fun {y z} h => by
    rcases eq_or_eq_turn_of_fst_eq h with rfl | rfl
    exacts [rfl, F.matching.chainOf_turn z]
  have hin : ∀ (p : Σ j, Fin (F.inner j).graph.ribbons) (e : Bool),
      F.matching.IsPath (F.matching.chainOf (.inr p, e)) := by
    rintro ⟨j, r⟩ e
    obtain ⟨e', c, top, h⟩ := hinner j r
    rw [hturn (y := (.inr ⟨j, r⟩, e)) (z := (.inr ⟨j, r⟩, e')) rfl]
    exact F.matching.isPath_of_mate_eq
      (F.legs_unmatched (.inr ⟨j, c⟩) top _ (List.mem_map.2 ⟨(r, e'), h, rfl⟩))
  obtain ⟨r | p, e⟩ := x
  · rcases F.exists_leg_or_partner (.inl r, e) with h | ⟨c, top, h⟩
    · have hstep : F.matching.chainOf (turn (.inl r, e)) =
          F.matching.chainOf (F.mate (.inl r, e)) :=
        F.matching.chainOf_eq_iff.2 ⟨1, Or.inl (by
          change F.mate (.inl r, e) = next F.mate (turn (.inl r, e))
          rw [next, turn_turn])⟩
      rw [← F.matching.chainOf_turn, hstep]
      rcases F.mate_cases h with ⟨ha, -⟩ | hp
      · exact absurd ha (by simp [Filling.annular, houter r])
      · have hside := hp.isRight_ne
        generalize F.mate (.inl r, e) = z at hside
        obtain ⟨r' | p, e'⟩ := z
        exacts [absurd rfl hside, hin p e']
    · exact F.matching.isPath_of_mate_eq (F.legs_unmatched c top _ h)
  · exact hin p e

end Path

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {S : Shape C} (K : S.graph.Colouring C)
  (u : ∀ r, S.colouring.ribbon r ⟶ K.ribbon r) (v : ∀ r, K.ribbon r ⟶ S.colouring.ribbon r)
  (s : Fin S.graph.ribbons → k) (huv : ∀ r, u r ≫ v r = s r • 𝟙 _)
  (hvu : ∀ r, v r ≫ u r = s r • 𝟙 _) (a : Fin S.graph.coupons → k)

/-- The colours by pairs of the pieces: the two colours of the ribbon with the sign of the end. -/
def cutPairs (i : Fin (Fintype.card (CutPiece S.graph))) : ColourPair C k :=
  signedPair (u (pieceRibbon _ (pieceAt S.graph i))) (v (pieceRibbon _ (pieceAt S.graph i)))
    (s (pieceRibbon _ (pieceAt S.graph i))) (huv _) (hvu _)
    (endSign S.graph (pieceRibbon _ (pieceAt S.graph i)) (pieceAt S.graph i).isRight)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The colour of the piece at an end of a ribbon. -/
theorem cutPairs_endPiece (r : Fin S.graph.ribbons) (e : Bool) :
    cutPairs K u v s huv hvu (pieceIndex S.graph (endPiece S.graph r e)) =
      signedPair (u r) (v r) (s r) (huv r) (hvu r) (endSign S.graph r e) := by
  have hsign : endSign S.graph r (endPiece S.graph r e).isRight = endSign S.graph r e := by
    cases h : S.graph.annular r
    · cases e
      · rw [endPiece_false]; rfl
      · rw [endPiece_true _ h]; rfl
    · rw [endSign_of_annular _ h, endSign_of_annular _ h]
  have key : ∀ q : CutPiece S.graph, ∀ r', pieceRibbon _ q = r' → ∀ b,
      endSign S.graph r' q.isRight = b →
      (signedPair (u (pieceRibbon _ q)) (v (pieceRibbon _ q)) (s (pieceRibbon _ q)) (huv _) (hvu _)
        (endSign S.graph (pieceRibbon _ q) q.isRight) : ColourPair C k) =
      signedPair (u r') (v r') (s r') (huv r') (hvu r') b := by
    rintro q _ rfl _ rfl
    rfl
  refine key (pieceAt S.graph (pieceIndex S.graph (endPiece S.graph r e))) r ?_ _ ?_ <;>
    rw [pieceAt_pieceIndex]
  exacts [pieceRibbon_endPiece _ r e, hsign]

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- The objects at the bases of the coupons of the cut graph. -/
theorem baseColour_cutGraph (X : Fin S.graph.ribbons → C) (c : Fin S.graph.coupons) (top : Bool) :
    (cutGraph S.graph).baseColour (fun i => X (pieceRibbon _ (pieceAt S.graph i))) c top =
      S.graph.baseColour X c top :=
  tensorList_legColour_map (Γ' := cutGraph S.graph) (φ := cutBase S.graph)
    (g := fun i => pieceRibbon _ (pieceAt S.graph i)) (pieceRibbon_cutBase S.graph)
    (upward_cutBase S.graph) X _ _

/-- The colouring by pairs of the pieces and coupons. -/
def cutColouring : (cutGraph S.graph).Colouring (ColourPair C k) :=
  pairColouring (cutPairs K u v s huv hvu)
    (fun c => eqToHom (baseColour_cutGraph S.colouring.ribbon c false) ≫ S.colouring.coupon c ≫
      eqToHom (baseColour_cutGraph S.colouring.ribbon c true).symm)
    (fun c => eqToHom (baseColour_cutGraph K.ribbon c false) ≫ K.coupon c ≫
      eqToHom (baseColour_cutGraph K.ribbon c true).symm) a

variable {a}

/-- The coupons of the colouring by pairs are scaled. -/
theorem isScaled_cutColouring
    (ha : ∀ c, baseMap S.graph v u c false ≫ S.colouring.coupon c ≫ baseMap S.graph u v c true =
      a c • K.coupon c) (c : Fin S.graph.coupons) :
    ColourPair.IsScaled (Arrow.mk ((cutColouring K u v s huv hvu a).coupon c)) := by
  refine isScaled_pairColouring _ ?_
  have h₁ := legsMap_map (Γ' := cutGraph S.graph) (φ := cutBase S.graph)
    (g := fun i => pieceRibbon _ (pieceAt S.graph i)) (pieceRibbon_cutBase S.graph)
    (upward_cutBase S.graph) v u (!false) (S.graph.legs c false)
  have h₂ := legsMap_map (Γ' := cutGraph S.graph) (φ := cutBase S.graph)
    (g := fun i => pieceRibbon _ (pieceAt S.graph i)) (pieceRibbon_cutBase S.graph)
    (upward_cutBase S.graph) u v (!true) (S.graph.legs c true)
  refine (congrArg₂ (fun g g' => g ≫ _ ≫ g') h₁ h₂).trans ?_
  exact comp_eq_smul_of_eq (baseColour_cutGraph S.colouring.ribbon c false)
    (baseColour_cutGraph S.colouring.ribbon c true) (baseColour_cutGraph K.ribbon c false)
    (baseColour_cutGraph K.ribbon c true) (ha c)

/-- The signs at the coupons of the colouring by pairs are positive. -/
theorem isAllUp_cutColouring (c : Fin S.graph.coupons) :
    ColourPair.IsAllUp (Arrow.mk ((cutColouring K u v s huv hvu a).coupon c)) := by
  have h : ∀ top, ∀ x ∈ ((cutGraph S.graph).baseColour (cutPairs K u v s huv hvu) c top).signs,
      x = true := fun top => by
    refine (forall_signs_baseColour_iff (cutGraph S.graph) (cutPairs K u v s huv hvu) c top
      (fun i => endSign S.graph (pieceRibbon _ (pieceAt S.graph i)) (pieceAt S.graph i).isRight)
      fun i => rfl).2 fun z hz => ?_
    obtain ⟨⟨r, e⟩, hb, rfl⟩ := List.mem_map.1 hz
    have hp := congrArg ColourPair.signs (cutPairs_endPiece K u v s huv hvu r e)
    simp only [cutPairs, signedPair, List.cons.injEq, and_true] at hp
    rw [upward_cutBase]
    exact hp.trans (endSign_of_mem _ hb)
  exact ⟨h false, h true⟩

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {N : Set (ℝ × ℝ × ℝ)}

/-- **Coherent data from cut ribbons.** -/
theorem exists_coherentCut (hS : S.IsLoose) (hN : shapePoints S ⊆ N)
    (B : MiddleBoxes S (cutSense S.graph) N)
    (ha : ∀ c, baseMap S.graph v u c false ≫ S.colouring.coupon c ≫ baseMap S.graph u v c true =
      a c • K.coupon c) :
    ∃ S₂ : Shape (ColourPair C k), S₂.IsLoose ∧ shapePoints S₂ ⊆ N ∧ IsCoherent S₂ ∧
      (∀ c, ColourPair.IsScaled (Arrow.mk (S₂.colouring.coupon c))) ∧
      (∏ c, (Arrow.mk (S₂.colouring.coupon c)).right.scalar) =
        (∏ r, if S.graph.annular r then s r else s r * s r) ∧
      (∏ c, (Arrow.mk (S₂.colouring.coupon c)).hom.weight) = (∏ c, a c) * ∏ r, s r ∧
      (∃ D : ∀ r, RibbonDiagramB C
          (.of (S.colouring.ribbon r, S.graph.dir r == cutSense S.graph r))
          (.of (S.colouring.ribbon r, S.graph.dir r == cutSense S.graph r)),
        (∀ r, eval θ (D r) = 𝟙 _) ∧ mapSpaceFigure (ColourPair.fst C k) (shapeFigure S₂) =
          shapeFigure (cutShape B (mapColouring ColourPair.isStrictOnObjects_fst
              (cutColouring K u v s huv hvu a))) ⊔
            ⨆ r, (D r).figure.map (B.box r)) ∧
      ∃ D : ∀ r, RibbonDiagramB C (.of (K.ribbon r, S.graph.dir r == cutSense S.graph r))
          (.of (K.ribbon r, S.graph.dir r == cutSense S.graph r)),
        (∀ r, eval θ (D r) = 𝟙 _) ∧ mapSpaceFigure (ColourPair.snd C k) (shapeFigure S₂) =
          shapeFigure (cutShape B (mapColouring ColourPair.isStrictOnObjects_snd
              (cutColouring K u v s huv hvu a))) ⊔
            ⨆ r, (D r).figure.map (B.box r) := by
  choose D hD hD₁ hD₂ using fun r => exists_middle θ (u r) (v r) (s r) (huv r) (hvu r)
    (endSign_cases S.graph r)
  choose D₁ hev₁ hfig₁ using hD₁
  choose D₂ hev₂ hfig₂ using hD₂
  choose Λ₀ hΛ₀ using fun r => (D r).isDrawn
  choose Λ hΛ hstr using fun r => (Λ₀ r).exists_isStraight
  have hfig : ∀ r, (Λ r).figure = (D r).figure := fun r => (hΛ r).trans (hΛ₀ r)
  have hcol : ∀ r e, (cutColouring K u v s huv hvu a).ribbon (midBase S.graph (r, e)).1 =
      if (e != cutSense S.graph r) then
        signedPair (u r) (v r) (s r) (huv r) (hvu r) (endSign S.graph r (cutSense S.graph r))
      else
        signedPair (u r) (v r) (s r) (huv r) (hvu r) (endSign S.graph r (!cutSense S.graph r)) := by
    intro r e
    refine (cutPairs_endPiece K u v s huv hvu r (!e)).trans ?_
    cases e <;> cases cutSense S.graph r <;> rfl
  set F : Filling B.box _ _ := ⟨cutShape B (cutColouring K u v s huv hvu a), Λ, B.isBoxes,
    isOuter_cutShape B hS (K := cutColouring K u v s huv hvu a) hcol, hstr⟩ with hF
  obtain ⟨Θ, hΘ, hinj, hdet, hup, hcube⟩ := F.exists_straighteningMap
  obtain ⟨hloose, hmfig⟩ := F.isLoose_mergedShape hΘ hinj hdet hup hcube
  set T := F.assembly hΘ hinj hdet hup hcube with hT
  have hfigure : shapeFigure (F.mergedShape T) =
      shapeFigure (cutShape B (cutColouring K u v s huv hvu a)) ⊔
        ⨆ r, (D r).figure.map (B.box r) := by
    rw [hmfig, Filling.figure_eq]
    exact congrArg _ (iSup_congr fun r => by rw [show F.inner r = Λ r from rfl, hfig r])
  have harr : ∀ c, Arrow.mk ((F.mergedShape T).colouring.coupon c) =
      F.arrow ((Finite.equivFin F.Coupon).symm c) := fun c => Assembly.arrow_mk_eqToHom _ _ _
  have hcoupon : ∀ r c, ColourPair.IsScaled (F.arrow (.inr ⟨r, c⟩)) ∧
      ColourPair.IsAllUp (F.arrow (.inr ⟨r, c⟩)) ∧
      (F.arrow (.inr ⟨r, c⟩)).right.scalar = middleScalar (s r)
        (endSign S.graph r (!cutSense S.graph r)) (endSign S.graph r (cutSense S.graph r)) ∧
      (F.arrow (.inr ⟨r, c⟩)).hom.weight = s r :=
    fun r c => ((hD r).exists_coupon (hfig r)).2 c
  have hall : ∀ x, ColourPair.IsScaled (F.arrow x) ∧ ColourPair.IsAllUp (F.arrow x) := by
    rintro (c | ⟨r, c⟩)
    exacts [⟨isScaled_cutColouring K u v s huv hvu ha c, isAllUp_cutColouring K u v s huv hvu c⟩,
      ⟨(hcoupon r c).1, (hcoupon r c).2.1⟩]
  have hprod : ∀ g : Arrow (ColourPair C k) → k,
      (∏ c, g (Arrow.mk ((F.mergedShape T).colouring.coupon c))) =
        (∏ c : Fin S.graph.coupons,
          g (Arrow.mk ((cutColouring K u v s huv hvu a).coupon c))) *
          ∏ r, ∏ c, g (F.arrow (.inr ⟨r, c⟩)) := fun g => by
    simp only [harr]
    rw [(Finite.equivFin F.Coupon).symm.prod_comp fun x => g (F.arrow x), Fintype.prod_sum_type,
      Fintype.prod_sigma]
    rfl
  have hone : ∀ r (x : k), (∏ _c : Fin (F.inner r).graph.coupons, x) = x := fun r x => by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (F.inner r).graph.coupons = 1 from ((hD r).exists_coupon (hfig r)).1, pow_one]
  refine ⟨F.mergedShape T, hloose, ?_, ?_, fun c => (harr c).symm ▸ (hall _).1, ?_, ?_,
    ⟨D₁, hev₁, ?_⟩, D₂, hev₂, ?_⟩
  · refine shapePoints_subset_of_figure_eq (S := cutShape B (cutColouring K u v s huv hvu a))
      (P := Λ)
      (hfigure.trans (by simp only [hfig])) (shapePoints_cutShape_subset B hS hN) fun r =>
        (image_subset_range _ _).trans (B.range_box r)
  · refine isCoherent_of_isAllUp hloose.closed (fun i => ?_) (fun i => ?_)
      fun c => (harr c).symm ▸ (hall _).2
    · refine Bool.eq_false_iff.2 fun h => (T.annular_iff i).1 h ?_
      have hpath := Filling.isPath_of_legs F (fun _ => rfl)
        (fun r p => ((hD r).exists_leg (hfig r) p).2) (T.M.start (T.chain i))
      rwa [show F.matching.chainOf (T.M.start (T.chain i)) = T.chain i from
        T.M.chainOf_start _] at hpath
    · change ∃ σ, (F.col (T.M.start (T.chain i)).1).signs = [σ]
      rcases (T.M.start (T.chain i)).1 with p | ⟨r, p⟩
      · exact ⟨_, rfl⟩
      · rcases ((hD r).exists_leg (hfig r) p).1 with h | h <;>
          exact ⟨_, congrArg ColourPair.signs h⟩
  · rw [hprod fun φ => φ.right.scalar]
    have e₁ : ∀ c : Fin S.graph.coupons,
        (Arrow.mk ((cutColouring K u v s huv hvu a).coupon c)).right.scalar =
          ((S.graph.legs c true).map fun b => s b.1).prod := fun c => by
      refine (scalar_baseColour (cutGraph S.graph) (cutPairs K u v s huv hvu) c true).trans ?_
      refine congrArg List.prod ((List.map_map ..).trans (List.map_congr_left fun b _ => ?_))
      exact congrArg s (pieceRibbon_cutBase S.graph b)
    have e₂ : ∀ r, (∏ c, (F.arrow (.inr ⟨r, c⟩)).right.scalar) = middleScalar (s r)
        (endSign S.graph r (!cutSense S.graph r)) (endSign S.graph r (cutSense S.graph r)) :=
      fun r => (Finset.prod_congr rfl fun c _ => (hcoupon r c).2.2.1).trans (hone r _)
    simp only [e₁, e₂]
    rw [prod_legs_top S.graph s, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    cases h : S.graph.annular r
    · rw [if_neg Bool.false_ne_true]
      exact middleScalar_mul_ite S.graph r h (s r)
    · rw [if_pos rfl]
      exact middleScalar_mul_ite_of_annular S.graph r h (s r)
  · rw [hprod fun φ => φ.hom.weight]
    have e₂ : ∀ r, (∏ c, (F.arrow (.inr ⟨r, c⟩)).hom.weight) = s r :=
      fun r => (Finset.prod_congr rfl fun c _ => (hcoupon r c).2.2.2).trans (hone r _)
    simp only [e₂]
    rfl
  · rw [hfigure, mapSpaceFigure_sup, mapSpaceFigure_iSup,
      ← shapeFigure_mapShape ColourPair.isStrictOnObjects_fst]
    simp only [mapSpaceFigure_map, ← hfig₁]
    rfl
  · rw [hfigure, mapSpaceFigure_sup, mapSpaceFigure_iSup,
      ← shapeFigure_mapShape ColourPair.isStrictOnObjects_snd]
    simp only [mapSpaceFigure_map, ← hfig₂]
    rfl

end StandardForms.SkeinBaseChange

end
