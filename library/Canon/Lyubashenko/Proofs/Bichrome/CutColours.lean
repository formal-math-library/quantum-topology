import Canon.Bridge.Proofs.CGP.Picture.Drawn
import Canon.Lyubashenko.Proofs.Bichrome.CutDrawing
import Canon.Lyubashenko.Proofs.Bichrome.CutValue
import Canon.Lyubashenko.Proofs.Bichrome.LoopComponent

/-!
# The colours of an uncut word

In a word with new colours for the components of a link these colours are red.  What is lowered
has only old colours, so it does not depend on the colours filled in, and above the minima of the
cut no red minimum closes an arc on itself.

## Main definitions

* `Lyubashenko.Bichrome.IsNewColour`: the new colours.
* `Lyubashenko.Bichrome.cappedWord`: a cut word closed at the top right.

## Main results

* `Lyubashenko.Bichrome.map_vec_fill`: the lowered part does not see the colours filled in.
* `Lyubashenko.Bichrome.noClose_cappedWord`: no red minimum above the cut closes an arc.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

open Canon Canon.SlicedTangle Lyubashenko.Contraction

universe w v u

section Shapes

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {red : κ → Prop}

/-- No red minimum closes an arc on itself when this holds at every place of the word. -/
theorem noClose_of_forall : ∀ {W : List (Slice κ Coupon)},
    (∀ (b : List (Slice κ Coupon)) (x : Slice κ Coupon) (a : List (Slice κ Coupon)),
      W = b ++ x :: a → ∀ c, keep red x.gen = some (.cup c) →
        mate (evs (nf red a).word) x.left.length ≠ x.left.length + 1) → NoClose red W
  | [], _ => trivial
  | x :: W, h => ⟨fun c hc => h [] x W rfl c hc,
      noClose_of_forall fun b y a e => h (x :: b) y a (by rw [e]; rfl)⟩

theorem mem_cupsWord : ∀ {S : List (TangleEnd κ)} {y : Slice κ Coupon}, y ∈ cupsWord S →
    ∀ a ∈ y.src ++ y.tgt, ∃ b ∈ S, b.1 = a.1
  | c :: S, y, hy, a, ha => by
    rcases List.mem_cons.1 hy with rfl | hy
    · refine ⟨c, List.mem_cons_self, ?_⟩
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      simp only [Slice.src_whisker, Slice.tgt_whisker, List.mem_append, List.mem_singleton] at ha
      rcases ha with (rfl | h | rfl) | (rfl | h | rfl)
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb, e⟩ := mem_cupsWord hz a (List.mem_append_left _ h)
        exact ⟨b, List.mem_cons_of_mem _ hb, e⟩
      · exact ⟨c, List.mem_cons_self, rfl⟩
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb, e⟩ := mem_cupsWord hz a (List.mem_append_right _ h)
        exact ⟨b, List.mem_cons_of_mem _ hb, e⟩
      · exact ⟨c, List.mem_cons_self, rfl⟩

/-- The word that creates the lowered ends has blue ends throughout. -/
theorem blue_of_mem_vec : ∀ {W : List (Slice κ Coupon)} {s t : List (TangleEnd κ)},
    IsPath s W t → IsSeparated red W →
      ∀ y ∈ (nf red W).vec, ∀ a ∈ y.src ++ y.tgt, ¬ red a.1
  | [], _, _, _, _, y, hy, _, _ => absurd hy (by simp [nf])
  | x :: W, _, _, ⟨_, h⟩, hs, y, hy, a, ha => by
    have hs' : IsSeparated red W := fun z hz => hs z (List.mem_cons_of_mem x hz)
    simp only [nf, Normal.below, List.mem_append] at hy
    rcases hy with hy | hy
    · exact blue_of_mem_vec h hs' y hy a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    simp only [Slice.src_whisker, Slice.tgt_whisker, List.nil_append, List.mem_append] at ha
    have hz' : ∀ b ∈ z.src ++ z.tgt, ¬ red b.1 := by
      rcases hk : keep red x.gen with _ | g
      · rw [low_of_keep_none hk] at hz
        have hblue : ∀ e ∈ dualEnds x.gen.src ++ x.gen.tgt, ¬ red e.1 := hs x List.mem_cons_self hk
        intro b hb
        rcases List.mem_append.1 hz with hz | hz
        · obtain ⟨e, he, hb'⟩ := mem_cupsWord hz b hb
          exact hb' ▸ hblue e (List.mem_append_left _ he)
        · obtain rfl := List.mem_singleton.1 hz
          simp only [Slice.src, Slice.tgt, List.append_nil, List.mem_append] at hb
          rcases hb with (hb | hb) | (hb | hb)
          · exact hblue b (List.mem_append_left _ hb)
          · exact hblue b.flip (List.mem_append_left _
              (List.mem_reverse.2 (List.mem_map_of_mem hb)))
          · exact hblue b (List.mem_append_left _ hb)
          · exact hblue b (List.mem_append_right _ hb)
      · rw [low_of_keep hk] at hz
        exact absurd hz (by simp)
    rcases ha with (ha | ha) | (ha | ha)
    · exact hz' a (List.mem_append_left _ ha)
    · exact (reads_nf h hs').blue a ha
    · exact hz' a (List.mem_append_right _ ha)
    · exact (reads_nf h hs').blue a ha

theorem exists_mem_pairCups {S : List (TangleEnd κ)} : ∀ {cs : List κ} {c : κ}, c ∈ cs →
    ∃ y ∈ pairCups (Coupon := Coupon) cs S, ∃ e ∈ y.tgt, e.1 = c
  | b :: cs, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, List.mem_append_right _ List.mem_cons_self, (c, false),
        by simp [Slice.tgt, Generator.tgt], rfl⟩
    · obtain ⟨y, hy, e⟩ := exists_mem_pairCups hc
      exact ⟨y, List.mem_append_left _ hy, e⟩

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {n : ℕ}

/-- The colours of the components of the link are the new ones. -/
abbrev IsNewColour (C : Type u) (n : ℕ) (c : C ⊕ Fin n) : Prop := c.isLeft = false

/-- Coupons and minima of old colours are all that is lowered. -/
theorem isSeparated_uncut (W : List (Slice (C ⊕ Fin n) (UncutColour C n))) :
    IsSeparated (IsNewColour C n) W := by
  rintro ⟨l, g, r⟩ - hk a ha hred
  cases g with
  | crossing => simp [keep] at hk
  | cap => simp [keep] at hk
  | cup b =>
    simp only [keep, ite_eq_right_iff, reduceCtorEq, imp_false] at hk
    simp only [block, Generator.src, Generator.tgt, dualEnds, List.map_nil, List.reverse_nil,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact hk hred
  | @coupon s t box =>
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
      exact Bool.noConfusion ((box.2 b (List.mem_append_left _ hb)).symm.trans hred)
    · exact Bool.noConfusion ((box.2 a (List.mem_append_right _ h)).symm.trans hred)

/-- A coupon of old colours is the same however the new colours are filled in. -/
theorem coupon_fill (X : Fin n → C) {s t : List (TangleEnd (C ⊕ Fin n))}
    (f : UncutColour C n s t) :
    (Generator.coupon (fillCoupon X f) : Generator C (CouponColour C)) =
      Generator.coupon (s := s.map (Prod.map (baseOf C n) _root_.id))
        (t := t.map (Prod.map (baseOf C n) _root_.id)) f.1 := by
  have key : ∀ {s₀ t₀ s₁ t₁ : List (TangleEnd C)} (hs : s₁ = s₀) (ht : t₁ = t₀)
      (f₀ : CouponColour C s₀ t₀) (f₁ : CouponColour C s₁ t₁),
      f₁ = eqToHom (congrArg (endsObject _root_.id) hs) ≫ f₀ ≫
          eqToHom (congrArg (endsObject _root_.id) ht.symm) →
        (Generator.coupon f₁ : Generator C (CouponColour C)) = Generator.coupon f₀ := by
    rintro _ _ _ _ rfl rfl f₀ _ rfl
    simp
  exact key (map_fill_eq X fun a ha => f.2 a (List.mem_append_left _ ha))
    (map_fill_eq X fun a ha => f.2 a (List.mem_append_right _ ha)) _ _ rfl

/-- A slice with old colours alone is the same however the new colours are filled in. -/
theorem mapColours_fill_eq (X Y : Fin n → C) {y : Slice (C ⊕ Fin n) (UncutColour C n)}
    (h : ∀ a ∈ y.src ++ y.tgt, a.1.isLeft = true) :
    y.mapColours (Sum.elim _root_.id X) (fillCoupon X) =
      y.mapColours (Sum.elim _root_.id Y) (fillCoupon Y) := by
  obtain ⟨l, g, r⟩ := y
  have e : ∀ {s : List (TangleEnd (C ⊕ Fin n))}, (∀ a ∈ s, a.1.isLeft = true) →
      s.map (Prod.map (Sum.elim _root_.id X) _root_.id) =
        s.map (Prod.map (Sum.elim _root_.id Y) _root_.id) :=
    fun hs => (map_fill_eq X hs).trans (map_fill_eq Y hs).symm
  have ha : ∀ a : TangleEnd (C ⊕ Fin n), a.1.isLeft = true →
      Prod.map (Sum.elim _root_.id X) _root_.id a =
        Prod.map (Sum.elim _root_.id Y) _root_.id a := by
    rintro ⟨c | i, o⟩ ha
    · rfl
    · simp at ha
  simp only [Slice.src, Slice.tgt, List.mem_append] at h
  have hl := e (s := l) fun a h' => h a (Or.inl (Or.inl h'))
  have hr := e (s := r) fun a h' => h a (Or.inl (Or.inr (Or.inr h')))
  cases g with
  | crossing a b o =>
    simp [Slice.mapColours, Generator.mapColours, hl, hr,
      ha a (h a (by simp [Generator.src])), ha b (h b (by simp [Generator.src]))]
  | cup a =>
    simp [Slice.mapColours, Generator.mapColours, hl, hr, ha a (h a (by simp [Generator.tgt]))]
  | cap a =>
    simp [Slice.mapColours, Generator.mapColours, hl, hr, ha a (h a (by simp [Generator.src]))]
  | coupon f =>
    simp [Slice.mapColours, Generator.mapColours, hl, hr, coupon_fill]

/-- **The lowered part does not see the colours filled in.** -/
theorem map_vec_fill (X Y : Fin n → C) {W : List (Slice (C ⊕ Fin n) (UncutColour C n))}
    {s t : List (TangleEnd (C ⊕ Fin n))} (h : IsPath s W t) :
    (nf (IsNewColour C n) W).vec.map (Slice.mapColours (Sum.elim _root_.id X) (fillCoupon X)) =
      (nf (IsNewColour C n) W).vec.map (Slice.mapColours (Sum.elim _root_.id Y) (fillCoupon Y)) :=
  List.map_congr_left fun y hy => mapColours_fill_eq X Y fun a ha =>
    Bool.eq_true_of_not_eq_false (blue_of_mem_vec h (isSeparated_uncut W) y hy a ha)

/-- A cut word closed at the top right. -/
def cappedWord (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (UncutColour C n)
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)]) : List (Slice (C ⊕ Fin n) (UncutColour C n)) :=
  W.slices.map (Slice.whisker · [] [(.inl V, false)]) ++ [⟨[], .cap (.inl V, true), []⟩]

theorem isPath_cappedWord (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (UncutColour C n)
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)]) :
    IsPath (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++
      [(.inl V, true), (.inl V, false)]) (cappedWord V W) [] :=
  IsPath.append (t := [(.inl V, true), (.inl V, false)])
    (by simpa using W.isPath.whisker [] [(.inl V, false)]) ⟨rfl, rfl⟩

/-- **No red minimum above the cut closes an arc on itself**, if in the drawings of the closure
each new colour is that of one loop alone. -/
theorem noClose_cappedWord (V : C)
    (W : SlicedTangle (C ⊕ Fin n) (UncutColour C n)
      (redPairs (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) ++ [(.inl V, true)])
      [(.inl V, true)])
    (hW : ∀ T : ClosedEmbeddedRibbonGraph (C ⊕ Fin n) (UncutColour C n) (𝓡 3)
        (EuclideanSpace ℝ (Fin 3)),
      Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) (SlicedTangle.closeUp
        ⟨pairCups (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) [(.inl V, true)] ++ W.slices,
          (isPath_pairCups _ _).append W.isPath⟩) →
      ∀ i, ∃ l, T.1.strandColour (Sum.inl l) = Sum.inr i ∧
        ∀ e, T.1.strandColour e = Sum.inr i → e = Sum.inl l) :
    NoClose (IsNewColour C n) (cappedWord V W) := by
  obtain ⟨T, hT⟩ := Skein.RibbonLevel.exists_graph_isDrawing (SlicedTangle.closeUp
    ⟨pairCups (List.ofFn (Sum.inr : Fin n → C ⊕ Fin n)) [(.inl V, true)] ++ W.slices,
      (isPath_pairCups _ _).append W.isPath⟩)
  refine noClose_of_forall fun b x a e c hc => ?_
  obtain ⟨⟨v | i, o⟩, rfl⟩ : ∃ d, d = c := ⟨c, rfl⟩
  · exact absurd (red_of_keep_cup hc) (by simp)
  obtain ⟨l, hl, hu⟩ := hW T hT i
  obtain ⟨y, hy, f, hf, hfc⟩ := exists_mem_pairCups
    (Coupon := UncutColour C n) (S := [(.inl V, true), (.inl V, false)])
    ((List.mem_ofFn (f := (Sum.inr : Fin n → C ⊕ Fin n))).2 ⟨i, rfl⟩)
  refine mate_ne_of_loopColour (red := IsNewColour C n) hT rfl l hl hu
    (fun k f hf => by
      intro h
      exact Bool.noConfusion ((congrArg Sum.isLeft h).symm.trans ((T.1.label k).2.2.2 f hf)))
    (isSeparated_uncut _) (b := [⟨[], .cup (.inl V, true), []⟩] ++
      (pairCups (List.ofFn Sum.inr) [(.inl V, true), (.inl V, false)] ++ b)) (a := a) ?_ hc rfl
    ⟨y, List.mem_append_right _ (List.mem_append_left _ hy), f, hf, hfc⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [← e]
  simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    cappedWord, map_whisker_pairCups, TangleEnd.flip]

end Lyubashenko.Bichrome

end
