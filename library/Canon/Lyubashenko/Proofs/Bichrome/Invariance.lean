import Canon.Lyubashenko.Proofs.Bichrome.MoveGenerators

/-!
# The value of a bichrome word is invariant under isotopy moves

If a blue colour in the ideal is among the lowered ends, it is so after every move and the value
stays the same.  A colour that is only inside the move is first lowered by an identity coupon
above the move.

## Main results

* `Lyubashenko.Bichrome.value_insert_id`: an identity coupon does not change the value.
* `Lyubashenko.Bichrome.value_eq_of_equivalent`: **equivalent diagrams have one value.**
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

/-- The slice of the identity on a strand. -/
def idSlice (p q : List (TangleEnd C)) (c : TangleEnd C) : Sl C :=
  ⟨p, .coupon (𝟙 (lineObj [c]) : Box C [c] [c]), q⟩

theorem pullW_idSlice (p q : List (TangleEnd C)) (c : TangleEnd C) (R : List (TangleEnd C))
    (K : Val C) :
    pullW [(idSlice p q c).whisker [] R] K ((p ++ c :: q) ++ R) = K ((p ++ c :: q) ++ R) := by
  have h : (p ++ c :: q) ++ R = ((idSlice p q c).whisker [] R).src := by
    simp [idSlice, Slice.whisker, Slice.src, Generator.src]
  refine eq_of_line_eq h ?_
  rw [pullW_singleton_src]
  have e : ((idSlice p q c).whisker [] R).eval id boxMap = 𝟙 _ :=
    padEnds_eqToHom (id : C → C) _ _ (rfl : [c] = [c])
  rw [e]
  exact Category.id_comp _

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem isPath_idSlice (p q : List (TangleEnd C)) (c : TangleEnd C) :
    IsPath (p ++ c :: q) [idSlice p q c] (p ++ c :: q) := by
  simp [IsPath, idSlice, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem isSeparated_idSlice (p q : List (TangleEnd C)) {c : TangleEnd C} (hc : ¬ red c.1) :
    IsSeparated red [idSlice p q c] := by
  refine isSeparated_iff.2 fun x hx s t box e a ha => ?_
  obtain rfl := List.mem_singleton.1 hx
  simp only [idSlice, Generator.coupon.injEq] at e
  obtain ⟨rfl, rfl, -⟩ := e
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact hc

variable {I : ObjectProperty C} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- An identity coupon on a blue strand does not change the value. -/
theorem value_insert_id (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b a : List (Sl C)} {p q : List (TangleEnd C)} {c : TangleEnd C}
    (hb : IsPath [] b (p ++ c :: q)) (ha : IsPath (p ++ c :: q) a []) (sb : IsSeparated red b)
    (sa : IsSeparated red a) (hc : ¬ red c.1) {e : TangleEnd C}
    (he : e ∈ (nf red b).ends ++ (nf red a).ends) (heI : I e.1) :
    value j α red t (b ++ a) = value j α red t (b ++ idSlice p q c :: a) := by
  refine value_eq_of_related hj hI ht (u₁ := []) (u₂ := [idSlice p q c]) hb rfl
    (isPath_idSlice p q c) ha sb (fun _ h => absurd h List.not_mem_nil) (isSeparated_idSlice p q hc)
    sa ?_ he heI
  refine related_of_alike rfl (isPath_idSlice p q c) ha (fun _ h => absurd h List.not_mem_nil)
    (isSeparated_idSlice p q hc) sa fun L hL => ?_
  obtain ⟨p', z, rfl, hp, hz⟩ := hL.of_append
  match z, hz with
  | _, .cons (b := c') (l₂ := q') hcc hq =>
    obtain rfl := hcc.2 hc
    exact ⟨p' ++ c :: q', [], [idSlice p' q' c], .nil,
      .cons (.lowered rfl hp.length_eq.symm (List.Forall₂.length_eq hq)) .nil, rfl,
      isPath_idSlice p' q' c,
      fun R K => (pullW_idSlice p' q' c R K).symm⟩

/-- The isotopy moves give related middles. -/
theorem relatedMiddles_of_move (hj : IsRightDualCoend F j) {w w' : List (Sl C)}
    (hm : IsotopyMove w w') {s t : List (TangleEnd C)} (hw : IsPath s w t) (hw' : IsPath s w' t)
    (l r : List (TangleEnd C)) {a : List (Sl C)} (ha : IsPath (l ++ (t ++ r)) a [])
    (sw : IsSeparated red (w.map (Slice.whisker · l r)))
    (sw' : IsSeparated red (w'.map (Slice.whisker · l r))) (sa : IsSeparated red a) :
    RelatedMiddles j α red (l ++ (s ++ r)) (w.map (Slice.whisker · l r))
      (w'.map (Slice.whisker · l r)) a :=
  hm.elim (fun h => relatedMiddles_of_turaev hj h hw hw' l r ha sw sw' sa)
    fun h => relatedMiddles_of_rule h hw hw' l r ha sw sw' sa

variable (red I) in
/-- The lowered generators have blue ends and one of their colours is in the ideal. -/
def IsAdmissible (W : List (Sl C)) : Prop :=
  IsSeparated red W ∧ ∃ e ∈ (nf red W).ends, I e.1

/-- A move keeps the value of an admissible word. -/
theorem value_eq_of_related_middles (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b m m' a : List (Sl C)} {S T : List (TangleEnd C)} (hb : IsPath [] b S) (hm : IsPath S m T)
    (hm' : IsPath S m' T) (ha : IsPath T a []) (sb : IsSeparated red b) (sm : IsSeparated red m)
    (sm' : IsSeparated red m') (sa : IsSeparated red a)
    (hrel : ∀ a', IsPath T a' [] → IsSeparated red a' → RelatedMiddles j α red S m m' a')
    (hcol : ∀ e ∈ (nf red m).ends, ∃ c ∈ S ++ T, c.1 = e.1)
    {e : TangleEnd C} (he : e ∈ (nf red (b ++ (m ++ a))).ends) (heI : I e.1) :
    (∃ e' ∈ (nf red (b ++ (m' ++ a))).ends, I e'.1) ∧
      value j α red t (b ++ (m ++ a)) = value j α red t (b ++ (m' ++ a)) := by
  simp only [nf_append, Normal.below, List.mem_append] at he
  by_cases h : ∃ e' ∈ (nf red b).ends ++ (nf red a).ends, I e'.1
  · obtain ⟨e', he', hI'⟩ := h
    refine ⟨⟨e', ?_, hI'⟩, ?_⟩
    · simp only [nf_append, Normal.below, List.mem_append] at he' ⊢
      exact he'.imp id Or.inr
    · exact value_eq_of_related hj hI ht hb hm hm' ha sb sm sm' sa (hrel a ha sa) he' hI'
  · simp only [List.mem_append, not_exists, not_and] at h
    have hem : e ∈ (nf red m).ends := by
      rcases he with he | he | he
      · exact absurd heI (h e (Or.inl he))
      · exact he
      · exact absurd heI (h e (Or.inr he))
    have hblue : ¬ red e.1 := (reads_nf hm sm).blue e hem
    obtain ⟨c, hc, hce⟩ := hcol e hem
    have hcI : I c.1 := hce ▸ heI
    have hcr : ¬ red c.1 := hce ▸ hblue
    rcases List.mem_append.1 hc with hc | hc
    · rcases exists_mem_ends (red := red) hb hc hcr with ⟨d, hd, -⟩ | ⟨d, hd, hd'⟩
      · exact absurd hd List.not_mem_nil
      · exact absurd (hd'.symm ▸ hcI) (h d (Or.inl hd))
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    have low : ∀ {u : List (Sl C)}, IsPath S u (p ++ c :: q) →
        ∃ d ∈ (nf red (b ++ u)).ends, I d.1 := by
      intro u hu
      rcases exists_mem_ends (red := red) (hb.append hu) hc hcr with ⟨d, hd, -⟩ | ⟨d, hd, hd'⟩
      · exact absurd hd List.not_mem_nil
      · exact ⟨d, hd, hd'.symm ▸ hcI⟩
    obtain ⟨d, hd, hdI⟩ := low hm
    obtain ⟨d', hd', hdI'⟩ := low hm'
    refine ⟨⟨d', ?_, hdI'⟩, ?_⟩
    · rw [← List.append_assoc]
      simp only [nf_append (b ++ m') a, Normal.below, List.mem_append]
      exact Or.inl hd'
    · have e₁ := value_insert_id (α := α) hj hI ht (hb.append hm) ha
        (isSeparated_append.2 ⟨sb, sm⟩) sa hcr (List.mem_append_left _ hd) hdI
      have e₂ := value_insert_id (α := α) hj hI ht (hb.append hm') ha
        (isSeparated_append.2 ⟨sb, sm'⟩) sa hcr (List.mem_append_left _ hd') hdI'
      have sa' : IsSeparated red (idSlice p q c :: a) :=
        isSeparated_append.2 ⟨isSeparated_idSlice p q hcr, sa⟩
      have pa : IsPath (p ++ c :: q) (idSlice p q c :: a) [] := (isPath_idSlice p q c).append ha
      have e₃ := value_eq_of_related hj hI ht hb hm hm' pa sb sm sm' sa' (hrel _ pa sa')
        (c := c) (List.mem_append_right _ (by
          rw [nf, low_of_keep_none (x := idSlice p q c) rfl]
          simp [Normal.below, block, idSlice, Generator.tgt])) hcI
      simp only [List.append_assoc] at e₁ e₂
      exact e₁.trans (e₃.trans e₂.symm)

/-- One side of a move, below and above fixed words. -/
theorem step_side (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {b w w' a : List (Sl C)} (hm : IsotopyMove w w' ∨ IsotopyMove w' w)
    {l r s u : List (TangleEnd C)}
    (hw : IsPath s w u) (hw' : IsPath s w' u) (hb : IsPath [] b (l ++ (s ++ r)))
    (ha : IsPath (l ++ (u ++ r)) a [])
    (h : IsAdmissible red I (b ++ (w.map (Slice.whisker · l r) ++ a))) :
    IsAdmissible red I (b ++ (w'.map (Slice.whisker · l r) ++ a)) ∧
      value j α red t (b ++ (w.map (Slice.whisker · l r) ++ a)) =
        value j α red t (b ++ (w'.map (Slice.whisker · l r) ++ a)) := by
  obtain ⟨hs, e, he, heI⟩ := h
  obtain ⟨sb, sma⟩ := isSeparated_append.1 hs
  obtain ⟨sm, sa⟩ := isSeparated_append.1 sma
  have sm' : IsSeparated red (w'.map (Slice.whisker · l r)) :=
    hm.elim (fun h => (isSeparated_iff_of_move h l r).1 sm)
      fun h => (isSeparated_iff_of_move h l r).2 sm
  have key := value_eq_of_related_middles (α := α) hj hI ht hb (hw.whisker l r) (hw'.whisker l r) ha
    sb sm sm' sa (fun a' ha' sa' => hm.elim
      (fun h => relatedMiddles_of_move hj h hw hw' l r ha' sm sm' sa')
      fun h => (relatedMiddles_of_move hj h hw' hw l r ha' sm' sm sa').symm)
    (fun e he => by
      obtain ⟨c, hc, hce⟩ : OnLines s u e := hm.elim
        (fun h => colours_of_move h hw hw' l r (Or.inl he))
        fun h => colours_of_move h hw' hw l r (Or.inr he)
      refine ⟨c, ?_, hce⟩
      simp only [List.mem_append] at hc ⊢
      tauto) he heI
  exact ⟨⟨isSeparated_append.2 ⟨sb, isSeparated_append.2 ⟨sm', sa⟩⟩, key.1⟩, key.2⟩

/-- **Equivalent diagrams have one value.** -/
theorem value_eq_of_equivalent (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {d d' : SlicedTangle C (Box C) [] []} (h : d.Equivalent d') :
    (IsAdmissible red I d.slices ↔ IsAdmissible red I d'.slices) ∧
      (IsAdmissible red I d.slices →
        value j α red t d.slices = value j α red t d'.slices) := by
  induction h with
  | refl x => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx => (ih.2 hx).trans (ih'.2 (ih.1.1 hx))⟩
  | rel x y hxy =>
    obtain ⟨b, a, w, w', l, r, hm, hx, hy⟩ := hxy
    obtain ⟨S, hb, hwa⟩ := isPath_append_iff.1 (hx ▸ x.isPath)
    obtain ⟨T, hwm, ha⟩ := isPath_append_iff.1 hwa
    obtain ⟨S', hb', hwa'⟩ := isPath_append_iff.1 (hy ▸ y.isPath)
    obtain ⟨T', hwm', -⟩ := isPath_append_iff.1 hwa'
    obtain rfl := IsPath.tgt_unique hb hb'
    obtain ⟨s, u, p, p', -⟩ : EvalEq (id : C → C) boxMap w w' :=
      hm.elim (evalEq_of_move (id : C → C) boxMap)
        fun h => respectsCouponMoves (id : C → C) boxMap w w' h
    have hne : w ≠ [] := by
      rcases hm with hm | ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
      · cases hm <;> simp
      · simp
      · simp
    obtain rfl := IsPath.src_unique (by simpa using hne) (p.whisker l r) hwm
    obtain rfl := IsPath.tgt_unique (p.whisker l r) hwm
    rw [hx, hy]
    exact ⟨⟨fun h => (step_side (α := α) (t := t) hj hI ht (Or.inl hm) p p' hb ha h).1,
      fun h => (step_side (α := α) (t := t) hj hI ht (Or.inr hm) p' p hb ha h).1⟩,
      fun h => (step_side hj hI ht (Or.inl hm) p p' hb ha h).2⟩

end Lyubashenko.Bichrome
