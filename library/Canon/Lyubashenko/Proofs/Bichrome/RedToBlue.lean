import Canon.Lyubashenko.Proofs.Bichrome.BlueMinima
import Canon.Lyubashenko.Proofs.Bichrome.CouponLinear
import Canon.Lyubashenko.Proofs.Bichrome.CutValue
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.NoCoupon

/-!
# A red loop beside a strand of the ideal traded for a blue one with a coupon

A closed word runs somewhere through two neighbouring strands, the left one of a red colour and
the right one of a blue colour in the ideal.  If the red minima above the cut at these strands
continue arcs, the value is that of the word with a blue colour for the red one and a coupon on
the two strands: the coupon is a lift of the element put in along the leg of the blue colour.

## Main definitions

* `Lyubashenko.Bichrome.movedWord`: what is above a place that is moved to the bottom.

## Main results

* `Lyubashenko.Bichrome.wordIsotopic_movedWord`: a place of a closed word moved to the bottom.
* `Lyubashenko.Bichrome.value_closingLoop`: a closing red minimum as a coupon.
* `Lyubashenko.Bichrome.value_redToBlue`: the red colour traded for a blue one with a coupon.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Lists

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The word above the strands `s` between `l` and `r` once they are moved to the bottom. -/
def movedWord (b a : List (Slice κ Coupon)) (l s r : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  b.map (Slice.whisker · [] (dualEnds s ++ s)) ++
    (carryWord l s r (dualEnds s ++ s) s ++ a)

theorem isPath_movedWord {b a : List (Slice κ Coupon)} {l s r : List (TangleEnd κ)}
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (s ++ r)) a []) :
    IsPath (dualEnds s ++ s) (movedWord b a l s r) [] := by
  refine IsPath.append (t := l ++ (s ++ (r ++ (dualEnds s ++ s)))) ?_
    ((isPath_carryWord l s r s).append ha)
  simpa using hb.whisker [] (dualEnds s ++ s)

/-- Strands turned down to the right of the line and carried back are the strands. -/
theorem wordIsotopic_lowered_nil (l s r : List (TangleEnd κ)) :
    WordIsotopic (Coupon := Coupon) (l ++ (s ++ r)) (l ++ (s ++ r))
      ((cupsWord (dualEnds s)).map (Slice.whisker · (l ++ (s ++ r)) []) ++
        carryWord l s r (dualEnds s ++ s) s) [] := by
  have hb : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds s)) (dualEnds s ++ s) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)
  have hc : IsPath (Coupon := Coupon) (s ++ ((dualEnds s ++ s) ++ r))
      ((capsWord s).map (Slice.whisker · [] (s ++ r))) (s ++ r) := by
    simpa using (isPath_capsWord (Coupon := Coupon) s).whisker [] (s ++ r)
  have h₁ : WordIsotopic r ((dualEnds s ++ s) ++ r)
      ((cupsWord (Coupon := Coupon) (dualEnds s)).map (Slice.whisker · r []) ++
        braidWord true r (dualEnds s ++ s))
      ((cupsWord (Coupon := Coupon) (dualEnds s)).map (Slice.whisker · [] r)) := by
    simpa [braidWord_nil_right] using (wordIsotopic_braidWord_natural_right true r hb).cast
      (List.append_nil r) rfl
  have h₃ := ((wordIsotopic_cups_caps_left (Coupon := Coupon) (dualEnds s)).cast
    (s' := s) (t' := s) (dualEnds_dualEnds _) (dualEnds_dualEnds _)).whisker [] r
      |>.cast (s' := s ++ r) (t' := s ++ r) (by simp) (by simp)
  have h₄ := ((h₁.whisker s []).cast (s' := s ++ r) (t' := s ++ ((dualEnds s ++ s) ++ r))
    (by simp) (by simp)).appendRight hc
  simp only [dualEnds_dualEnds, List.map_append, List.map_nil, List.map_map, Function.comp_def,
    Slice.whisker, List.append_nil, List.nil_append, List.append_assoc] at h₃ h₄ ⊢
  have h := ((h₄.trans h₃).whisker l []).cast
    (s' := l ++ (s ++ r)) (t' := l ++ (s ++ r)) (by simp) (by simp)
  simpa [carryWord, Function.comp_def, Slice.whisker, List.append_assoc] using h

/-- A place of a closed word is moved to the bottom. -/
theorem wordIsotopic_movedWord {b a : List (Slice κ Coupon)} {l s r : List (TangleEnd κ)}
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (s ++ r)) a []) :
    WordIsotopic [] [] (cupsWord (dualEnds s) ++ movedWord b a l s r) (b ++ a) := by
  have hc : IsPath (Coupon := Coupon) [] (cupsWord (dualEnds s)) (dualEnds s ++ s) := by
    simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds s)
  have e₁ := (wordIsotopic_comm hb hc []).symm
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at e₁
  have e₂ := e₁.appendRight ((isPath_carryWord l s r s).append ha |> fun h => by
    simpa using h : IsPath ((l ++ (s ++ r)) ++ (dualEnds s ++ s))
      (carryWord l s r (dualEnds s ++ s) s ++ a) [])
  have e₃ := ((wordIsotopic_lowered_nil l s r).appendRight ha).appendLeft hb
  simp only [List.append_assoc, List.nil_append, movedWord] at e₂ e₃ ⊢
  exact e₂.trans e₃

/-- A coupon on a place of a closed word is moved to the bottom. -/
theorem wordIsotopic_movedWord_coupon {b a : List (Slice κ Coupon)} {l s r : List (TangleEnd κ)}
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (s ++ r)) a []) (f : Coupon s s) :
    WordIsotopic [] [] (blockWord (.coupon f) ++ movedWord b a l s r)
      (b ++ (⟨l, .coupon f, r⟩ :: a)) := by
  have hc : IsPath [] (blockWord (.coupon f)) (dualEnds s ++ s) :=
    isPath_blockWord (.coupon f)
  have e₁ := (wordIsotopic_comm hb hc []).symm
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at e₁
  have e₂ := e₁.appendRight ((isPath_carryWord l s r s).append ha |> fun h => by
    simpa using h : IsPath ((l ++ (s ++ r)) ++ (dualEnds s ++ s))
      (carryWord l s r (dualEnds s ++ s) s ++ a) [])
  have e₃ := ((wordIsotopic_lowered (.coupon f) l r).appendRight
    (u := []) (v := a) (by simpa [Generator.tgt] using ha)).appendLeft
      (u := []) (v := b) (by simpa [Generator.src] using hb)
  simp only [List.append_assoc, List.nil_append, movedWord, block, Generator.src, Generator.tgt,
    List.cons_append] at e₂ e₃ ⊢
  exact e₂.trans e₃

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Preadditive C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red red' : C → Prop}
  {I : ObjectProperty C} {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  {σ : C → C} {c : C}

/-- **A closing red minimum is a coupon.** The loop above it is blue once its other minima are
lowered. -/
theorem value_closingLoop (hσ : IsBlueing red red' σ c) (hj : IsRightDualCoend F j)
    (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {q q₀ : TangleEnd C} (hq₀ : q.flip = q₀) (hq : ¬ red q.1) (hqI : I q.1) {o o' : Bool}
    (ho : (!o) = o') {rest : List (Sl C)}
    (hrest : IsPath [q, (c, o), (c, o'), q₀] rest []) (sr : IsSeparated red rest)
    (hopen : ∀ b x a, rest = b ++ x :: a → ∀ e : TangleEnd C, keep red x.gen = some (.cup e) →
      e.1 = c → mate (evs (nf red a).word) x.left.length ≠ x.left.length + 1)
    {h : Box C [q₀] [(σ c, o), (σ c, o'), q₀]}
    (hh : Same [(⟨[], .coupon h, []⟩ : Sl C), legS j [] [q₀] o (σ c)]
      [pointS [] [q₀] α]) :
    value j α red t (⟨[], .cup q, []⟩ :: ⟨[q], .cup (c, o), [q₀]⟩ :: rest) =
      value j α red' t (⟨[], .cup q, []⟩ :: ⟨[q], .coupon h, []⟩ :: rest.map (blueSlice σ)) := by
  subst hq₀ ho
  obtain ⟨Φ, hrel, hiso⟩ := hσ.exists_related (j := j) (α := α) hj hrest sr hopen
  have rr := reads_nf hrest sr
  set E := (nf red rest).ends
  set vE := (nf red rest).vec
  set B := (nf red' (rest.map (blueSlice σ))).ends
  set vB := (nf red' (rest.map (blueSlice σ))).vec
  set g₁ := evs (nf red rest).word
  set g₂ := evs (nf red' (rest.map (blueSlice σ))).word
  let X : C := σ c
  let P : List (TangleEnd C) := [q, q.flip]
  let S : List (TangleEnd C) := [q, (X, o), (X, !o), q.flip]
  have hqf : σ q.1 = q.1 := hσ.fix _ (hσ.ne_of_blue hq)
  have hS : [q, (c, o), (c, !o), q.flip].map (Prod.map σ _root_.id) = S := by
    simp [S, X, Prod.map, TangleEnd.flip, hqf]
  rw [hS] at hrel
  have hq' : ¬ red' q.1 := hσ.blue_of_blue hq
  -- the minimum closes
  have hm : mate g₁ 1 = 2 := by
    refine mate_eq_succ_of_fit (A := [q]) (x := (c, o)) (y := (c, !o)) (B := q.flip :: E)
      (valid_evs rr.word) (fit_evs rr.word) fun e he => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact hσ.ne_of_blue hq
    · exact hσ.ne_of_blue hq
    · exact hσ.ne_of_blue (rr.blue e he)
  have hV : Valid g₁ ((S ++ E).map Prod.snd) := by
    simpa [S] using valid_evs rr.word
  -- the closed minimum is the coupon
  let x : Sl C := ⟨[q], .coupon h, []⟩
  have hx : IsPath P [x] S := by
    simp [x, P, S, X, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hclose : zv j α (.cup 1 o :: g₁) (P ++ E) = pullW [x.whisker [] E] (zv j α g₁) (P ++ E) := by
    obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (l := [q]) (r := q.flip :: E) (d := o)
      (w := g₁) (by simpa [S, pairLine_self] using hV) (by simpa using hm)
    refine (zv_cup_close hj g₁ o [q] (q.flip :: E) (by simpa using hm) hH).trans ?_
    have p₁ : IsPath (P ++ E) ([(⟨[], .coupon h, []⟩ : Sl C), legS j [] [q.flip] o (σ c)].map
        (Slice.whisker · [q] E)) (q :: (F, true) :: q.flip :: E) := by
      simp [P, IsPath, legS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        pairLine_self]
    have p₂ : IsPath (P ++ E) ([pointS [] [q.flip] α].map (Slice.whisker · [q] E))
        (q :: (F, true) :: q.flip :: E) := by
      simp [P, IsPath, pointS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]
    have e := pullW_eq_of_evalEq hh [q] E p₁ p₂ H
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp [P, pointS, Slice.whisker]
      rfl
    · refine pullW_congr (t := S ++ E) (w := [x.whisker [] E])
        (by simpa using hx.whisker [] E) ?_
      refine eq_of_line_eq (show S ++ E = [q] ++ (pairLine o X X ++ q.flip :: E) by
        simp [S, pairLine_self]) ?_
      simpa [legS, Slice.whisker] using hH X
  -- the common upper part
  have hfit : Fit (mate g₁) (S ++ E) := by
    simpa [g₁, evs_map_bareMap] using fit_evs hrel.fst.word
  have hupper : pullW (vB.map (Slice.whisker · S [])) (zv j α g₂) S =
      pullW (vE.map (Slice.whisker · S [])) (zv j α g₁) S := by
    have e := pullW_eq_of_wordIsotopic (hiso.whisker S []) (zv j α g₂)
    refine e.trans ?_
    rw [List.map_append, pullW_append]
    refine pullW_congr (t := S ++ E) (by simpa using rr.vec.whisker S []) ?_
    have := hrel.value S (Recoloured.refl S) (by simpa [evs_map_bareMap] using hfit)
    simpa [evs_map_bareMap, g₁, g₂] using this.symm
  -- the red side
  have pP : IsPath P (vE.map (Slice.whisker · P [])) (P ++ E) := by
    simpa using rr.vec.whisker P []
  have pP' : IsPath P (vB.map (Slice.whisker · P [])) (P ++ B) := by
    simpa using hiso.isPath_left.whisker P []
  let common := pullW [x] (fun L => pullW (vE.map (Slice.whisker · S [])) (zv j α g₁) L) P
  have hu₁ : IsPath P (⟨[q], .cup (c, o), [q.flip]⟩ :: rest : List (Sl C)) [] :=
    ⟨by simp [P, Slice.src, Generator.src],
      by simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using hrest⟩
  have su₁ : IsSeparated red (⟨[q], .cup (c, o), [q.flip]⟩ :: rest : List (Sl C)) :=
    fun z hz hk => by
      rcases List.mem_cons.1 hz with rfl | hz
      · simp [keep, hσ.red_colour] at hk
      · exact sr z hz hk
  have h₁ : pullW ((nf red (⟨[q], .cup (c, o), [q.flip]⟩ :: rest : List (Sl C))).vec.map
      (Slice.whisker · P []))
      (zv j α (evs (nf red (⟨[q], .cup (c, o), [q.flip]⟩ :: rest : List (Sl C))).word)) P =
        common := by
    have hlow : low red (⟨[q], .cup (c, o), [q.flip]⟩ : Sl C) =
        ⟨[], [], [⟨[q], .cup (c, o), [q.flip]⟩]⟩ :=
      low_of_keep (g := .cup (c, o)) (if_pos hσ.red_colour)
    have hn : nf red (⟨[q], .cup (c, o), [q.flip]⟩ :: rest : List (Sl C)) =
        (⟨E, vE, ⟨[q], .cup (c, o), q.flip :: E⟩ :: (nf red rest).word⟩ : Normal C (Box C)) := by
      simp [nf, Normal.below, E, vE, hlow, Slice.whisker]
    rw [hn]
    refine (pullW_congr pP hclose).trans ?_
    have e := pullW_comm hx rr.vec (zv j α g₁)
    simp only [List.map_cons, List.map_nil, Slice.whisker_nil] at e
    exact e.symm
  -- the blue side
  have hsb : ∀ a ∈ [q.flip] ++ [(σ c, o), (σ c, !o), q.flip], ¬ red' a.1 := by
    intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> first | exact hq' | exact hσ.blue
  have sx : IsSeparated red' [x] := isSeparated_coupon h hsb
  have hu₂ : IsPath P (x :: rest.map (blueSlice σ)) [] := by
    refine hx.append ?_
    have := hrest.mapColours σ (fun {_ _} box => substituteBox σ box)
    rw [hS] at this
    exact this
  have su₂ : IsSeparated red' (x :: rest.map (blueSlice σ)) :=
    isSeparated_append.2 ⟨sx, hσ.isSeparated_blueSlice sr⟩
  have h₂ : pullW ((nf red' (x :: rest.map (blueSlice σ))).vec.map (Slice.whisker · P []))
      (zv j α (evs (nf red' (x :: rest.map (blueSlice σ))).word)) P = common := by
    have hn := nf_append (red := red') [x] (rest.map (blueSlice σ))
    rw [List.singleton_append] at hn
    have e₁ := pullW_nf (j := j) (α := α) red' g₂ hx sx (fun y hy a => by
      simp [List.mem_singleton.1 hy, x, keep]) B
    have e₂ := pullW_comm hx hiso.isPath_left (zv j α g₂)
    simp only [List.map_cons, List.map_nil, Slice.whisker_nil] at e₁ e₂
    rw [hn]
    simp only [Normal.below, List.map_append, pullW_append, evs_append, evs_map_whisker_right,
      List.map_map, Function.comp_def, Slice.whisker_whisker, List.append_nil]
    refine (pullW_congr pP' e₁).trans (e₂.symm.trans ?_)
    exact pullW_congr hx hupper
  have hqf' : [q, q.flip] = P := rfl
  rw [value_cup_cons hI ht hq hqI (by simpa [hqf'] using hu₁) su₁ h₁,
    value_cup_cons hI ht hq' hqI (by simpa [hqf'] using hu₂) su₂ h₂]

/-- **A red colour beside a strand of the ideal is traded for a blue one with a coupon.** -/
theorem value_redToBlue (hσ : IsBlueing red red' σ c) (hj : IsRightDualCoend F j)
    (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {p : TangleEnd C} (hp : ¬ red p.1) (hpI : I p.1) {d : Bool}
    {l r : List (TangleEnd C)} {b a : List (Sl C)}
    (hb : IsPath [] b (l ++ ([(c, d), p] ++ r))) (ha : IsPath (l ++ ([(c, d), p] ++ r)) a [])
    (sb : IsSeparated red b) (sa : IsSeparated red a)
    (hopen : ∀ b' x a', movedWord b a l [(c, d), p] r = b' ++ x :: a' →
      ∀ e : TangleEnd C, keep red x.gen = some (.cup e) →
        e.1 = c → mate (evs (nf red a').word) x.left.length ≠ x.left.length + 1)
    {h : Box C [p] [(σ c, !d), (σ c, d), p]} {f : Box C [(σ c, d), p] [(σ c, d), p]}
    (hh : Same [(⟨[], .coupon h, []⟩ : Sl C), legS j [] [p] (!d) (σ c)] [pointS [] [p] α])
    (hf : Same [(⟨[], .cup (σ c, !d), [p]⟩ : Sl C), ⟨[(σ c, !d)], .coupon f, []⟩]
      [(⟨[], .coupon h, []⟩ : Sl C)]) :
    value j α red t (b ++ a) =
      value j α red' t (b.map (blueSlice σ) ++
        (⟨l.map (Prod.map σ _root_.id), .coupon f, r.map (Prod.map σ _root_.id)⟩ ::
          a.map (blueSlice σ))) := by
  obtain ⟨Z, e⟩ := p
  let q : TangleEnd C := (Z, !e)
  let s : List (TangleEnd C) := [(c, d), (Z, e)]
  let s' : List (TangleEnd C) := [(σ c, d), (Z, e)]
  let rest := movedWord b a l s r
  let x₁ : Sl C := ⟨[q], .cup (c, !d), [(Z, e)]⟩
  have hq₁ : q.flip = (Z, e) := by simp [q, TangleEnd.flip]
  have hZ : σ Z = Z := hσ.fix _ (hσ.ne_of_blue hp)
  have hp' : ¬ red' Z := hσ.blue_of_blue hp
  have hs' : s.map (Prod.map σ _root_.id) = s' := by simp [s, s', Prod.map, hZ]
  have hds : dualEnds s ++ s = [q, (c, !d), (c, d), (Z, e)] := by
    simp [s, q, dualEnds, TangleEnd.flip]
  have hrest : IsPath [q, (c, !d), (c, d), (Z, e)] rest [] := hds ▸ isPath_movedWord hb ha
  have srest : IsSeparated red rest := by
    rw [isSeparated_iff] at sb sa ⊢
    intro z hz
    simp only [rest, movedWord, List.mem_append] at hz
    rcases hz with hz | hz | hz
    · exact ((couponsBlue_map_whisker _ _).2 sb) z hz
    · intro _ _ box hg
      have := (cupFree_carryWord (κ := C) l s r (dualEnds s ++ s) s)
      obtain ⟨y, -, rfl⟩ : ∃ y ∈ carryWord (Coupon := NoCoupon C) l s r (dualEnds s ++ s) s,
          y.liftNoCoupon = z := List.mem_map.1
        (map_liftNoCoupon_carryWord (Coupon := Box C) l s r (dualEnds s ++ s) s ▸ hz)
      obtain ⟨l₀, g₀, r₀⟩ := y
      cases g₀ with
      | coupon box => exact nomatch box
      | _ => simp [Generator.liftNoCoupon] at hg
    · exact sa z hz
  -- the red side
  have sba : IsSeparated red (b ++ a) := isSeparated_append.2 ⟨sb, sa⟩
  have hcups : (cupsWord (dualEnds s) : List (Sl C)) = [⟨[], .cup q, []⟩, x₁] := by
    simp [s, x₁, q, dualEnds, TangleEnd.flip, cupsWord, Slice.whisker]
  have iso₁ := wordIsotopic_movedWord (s := s) hb ha
  rw [hcups] at iso₁
  have sW₁ : IsSeparated red (⟨[], .cup q, []⟩ :: x₁ :: rest : List (Sl C)) := fun z hz hk => by
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [block, q, Generator.src, Generator.tgt, dualEnds, TangleEnd.flip, hp]
    rcases List.mem_cons.1 hz with rfl | hz
    · simp [x₁, keep, hσ.red_colour] at hk
    · exact srest z hz hk
  obtain ⟨p₁, p₂, eq₁⟩ := iso₁
  have adm₁ : IsAdmissible red I (⟨[], .cup q, []⟩ :: x₁ :: rest) := by
    obtain ⟨z, hz, he⟩ := exists_mem_ends_of_mem (red := red) p₁
      (x := (⟨[], .cup q, []⟩ : Sl C)) List.mem_cons_self (a := q)
      (by simp [Slice.tgt, Generator.tgt]) hp
    exact ⟨sW₁, z, hz, he ▸ hpI⟩
  refine ((value_eq_of_equivalent hj hI ht eq₁).2 adm₁).symm.trans ?_
  refine (value_closingLoop hσ hj hI ht (q := q) (q₀ := (Z, e)) hq₁ hp hpI (o := !d)
    (o' := d) (Bool.not_not d) hrest srest hopen hh).trans ?_
  -- the blue side
  let rest' := rest.map (blueSlice σ)
  have hmoved : rest' = movedWord (b.map (blueSlice σ)) (a.map (blueSlice σ))
      (l.map (Prod.map σ _root_.id)) s' (r.map (Prod.map σ _root_.id)) := by
    simp only [rest', rest, movedWord, List.map_append, map_mapColours_whisker,
      map_mapColours_carryWord, List.map_nil, ← dualEnds_map, hs']
  have hb' : IsPath [] (b.map (blueSlice σ))
      (l.map (Prod.map σ _root_.id) ++ (s' ++ r.map (Prod.map σ _root_.id))) := by
    simpa [← hs', s] using hb.mapColours σ (fun {_ _} box => substituteBox σ box)
  have ha' : IsPath (l.map (Prod.map σ _root_.id) ++ (s' ++ r.map (Prod.map σ _root_.id)))
      (a.map (blueSlice σ)) [] := by
    simpa [← hs', s] using ha.mapColours σ (fun {_ _} box => substituteBox σ box)
  obtain ⟨p₃, p₄, eq₂⟩ := wordIsotopic_movedWord_coupon hb' ha' f
  rw [← hmoved] at p₃
  let U : List (Sl C) := [⟨[q], .cup (σ c, !d), [(Z, e)]⟩, ⟨[q, (σ c, !d)], .coupon f, []⟩]
  have hblock : blockWord (Generator.coupon f : Generator C (Box C)) = ⟨[], .cup q, []⟩ :: U := by
    simp [blockWord, U, q, Generator.src, dualEnds, TangleEnd.flip, cupsWord, Slice.whisker]
  have hT : IsPath [q, (σ c, !d), (σ c, d), (Z, e)] rest' [] := by
    have := hrest.mapColours σ (fun {_ _} box => substituteBox σ box)
    simpa [rest', q, Prod.map, hZ] using this
  have sr' : IsSeparated red' rest' := hσ.isSeparated_blueSlice srest
  have sc : IsSeparated red' [(⟨[], .cup q, []⟩ : Sl C)] := fun z hz _ => by
    obtain rfl := List.mem_singleton.1 hz
    simp [block, q, Generator.src, Generator.tgt, dualEnds, TangleEnd.flip, hp']
  have hsf : ∀ y ∈ [(σ c, d), (Z, e)] ++ [(σ c, d), (Z, e)], ¬ red' (y : TangleEnd C).1 := by
    simp [hσ.blue, hp']
  have sU : IsSeparated red' U := by
    intro z hz hk
    simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp [block, Generator.src, Generator.tgt, dualEnds, TangleEnd.flip, hσ.blue]
    · exact isSeparated_coupon (l := [q, (σ c, !d)]) (r := []) f hsf _ List.mem_cons_self hk
  have hU : IsPath [q, (Z, e)] U [q, (σ c, !d), (σ c, d), (Z, e)] := by
    simp [U, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have sH : IsSeparated red' [(⟨[q], .coupon h, []⟩ : Sl C)] := isSeparated_coupon h (by
    simp [hσ.blue, hp'])
  have hH : IsPath [q, (Z, e)] [(⟨[q], .coupon h, []⟩ : Sl C)]
      [q, (σ c, !d), (σ c, d), (Z, e)] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hcupq : IsPath [] [(⟨[], .cup q, []⟩ : Sl C)] [q, (Z, e)] := by
    simp [IsPath, q, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]
  have hends : q ∈ (nf red' [(⟨[], .cup q, []⟩ : Sl C)]).ends ++ (nf red' rest').ends := by
    rw [nf_singleton, low_of_keep_none (x := (⟨[], .cup q, []⟩ : Sl C))
      (by simp [keep, q, hp'])]
    simp [block, Generator.tgt]
  have hrel := related_of_alike (j := j) (α := α) hU hH hT sU sH sr' fun L hL => by
    obtain rfl := hL.eq_of_blue (by simp [q, hp'])
    have alike : ∀ u : List (Sl C), (∀ z ∈ u, keep red' z.gen = none) →
        List.Forall₂ (Alike red') u u := fun u hu => by
      induction u with
      | nil => exact .nil
      | cons z u ih =>
        exact .cons (.lowered (hu z List.mem_cons_self) rfl rfl)
          (ih fun y hy => hu y (List.mem_cons_of_mem z hy))
    refine ⟨[q, (σ c, !d), (σ c, d), (Z, e)], U, [(⟨[q], .coupon h, []⟩ : Sl C)],
      alike U ?_, alike _ ?_, hU, hH, fun R K => ?_⟩
    · simp [U, keep, hσ.blue]
    · simp [keep]
    · have e' := pullW_eq_of_evalEq hf [q] R (L := q :: (Z, e) :: R)
        (t := q :: (σ c, !d) :: (σ c, d) :: (Z, e) :: R)
        (t' := q :: (σ c, !d) :: (σ c, d) :: (Z, e) :: R)
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          TangleEnd.flip])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) K
      simpa [U, Slice.whisker] using e'
  have e₅ := value_eq_of_related hj hI ht hcupq hU hH hT sc sU sH sr' hrel hends hpI
  have adm₂ : IsAdmissible red' I (blockWord (Generator.coupon f) ++ rest') := by
    rw [hblock]
    have sW : IsSeparated red' ([(⟨[], .cup q, []⟩ : Sl C)] ++ (U ++ rest')) :=
      isSeparated_append.2 ⟨sc, isSeparated_append.2 ⟨sU, sr'⟩⟩
    obtain ⟨z, hz, he⟩ := exists_mem_ends_of_mem (red := red')
      (W := ([(⟨[], .cup q, []⟩ : Sl C)] ++ (U ++ rest'))) (hcupq.append (hU.append hT))
      List.mem_cons_self (a := q) (by simp [Slice.tgt, Generator.tgt]) hp'
    exact ⟨by simpa using sW, z, by simpa using hz, he ▸ hpI⟩
  have e₆ := (value_eq_of_equivalent (α := α) (red := red') hj hI ht eq₂).2
    (by simpa [← hmoved] using adm₂)
  simp only [← hmoved, hblock, List.cons_append, List.nil_append] at e₆ e₅
  refine Eq.trans ?_ e₆
  refine Eq.trans ?_ e₅.symm
  simp only [rest']

end Lyubashenko.Bichrome

end
