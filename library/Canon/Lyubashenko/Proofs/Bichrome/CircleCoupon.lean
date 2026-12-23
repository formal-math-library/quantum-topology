import Canon.Lyubashenko.Proofs.Bichrome.CircleValue
import Canon.Lyubashenko.Proofs.Bichrome.CouponLinear
import Canon.Lyubashenko.Proofs.Bichrome.Moves

/-!
# An unframed red circle round a blue bundle as a coupon

Where a blue bundle is encircled by a red circle without curls, the value is that of the word with a
coupon on the bundle: the form of the circle at the element put in.  The value is linear in a
coupon, and a coupon of a composite through no points is two coupons.

## Main results

* `Lyubashenko.Bichrome.value_circle`: the circle is a coupon.
* `Lyubashenko.Bichrome.exists_linearMap_value_coupon`: linearity in a coupon.
* `Lyubashenko.Bichrome.value_coupon_comp`: a composite is two coupons.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein.RibbonLevel Generator

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Lists

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The circle above its minimum. -/
abbrev plainTail (o : Bool) (s : List (TangleEnd κ)) (c : κ) (r : List (TangleEnd κ)) :
    List (Slice κ Coupon) :=
  (circlePassages o s c).map (Slice.whisker · [] r) ++ [⟨s, .cap (c, true), r⟩]

theorem circleWord_whisker (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    (circleWord (Coupon := Coupon) o s c).map (Slice.whisker · [] r) =
      ⟨s, .cup (c, true), r⟩ :: plainTail o s c r := by
  simp [circleWord, plainTail, Slice.whisker]

theorem map_liftNoCoupon_plainTail (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    (plainTail (Coupon := NoCoupon κ) o s c r).map (Slice.liftNoCoupon (Coupon := Coupon)) =
      plainTail o s c r := by
  simp only [plainTail, circlePassages, List.map_append, map_liftNoCoupon_whisker,
    map_liftNoCoupon_braidWord]
  rfl

theorem cupFree_plainTail (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) : CupFree (plainTail o s c r) :=
  (((cupFree_braidWord _ _ _).map_whisker _ _).append
    ((cupFree_braidWord _ _ _).map_whisker _ _) |>.map_whisker _ _).append (by simp [CupFree])

theorem isPath_plainTail (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    IsPath (Coupon := Coupon) (s ++ (c, true) :: (c, false) :: r) (plainTail o s c r) (s ++ r) := by
  refine IsPath.append (t := s ++ (c, true) :: (c, false) :: r)
    (by simpa using (isPath_circlePassages o s c).whisker [] r) ?_
  simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

theorem evs_plainTail_congr (o : Bool) {s s' r r' : List (TangleEnd κ)}
    (hs : s.length = s'.length) (c c' : κ) :
    evs (plainTail o s c r) = evs (plainTail o s' c' r') := by
  simp only [plainTail, circlePassages, List.map_append, evs_append, evs_map_whisker_right]
  rw [evs_braidWord_congr o hs (t := [(c, true)]) (t' := [(c', true)]) rfl,
    evs_braidWord_congr o (s := [(c, true)]) (s' := [(c', true)]) rfl hs]
  simp [evs, evOf, hs]

theorem isSeparated_circleWord (red : κ → Prop) (o : Bool) (s : List (TangleEnd κ)) (c : κ)
    (r : List (TangleEnd κ)) :
    IsSeparated red ((circleWord (Coupon := Coupon) o s c).map (Slice.whisker · [] r)) := by
  have e : (⟨s, .cup (c, true), r⟩ :: plainTail o s c r : List (Slice κ Coupon)) =
      (⟨s, .cup (c, true), r⟩ :: plainTail o s c r).map Slice.liftNoCoupon := by
    rw [List.map_cons, map_liftNoCoupon_plainTail]
    rfl
  rw [circleWord_whisker, e]
  exact isSeparated_map_liftNoCoupon red _

end Lists

section Circle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {F : C}

/-- A form that restricts on a leg to the two passages of a strand is, as a coupon on the leg, the
circle without curls above its minimum. -/
theorem same_plainTail_leg {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (o : Bool) (s : List (TangleEnd C))
    {X : C} {Φ : lineObj s ⊗ F ⟶ lineObj s}
    (hΦ : lineObj s ◁ ((twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X) ≫ Φ =
      (α_ (lineObj s) X (Xᘁ : C)).inv ≫
        (overUnder (lineObj s) X o ≫ overUnder X (lineObj s) o) ▷ (Xᘁ : C) ≫
        (α_ (lineObj s) X (Xᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation X ≫
          (ρ_ (lineObj s)).hom) :
    Same [legS j s [] true X, (⟨[], .coupon (formBox s Φ), []⟩ : Sl C)]
      (plainTail o s X []) := by
  let D : SlicedTangle C (Box C) (s ++ [(X, true)]) (s ++ [(X, true)]) :=
    (⟨braidWord o s [(X, true)], isPath_braidWord o s [(X, true)]⟩ :
      SlicedTangle C (Box C) _ _).comp ⟨braidWord o [(X, true)] s, isPath_braidWord o [(X, true)] s⟩
  have hD : D.eval id boxMap = (endsSnocIso id s (X, true)).hom ≫
      (overUnder (lineObj s) X o ≫ overUnder X (lineObj s) o) ≫
        (endsSnocIso id s (X, true)).inv := by
    rw [eval_comp, eval_crossingDiagram, eval_crossingDiagram,
      ← cancel_epi (endsSnocIso id s (X, true)).inv, Iso.inv_hom_id_assoc,
      ← cancel_mono (endsSnocIso id s (X, true)).hom]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))).symm)
    refine Eq.trans ?_ (overUnder_singleton (lineObj s) X o)
    exact cancel_conjugation (tensorListAppendIso (endObject id) s [(X, true)])
      (tensorListAppendIso (endObject id) [(X, true)] s)
      (whiskerLeftIso (lineObj s) (ρ_ X)) _ _
  have h := same_form_leg s D hD hΦ
  simpa [D, SlicedTangle.comp, plainTail, circlePassages, Slice.whisker, Function.comp_def]
    using h

/-- A form at the element put in, as a coupon on the bundle. -/
theorem same_form_point {α : 𝟙_ C ⟶ F} (s : List (TangleEnd C))
    {Φ : lineObj s ⊗ F ⟶ lineObj s} {L : lineObj s ⟶ lineObj s}
    (hα : lineObj s ◁ α ≫ Φ = (ρ_ (lineObj s)).hom ≫ L) :
    Same [pointS s [] α, (⟨[], .coupon (formBox s Φ), []⟩ : Sl C)]
      [(⟨[], .coupon (L : Box C s s), []⟩ : Sl C)] := by
  let p : Box C [] [(F, true)] := α ≫ (ρ_ F).inv
  let D₁ : SlicedTangle C (Box C) s s :=
    (((couponDiagram p).whiskerLeft s).copy (List.append_nil s) rfl).comp
      (couponDiagram (formBox s Φ))
  let D₂ : SlicedTangle C (Box C) s s := couponDiagram (L : Box C s s)
  have h₁ : D₁.slices = [pointS s [] α, ⟨[], .coupon (formBox s Φ), []⟩] := by
    simp [D₁, p, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft, ofGenerator,
      pointS, Slice.whisker]
  have h₂ : D₂.slices = [(⟨[], .coupon (L : Box C s s), []⟩ : Sl C)] := by
    simp [D₂, ofGenerator]
  refine ⟨s, s, h₁ ▸ D₁.isPath, h₂ ▸ D₂.isPath, ?_⟩
  refine (evalPath_heq_eq id boxMap h₁ D₁.isPath).trans
    (Eq.trans ?_ (evalPath_heq_eq id boxMap h₂ D₂.isPath).symm)
  show D₁.eval id boxMap = D₂.eval id boxMap
  refine ((eval_comp id boxMap _ _).trans (congrArg₂ (· ≫ ·)
    ((eval_copy id boxMap _ _ _).trans (congrArg
      (fun f => eqToHom _ ≫ f ≫ eqToHom _)
      ((eval_whiskerLeft id boxMap s _).trans (congrArg (padLeft id s)
        (eval_couponDiagram id boxMap p)))))
    (eval_couponDiagram id boxMap (formBox s Φ)))).trans
      (Eq.trans ?_ (eval_couponDiagram id boxMap (L : Box C s s)).symm)
  simp only [p, boxMap, padLeft, formBox, endsSnocIso]
  have hn : (tensorListAppendIso (endObject id) s []).hom =
      eqToHom (congrArg lineObj (List.append_nil s)) ≫ (ρ_ (lineObj s)).inv := by
    rw [tensorListAppendIso_nil_right]
  simp [hn, endObject, tensorListSingletonIso]
  erw [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  simp
  erw [hα]
  simp

variable [HasZeroMorphisms C] {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

/-- The circle above its minimum reads as that circle in any colours. -/
theorem readsAs_plainTail (o : Bool) (c X : C) {s r s' r' : List (TangleEnd C)}
    (hs : s'.length = s.length) :
    ReadsAs j α red (plainTail o s c r) (s' ++ (X, true) :: (X, false) :: r')
      (plainTail o s' X r') (s' ++ r') := by
  have h := readsAs_cupFree (j := j) (α := α) (red := red)
    (cupFree_plainTail o s c r) (cupFree_plainTail o s' X r')
    (evs_plainTail_congr o hs.symm c X) (isPath_plainTail o s' X r')
  rwa [map_liftNoCoupon_plainTail, map_liftNoCoupon_plainTail] at h

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem nf_plainTail (o : Bool) (c : C) (s r : List (TangleEnd C)) :
    nf red (plainTail (Coupon := Box C) o s c r) = ⟨[], [], plainTail o s c r⟩ := by
  rw [← map_liftNoCoupon_plainTail,
    nf_lift fun z hz a ha => absurd ha (cupFree_plainTail o s c r z hz a)]

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The circle closes on itself. -/
theorem mate_plainTail (o : Bool) {c : C} (hc : red c) {Z : C} (hZ : ¬ red Z)
    {s r R : List (TangleEnd C)} {g : List Ev} (hg : Valid g ((s ++ r ++ R).map Prod.snd)) :
    mate (evs (plainTail (Coupon := NoCoupon C) o s c r) ++ g) s.length = s.length + 1 := by
  let zl : List (TangleEnd C) → List (TangleEnd C) := fun l => l.map fun a => (Z, a.2)
  have hg' : Valid g ((zl s ++ (zl r ++ zl R)).map Prod.snd) := by
    simpa [zl, Function.comp_def] using hg
  have hp : IsPath (zl s ++ (c, true) :: (c, false) :: (zl r ++ zl R))
      (plainTail (Coupon := NoCoupon C) o (zl s) c (zl r ++ zl R)) (zl s ++ (zl r ++ zl R)) :=
    isPath_plainTail o (zl s) c _
  rw [evs_plainTail_congr o (s' := zl s) (r' := zl r ++ zl R) (by simp [zl]) c c]
  have h := mate_eq_succ_of_fit (valid_evs_append hp hg')
    ((fit_cupFree_iff g hp (cupFree_plainTail _ _ _ _)).2 (fit_of_forall_eq hg' (z := Z) ?_))
    fun b hb e => hZ ?_
  · simpa [zl] using h
  · simp only [zl, List.mem_append, List.mem_map]
    rintro a (⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) <;> rfl
  · simp only [zl, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
      exact (show Z = c from e).symm ▸ hc

omit [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- Colours fit below the circle as they fit above. -/
theorem fit_circle (o : Bool) {c Z : C} (hc : red c) (hZ : ¬ red Z)
    {s r s' r' R : List (TangleEnd C)} {g : List Ev} (hs : Recoloured red s s')
    (hr : Recoloured red r r') (hg : Valid g ((s' ++ r' ++ R).map Prod.snd)) :
    Fit (mate (.cup s.length true ::
        (evs (plainTail (Coupon := NoCoupon C) o s c r) ++ g))) (s' ++ r' ++ R) ↔
      Fit (mate g) (s' ++ r' ++ R) := by
  have hm := mate_plainTail o hc hZ (s := s) (r := r) (R := R) (g := g)
    (by simpa [hs.map_snd, hr.map_snd] using hg)
  rw [evs_plainTail_congr o (s' := s') (r' := r' ++ R) hs.length_eq.symm c c] at hm ⊢
  rw [List.append_assoc] at hg ⊢
  rw [← hs.length_eq] at hm ⊢
  have hp : IsPath (s' ++ (c, true) :: (c, false) :: (r' ++ R))
      (plainTail (Coupon := NoCoupon C) o s' c (r' ++ R)) (s' ++ (r' ++ R)) :=
    isPath_plainTail o s' c _
  have hf := fit_cupFree_iff g hp (cupFree_plainTail _ _ _ _)
  have hins : insert2 (s' ++ (r' ++ R)) s'.length (c, true) (c, !true) =
      s' ++ (c, true) :: (c, false) :: (r' ++ R) := by
    rw [insert2_append]
    simp
  have hv := valid_evs_append hp hg
  rw [← hins] at hv hf
  have hi : s'.length ≤ (s' ++ (r' ++ R)).length := by simp
  refine ⟨fun h => hf.1 (h.insert2_close true c hi hm ?_), fun h => fit_cup hi hv (hf.2 h)⟩
  simpa [insert2, List.map_take, List.map_drop] using hv

variable (j α) in
/-- The circle is the element put in, read through a form that restricts to the circles. -/
theorem zv_circle (hj : IsRightDualCoend F j) (o : Bool) {c Z : C} (hc : red c)
    (hZ : ¬ red Z) {s r r' R : List (TangleEnd C)} {g : List Ev}
    (hr : Recoloured red r r') (hg : Valid g ((s ++ r' ++ R).map Prod.snd))
    (hf : Fit (mate g) (s ++ r' ++ R)) {Φ : lineObj s ⊗ F ⟶ lineObj s}
    (hΦ : ∀ U : C, lineObj s ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
      (α_ (lineObj s) U (Uᘁ : C)).inv ≫
        (overUnder (lineObj s) U o ≫ overUnder U (lineObj s) o) ▷ (Uᘁ : C) ≫
        (α_ (lineObj s) U (Uᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation U ≫
          (ρ_ (lineObj s)).hom) :
    zv j α (.cup s.length true :: (evs (plainTail (Coupon := NoCoupon C) o s c r) ++ g))
        (s ++ r' ++ R) =
      pullW ([pointS s [] α, ⟨[], .coupon (formBox s Φ), []⟩].map
        (Slice.whisker · [] (r' ++ R))) (zv j α g) (s ++ r' ++ R) := by
  have hm := mate_plainTail o hc hZ (s := s) (r := r) (R := R) (g := g)
    (by simpa [hr.map_snd] using hg)
  refine eq_of_line_eq (List.append_assoc s r' R) ?_
  rw [zv_cup_close hj _ true s (r' ++ R) hm
    (H := pullW [⟨[], .coupon (formBox s Φ), r' ++ R⟩] (zv j α g)) ?_]
  · simp [pointS, Slice.whisker, formBox]
  intro X
  have h := readsAs_plainTail (j := j) (α := α) (red := red) o c X (r := r) (r' := r')
    (rfl : s.length = s.length)
  have e := h.value g R hg hf
  rw [nf_plainTail] at e
  simp only [List.map_nil, pullW_nil] at e
  refine Eq.symm ((eq_of_line_eq (show s ++ (pairLine true X X ++ (r' ++ R)) =
    s ++ (X, true) :: (X, false) :: r' ++ R by simp) e).trans ?_)
  have e' := pullW_eq_of_evalEq (same_plainTail_leg o s (hΦ X)) [] (r' ++ R)
    (L := s ++ (pairLine true X X ++ (r' ++ R))) (t := s ++ (r' ++ R)) (t' := s ++ (r' ++ R))
    (by simp [IsPath, legS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simpa [plainTail, circlePassages, Function.comp_def, Slice.whisker_whisker,
      Slice.whisker, List.append_assoc] using h.path.whisker [] R) (zv j α g)
  refine Eq.trans ?_ e'.symm |>.trans ?_
  · simp [plainTail, circlePassages, Function.comp_def, Slice.whisker, List.append_assoc]
  · simp [legS, Slice.whisker]

/-- The circle and the coupon are related below every upper part. -/
theorem related_circle (hj : IsRightDualCoend F j) (o : Bool) {c Z : C} (hc : red c)
    (hZ : ¬ red Z) {s r : List (TangleEnd C)} (hsb : ∀ a ∈ s, ¬ red a.1) {a : List (Sl C)}
    (ha : IsPath (s ++ r) a []) (sa : IsSeparated red a) {L : lineObj s ⟶ lineObj s}
    {Φ : lineObj s ⊗ F ⟶ lineObj s}
    (hΦ : ∀ U : C, lineObj s ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
      (α_ (lineObj s) U (Uᘁ : C)).inv ≫
        (overUnder (lineObj s) U o ≫ overUnder U (lineObj s) o) ▷ (Uᘁ : C) ≫
        (α_ (lineObj s) U (Uᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation U ≫
          (ρ_ (lineObj s)).hom)
    (hα : lineObj s ◁ α ≫ Φ = (ρ_ (lineObj s)).hom ≫ L) :
    Related j α red (s ++ r) (nf red a).ends
      (nf red ((circleWord o s c).map (Slice.whisker · [] r) ++ a)).ends
      (nf red ([(⟨[], .coupon (L : Box C s s), r⟩ : Sl C)] ++ a)).ends
      ((nf red ((circleWord o s c).map (Slice.whisker · [] r))).vec.map
        (Slice.whisker · [] (nf red a).ends))
      ((nf red [(⟨[], .coupon (L : Box C s s), r⟩ : Sl C)]).vec.map
        (Slice.whisker · [] (nf red a).ends))
      (nf red ((circleWord o s c).map (Slice.whisker · [] r) ++ a)).word
      (nf red ([(⟨[], .coupon (L : Box C s s), r⟩ : Sl C)] ++ a)).word := by
  set R := (nf red a).ends with hR
  set g := evs (nf red a).word with hg
  have hu₁ : IsPath (s ++ r) ((circleWord (Coupon := Box C) o s c).map (Slice.whisker · [] r))
      (s ++ r) := by
    simpa using (isPath_circleWord (Coupon := Box C) o s c).whisker [] r
  have n₁ : nf red ((circleWord o s c).map (Slice.whisker · [] r)) =
      (⟨[], [], ⟨s, .cup (c, true), r⟩ :: plainTail o s c r⟩ : Normal C (Box C)) := by
    rw [circleWord_whisker, nf, nf_plainTail,
      low_of_keep (x := (⟨s, .cup (c, true), r⟩ : Sl C)) (g := .cup (c, true)) (by simp [keep, hc])]
    simp [Normal.below]
  have hu₂ : IsPath (s ++ r) [(⟨[], .coupon (L : Box C s s), r⟩ : Sl C)] (s ++ r) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have su : ∀ r' : List (TangleEnd C),
      IsSeparated red [(⟨[], .coupon (L : Box C s s), r'⟩ : Sl C)] := fun r' =>
    isSeparated_coupon _ fun a ha => (List.mem_append.1 ha).elim (hsb a) (hsb a)
  refine ⟨isUpper_nf hu₁ ha (isSeparated_circleWord red o s c r) sa,
    isUpper_nf hu₂ ha (su r) sa, fun M hM => ?_, fun M hM hf => ?_⟩
  all_goals
    obtain ⟨s', r', rfl, hs, hr⟩ := Recoloured.of_append hM
    obtain rfl := hs.eq_of_blue hsb
    have hgv : Valid g ((s' ++ r' ++ R).map Prod.snd) := by
      have := valid_evs (reads_nf ha sa).word
      simpa [hr.map_snd] using this
    obtain ⟨n1, n2, n3⟩ := nf_whisker_congr red (l := []) (l' := []) (r := r) (r' := r') rfl
      hr.length_eq.symm [(⟨[], .coupon (L : Box C s' s'), []⟩ : Sl C)]
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.nil_append] at n1 n2 n3
    have h₂ := readsAs_of_no_red_cup (j := j) (α := α) (red := red)
      (W := [(⟨[], .coupon (L : Box C s' s'), r⟩ : Sl C)])
      (V := [(⟨[], .coupon (L : Box C s' s'), r'⟩ : Sl C)]) (L := s' ++ r') (T := s' ++ r')
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) (su r')
      (fun x hx a => by simp [List.mem_singleton.1 hx, keep]) n1 n2 n3
    have e₁ : evs (nf red ((circleWord o s' c).map (Slice.whisker · [] r) ++ a)).word =
        .cup s'.length true :: (evs (plainTail (Coupon := NoCoupon C) o s' c r) ++ g) := by
      rw [nf_append, n₁, Normal.below, evs_append, evs_map_whisker_right]
      rfl
    have e₁' : (nf red ((circleWord o s' c).map (Slice.whisker · [] r) ++ a)).ends = R := by
      rw [nf_append, n₁]
      simp [Normal.below, R]
    have e₂ : evs (nf red ([(⟨[], .coupon (L : Box C s' s'), r⟩ : Sl C)] ++ a)).word =
        evs (nf red [(⟨[], .coupon (L : Box C s' s'), r⟩ : Sl C)]).word ++ g := by
      rw [nf_append]
      simp only [Normal.below, evs_append, evs_map_whisker_right, g]
    have e₂' : (nf red ([(⟨[], .coupon (L : Box C s' s'), r⟩ : Sl C)] ++ a)).ends =
        (nf red [(⟨[], .coupon (L : Box C s' s'), r⟩ : Sl C)]).ends ++ R := by
      rw [nf_append]
      rfl
  · rw [e₁, e₁', fit_circle o hc hZ (Recoloured.refl _) hr hgv]
    rw [e₂, e₂']
    exact (h₂.fit g R hgv).symm
  · rw [e₁, e₁', fit_circle o hc hZ (Recoloured.refl _) hr hgv] at hf
    rw [e₁, n₁]
    simp only [List.map_nil, pullW_nil]
    refine (zv_circle j α hj o hc hZ hr hgv hf hΦ).trans ?_
    refine Eq.trans ?_ ((h₂.value g R hgv hf).symm.trans ?_)
    · have e := pullW_eq_of_evalEq (same_form_point s' hα) [] (r' ++ R)
        (L := s' ++ (r' ++ R)) (t := s' ++ (r' ++ R)) (t' := s' ++ (r' ++ R))
        (by simp [IsPath, pointS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt])
        (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
        (zv j α g)
      refine (eq_of_line_eq (List.append_assoc s' r' R) e).trans ?_
      simp [Slice.whisker]
    · rw [e₂]
      simp [Function.comp_def, Slice.whisker_whisker]

/-- A coupon of a composite through no points and two coupons are related below every upper
part. -/
theorem related_coupon_comp {l s r t : List (TangleEnd C)} (hst : ∀ a ∈ s ++ t, ¬ red a.1)
    {a : List (Sl C)} (ha : IsPath (l ++ (t ++ r)) a []) (sa : IsSeparated red a)
    (f : Box C s []) (g : Box C [] t) :
    Related j α red (l ++ (s ++ r)) (nf red a).ends
      (nf red ([(⟨l, .coupon (f ≫ g : Box C s t), r⟩ : Sl C)] ++ a)).ends
      (nf red ([(⟨l, .coupon f, r⟩ : Sl C), ⟨l, .coupon g, r⟩] ++ a)).ends
      ((nf red [(⟨l, .coupon (f ≫ g : Box C s t), r⟩ : Sl C)]).vec.map
        (Slice.whisker · [] (nf red a).ends))
      ((nf red [(⟨l, .coupon f, r⟩ : Sl C), ⟨l, .coupon g, r⟩]).vec.map
        (Slice.whisker · [] (nf red a).ends))
      (nf red ([(⟨l, .coupon (f ≫ g : Box C s t), r⟩ : Sl C)] ++ a)).word
      (nf red ([(⟨l, .coupon f, r⟩ : Sl C), ⟨l, .coupon g, r⟩] ++ a)).word := by
  have hs : IsSeparated red [(⟨l, .coupon f, r⟩ : Sl C)] :=
    isSeparated_coupon f fun x hx => hst x (List.mem_append_left t (by simpa using hx))
  have ht : IsSeparated red [(⟨l, .coupon g, r⟩ : Sl C)] :=
    isSeparated_coupon g fun x hx => hst x (List.mem_append_right s (by simpa using hx))
  refine related_of_alike (T := l ++ (t ++ r))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ha
    (isSeparated_coupon _ hst)
    (isSeparated_append.2 ⟨hs, ht⟩ : IsSeparated red ([_] ++ [_])) sa fun M hM => ?_
  obtain ⟨l', q, rfl, hl, hq⟩ := hM.of_append
  obtain ⟨s', r', rfl, hs', hr⟩ := hq.of_append
  obtain rfl := hs'.eq_of_blue fun x hx => hst x (List.mem_append_left t hx)
  refine ⟨l' ++ (t ++ r'), [(⟨l', .coupon (f ≫ g : Box C s' t), r'⟩ : Sl C)],
    [(⟨l', .coupon f, r'⟩ : Sl C), ⟨l', .coupon g, r'⟩], ?_, ?_,
    by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt],
    by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt], fun R K => ?_⟩
  · exact .cons (.lowered rfl hl.length_eq.symm hr.length_eq.symm) .nil
  · exact .cons (.lowered rfl hl.length_eq.symm hr.length_eq.symm)
      (.cons (.lowered rfl hl.length_eq.symm hr.length_eq.symm) .nil)
  · have e : Same [(⟨[], .coupon (f ≫ g : Box C s' t), []⟩ : Sl C)]
        [(⟨[], .coupon f, []⟩ : Sl C), ⟨[], .coupon g, []⟩] := by
      let D₁ : SlicedTangle C (Box C) s' t := couponDiagram (f ≫ g : Box C s' t)
      let D₂ : SlicedTangle C (Box C) s' t := (couponDiagram f).comp (couponDiagram g)
      have h₁ : D₁.slices = [(⟨[], .coupon (f ≫ g : Box C s' t), []⟩ : Sl C)] := by
        simp [D₁, ofGenerator]
      have h₂ : D₂.slices = [(⟨[], .coupon f, []⟩ : Sl C), ⟨[], .coupon g, []⟩] := by
        simp [D₂, SlicedTangle.comp, ofGenerator]
      refine ⟨s', t, h₁ ▸ D₁.isPath, h₂ ▸ D₂.isPath, ?_⟩
      refine (evalPath_heq_eq id boxMap h₁ D₁.isPath).trans
        (Eq.trans ?_ (evalPath_heq_eq id boxMap h₂ D₂.isPath).symm)
      show D₁.eval id boxMap = D₂.eval id boxMap
      rw [eval_comp, eval_couponDiagram, eval_couponDiagram, eval_couponDiagram]
      rfl
    have e' := pullW_eq_of_evalEq e l' (r' ++ R) (L := l' ++ (s' ++ r') ++ R)
      (t := l' ++ (t ++ r') ++ R) (t' := l' ++ (t ++ r') ++ R)
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) K
    simpa [Slice.whisker] using e'

end Circle

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I)
  (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)

include hI
variable (hj : IsRightDualCoend F j)
  (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f))

include hj ht

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **A red circle round a blue bundle is a coupon.** -/
theorem value_circle (o : Bool) {c : C} (hc : red c) {s r : List (TangleEnd C)}
    (hsb : ∀ a ∈ s, ¬ red a.1) {L : lineObj s ⟶ lineObj s} {Φ : lineObj s ⊗ F ⟶ lineObj s}
    (hΦ : ∀ U : C, lineObj s ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
      (α_ (lineObj s) U (Uᘁ : C)).inv ≫
        (overUnder (lineObj s) U o ≫ overUnder U (lineObj s) o) ▷ (Uᘁ : C) ≫
        (α_ (lineObj s) U (Uᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation U ≫
          (ρ_ (lineObj s)).hom)
    (hα : lineObj s ◁ α ≫ Φ = (ρ_ (lineObj s)).hom ≫ L)
    {b a : List (Sl C)} (hb : IsPath [] b (s ++ r))
    (ha : IsPath (s ++ r) a []) (sb : IsSeparated red b) (sa : IsSeparated red a)
    {z : TangleEnd C} (hz : z ∈ (nf red b).ends ++ (nf red a).ends) (hzI : I z.1) :
    value j α red (fun P f => t P f)
        (b ++ ((circleWord o s c).map (Slice.whisker · [] r) ++ a)) =
      value j α red (fun P f => t P f)
        (b ++ (⟨[], .coupon (L : Box C s s), r⟩ :: a)) := by
  have hZ : ¬ red z.1 := by
    rcases List.mem_append.1 hz with h | h
    exacts [(reads_nf hb sb).blue z h, (reads_nf ha sa).blue z h]
  exact value_eq_of_related hj hI ht hb
    (by simpa using (isPath_circleWord (Coupon := Box C) o s c).whisker [] r)
    (u₂ := [(⟨[], .coupon (L : Box C s s), r⟩ : Sl C)])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ha sb
    (isSeparated_circleWord red o s c r)
    (isSeparated_coupon _ fun x hx => (List.mem_append.1 hx).elim (hsb x) (hsb x)) sa
    (related_circle hj o hc hZ hsb ha sa hΦ hα) hz hzI

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A coupon of a composite through no points has the value of two coupons. -/
theorem value_coupon_comp {l s r u : List (TangleEnd C)} (hsu : ∀ a ∈ s ++ u, ¬ red a.1)
    (f : Box C s []) (g : Box C [] u) {b a : List (Sl C)} (hb : IsPath [] b (l ++ (s ++ r)))
    (ha : IsPath (l ++ (u ++ r)) a []) (sb : IsSeparated red b) (sa : IsSeparated red a)
    {z : TangleEnd C} (hz : z ∈ (nf red b).ends ++ (nf red a).ends) (hzI : I z.1) :
    value j α red (fun P f => t P f) (b ++ (⟨l, .coupon (f ≫ g : Box C s u), r⟩ :: a)) =
      value j α red (fun P f => t P f) (b ++ (⟨l, .coupon f, r⟩ :: ⟨l, .coupon g, r⟩ :: a)) :=
  value_eq_of_related hj hI ht hb (u₁ := [(⟨l, .coupon (f ≫ g : Box C s u), r⟩ : Sl C)])
    (u₂ := [(⟨l, .coupon f, r⟩ : Sl C), ⟨l, .coupon g, r⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) ha sb
    (isSeparated_coupon _ hsu)
    (isSeparated_append.2 ⟨isSeparated_coupon f fun x hx => hsu x (List.mem_append_left u
        (by simpa using hx)),
      isSeparated_coupon g fun x hx => hsu x (List.mem_append_right s (by simpa using hx))⟩ :
      IsSeparated red ([_] ++ [_]))
    sa (related_coupon_comp hsu ha sa f g) hz hzI

end Value

end Lyubashenko.Bichrome
