import Canon.Lyubashenko.Proofs.Contraction.MergeLine
import Canon.Lyubashenko.Proofs.Contraction.LinkValue

/-!
# The contraction of a doubled diagram

When no arc of the doubled strands closes on itself, the contraction of a diagram with doubled
upward strands is the contraction of the diagram after the merging of the bottom line, with the
product colour on the doubled strands.

## Main results

* `Lyubashenko.Contraction.zv_double`: the contraction of a doubled word.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A coloured slice that does not close an arc reads as the same slice. -/
theorem zv_evs_slice (x : Slice C (NoCoupon C)) {v : List (Slice C (NoCoupon C))}
    (h : IsPath x.tgt v [])
    (hc : ∀ a, x.gen = .cup a → mate (evs v) x.left.length ≠ x.left.length + 1) :
    zv j α (evs (x :: v)) x.src =
      pullW [x.colourStrands (Coupon := Box C) _root_.id] (zv j α (evs v)) x.src := by
  obtain ⟨l, g, r⟩ := x
  have e : ∀ t : List (TangleEnd C), t.map (Prod.map _root_.id _root_.id) = t := fun t => by simp
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o =>
    simpa [evs, evOf, Slice.colourStrands, Generator.colourStrands, Slice.src, Generator.src, e]
      using zv_cross_read (j := j) (α := α) (evs v) o (l := l) (r := r) (a := a) (b := b) rfl rfl
  | cap a =>
    simpa [evs, evOf, Slice.colourStrands, Generator.colourStrands, Slice.src, Generator.src, e]
      using zv_cap_read (j := j) (α := α) (evs v) (l := l) (r := r) (a := a) (b := a.flip) rfl rfl
  | cup a =>
    have hc' := hc a rfl
    have hf := fit_evs h l.length (by simp [Slice.tgt, Generator.tgt])
    have hne := (valid_evs h).mate.ne (n := l.length) (by simp [Slice.tgt, Generator.tgt])
    simp only [Slice.tgt, Generator.tgt] at hf
    rw [show l ++ ([a, a.flip] ++ r) = insert2 (l ++ r) l.length a a.flip from
      (insert2_append l r a a.flip).symm, ← ins2_del2 hne hc', getElem?_insert2 (by simp),
      getElem?_insert2_left (by simp)] at hf
    have hcol : joinColour (evs v) (l ++ r) l.length = a.1 := by
      obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.1 hf
      simp [joinColour, endAt, List.getD_eq_getElem?_getD, hb, hb']
    simpa [evs, evOf, Slice.colourStrands, Generator.colourStrands, Slice.src, Generator.src, e]
      using zv_cup_read (j := j) (α := α) (evs v) a.2 (l := l) (r := r) rfl rfl hc' hcol

/-- A coloured word none of whose minima closes an arc reads as the same word. -/
theorem zv_evs_read : ∀ (u : List (Slice C (NoCoupon C))) {L L' : List (TangleEnd C)}
    {v : List (Slice C (NoCoupon C))}, IsPath L u L' → IsPath L' v [] →
    (∀ u₁ x u₂, u = u₁ ++ x :: u₂ → ∀ a, x.gen = .cup a →
      mate (evs (u₂ ++ v)) x.left.length ≠ x.left.length + 1) →
    zv j α (evs u ++ evs v) L =
      pullW (u.map (Slice.colourStrands (Coupon := Box C) _root_.id)) (zv j α (evs v)) L
  | [], _, _, _, _, _, _ => rfl
  | x :: u, _, _, v, ⟨rfl, hu⟩, hv, hJ => by
    have ih := zv_evs_read u hu hv fun u₁ y u₂ e =>
      hJ (x :: u₁) y u₂ (by rw [e]; rfl)
    rw [← evs_append] at ih ⊢
    refine (zv_evs_slice x (hu.append hv) (hJ [] x u rfl)).trans ?_
    rw [List.map_cons]
    refine pullW_congr (w := [_]) (t := x.tgt) ⟨by simp [Slice.src_colourStrands], ?_⟩ ih
    simp [IsPath, Slice.tgt_colourStrands]

variable (A U : C)

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- The coupon-free doubled slice is the doubled generator between the doubled sides. -/
theorem colourStrands_doubleSlice : ∀ x : Slice (PUnit.{u + 1} ⊕ C) (NoCoupon _),
    (doubleSlice (fun _ => A) (fun _ => U) x).map
        (Slice.colourStrands (Coupon := Box C) _root_.id) =
      (bundleGen A U x.gen).map
        (Slice.whisker · (bundleLine A U x.left) (bundleLine A U x.right))
  | ⟨_, .crossing a b _, _⟩ => by
    obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;>
      simp [doubleSlice, bundleGen, bundleLine, doubleEnd, braidWord, passRight,
        Slice.colourStrands, Generator.colourStrands, Slice.whisker]
  | ⟨_, .cup a, _⟩ => by
    obtain ⟨_ | _, _ | _⟩ := a <;>
      simp [doubleSlice, bundleGen, bundleLine, doubleEnd, cupsWord,
        Slice.colourStrands, Generator.colourStrands, Slice.whisker, TangleEnd.flip]
  | ⟨_, .cap a, _⟩ => by
    obtain ⟨_ | _, _ | _⟩ := a <;>
      simp [doubleSlice, bundleGen, bundleLine, doubleEnd, capsWord,
        Slice.colourStrands, Generator.colourStrands, Slice.whisker, TangleEnd.flip]
  | ⟨_, .coupon box, _⟩ => nomatch box

/-- The colours of a line are forgotten, the doubled strands kept. -/
abbrev markOnly : PUnit.{u + 1} ⊕ C → PUnit.{u + 1} ⊕ PUnit.{u + 1} :=
  Sum.map _root_.id fun _ => PUnit.unit

/-- No minimum of a doubled strand closes an arc. -/
def Joins {δ κ : Type u} (w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))) : Prop :=
  ∀ u l a r v, w = u ++ ⟨l, .cup a, r⟩ :: v → a.1.isLeft →
    mate (evs v) l.length ≠ l.length + 1

theorem Joins.tail {δ κ : Type u} {x : Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ))}
    {w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))} (h : Joins (x :: w)) : Joins w :=
  fun u l a r v e => h (x :: u) l a r v (by rw [e]; rfl)

/-- A coupon that is the identity changes nothing. -/
theorem pullW_coupon_id (l r s : List (TangleEnd C)) (K : Val C) :
    pullW [⟨l, .coupon (show Box C s s from 𝟙 _), r⟩] K (l ++ (s ++ r)) = K (l ++ (s ++ r)) := by
  refine (pullW_singleton_src (⟨l, .coupon (show Box C s s from 𝟙 _), r⟩ : Sl C) K).trans ?_
  simp [Slice.eval, padEnds, Generator.eval, boxMap, Slice.tgt, Generator.src, Generator.tgt]
  exact Category.id_comp _

/-- The contraction of a doubled word is the contraction of the word, merged. -/
theorem zv_double (hj : IsRightDualCoend F j) :
    ∀ {w : List (Slice (PUnit.{u + 1} ⊕ PUnit.{u + 1}) (NoCoupon _))}
      {S : List (TangleEnd (PUnit.{u + 1} ⊕ PUnit.{u + 1}))}, IsPath S w [] →
      (∀ x ∈ w, IsUpward x.gen) → Joins w →
      ∀ {R : List (TangleEnd (PUnit.{u + 1} ⊕ C))}, R.map (relabelEnd markOnly) = S →
        Fit (mate (evs w)) R →
        zv j α (evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit) w))
            (bundleLine A U R) =
          pullW (mergeLine A U R) (zv j α (evs w)) (bundleLine A U R)
  | [], _, h, _, _, R, hR, _ => by
    obtain rfl := h
    obtain rfl : R = [] := by simpa using hR
    rfl
  | x :: w, S, h, hup, hJ, R, hR, hf => by
    obtain ⟨w', hp, hw'⟩ := exists_relabel markOnly (σ := Sum.map _root_.id fun _ => A)
      (fun x => by rcases x with _ | _ <;> rfl) h hR hf
    obtain ⟨x', v', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hw'
    obtain ⟨rfl, hp'⟩ := hp
    have hv' : evs (v'.map (Slice.colourStrands (Coupon := NoCoupon _) (markOnly (C := C)))) =
        evs v' := evs_colourStrands _ _
    have hd : ∀ t : List (Slice (PUnit.{u + 1} ⊕ C) (NoCoupon _)),
        evs (doubleWord (fun _ => PUnit.unit) (fun _ => PUnit.unit)
          (t.map (Slice.colourStrands (Coupon := NoCoupon _) (markOnly (C := C))))) =
        evs (doubleWord (fun _ => A) (fun _ => U) t) :=
      evs_doubleWord_map (fun _ => A) (fun _ => U) _ _ (fun _ => rfl) (fun _ => rfl)
    have ih : ∀ {R' : List (TangleEnd (PUnit.{u + 1} ⊕ C))},
        R'.map (relabelEnd markOnly) = x'.tgt.map (relabelEnd markOnly) →
        Fit (mate (evs v')) R' →
        zv j α (evs (doubleWord (fun _ => A) (fun _ => U) v')) (bundleLine A U R') =
          pullW (mergeLine A U R') (zv j α (evs v')) (bundleLine A U R') := fun {R'} e e' => by
      have := zv_double hj h.2 (fun y hy => hup y (List.mem_cons_of_mem _ hy)) hJ.tail
        (R := R') (e.trans (Slice.tgt_colourStrands _ _).symm) (hv'.symm ▸ e')
      rwa [hd, hv'] at this
    rw [← List.map_cons, evs_colourStrands, hd, doubleWord_cons, evs_append]
    have hg : IsUpward x'.gen := by
      have := hup _ List.mem_cons_self
      obtain ⟨l, g, r⟩ := x'
      cases g with
      | coupon box => exact nomatch box
      | _ => simpa [Slice.colourStrands, Generator.colourStrands, IsUpward] using this
    by_cases hclose : ∃ c, x'.gen = .cup (.inr c, true) ∧
        mate (evs v') x'.left.length = x'.left.length + 1
    · obtain ⟨c, hgen, hm⟩ := hclose
      obtain ⟨l, g, r⟩ := x'
      obtain rfl : g = .cup (.inr c, true) := hgen
      have hp₁ : IsPath (l ++ (Sum.inr c, true) :: (Sum.inr c, false) :: r) v' [] := hp'
      have hmd := (mate_doubleWord_eq_succ (fun _ => A) (fun _ => U) hp₁ rfl).2 hm
      have hu := isPath_mergeLine A U l
      have hr := isPath_mergeLine A U r
      have hwh : IsPath (((l ++ (Sum.inr c, true) :: (Sum.inr c, false) :: r).map
          (wholeEnd A U))) (v'.map (Slice.colourStrands (Coupon := NoCoupon C)
            (Sum.elim (fun _ => A ⊗ U) _root_.id))) [] :=
        IsPath.colourStrands _ hp₁
      obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := evs v')
        (l := l.map (wholeEnd A U)) (r := r.map (wholeEnd A U)) (d := true)
        (by simpa [evs_colourStrands, Function.comp_def] using valid_evs hwh) (by simpa using hm)
      have e₁ : evs (doubleSlice (fun _ => A) (fun _ => U)
          (⟨l, .cup (Sum.inr c, true), r⟩ : Slice (PUnit.{u + 1} ⊕ C) (NoCoupon _))) =
          [Ev.cup (bundleLine A U l).length true] := by
        simp [doubleSlice, doubleEnd, cupsWord, evs, evOf, Slice.whisker, bundleLine]
      have e₂ : bundleLine A U (Slice.src
          (⟨l, .cup (Sum.inr c, true), r⟩ : Slice (PUnit.{u + 1} ⊕ C) (NoCoupon _))) =
          bundleLine A U l ++ bundleLine A U r := by
        simp [Slice.src, Generator.src, bundleLine, doubleLine]
      rw [e₁, e₂, List.singleton_append, zv_cup_closeV _ _ hmd]
      refine (closeV_words hj hu hr true hH fun X => ?_).trans ?_
      · have hfX : Fit (mate (evs v')) (l ++ (Sum.inr X, true) :: (Sum.inr X, false) :: r) := by
          rw [← insert2_append]
          refine Fit.insert2_close (L := l ++ r) true _ (by simp) hm ?_ ?_
          · rw [List.map_append, show l.length = (l.map Prod.snd).length by simp, insert2_append]
            simpa using valid_evs hp₁
          · rw [← List.map_cons, evs_colourStrands] at hf
            exact hf
        have e := ih (R' := l ++ (Sum.inr X, true) :: (Sum.inr X, false) :: r)
          (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip]) hfX
        rw [show l ++ (Sum.inr X, true) :: (Sum.inr X, false) :: r =
          l ++ ([(Sum.inr X, true), (Sum.inr X, false)] ++ r) from rfl, mergeLine_append,
          mergeLine_append] at e
        have eb : bundleLine A U (l ++ ([(Sum.inr X, true), (Sum.inr X, false)] ++ r)) =
            bundleLine A U l ++ (pairLine true X X ++ bundleLine A U r) := by
          simp [bundleLine, doubleLine, doubleEnd]
        rw [eb] at e
        refine e.trans ?_
        simp only [List.map_map, pullW_append, mergeLine, List.map_cons,
          List.map_nil, Function.comp_def, Slice.whisker, bundleLine, doubleLine,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, doubleEnd, List.cons_append]
        refine pullW_congr (hu.whisker [] (pairLine true X X ++ bundleLine A U r)) ?_
        refine (pullW_coupon_id (l.map (wholeEnd A U)) ((X, false) :: bundleLine A U r)
          [(X, true)] _).trans ?_
        exact (eq_of_line_eq (show l.map (wholeEnd A U) ++
          ([(X, true)] ++ (X, false) :: bundleLine A U r) = (l.map (wholeEnd A U) ++ [(X, true)])
            ++ ([(X, false)] ++ bundleLine A U r) by simp)
          (pullW_coupon_id _ _ _ _)).trans (by simp [wholeEnd])
      · have p : IsPath (bundleLine A U l ++ bundleLine A U r)
            (mergeLine A U (l ++ r)) ((l ++ r).map (wholeEnd A U)) := by
          simpa [bundleLine, doubleLine, List.flatMap_append] using
            isPath_mergeLine A U (l ++ r)
        rw [show Slice.src (⟨l, .cup (Sum.inr c, true), r⟩ :
            Slice (PUnit.{u + 1} ⊕ C) (NoCoupon _)) = l ++ r from rfl]
        rw [mergeLine_append, pullW_append] at *
        refine pullW_congr (hu.whisker [] _) ?_
        refine pullW_congr (t := (l ++ r).map (wholeEnd A U)) (by
          simpa using hr.whisker (l.map (wholeEnd A U)) []) ?_
        simp [evs, evOf]
        exact (zv_cup_closeV true _ hm).symm
    · have hpD := isPath_doubleWord (fun _ => A) (fun _ => U) hp'
      have hpS : IsPath (bundleLine A U x'.src) (doubleSlice (fun _ => A) (fun _ => U) x')
          (bundleLine A U x'.tgt) := by
        simpa [doubleWord] using isPath_doubleWord (fun _ => A) (fun _ => U)
          (w := [x']) (S := x'.src) (T := x'.tgt) ⟨rfl, rfl⟩
      rw [zv_evs_read _ hpS hpD ?_, colourStrands_doubleSlice]
      · have hslice : zv j α (evs (x' :: v')) (x'.src.map (wholeEnd A U)) =
            pullW [⟨x'.left.map (wholeEnd A U), wholeGen A U x'.gen,
              x'.right.map (wholeEnd A U)⟩] (zv j α (evs v')) (x'.src.map (wholeEnd A U)) := by
          have hwh := IsPath.colourStrands (Coupon := NoCoupon C)
            (Sum.elim (fun _ => A ⊗ U) _root_.id) hp'
          have e := zv_evs_slice (j := j) (α := α)
            (x'.colourStrands (Coupon := NoCoupon C) (Sum.elim (fun _ => A ⊗ U) _root_.id))
            (v := v'.map (Slice.colourStrands (Coupon := NoCoupon C)
              (Sum.elim (fun _ => A ⊗ U) _root_.id)))
            (by rw [Slice.tgt_colourStrands]; exact hwh) ?_
          · rw [← List.map_cons, evs_colourStrands, evs_colourStrands,
              Slice.src_colourStrands] at e
            refine e.trans ?_
            obtain ⟨l, g, r⟩ := x'
            cases g with
            | coupon box => exact nomatch box
            | _ =>
              simp [Slice.colourStrands, Generator.colourStrands, wholeGen]
          · intro a ha
            rw [evs_colourStrands]
            obtain ⟨l, g, r⟩ := x'
            cases g with
            | coupon box => exact nomatch box
            | crossing a b o => simp [Slice.colourStrands, Generator.colourStrands] at ha
            | cap a => simp [Slice.colourStrands, Generator.colourStrands] at ha
            | cup b =>
              simp only [Slice.colourStrands, List.length_map]
              obtain ⟨z, d⟩ := b
              obtain rfl : d = true := hg
              rcases z with z | z
              · simpa [evs_colourStrands, Slice.colourStrands] using
                  hJ [] _ (markOnly (C := C) (Sum.inl z), true) _ _ rfl rfl
              · exact fun e => hclose ⟨z, rfl, e⟩
        obtain ⟨l, g, r⟩ := x'
        refine Eq.trans ?_ (pullW_congr (isPath_mergeLine A U _) hslice).symm
        refine Eq.trans (pullW_congr ?_ (ih rfl (fit_evs hp'))) (pullW_doubleSlice A U g hg l r _)
        exact (isPath_bundleGen A U g).whisker (bundleLine A U l) (bundleLine A U r) |> fun p => by
          simpa [Slice.src, Slice.tgt, bundleLine, doubleLine, List.flatMap_append] using p
      · obtain ⟨l, g, r⟩ := x'
        intro u₁ y u₂ e a ha
        have hmem : y ∈ doubleSlice (fun _ => A) (fun _ => U) (⟨l, g, r⟩ :
            Slice (PUnit.{u + 1} ⊕ C) (NoCoupon _)) := by rw [e]; simp
        cases g with
        | coupon box => exact nomatch box
        | crossing p q o =>
          exfalso
          obtain ⟨_ | _, _ | _⟩ := p <;> obtain ⟨_ | _, _ | _⟩ := q <;>
            simp [doubleSlice, doubleEnd, braidWord, passRight, Slice.whisker] at hmem <;>
            aesop
        | cap p =>
          exfalso
          obtain ⟨_ | _, _ | _⟩ := p <;>
            simp [doubleSlice, doubleEnd, capsWord, Slice.whisker] at hmem <;> aesop
        | cup p =>
          obtain ⟨z, d⟩ := p
          obtain rfl : d = true := hg
          have hp₁ : IsPath (l ++ (z, true) :: (z, false) :: r) v' [] := hp'
          rcases z with z | z
          · have hc : mate (evs v') l.length ≠ l.length + 1 := by
              simpa [evs_colourStrands, Slice.colourStrands] using
                hJ [] _ (markOnly (C := C) (Sum.inl z), true) _ _ rfl rfl
            obtain ⟨h1, h0⟩ := mate_doubleWord_inl (fun _ => A) (fun _ => U) hp₁ rfl rfl hc
            simp only [doubleSlice, doubleEnd, cupsWord, List.map_cons, List.map_nil,
              Slice.whisker] at e
            rcases u₁ with _ | ⟨y₀, _ | ⟨y₁, u₁⟩⟩ <;>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
            · obtain ⟨rfl, rfl⟩ := e
              simpa [evs, evOf, bundleLine] using h0
            · obtain ⟨-, rfl, rfl⟩ := e
              simpa [evs, evOf, bundleLine] using h1
            · simp at e
          · simp only [doubleSlice, doubleEnd, cupsWord, List.map_cons, List.map_nil,
              Slice.whisker] at e
            rcases u₁ with _ | ⟨y₀, u₁⟩ <;>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
            · obtain ⟨rfl, rfl⟩ := e
              intro hm
              refine hclose ⟨z, rfl, (mate_doubleWord_eq_succ (fun _ => A) (fun _ => U) hp₁
                rfl).1 ?_⟩
              simpa [bundleLine] using hm
            · simp at e

end Lyubashenko.Contraction
