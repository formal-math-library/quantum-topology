/-
The steps of the base of the parallelity bundle and the Euler weight of a gap.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleCensus
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Lemmas.NormalSurfaces.Knottedness.TwoInvolutions

/-!
# The base of the parallelity bundle

The base of a component of the parallelity bundle has its gaps as corners: its vertices are the
classes of gaps under flips and the gluing, its edges those under strips and the gluing, and its
faces those under flips and strips, all within parallel gaps. When no curve crosses an edge
twice, each class meets a dart once, so the gap on the least dart of its class may stand for it.
This gives an integer weight on gaps whose total on a component is the Euler characteristic of
its base.

## Main definitions

* `Pattern.glueIn`, `Pattern.mateIn`: the steps inside the bundle.
* `Pattern.baseEuler`, `Pattern.chiWeight`.

## Main results

* `Pattern.eq_of_gapChainSetoid`: a cell meets a dart in one gap.
* `Pattern.sum_chiWeight`: the weights add to the Euler characteristic of the base.
-/

namespace NormalSurfaces.Knottedness

open Function Relation Finset StateCircles

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- The gap seen from the glued region, if there is one. -/
noncomputable def glueFull (x : Place P.count) : Place P.count :=
  @ite _ (C.kind x.1 = .glued) (Classical.propDecidable _) (P.glueGap x) x

open Classical in
/-- The glued gap, as long as both are parallel. -/
noncomputable def glueIn (x : Place P.count) : Place P.count :=
  if P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x) then P.glueGap x
  else x

open Classical in
/-- The gap across the strip of a parallel gap. -/
noncomputable def mateIn (x : Place P.count) : Place P.count :=
  if P.IsParallelGap x then P.stripMate x else x

/-- The Euler characteristic of the base over a set of gaps: vertices less edges plus faces. -/
noncomputable def baseEuler (c : Finset (Place P.count)) : ℤ :=
  (Nat.card (Quotient ((circleSetoid P.flipGap P.glueIn).comap
      (Subtype.val : {x // x ∈ c} → Place P.count))) : ℤ) -
    Nat.card (Quotient ((circleSetoid P.mateIn P.glueIn).comap
      (Subtype.val : {x // x ∈ c} → Place P.count))) +
    Nat.card (Quotient ((circleSetoid P.flipGap P.mateIn).comap
      (Subtype.val : {x // x ∈ c} → Place P.count)))

open Classical in
/-- One for each class of the base for which the gap stands, edges counted negatively. -/
noncomputable def chiWeight (x : Place P.count) : ℤ :=
  if P.IsParallelGap x then
    (if IsLeastInClass P.flipGap P.glueIn Sigma.fst x then 1 else 0) -
      (if IsLeastInClass P.mateIn P.glueIn Sigma.fst x then 1 else 0) +
      (if IsLeastInClass P.flipGap P.mateIn Sigma.fst x then 1 else 0)
  else 0

variable {P}

/-- Gluing a gap twice gives it back. -/
theorem glueFull_glueFull (x : Place P.count) : P.glueFull (P.glueFull x) = x := by
  simp only [glueFull]
  split_ifs with h h'
  · exact P.glueGap_glueGap x
  · exact absurd ((C.kind_glue x.1).trans h) h'
  · rfl

/-- Gluing within the bundle twice gives the gap back. -/
theorem glueIn_glueIn (x : Place P.count) : P.glueIn (P.glueIn x) = x := by
  by_cases h : P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x)
  · have h' : P.IsParallelGap (P.glueGap x) ∧ C.kind (P.glueGap x).1 = .glued ∧
        P.IsParallelGap (P.glueGap (P.glueGap x)) :=
      ⟨h.2.2, (C.kind_glue x.1).trans h.2.1, (P.glueGap_glueGap x).symm ▸ h.1⟩
    rw [show P.glueIn x = P.glueGap x from if_pos h,
      show P.glueIn (P.glueGap x) = P.glueGap (P.glueGap x) from if_pos h', P.glueGap_glueGap]
  · rw [show P.glueIn x = x from if_neg h, show P.glueIn x = x from if_neg h]

/-- Crossing a strip within the bundle twice gives the gap back. -/
theorem mateIn_mateIn (x : Place P.count) : P.mateIn (P.mateIn x) = x := by
  by_cases h : P.IsParallelGap x
  · rw [show P.mateIn x = P.stripMate x from if_pos h,
      show P.mateIn (P.stripMate x) = P.stripMate (P.stripMate x) from if_pos h.stripMate]
    exact h.isStrip.stripMate.2
  · rw [show P.mateIn x = x from if_neg h, show P.mateIn x = x from if_neg h]

/-- Gluing within the bundle keeps a gap or glues it. -/
theorem glueIn_eq_or (x : Place P.count) : P.glueIn x = x ∨ P.glueIn x = P.glueFull x := by
  by_cases h : P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x)
  · exact .inr (by rw [glueIn, if_pos h, glueFull, if_pos h.2.1])
  · exact .inl (by rw [glueIn, if_neg h])

/-- Gluing within the bundle stays in it. -/
theorem isParallelGap_glueIn {x : Place P.count} (hx : P.IsParallelGap x) :
    P.IsParallelGap (P.glueIn x) := by
  by_cases h : P.IsParallelGap x ∧ C.kind x.1 = .glued ∧ P.IsParallelGap (P.glueGap x)
  · rw [glueIn, if_pos h]; exact h.2.2
  · rw [glueIn, if_neg h]; exact hx

/-- Crossing a strip stays in the bundle. -/
theorem isParallelGap_mateIn {x : Place P.count} (hx : P.IsParallelGap x) :
    P.IsParallelGap (P.mateIn x) := by
  rw [mateIn, if_pos hx]; exact hx.stripMate

/-- Gluing within the bundle neither enters nor leaves it. -/
theorem isParallelGap_glueIn_iff (x : Place P.count) :
    P.IsParallelGap (P.glueIn x) ↔ P.IsParallelGap x :=
  ⟨fun hx => P.glueIn_glueIn x ▸ isParallelGap_glueIn hx, isParallelGap_glueIn⟩

/-- Crossing a strip within the bundle neither enters nor leaves it. -/
theorem isParallelGap_mateIn_iff (x : Place P.count) :
    P.IsParallelGap (P.mateIn x) ↔ P.IsParallelGap x :=
  ⟨fun hx => P.mateIn_mateIn x ▸ isParallelGap_mateIn hx, isParallelGap_mateIn⟩

/-- The classes of steps that keep the bundle lie inside it or outside. -/
theorem isParallelGap_of_circleSetoid {a b : Place P.count → Place P.count}
    (ha : ∀ u, P.IsParallelGap (a u) ↔ P.IsParallelGap u)
    (hb : ∀ u, P.IsParallelGap (b u) ↔ P.IsParallelGap u) {u v : Place P.count}
    (huv : circleSetoid a b u v) (hu : P.IsParallelGap u) : P.IsParallelGap v :=
  ((circleSetoid_le (r := Setoid.ker P.IsParallelGap) (fun w => propext (ha w).symm)
    (fun w => propext (hb w).symm)) huv).mp hu

/-- Strips and the gluing commute. -/
theorem IsStrip.glueGap_stripMate {x : Place P.count} (h : P.IsStrip x)
    (hk : C.kind x.1 = .glued) :
    P.glueGap (P.stripMate x) = P.stripMate (P.glueGap x) := by
  obtain ⟨p, q, hp, hq, hd, hn⟩ := h
  obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
  have hp₁ : p.1 = x.1 := congrArg Sigma.fst hp
  have hp₂ : p.2.1 + 1 = x.2.1 := by
    have := congrArg (fun y : Place P.count => (y.2 : ℕ)) hp
    simpa [Point.place] using this
  have hkp : C.kind p.1 = .glued := by rw [hp₁, hk]
  have hg : P.gapBefore (P.gluePoint p) = P.glueGap x := by
    refine P.gapBefore_eq_iff.2 ⟨by simp [hp₁], ?_⟩
    have := p.2.2
    have : P.count p.1 = P.count x.1 := by rw [hp₁]
    simp only [Pattern.glueGap, reverseGap, P.val_gluePoint hkp]
    omega
  rw [stripMate_eq hq, stripMate_eq hg, P.arc_gluePoint]
  refine Place.ext_val ?_ ?_
  · simp [Point.place, hd]
  · have := (P.arc p).2.2
    have : P.count (P.arc q).1 = P.count (P.arc p).1 := by rw [hd]
    simp only [Pattern.glueGap, reverseGap, Point.place, Fin.val_succ,
      P.val_gluePoint ((P.kind_arc p).trans hkp)]
    omega

/-! ### A vertex class meets a dart once -/

/-- A segment of an edge passes a dart once. -/
theorem eq_of_circleSetoid_glueFull {x y : Place P.count}
    (h : circleSetoid P.flipGap P.glueFull x y) (hd : y.1 = x.1) : y = x := by
  have ha : Involutive P.flipGap := P.flipGap_flipGap
  have hb : Involutive P.glueFull := P.glueFull_glueFull
  have hinj : Injective (P.glueFull ∘ P.flipGap) := hb.injective.comp ha.injective
  let H : Fin C.size → Fin C.size := fun d => C.glue (C.flip d)
  have hH : Injective H := C.glue.injective.comp C.flip.injective
  have hfst : ∀ k z, ((P.glueFull ∘ P.flipGap)^[k] z).1 = H^[k] z.1 := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [iterate_succ_apply' (P.glueFull ∘ P.flipGap), iterate_succ_apply' H, comp_apply,
        glueFull, ← ih z]
      split_ifs with hk
      · rfl
      · exact (C.glue_eq_self hk).symm
  have claim : ∀ k z, ((P.glueFull ∘ P.flipGap)^[k] (P.flipGap z)).1 = z.1 →
      (P.glueFull ∘ P.flipGap)^[k] (P.flipGap z) = z := by
    intro k z hk
    rw [hfst] at hk
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Nat.even_or_odd k
    · exfalso
      set u := (P.glueFull ∘ P.flipGap)^[j] (P.flipGap z) with hu
      have e : H^[j] (P.flipGap u).1 = z.1 := by
        rw [← hfst, hu, iterate_apply_iterate ha hb, P.flipGap_flipGap]
      rw [iterate_add_apply] at hk
      have h' := hH.iterate j (e.trans hk.symm)
      rw [← hfst, ← hu, fst_flipGap] at h'
      exact C.flip_ne u.1 h'
    · set u := (P.glueFull ∘ P.flipGap)^[j] (P.flipGap z) with hu
      have e : (P.glueFull ∘ P.flipGap)^[j] (P.flipGap u) = z := by
        rw [hu, iterate_apply_iterate ha hb, P.flipGap_flipGap]
      rw [show 2 * j + 1 = j + (1 + j) by omega, iterate_add_apply, iterate_add_apply] at hk
      have e' : H^[j] (P.flipGap u).1 = z.1 := by rw [← hfst, e]
      have h'' := hH.iterate j (hk.trans e'.symm)
      rw [← hfst j (P.flipGap z), ← hu, iterate_one, fst_flipGap] at h''
      have h' : C.glue (C.flip u.1) = C.flip u.1 := h''
      have hfix : P.glueFull (P.flipGap u) = P.flipGap u := by
        rw [glueFull, if_neg]
        exact fun hg => (C.glue_ne_iff _).2 hg h'
      rw [show 2 * j + 1 = j + (1 + j) by omega, iterate_add_apply, iterate_add_apply, ← hu,
        iterate_one, comp_apply, hfix, e]
  obtain ⟨k, rfl | rfl⟩ := exists_iterate_of_circleSetoid ha hb h
  · by_cases hstop : ∃ m, C.kind (C.flip ((P.glueFull ∘ P.flipGap)^[m] x).1) ≠ .glued
    · obtain ⟨m, hm⟩ := hstop
      have hfix : P.glueFull (P.flipGap ((P.glueFull ∘ P.flipGap)^[m] x)) =
          P.flipGap ((P.glueFull ∘ P.flipGap)^[m] x) := by
        rw [glueFull, if_neg]
        exact hm
      have hax : (P.glueFull ∘ P.flipGap)^[m + (1 + m)] x = P.flipGap x := by
        rw [iterate_add_apply, iterate_add_apply, iterate_one, comp_apply, hfix,
          iterate_apply_iterate ha hb]
      have hp := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
      have hk : (P.glueFull ∘ P.flipGap)^[k + minimalPeriod (P.glueFull ∘ P.flipGap) x *
          (m + (1 + m))] x = (P.glueFull ∘ P.flipGap)^[k] x := by
        rw [iterate_add_apply]
        exact congrArg _ ((isPeriodicPt_minimalPeriod _ _).mul_const _).eq
      have hle : m + (1 + m) ≤
          k + minimalPeriod (P.glueFull ∘ P.flipGap) x * (m + (1 + m)) :=
        le_add_left (Nat.le_mul_of_pos_left _ hp)
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      rw [← hk, hr, Nat.add_comm (m + (1 + m)) r, iterate_add_apply, hax] at hd ⊢
      exact claim r x hd
    · simp only [not_exists, not_not] at hstop
      have hidx : ∀ n, P.count ((P.glueFull ∘ P.flipGap)^[n] x).1 = P.count x.1 ∧
          (((P.glueFull ∘ P.flipGap)^[n] x).2 : ℕ) = x.2 := by
        intro n
        induction n with
        | zero => exact ⟨rfl, rfl⟩
        | succ n ih =>
          rw [iterate_succ_apply', comp_apply, glueFull,
            if_pos (show C.kind (P.flipGap ((P.glueFull ∘ P.flipGap)^[n] x)).1 = .glued
              from hstop n)]
          refine ⟨?_, ?_⟩
          · rw [fst_glueGap, fst_flipGap, P.count_glue, P.count_flip, ih.1]
          · have := x.2.2
            simp only [Pattern.glueGap, Pattern.flipGap, reverseGap, P.count_flip]
            omega
      exact Place.ext_val hd (hidx k).2
  · exact claim k x hd

/-! ### The classes of the base meet a dart once -/

/-- A vertex class meets a dart once. -/
theorem eq_of_circleSetoid_glueIn {x y : Place P.count}
    (h : circleSetoid P.flipGap P.glueIn x y) (hd : x.1 = y.1) : x = y :=
  (eq_of_circleSetoid_glueFull (circleSetoid_le (fun z => circleSetoid_left _ _ z) (fun z => by
    rcases P.glueIn_eq_or z with e | e
    · rw [e]
    · rw [e]
      exact circleSetoid_right _ _ z) h) hd.symm).symm

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- **A cell of the cut meets a dart in one gap**, as far as strips lead. -/
theorem eq_of_gapChainSetoid {x y : Place P.count} (h : P.gapChainSetoid x y) (hd : x.1 = y.1) :
    x = y := by
  have inner : ∀ z, P.IsStrip z → 0 < (z.2 : ℕ) ∧ (z.2 : ℕ) < P.count z.1 := by
    rintro z ⟨p, q, hp, hq, -, -⟩
    obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
    have := q.2.2
    have : P.count q.1 = P.count z.1 := by rw [hq₁]
    have := congrArg (fun w : Place P.count => (w.2 : ℕ)) hp
    simp only [Point.place, Fin.val_succ] at this
    omega
  have twice : ∀ Q : Place P.count → Prop, (∀ z, Q z → Q (P.flipGap z)) →
      (∀ z, P.IsStrip z → Q z → Q (P.stripMate z)) → Q x → Q y := by
    intro Q hflip hmate hx
    have key : ∀ z w, P.gapChainSetoid z w → (Q z ↔ Q w) := by
      intro z w hzw
      induction hzw with
      | rel z w hzw =>
        rcases hzw with rfl | ⟨hz, rfl⟩
        · exact ⟨hflip z, fun hw => P.flipGap_flipGap z ▸ hflip _ hw⟩
        · exact ⟨hmate z hz, fun hw => hz.stripMate.2 ▸ hmate _ hz.stripMate.1 hw⟩
      | refl z => exact Iff.rfl
      | symm z w _ ih => exact ih.symm
      | trans z w v _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key x y h).1 hx
  by_cases hx : 0 < (x.2 : ℕ) ∧ (x.2 : ℕ) < P.count x.1
  swap
  · have hfx : ¬ (0 < ((P.flipGap x).2 : ℕ) ∧ ((P.flipGap x).2 : ℕ) < P.count (P.flipGap x).1) := by
      have := x.2.2
      simp only [Pattern.flipGap, reverseGap, P.count_flip]
      omega
    rcases twice (fun z => z = x ∨ z = P.flipGap x)
      (fun z hz => hz.symm.imp (fun e => by rw [e, P.flipGap_flipGap]) (fun e => by rw [e]))
      (fun z hz h' => by
        rcases h' with rfl | rfl
        exacts [absurd (inner _ hz) hx, absurd (inner _ hz) hfx]) (.inl rfl) with rfl | rfl
    · rfl
    · exact absurd hd.symm (C.flip_ne x.1)
  let p : Point P.count := ⟨x.1, ⟨x.2 - 1, by omega⟩⟩
  let q : Point P.count := ⟨x.1, ⟨x.2, hx.2⟩⟩
  let S : Place P.count → Prop := fun z => ∃ p' q' : Point P.count,
    p'.place = z ∧ P.gapBefore q' = z ∧
      ((P.SameCurve p p' ∧ P.SameCurve q q') ∨ (P.SameCurve p q' ∧ P.SameCurve q p'))
  have hflip : ∀ z, S z → S (P.flipGap z) := by
    rintro z ⟨p', q', hp', hq', hs⟩
    obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq'
    have hp₁ : p'.1 = z.1 := congrArg Sigma.fst hp'
    have hp₂ : p'.2.1 + 1 = z.2.1 := by
      have := congrArg (fun w : Place P.count => (w.2 : ℕ)) hp'
      simpa [Point.place] using this
    have := q'.2.2
    have : P.count q'.1 = P.count z.1 := by rw [hq₁]
    have : P.count p'.1 = P.count z.1 := by rw [hp₁]
    refine ⟨P.flipPoint q', P.flipPoint p', Place.ext_val (by simp [Point.place, hq₁]) ?_,
      P.gapBefore_eq_iff.2 ⟨by simp [hp₁], ?_⟩, ?_⟩
    · simp only [Point.place, Fin.val_succ, Pattern.flipGap, reverseGap, P.val_flipPoint]
      omega
    · simp only [Pattern.flipGap, reverseGap, P.val_flipPoint]
      omega
    · rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inr ⟨h₁.trans (P.sameCurve_flipPoint _), h₂.trans (P.sameCurve_flipPoint _)⟩
      · exact .inl ⟨h₁.trans (P.sameCurve_flipPoint _), h₂.trans (P.sameCurve_flipPoint _)⟩
  have hmate : ∀ z, P.IsStrip z → S z → S (P.stripMate z) := by
    rintro z hz ⟨p', q', hp', hq', hs⟩
    obtain ⟨p'', q'', hp'', hq'', hd', hn'⟩ := hz
    obtain rfl : p'' = p' := Point.ext_val
      ((congrArg Sigma.fst hp'').trans (congrArg Sigma.fst hp').symm) (by
      have e₁ := congrArg (fun w : Place P.count => (w.2 : ℕ)) hp''
      have e₂ := congrArg (fun w : Place P.count => (w.2 : ℕ)) hp'
      simp only [Point.place, Fin.val_succ] at e₁ e₂
      omega)
    obtain rfl : q'' = q' := Point.ext_val
      ((P.gapBefore_eq_iff.1 hq'').1.trans (P.gapBefore_eq_iff.1 hq').1.symm)
      ((P.gapBefore_eq_iff.1 hq'').2.trans (P.gapBefore_eq_iff.1 hq').2.symm)
    refine ⟨P.arc q'', P.arc p'', (stripMate_eq hq'').symm, ?_, ?_⟩
    · rw [stripMate_eq hq'']
      exact P.gapBefore_eq_iff.2 ⟨hd'.symm, by simp only [Point.place, Fin.val_succ]; omega⟩
    · rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inr ⟨h₁.trans (P.sameCurve_arc _), h₂.trans (P.sameCurve_arc _)⟩
      · exact .inl ⟨h₁.trans (P.sameCurve_arc _), h₂.trans (P.sameCurve_arc _)⟩
  obtain ⟨p', q', hp', hq', hs⟩ := twice S hflip hmate
    ⟨p, q, Place.ext_val rfl (by simp only [p, Point.place, Fin.val_succ]; omega),
      P.gapBefore_eq_iff.2 ⟨rfl, rfl⟩, .inl ⟨.refl _, .refl _⟩⟩
  have once : ∀ a b : Point P.count, b.1 = a.1 → P.SameCurve a b → b = a := by
    rintro ⟨d, i⟩ ⟨e, j⟩ rfl hab
    rw [hedge e i j hab]
  have hp'₁ : p'.1 = y.1 := congrArg Sigma.fst hp'
  have hp'₂ := congrArg (fun w : Place P.count => (w.2 : ℕ)) hp'
  obtain ⟨hq'₁, hq'₂⟩ := P.gapBefore_eq_iff.1 hq'
  simp only [Point.place, Fin.val_succ] at hp'₂
  rcases hs with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · have e := congrArg (fun w : Point P.count => (w.2 : ℕ)) (once p p' (hp'₁.trans hd.symm) h₁)
    exact Place.ext_val hd (by dsimp only [p] at e; omega)
  · exfalso
    have e₁ := congrArg (fun w : Point P.count => (w.2 : ℕ))
      (once p q' (hq'₁.trans hd.symm) h₁)
    have e₂ := congrArg (fun w : Point P.count => (w.2 : ℕ))
      (once q p' (hp'₁.trans hd.symm) h₂)
    dsimp only [p, q] at e₁ e₂
    omega

/-- The cell of a gap within the bundle meets a dart once. -/
theorem eq_of_circleSetoid_mateIn {x y : Place P.count}
    (h : circleSetoid P.flipGap P.mateIn x y) (hd : x.1 = y.1) : x = y := by
  refine eq_of_gapChainSetoid hedge ((circleSetoid_le (fun z => EqvGen.rel _ _ (.inl rfl))
    fun z => ?_) h) hd
  by_cases hz : P.IsParallelGap z
  · rw [mateIn, if_pos hz]
    exact EqvGen.rel _ _ (.inr ⟨hz.isStrip, rfl⟩)
  · rw [mateIn, if_neg hz]

/-- An edge of the base meets a dart once. -/
theorem eq_of_circleSetoid_mateIn_glueIn {x y : Place P.count} (hx : P.IsParallelGap x)
    (h : circleSetoid P.mateIn P.glueIn x y) (hd : x.1 = y.1) : x = y := by
  let T : Place P.count → Prop := fun z =>
    z = x ∨ z = P.stripMate x ∨ z = P.glueFull x ∨ z = P.glueFull (P.stripMate x)
  have hglue : ∀ z, T z → T (P.glueIn z) := by
    intro z hz
    rcases P.glueIn_eq_or z with e | e
    · rwa [e]
    · rw [e]
      rcases hz with rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
      · exact .inl (P.glueFull_glueFull x)
      · exact .inr (.inl (P.glueFull_glueFull _))
  have hkind : C.kind (P.stripMate x).1 = C.kind x.1 := by
    obtain ⟨p, q, hp, hq, -, -⟩ := hx.isStrip
    rw [stripMate_eq hq]
    exact (P.kind_arc q).trans (by rw [(P.gapBefore_eq_iff.1 hq).1])
  have hmate : ∀ z, T z → T (P.mateIn z) := by
    intro z hz
    by_cases hp : P.IsParallelGap z
    swap
    · rwa [mateIn, if_neg hp]
    rw [mateIn, if_pos hp]
    rcases hz with rfl | rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl hx.isStrip.stripMate.2
    · by_cases hk : C.kind x.1 = .glued
      · refine .inr (.inr (.inr ?_))
        rw [glueFull, if_pos hk, glueFull, if_pos (hkind.trans hk),
          hx.isStrip.glueGap_stripMate hk]
      · exact .inr (.inl (by rw [glueFull, if_neg hk]))
    · by_cases hk : C.kind x.1 = .glued
      · refine .inr (.inr (.inl ?_))
        rw [glueFull, if_pos (hkind.trans hk), glueFull, if_pos hk,
          hx.isStrip.glueGap_stripMate hk, (hx.isStrip.glueGap hk).stripMate.2]
      · exact .inl (by rw [glueFull, if_neg (hkind ▸ hk), hx.isStrip.stripMate.2])
  have key : ∀ z w, circleSetoid P.mateIn P.glueIn z w → (T z ↔ T w) := by
    intro z w hzw
    induction hzw with
    | rel z w hzw =>
      rcases hzw with rfl | rfl
      · exact ⟨hmate z, fun hw => P.mateIn_mateIn z ▸ hmate _ hw⟩
      · exact ⟨hglue z, fun hw => P.glueIn_glueIn z ▸ hglue _ hw⟩
    | refl z => exact Iff.rfl
    | symm z w _ ih => exact ih.symm
    | trans z w v _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨p, q, hp, hq, -, -⟩ := hx.isStrip
  have hq₁ := (P.gapBefore_eq_iff.1 hq).1
  have hne : (P.stripMate x).1 ≠ x.1 := by
    rw [stripMate_eq hq]
    intro e
    have e' : (P.arc q).1 = q.1 := e.trans hq₁.symm
    have hs := P.sameCurve_arc q
    generalize hr : P.arc q = r at e' hs
    obtain ⟨d, i⟩ := q
    obtain ⟨d', j⟩ := r
    dsimp only at e'
    subst e'
    exact P.arc_ne _ (hr.trans (congrArg (Sigma.mk _) (hedge _ i j hs).symm))
  have hreg : C.SameRegion x.1 (P.stripMate x).1 := by
    rw [stripMate_eq hq, ← hq₁]
    exact P.sameRegion_arc q
  rcases (key x y h).1 (.inl rfl) with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hd.symm hne
  · by_cases hk : C.kind x.1 = .glued
    · rw [glueFull, if_pos hk, fst_glueGap] at hd
      exact absurd hd.symm ((C.glue_ne_iff _).2 hk)
    · rw [glueFull, if_neg hk]
  · by_cases hk : C.kind x.1 = .glued
    · rw [glueFull, if_pos (hkind.trans hk), fst_glueGap] at hd
      refine absurd ?_ (C.glue_not_sameCycle _ (hkind.trans hk))
      rw [← hd]
      exact hreg.symm
    · rw [glueFull, if_neg (hkind ▸ hk)] at hd
      exact absurd hd.symm hne

/-- **The weights of a component add to the Euler characteristic of its base.** -/
theorem sum_chiWeight {c : Finset (Place P.count)} (hc : c ∈ P.bundleClasses) :
    ∑ x ∈ c, P.chiWeight x = P.baseEuler c := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hc
  set c := univ.filter fun y => P.bundleSetoid x₀ y with hcdef
  have hpar : ∀ z ∈ c, P.IsParallelGap z := fun z hz => by
    rcases bundleSetoid_eq_or (mem_filter.1 hz).2 with rfl | h
    exacts [(mem_filter.1 hx₀).2, h.2]
  have hmem : ∀ z ∈ c, ∀ {w}, P.IsBundleStep z w → w ∈ c := fun z hz w hw =>
    mem_filter.2 ⟨mem_univ _, P.bundleSetoid.trans' (mem_filter.1 hz).2 (EqvGen.rel _ _ hw)⟩
  have hflip : ∀ z ∈ c, P.flipGap z ∈ c := fun z hz =>
    hmem z hz ⟨hpar z hz, (hpar z hz).flipGap, .inl rfl⟩
  have hmate : ∀ z ∈ c, P.mateIn z ∈ c := fun z hz => by
    rw [mateIn, if_pos (hpar z hz)]
    exact hmem z hz ⟨hpar z hz, (hpar z hz).stripMate, .inr (.inl rfl)⟩
  have hglue : ∀ z ∈ c, P.glueIn z ∈ c := fun z hz => by
    by_cases h : P.IsParallelGap z ∧ C.kind z.1 = .glued ∧ P.IsParallelGap (P.glueGap z)
    · rw [glueIn, if_pos h]
      exact hmem z hz ⟨h.1, h.2.2, .inr (.inr ⟨h.2.1, rfl⟩)⟩
    · rwa [glueIn, if_neg h]
  have closed : ∀ (a b : Place P.count → Place P.count), Involutive a → Involutive b →
      (∀ z ∈ c, a z ∈ c) → (∀ z ∈ c, b z ∈ c) →
      ∀ z ∈ c, ∀ w, circleSetoid a b z w → w ∈ c := by
    intro a b ha hb hac hbc z hz w hzw
    have key : ∀ u v, circleSetoid a b u v → (u ∈ c ↔ v ∈ c) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact ⟨hac u, fun hv => ha u ▸ hac _ hv⟩
        · exact ⟨hbc u, fun hv => hb u ▸ hbc _ hv⟩
      | refl u => exact Iff.rfl
      | symm u v _ ih => exact ih.symm
      | trans u v v' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (key z w hzw).1 hz
  have hV := card_classes_eq_card_least (a := P.flipGap) (b := P.glueIn) Sigma.fst c
    (closed _ _ P.flipGap_flipGap P.glueIn_glueIn hflip hglue)
    (fun z _ w h e => eq_of_circleSetoid_glueIn h e)
  have hE := card_classes_eq_card_least (a := P.mateIn) (b := P.glueIn) Sigma.fst c
    (closed _ _ P.mateIn_mateIn P.glueIn_glueIn hmate hglue)
    (fun z hz w h e => eq_of_circleSetoid_mateIn_glueIn hedge (hpar z hz) h e)
  have hF := card_classes_eq_card_least (a := P.flipGap) (b := P.mateIn) Sigma.fst c
    (closed _ _ P.flipGap_flipGap P.mateIn_mateIn hflip hmate)
    (fun z _ w h e => eq_of_circleSetoid_mateIn hedge h e)
  rw [baseEuler, hV, hE, hF, card_filter, card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun z hz => by rw [chiWeight, if_pos (hpar z hz)]

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
