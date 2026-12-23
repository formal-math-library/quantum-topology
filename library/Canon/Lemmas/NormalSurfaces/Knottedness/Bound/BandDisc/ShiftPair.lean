/-
Exchanging a set of sheets with the sheets that run above it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Unshifted

/-!
# Shifted pairs of sets of curves

Let two sets of curves of a two-sided surface change across the gluing in step: the second above
a gap as the first below it, and only where a sheet runs on beside a strip with the same side up.
Then one copy more of the first set and one less of the second glue up to a two-sided pattern.
The positions of the copies of glued points make up their dart up to the change of the first set,
where the point is crossed upwards, or of the second, where it is crossed downwards.

## Main definitions

* `PatternedComplex.Pattern.layerChange`: how a set changes across the gluing.
* `PatternedComplex.Pattern.IsShiftPair`: sets that change in step.
* `PatternedComplex.Pattern.followWeight`: the copies.

## Main results

* `PatternedComplex.Pattern.IsShiftPair.copyStart_gluePoint`: the positions.
* `PatternedComplex.Pattern.IsShiftPair.solvesMatching`, `IsShiftPair.isCoorientation_blow`,
  `IsShiftPair.signedCount_blow`: the two-sided pattern of the copies.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (A u : Point P.count → Prop)

open Classical in
/-- One for a point of the set, less one for its image across the gluing. -/
noncomputable def layerChange (p : Point P.count) : ℤ :=
  (if A p then 1 else 0) - if A (P.gluePoint p) then 1 else 0

/-- Two sets of curves changing in step across the gluing, the second above the first. -/
structure IsShiftPair : Prop where
  /-- The surface is two-sided. -/
  coorientation : P.IsCoorientation s
  /-- The first set consists of whole curves. -/
  arc_fst : ∀ p, A (P.arc p) ↔ A p
  /-- It is seen alike from both sides of the edges. -/
  flip_fst : ∀ p, A (P.flipPoint p) ↔ A p
  /-- The second set consists of whole curves. -/
  arc_snd : ∀ p, u (P.arc p) ↔ u p
  /-- It is seen alike from both sides of the edges. -/
  flip_snd : ∀ p, u (P.flipPoint p) ↔ u p
  /-- The second set changes above a gap as the first below it. -/
  step : ∀ f q, C.kind q.1 = .glued → P.upperGap s f = P.lowerGap s q →
    P.layerChange u q = P.layerChange A f
  /-- The first set changes only below another sheet of its side. -/
  upper : ∀ f, C.kind f.1 = .glued → (∀ q, P.lowerGap s q ≠ P.upperGap s f) →
    P.layerChange A f = 0
  /-- The second set changes only above another sheet of its side. -/
  lower : ∀ q, C.kind q.1 = .glued → (∀ f, P.upperGap s f ≠ P.lowerGap s q) →
    P.layerChange u q = 0
  /-- Where they change the two sheets run beside a strip. -/
  strip : ∀ f q, C.kind q.1 = .glued → P.upperGap s f = P.lowerGap s q →
    P.layerChange A f ≠ 0 → (P.arc q).1 = (P.arc f).1

open Classical in
/-- One copy more of the first set, one less of the second. -/
noncomputable def followWeight (p : Point P.count) : ℕ :=
  (if A p then 2 else 1) - if u p then 1 else 0

variable {P s A u}

/-- The lower side of a point that the dart crosses upwards is the gap before it. -/
theorem lowerGap_of_up {p : Point P.count} (h : s p = true) :
    P.lowerGap s p = P.gapBefore p :=
  upperGap_of_down (by simp [h])

/-- The lower side of a point that the dart crosses downwards is the gap after it. -/
theorem lowerGap_of_down {p : Point P.count} (h : s p = false) : P.lowerGap s p = p.place :=
  upperGap_of_up (by simp [h])

/-- With the sides exchanged the lower gap is the upper one. -/
theorem lowerGap_not (p : Point P.count) : P.lowerGap (fun q => !s q) p = P.upperGap s p := by
  simp [lowerGap]

/-- The upper gap of one point is the lower gap of another just for neighbours of one sign. -/
theorem adjacent_of_upperGap_eq_lowerGap {f q : Point P.count}
    (h : P.upperGap s f = P.lowerGap s q) : f.1 = q.1 ∧
      (s f = true ∧ s q = true ∧ q.2.1 = f.2.1 + 1 ∨
        s f = false ∧ s q = false ∧ f.2.1 = q.2.1 + 1) := by
  have h1 : f.1 = q.1 := by
    have e : (P.upperGap s f).1 = (P.lowerGap s q).1 := by rw [h]
    rwa [fst_upperGap, lowerGap, fst_upperGap] at e
  refine ⟨h1, ?_⟩
  cases hf : s f <;> cases hq : s q <;>
    simp only [upperGap_of_up, upperGap_of_down, lowerGap_of_up, lowerGap_of_down, hf, hq] at h <;>
    have h2 := congrArg (fun x : Place P.count => x.2.1) h <;>
    simp [Point.place, gapBefore] at h2
  · exact Or.inr ⟨rfl, rfl, h2⟩
  · rw [eq_of_gapBefore_eq h, hq] at hf
    exact Bool.noConfusion hf
  · rw [place_injective h, hq] at hf
    exact Bool.noConfusion hf
  · exact Or.inl ⟨rfl, rfl, h2.symm⟩

/-- One gap is the upper gap of one point if it is the lower gap of another. -/
theorem eq_of_upperGap_eq_lowerGap {f g q : Point P.count}
    (hf : P.upperGap s f = P.lowerGap s q) (hg : P.upperGap s g = P.lowerGap s q) : g = f := by
  obtain ⟨e₁, e₁'⟩ := adjacent_of_upperGap_eq_lowerGap hf
  obtain ⟨e₂, e₂'⟩ := adjacent_of_upperGap_eq_lowerGap hg
  refine Point.ext_val (e₂.trans e₁.symm) ?_
  rcases e₁' with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rcases e₂' with ⟨-, c, d⟩ | ⟨-, c, d⟩ <;>
    simp_all

/-- The place after a point is the gap before the next one. -/
theorem place_eq_gapBefore {a b : Point P.count} (h₁ : b.1 = a.1) (h₂ : b.2.1 = a.2.1 + 1) :
    a.place = P.gapBefore b :=
  Place.ext_val h₁.symm (by simp [Point.place, gapBefore, h₂])

/-- The copies, as an integer. -/
theorem followWeight_eq (p : Point P.count) [Decidable (A p)] [Decidable (u p)] :
    (P.followWeight A u p : ℤ) = 1 + (if A p then 1 else 0) - if u p then 1 else 0 := by
  unfold followWeight
  by_cases hA : A p <;> by_cases hu : u p <;> simp [hA, hu]

/-- With the sets exchanged the copies make up two of every point. -/
theorem followWeight_add (p : Point P.count) :
    P.followWeight A u p + P.followWeight u A p = 2 := by
  unfold followWeight
  by_cases hA : A p <;> by_cases hu : u p <;> simp [hA, hu]

/-- Across the gluing the copies change with the two sets. -/
theorem followWeight_gluePoint (p : Point P.count) :
    (P.followWeight A u p : ℤ) - P.followWeight A u (P.gluePoint p) =
      P.layerChange A p - P.layerChange u p := by
  classical
  simp only [followWeight_eq, layerChange]
  ring

namespace IsShiftPair

variable (h : P.IsShiftPair s A u)
include h

/-- Seen with the sides exchanged, the pair is exchanged. -/
theorem symm : P.IsShiftPair (fun q => !s q) u A where
  coorientation := h.coorientation.not
  arc_fst := h.arc_snd
  flip_fst := h.flip_snd
  arc_snd := h.arc_fst
  flip_snd := h.flip_fst
  step f q hq e := by
    rw [lowerGap_not] at e
    have hf : C.kind f.1 = .glued := by
      rwa [(adjacent_of_upperGap_eq_lowerGap e.symm).1] at hq
    exact (h.step q f hf e.symm).symm
  upper f hf hn := h.lower f hf fun q e => hn q ((lowerGap_not q).trans e)
  lower q hq hn := h.upper q hq fun f e => hn f (e.trans (lowerGap_not q).symm)
  strip f q hq e hne := by
    rw [lowerGap_not] at e
    have hf : C.kind f.1 = .glued := by
      rwa [(adjacent_of_upperGap_eq_lowerGap e.symm).1] at hq
    exact (h.strip q f hf e.symm (h.step q f hf e.symm ▸ hne)).symm

/-- Where the first set changes a sheet runs above. -/
theorem exists_above {f : Point P.count} (hf : C.kind f.1 = .glued)
    (hne : P.layerChange A f ≠ 0) : ∃ q, P.upperGap s f = P.lowerGap s q :=
  by_contra fun hn => hne (h.upper f hf fun q e => hn ⟨q, e.symm⟩)

/-- The copies follow the arcs and the edges. -/
theorem isWeight (hA : IsArcSystem P.arc) :
    (P.selfCarrier hA).IsWeight (P.followWeight A u) where
  arc p := by
    show P.followWeight A u (P.arc p) = P.followWeight A u p
    classical
    exact congrArg₂ (· - ·) (if_congr (h.arc_fst p) rfl rfl) (if_congr (h.arc_snd p) rfl rfl)
  flip p := by
    show P.followWeight A u (P.flipPoint p) = P.followWeight A u p
    classical
    exact congrArg₂ (· - ·) (if_congr (h.flip_fst p) rfl rfl) (if_congr (h.flip_snd p) rfl rfl)

/-- **The positions of glued copies**: those below a point and below its image make up the dart,
up to the change of a set. -/
theorem copyStart_gluePoint (hA : IsArcSystem P.arc) (p : Point P.count)
    (hp : C.kind p.1 = .glued) :
    ((P.selfCarrier hA).copyStart (P.followWeight A u) (P.gluePoint p) : ℤ) +
        (P.selfCarrier hA).copyStart (P.followWeight A u) p + P.followWeight A u p =
      (P.selfCarrier hA).blownCount (P.followWeight A u) p.1 +
        if s p then P.layerChange A p else -P.layerChange u p := by
  set μ := P.followWeight A u with hμ
  suffices ∀ n, ∀ v : Point P.count, C.kind v.1 = .glued → P.count v.1 = v.2.1 + 1 + n →
      ((P.selfCarrier hA).copyStart μ (P.gluePoint v) : ℤ) +
          (P.selfCarrier hA).copyStart μ v + μ v =
        (P.selfCarrier hA).blownCount μ v.1 +
          if s v then P.layerChange A v else -P.layerChange u v from
    this (P.count p.1 - p.2.1 - 1) p hp (by have := p.2.2; omega)
  intro n
  induction n with
  | zero =>
    intro v hkv hv
    have h0 : ∀ q : Point P.count, q.2.1 = 0 → (P.selfCarrier hA).copyStart μ q = 0 :=
      fun q hq => Finset.sum_eq_zero fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
        omega
    have h1 := h0 (P.gluePoint v) (by rw [P.val_gluePoint hkv]; omega)
    have h2 := h0 (P.flipPoint v) (by rw [P.val_flipPoint]; omega)
    have h3 : (P.selfCarrier hA).copyStart μ v + μ v +
        (P.selfCarrier hA).copyStart μ (P.flipPoint v) = (P.selfCarrier hA).blownCount μ v.1 :=
      Carrier.copyStart_add_copyStart_flipPoint (h.isWeight hA) v
    cases hsv : s v
    · rw [if_neg (by simp), h.lower v hkv fun f hf => ?_]
      · omega
      obtain ⟨e, ⟨-, g, -⟩ | ⟨-, -, g⟩⟩ := adjacent_of_upperGap_eq_lowerGap hf
      · simp [hsv] at g
      · have := f.2.2
        have : P.count f.1 = P.count v.1 := congrArg P.count e
        omega
    · rw [if_pos rfl, h.upper v hkv fun q hq => ?_]
      · omega
      obtain ⟨e, ⟨-, -, g⟩ | ⟨g, -, -⟩⟩ := adjacent_of_upperGap_eq_lowerGap hq.symm
      · have := q.2.2
        have : P.count q.1 = P.count v.1 := congrArg P.count e.symm
        omega
      · simp [hsv] at g
  | succ n ih =>
    intro a hka ha
    let b : Point P.count := ⟨a.1, ⟨a.2.1 + 1, by omega⟩⟩
    have hb₁ : b.1 = a.1 := rfl
    have hb₂ : b.2.1 = a.2.1 + 1 := rfl
    have hkb : C.kind b.1 = .glued := hka
    have := ih b hkb (by show P.count a.1 = a.2.1 + 1 + 1 + n; omega)
    have e1 : (P.selfCarrier hA).copyStart μ b = (P.selfCarrier hA).copyStart μ a + μ a :=
      Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := a) (q := b) hb₁.symm hb₂
    have e2 : (P.selfCarrier hA).copyStart μ (P.gluePoint a) =
        (P.selfCarrier hA).copyStart μ (P.gluePoint b) + μ (P.gluePoint b) :=
      Carrier.copyStart_eq_add (R := P.selfCarrier hA) μ (p := P.gluePoint b)
        (q := P.gluePoint a) (by rw [fst_gluePoint, fst_gluePoint]) (by
          rw [P.val_gluePoint hka, P.val_gluePoint hkb]
          show _ = P.count a.1 - 1 - (a.2.1 + 1) + 1
          omega)
    have e3 : (P.selfCarrier hA).blownCount μ b.1 = (P.selfCarrier hA).blownCount μ a.1 := rfl
    have hw := P.followWeight_gluePoint (A := A) (u := u) b
    rw [← hμ] at hw
    have hgap := place_eq_gapBefore hb₁ hb₂
    cases hsa : s a <;> cases hsb : s b <;> rw [hsb] at this <;>
      simp only [Bool.false_eq_true, if_false, if_true] at this ⊢
    · have := h.step b a hka (by rw [upperGap_of_down hsb, lowerGap_of_down hsa, hgap])
      omega
    · have := h.lower a hka fun f hf => by
        obtain ⟨e, ⟨-, g, -⟩ | ⟨g', -, g⟩⟩ := adjacent_of_upperGap_eq_lowerGap hf
        · simp [hsa] at g
        · simp [(Point.ext_val e g : f = b), hsb] at g'
      have := h.lower b hkb fun f hf => by
        obtain ⟨e, ⟨g', -, g⟩ | ⟨-, g, -⟩⟩ := adjacent_of_upperGap_eq_lowerGap hf
        · simp [(Point.ext_val e (by omega) : f = a), hsa] at g'
        · simp [hsb] at g
      omega
    · have := h.upper a hka fun q hq => by
        obtain ⟨e, ⟨-, g', g⟩ | ⟨g, -, -⟩⟩ := adjacent_of_upperGap_eq_lowerGap hq.symm
        · simp [(Point.ext_val e.symm g : q = b), hsb] at g'
        · simp [hsa] at g
      have := h.upper b hkb fun q hq => by
        obtain ⟨e, ⟨g, -, -⟩ | ⟨-, g', g⟩⟩ := adjacent_of_upperGap_eq_lowerGap hq.symm
        · simp [hsb] at g
        · simp [(Point.ext_val e.symm (by omega) : q = a), hsa] at g'
      omega
    · have := h.step a b hkb (by rw [upperGap_of_up hsa, lowerGap_of_up hsb, hgap])
      omega

/-- **The copies solve the matching.** -/
theorem solvesMatching (hA : IsArcSystem P.arc) :
    (P.selfCarrier hA).SolvesMatching (P.followWeight A u) where
  toIsWeight := h.isWeight hA
  matching d hd e := by
    classical
    let S : Fin C.size → Fin C.size → Finset (Point P.count) := fun d e =>
      {p | p.1 = d ∧ (P.arc p).1 = e}
    have hsum : ∀ d e, (P.selfCarrier hA).pairWeight (P.followWeight A u) d e =
        ∑ p ∈ S d e, P.followWeight A u p := fun d e => by
      have hset : S d e = (Finset.univ.filter fun i : Fin (P.count d) =>
          (P.arc ⟨d, i⟩).1 = e).map (Function.Embedding.sigmaMk d) := by
        ext ⟨d', i⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, he⟩
          exact ⟨i, he, rfl⟩
        · rintro ⟨j, hj, hij⟩
          obtain ⟨rfl, hji⟩ := Sigma.ext_iff.1 hij
          obtain rfl := eq_of_heq hji
          exact ⟨rfl, hj⟩
      rw [hset, Finset.sum_map]
      rfl
    have hS : ∀ p, p ∈ S d e → C.kind p.1 = .glued := fun p hp => by
      rw [(Finset.mem_filter.1 hp).2.1, hd]
    have hglue : ∑ p ∈ S (C.glue d) (C.glue e), P.followWeight A u p =
        ∑ p ∈ S d e, P.followWeight A u (P.gluePoint p) := by
      refine (Finset.sum_equiv P.gluePoint (fun p => ?_) fun p _ => rfl).symm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P.arc_gluePoint, fst_gluePoint,
        C.glue.apply_eq_iff_eq]
    -- the changes of the two sets are in bijection
    have hchange : ∑ p ∈ S d e, P.layerChange A p = ∑ p ∈ S d e, P.layerChange u p := by
      refine Finset.sum_bij_ne_zero (fun f hf hne => (h.exists_above (hS f hf) hne).choose)
        (fun f hf hne => ?_) (fun f hf hne g hg hne' e' => ?_) (fun q hq hne => ?_)
        fun f hf hne => ?_
      · have he := (h.exists_above (hS f hf) hne).choose_spec
        have h1 := (adjacent_of_upperGap_eq_lowerGap he).1
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have hkq : C.kind (h.exists_above (hf.1 ▸ hd) hne).choose.1 = .glued := by
          rw [← h1, hf.1, hd]
        exact ⟨h1 ▸ hf.1, (h.strip f _ hkq he hne).trans hf.2⟩
      · exact eq_of_upperGap_eq_lowerGap (e' ▸ (h.exists_above (hS g hg) hne').choose_spec)
          (h.exists_above (hS f hf) hne).choose_spec
      · have hne' : ∃ f, P.upperGap s f = P.lowerGap s q :=
          by_contra fun hn => hne (h.lower q (hS q hq) fun f e' => hn ⟨f, e'⟩)
        obtain ⟨f, he⟩ := hne'
        have h1 := (adjacent_of_upperGap_eq_lowerGap he).1
        have hchg := h.step f q (hS q hq) he
        have hf : f ∈ S d e := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact ⟨h1.trans hq.1, (h.strip f q (hq.1 ▸ hd) he (hchg ▸ hne)).symm.trans hq.2⟩
        refine ⟨f, hf, hchg ▸ hne, ?_⟩
        have he' := (h.exists_above (hS f hf) (hchg ▸ hne)).choose_spec
        exact eq_of_upperGap_eq_lowerGap (s := fun r => !s r)
          (f := q) (q := f) (by rw [lowerGap_not]; exact he.symm)
          (by rw [lowerGap_not]; exact he'.symm)
      · have he := (h.exists_above (hS f hf) hne).choose_spec
        exact (h.step f _ (by rw [← (adjacent_of_upperGap_eq_lowerGap he).1]; exact hS f hf)
          he).symm
    rw [hsum, hsum, hglue]
    suffices ((∑ p ∈ S d e, P.followWeight A u p : ℕ) : ℤ) =
        (∑ p ∈ S d e, P.followWeight A u (P.gluePoint p) : ℕ) by exact_mod_cast this
    rw [Nat.cast_sum, Nat.cast_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [followWeight_gluePoint, Finset.sum_sub_distrib, hchange, sub_self]

/-- A change of sign meets the copies exactly. -/
theorem copyStart_of_sign_ne (hA : IsArcSystem P.arc) {a b : Point P.count}
    (hk : C.kind a.1 = .glued) (h₁ : b.1 = a.1) (h₂ : b.2.1 = a.2.1 + 1) (hs : s b ≠ s a) :
    (P.selfCarrier hA).copyStart (P.followWeight A u) (P.gluePoint a) +
        (P.selfCarrier hA).copyStart (P.followWeight A u) a + P.followWeight A u a =
      (P.selfCarrier hA).blownCount (P.followWeight A u) a.1 := by
  have e := h.copyStart_gluePoint hA a hk
  cases hsa : s a <;> rw [hsa] at e hs <;>
    simp only [Bool.false_eq_true, if_false, if_true] at e
  · have := h.lower a hk fun f hf => by
      obtain ⟨e, ⟨-, g, -⟩ | ⟨g', -, g⟩⟩ := adjacent_of_upperGap_eq_lowerGap hf
      · simp [hsa] at g
      · exact hs ((Point.ext_val (e.trans h₁.symm) (g.trans h₂.symm) : f = b) ▸ g')
    omega
  · have := h.upper a hk fun q hq => by
      obtain ⟨e, ⟨-, g', g⟩ | ⟨g, -, -⟩⟩ := adjacent_of_upperGap_eq_lowerGap hq.symm
      · exact hs ((Point.ext_val (e.symm.trans h₁.symm) (g.trans h₂.symm) : q = b) ▸ g')
      · simp [hsa] at g
    omega

omit h in
/-- Between points of two signs on a dart the sign changes. -/
theorem exists_sign_ne {x z : Point P.count} (hxz : z.1 = x.1) (hlt : x.2.1 < z.2.1)
    (hs : s z ≠ s x) : ∃ a b : Point P.count, a.1 = x.1 ∧ x.2.1 ≤ a.2.1 ∧ b.1 = x.1 ∧
      b.2.1 = a.2.1 + 1 ∧ b.2.1 ≤ z.2.1 ∧ s b ≠ s a := by
  by_contra hn
  push Not at hn
  suffices ∀ n, ∀ v : Point P.count, v.1 = x.1 → v.2.1 = x.2.1 + n → v.2.1 ≤ z.2.1 → s v = s x by
    exact hs (this (z.2.1 - x.2.1) z hxz (by omega) le_rfl)
  intro n
  induction n with
  | zero =>
    intro v hv hv' _
    rw [Point.ext_val hv (hv'.trans (add_zero _))]
  | succ n ih =>
    intro v hv hv' hle
    have hcount : P.count v.1 = P.count x.1 := congrArg P.count hv
    let a : Point P.count := ⟨x.1, ⟨x.2.1 + n, by have := v.2.2; omega⟩⟩
    have ha : s a = s x := ih a rfl rfl (by show x.2.1 + n ≤ _; omega)
    exact (hn a v rfl (by show x.2.1 ≤ x.2.1 + n; omega) hv
      (by show _ = x.2.1 + n + 1; omega) hle).trans ha

/-- **The copies are two-sided**, each with the side of its point. -/
theorem isCoorientation_blow (hA : IsArcSystem P.arc) :
    (Carrier.blow (h.solvesMatching hA)).IsCoorientation
      ((fun x : Σ p : Point P.count, Fin (P.followWeight A u p) => s x.1) ∘
        ((P.selfCarrier hA).copyPoint (P.followWeight A u)).symm) := by
  set μ := P.followWeight A u with hμ
  suffices ∀ (px py : Point P.count) (cx : Fin (μ px)) (cy : Fin (μ py)),
      C.kind px.1 = .glued → py.1 = C.glue px.1 →
      (P.selfCarrier hA).copyStart μ px + cx.1 + ((P.selfCarrier hA).copyStart μ py + cy.1) + 1 =
        (P.selfCarrier hA).blownCount μ px.1 → s py = !s px from
    Carrier.isCoorientation_blow _ (fun x => h.coorientation.arc x.1)
      (fun p _ => h.coorientation.flip p) fun ⟨px, cx⟩ ⟨py, cy⟩ hk hy hpos =>
        this px py cx cy hk hy (by
          rw [← (P.selfCarrier hA).copyPoint_val μ px cx,
            ← (P.selfCarrier hA).copyPoint_val μ py cy]
          exact hpos)
  intro px py cx cy hk hy hpos
  have hky : C.kind py.1 = .glued := by rw [hy, C.kind_glue, hk]
  set z : Point P.count := P.gluePoint py with hz
  have hz1 : z.1 = px.1 := by rw [hz, fst_gluePoint, hy, C.glue_glue]
  have hgz : P.gluePoint z = py := P.gluePoint_gluePoint py
  have hkz : C.kind z.1 = .glued := by rw [hz1, hk]
  show s py = !s px
  rw [← hgz, h.coorientation.glue z hkz]
  refine congrArg (! ·) (by_contra fun hs => ?_)
  have hle : ∀ a b : Point P.count, a.1 = b.1 → a.2.1 < b.2.1 →
      (P.selfCarrier hA).copyStart μ a + μ a ≤ (P.selfCarrier hA).copyStart μ b :=
    fun a b h₁ h₂ => Carrier.copyStart_add_le (R := P.selfCarrier hA) h₁ h₂
  have hval : ∀ v : Point P.count, C.kind v.1 = .glued →
      (P.gluePoint v).2.1 = P.count v.1 - 1 - v.2.1 := fun v hv => P.val_gluePoint hv
  have hcx := cx.2
  have hcy := cy.2
  rcases lt_trichotomy px.2.1 z.2.1 with hlt | heq | hgt
  · obtain ⟨a, b, ha, hxa, hb, hab, hbz, hsab⟩ := exists_sign_ne hz1 hlt hs
    have e := h.copyStart_of_sign_ne hA (ha ▸ hk) (hb.trans ha.symm) hab hsab
    have hN : (P.selfCarrier hA).blownCount μ a.1 = (P.selfCarrier hA).blownCount μ px.1 := by
      rw [ha]
    have h1 : (P.selfCarrier hA).copyStart μ px + cx.1 + 1 ≤
        (P.selfCarrier hA).copyStart μ a + μ a := by
      rcases hxa.lt_or_eq with hl | hl
      · have := hle px a ha.symm hl
        omega
      · rw [← (Point.ext_val ha.symm hl : px = a)]
        omega
    have h2 : (P.selfCarrier hA).copyStart μ py + cy.1 + 1 ≤
        (P.selfCarrier hA).copyStart μ (P.gluePoint a) := by
      have := hle py (P.gluePoint a) (by rw [fst_gluePoint, ha, hy]) (by
        rw [← hgz, hval z hkz, hval a (ha ▸ hk)]
        have := z.2.2
        have : P.count z.1 = P.count a.1 := congrArg P.count (hz1.trans ha.symm)
        omega)
      omega
    rw [← hμ] at e
    omega
  · exact hs (congrArg s (Point.ext_val hz1 heq.symm))
  · obtain ⟨a, b, ha, hza, hb, hab, hbx, hsab⟩ :=
      exists_sign_ne hz1.symm hgt (Ne.symm hs)
    have e := h.copyStart_of_sign_ne hA (ha ▸ hkz) (hb.trans ha.symm) hab hsab
    have hN : (P.selfCarrier hA).blownCount μ a.1 = (P.selfCarrier hA).blownCount μ px.1 := by
      rw [ha, hz1]
    have h1 : (P.selfCarrier hA).copyStart μ a + μ a ≤ (P.selfCarrier hA).copyStart μ px :=
      hle a px (ha.trans hz1) (by omega)
    have h2 : (P.selfCarrier hA).copyStart μ (P.gluePoint a) ≤
        (P.selfCarrier hA).copyStart μ py := by
      rcases hza.lt_or_eq with hl | hl
      · have := hle (P.gluePoint a) py (by rw [fst_gluePoint, ha, hz1, hy]) (by
          rw [← hgz, hval z hkz, hval a (ha ▸ hkz)]
          have := a.2.2
          have : P.count z.1 = P.count a.1 := congrArg P.count ha.symm
          omega)
        omega
      · rw [← (Point.ext_val ha.symm hl : z = a), hgz]
    rw [← hμ] at e
    omega

/-- The signed count of the copies: that of the surface with the first set and without the
second. -/
theorem signedCount_blow (hA : IsArcSystem P.arc) (d : Fin C.size) :
    (Carrier.blow (h.solvesMatching hA)).signedCount
      ((fun x : Σ p : Point P.count, Fin (P.followWeight A u p) => s x.1) ∘
        ((P.selfCarrier hA).copyPoint (P.followWeight A u)).symm) d =
      ∑ i : Fin (P.count d), (P.followWeight A u ⟨d, i⟩ : ℤ) * sideSign (s ⟨d, i⟩) := by
  refine (Carrier.signedCount_blow (h.solvesMatching hA)
    (fun x : Σ p : Point P.count, Fin (P.followWeight A u p) => s x.1) d).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  show ∑ _c : Fin (P.followWeight A u (⟨d, i⟩ : Point P.count)),
    sideSign (s (⟨d, i⟩ : Point P.count)) = _
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end IsShiftPair

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
