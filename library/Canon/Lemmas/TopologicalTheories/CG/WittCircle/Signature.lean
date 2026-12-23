/-
A hermitian form over complex Laurent polynomials with vanishing signatures is metabolic.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.RootsDense
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Diagonal
import Canon.Lemmas.Knot.MetabolicSignature
import Mathlib.Order.Filter.Germ.Basic

/-!
# Signatures determine the Witt class

For finitely many angles the classes of the chords of the arcs between neighbours, together with
the class of `⟨1⟩`, span the classes of all entries with roots at these angles, and their sign
functions are independent.  So a nonsingular hermitian form over `ℂ[t, t⁻¹]` with signature zero
at all but finitely many points of the unit circle is metabolic over `ℂ(t)`.

## Main results

* `FarTopology.CG.WittCircle.isMetabolicForm_of_balanced`.
* `FarTopology.CG.WittCircle.isMetabolicForm_differenceMatrix`.
* `FarTopology.CG.WittCircle.eventually_hermitianSignature_eq_of_roots_of_unity`.
-/

open scoped LaurentPolynomial Topology
open LaurentPolynomial Filter Set
open Knot.IsTwistedIntersectionMatrix (conjugate conjugate_zero conjugate_conjugate)
open Knot.HasZeroCassonGordonTau (hermitianValue IsMetabolicForm differenceMatrix)
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG.WittCircle

/-- The arguments in `(-π, π]`, up to finitely many. -/
def circleArgs : Filter ℝ := cofinite ⊓ 𝓟 (Ioc (-Real.pi) Real.pi)

/-- The sign of a real number, zero counted as negative. -/
def sgn (r : ℝ) : ℤ := if 0 < r then 1 else -1

/-- A nonzero Laurent polynomial has finitely many zeros on the circle. -/
theorem eventually_ev_ne_zero {f : ℂ[T;T⁻¹]} (hf : f ≠ 0) :
    ∀ᶠ x in circleArgs, ev x f ≠ 0 := by
  rw [circleArgs, eventually_inf_principal, eventually_cofinite]
  have hinj : InjOn (fun x => Circle.toUnits (Circle.exp x)) (Ioc (-Real.pi) Real.pi) :=
    fun x hx y hy h => by
      have h' : Circle.exp x = Circle.exp y := Circle.ext (congrArg Units.val h)
      have := congrArg (fun z : Circle => Complex.arg z) h'
      exact (Circle.arg_exp hx.1 hx.2).symm.trans (this.trans (Circle.arg_exp hy.1 hy.2))
  refine ((Knot.CassonGordon.finite_setOf_evalUnit_eq_zero hf).subset
    (image_subset_iff.2 ?_)).of_finite_image (hinj.mono fun x hx => ?_)
  · intro x hx
    simp only [Classical.not_imp, not_not, mem_ofPred_eq] at hx
    exact hx.2
  · simp only [Classical.not_imp, not_not, mem_ofPred_eq] at hx
    exact hx.1

/-- Every interval of arguments has a point with a given generic property. -/
theorem exists_mem_Ioo {P : ℝ → Prop} (h : ∀ᶠ x in circleArgs, P x) {a b : ℝ} (hab : a < b)
    (ha : -Real.pi ≤ a) (hb : b ≤ Real.pi) : ∃ x ∈ Ioo a b, P x := by
  rw [circleArgs, eventually_inf_principal, eventually_cofinite] at h
  obtain ⟨x, hx, hxn⟩ := ((Ioo_infinite hab).sdiff h).nonempty
  refine ⟨x, hx, ?_⟩
  by_contra hP
  exact hxn fun hi => hP (hi ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩)

/-- The class of an entry with its sign function. -/
def invariant (f : Entry) : WittClass × circleArgs.Germ ℤ :=
  (cls f, ((fun x => sgn (ev x f.1).re : ℝ → ℤ) : circleArgs.Germ ℤ))

/-- Generically an entry has nonzero real value. -/
theorem eventually_re_ne_zero (f : Entry) : ∀ᶠ x in circleArgs, (ev x f.1).re ≠ 0 :=
  (eventually_ev_ne_zero f.2.2).mono fun x hx h => hx (Complex.ext h (f.2.1.im_ev x))

/-- The invariant of the opposite entry. -/
theorem invariant_neg (f : Entry) : invariant f.neg = -invariant f := by
  refine Prod.ext (cls_neg f) ?_
  rw [Prod.snd_neg, invariant, invariant, ← Germ.coe_neg, Germ.coe_eq]
  filter_upwards [eventually_re_ne_zero f] with x hx
  simp only [sgn, Entry.neg, map_neg, Complex.neg_re, Pi.neg_apply]
  rcases hx.lt_or_gt with h | h <;>
    simp [h, not_lt.2 h.le]

/-- The invariant ignores square norms. -/
theorem invariant_sqNorm {f g : Entry} {u : ℂ[T;T⁻¹]} (h : g.1 = f.1 * sqNorm u) :
    invariant g = invariant f := by
  refine Prod.ext (cls_sqNorm h) (Germ.coe_eq.2 ?_)
  have hu : u ≠ 0 := by
    rintro rfl
    exact g.2.2 (by rw [h, sqNorm, zero_mul, mul_zero])
  filter_upwards [eventually_ev_ne_zero hu] with x hx
  simp only [sgn, h, map_mul, ev_sqNorm, Complex.re_mul_ofReal,
    mul_pos_iff_of_pos_right (Complex.normSq_pos.2 hx)]

/-- The invariant of the diagonalisations of a binary form. -/
theorem invariant_binary {p q r s : Entry} {u v : ℂ[T;T⁻¹]}
    (hr : r.1 = p.1 * sqNorm u + q.1 * sqNorm v) (hs : s.1 = p.1 * q.1 * r.1) :
    invariant p + invariant q = invariant r + invariant s := by
  refine Prod.ext (cls_binary hr hs) ?_
  rw [Prod.snd_add, Prod.snd_add, invariant, invariant, invariant, invariant, ← Germ.coe_add,
    ← Germ.coe_add, Germ.coe_eq]
  filter_upwards [eventually_re_ne_zero p, eventually_re_ne_zero q, eventually_re_ne_zero r]
    with x hp hq hr0
  have er : (ev x r.1).re = (ev x p.1).re * Complex.normSq (ev x u) +
      (ev x q.1).re * Complex.normSq (ev x v) := by
    rw [hr, map_add, map_mul, map_mul, ev_sqNorm, ev_sqNorm, Complex.add_re,
      Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  have es : (ev x s.1).re = (ev x p.1).re * (ev x q.1).re * (ev x r.1).re := by
    rw [hs, map_mul, map_mul, Complex.mul_re, Complex.mul_re, p.2.1.im_ev, q.2.1.im_ev,
      r.2.1.im_ev]
    ring
  simp only [Pi.add_apply, sgn, es]
  rw [er] at hr0 ⊢
  have hu := Complex.normSq_nonneg (ev x u)
  have hv := Complex.normSq_nonneg (ev x v)
  generalize (ev x p.1).re = a, (ev x q.1).re = b, Complex.normSq (ev x u) = c,
    Complex.normSq (ev x v) = d at *
  rcases hp.lt_or_gt with ha | ha <;> rcases hq.lt_or_gt with hb | hb
  · have hc : a * c + b * d < 0 := lt_of_le_of_ne (by nlinarith) hr0
    have : a * b * (a * c + b * d) < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hc
    simp [not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 hc.le, not_lt.2 this.le]
  · rcases hr0.lt_or_gt with hc | hc
    · have : 0 < a * b * (a * c + b * d) :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos ha hb) hc
      simp [not_lt.2 ha.le, hb, not_lt.2 hc.le, this]
    · have : a * b * (a * c + b * d) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hc
      simp [not_lt.2 ha.le, hb, hc, not_lt.2 this.le]
  · rcases hr0.lt_or_gt with hc | hc
    · have : 0 < a * b * (a * c + b * d) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) hc
      simp [not_lt.2 hb.le, ha, not_lt.2 hc.le, this]
    · have : a * b * (a * c + b * d) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hb) hc
      simp [not_lt.2 hb.le, ha, hc, not_lt.2 this.le]
  · have hc : 0 < a * c + b * d := lt_of_le_of_ne (by nlinarith) (Ne.symm hr0)
    simp [ha, hb, hc, mul_pos (mul_pos ha hb) hc]

/-- The unit entry. -/
def unitEntry : Entry := ⟨1, isSelfConj_one, one_ne_zero⟩

/-- The product of the chords of a list of arcs is an entry. -/
def chordEntry (l : List (ℝ × ℝ)) : Entry :=
  ⟨(l.map fun p => chord p.1 p.2).prod, by
    induction l with
    | nil => exact isSelfConj_one
    | cons p l ih => rw [List.map_cons, List.prod_cons]; exact (isSelfConj_chord _ _).mul ih,
    List.prod_ne_zero fun h => by
      obtain ⟨p, -, hp⟩ := List.mem_map.1 h
      exact chord_ne_zero _ _ hp⟩

variable (Θ : Finset ℝ)

open Classical in
/-- The arcs between neighbours. -/
def arcs : Finset (ℝ × ℝ) :=
  (Θ ×ˢ Θ).filter fun p => p.1 < p.2 ∧ ∀ c ∈ Θ, c ∉ Ioo p.1 p.2

/-- The span of the invariants of `⟨1⟩` and of the arcs. -/
def arcSpan : Submodule ℤ (WittClass × circleArgs.Germ ℤ) :=
  Submodule.span ℤ (range fun o : Option (arcs Θ) =>
    o.elim (invariant unitEntry) fun p => invariant (chordEntry [p.1]))

variable {Θ}

/-- An arc joins two neighbours among the angles. -/
theorem mem_arcs {p : ℝ × ℝ} :
    p ∈ arcs Θ ↔ p.1 ∈ Θ ∧ p.2 ∈ Θ ∧ p.1 < p.2 ∧ ∀ c ∈ Θ, c ∉ Ioo p.1 p.2 := by
  classical
  simp [arcs, and_assoc]

/-- Products of chords of arcs lie in the span. -/
theorem invariant_chordEntry_mem (hΘ : ∀ a ∈ Θ, a ∈ Ioc (-Real.pi) Real.pi) :
    ∀ l : List (ℝ × ℝ), (∀ p ∈ l, p ∈ arcs Θ) → invariant (chordEntry l) ∈ arcSpan Θ
  | [], _ => Submodule.subset_span ⟨none, rfl⟩
  | [p], h => Submodule.subset_span ⟨some ⟨p, h p List.mem_cons_self⟩, rfl⟩
  | p :: q :: l, h => by
    have hl : ∀ x ∈ l, x ∈ arcs Θ := fun x hx =>
      h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have h1 := invariant_chordEntry_mem hΘ (p :: l)
        (List.forall_mem_cons.2 ⟨h p List.mem_cons_self, hl⟩)
    have h2 := invariant_chordEntry_mem hΘ (q :: l)
      (List.forall_mem_cons.2 ⟨h q (List.mem_cons_of_mem _ List.mem_cons_self), hl⟩)
    have h0 := invariant_chordEntry_mem hΘ l hl
    by_cases hpq : p = q
    · subst hpq
      rwa [invariant_sqNorm (f := chordEntry l) (u := chord p.1 p.2) ?_]
      simp only [chordEntry, List.map_cons, List.prod_cons, sqNorm,
        show conjugate (chord p.1 p.2) = chord p.1 p.2 from isSelfConj_chord _ _]
      ring
    obtain ⟨hp1, hp2, hp, hpc⟩ := mem_arcs.1 (h p List.mem_cons_self)
    obtain ⟨hq1, hq2, hq, hqc⟩ :=
      mem_arcs.1 (h q (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨u, v, g, hu, hv, hg, e⟩ : ∃ (u v : ℝ) (g : ℂ[T;T⁻¹]), 0 ≤ u ∧ 0 ≤ v ∧ g ≠ 0 ∧
        C (u : ℂ) * chord p.1 p.2 + C (v : ℂ) * chord q.1 q.2 = sqNorm g := by
      have hb : ∀ {a c : ℝ}, a ∈ Θ → c ∈ Θ → c < a + 2 * Real.pi := fun ha hc => by
        linarith [(hΘ _ ha).1, (hΘ _ hc).2]
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · obtain ⟨u, v, g, hu, hv, hg, e⟩ := exists_combination_eq_sqNorm hp
          (not_lt.1 fun h => hpc _ hq1 ⟨hlt, h⟩) hq (hb hp1 hq2)
        exact ⟨u, v, g, hu.le, hv.le, hg, e⟩
      · refine absurd (Prod.ext heq ?_) hpq
        rcases lt_trichotomy p.2 q.2 with h' | h' | h'
        exacts [absurd ⟨heq ▸ hp, h'⟩ (hqc _ hp2), h', absurd ⟨heq ▸ hq, h'⟩ (hpc _ hq2)]
      · obtain ⟨u, v, g, hu, hv, hg, e⟩ := exists_combination_eq_sqNorm hq
          (not_lt.1 fun h => hqc _ hp1 ⟨hgt, h⟩) hp (hb hq1 hp2)
        exact ⟨v, u, g, hv.le, hu.le, hg, by rw [add_comm, e]⟩
    have hsq : ∀ w : ℝ, 0 ≤ w → sqNorm (C (Real.sqrt w : ℂ)) = C (w : ℂ) := fun w hw => by
      rw [sqNorm_C_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]
    let r : Entry := ⟨(chordEntry l).1 * sqNorm g,
      (chordEntry l).2.1.mul (isSelfConj_sqNorm g), mul_ne_zero (chordEntry l).2.2
          (sqNorm_ne_zero hg)⟩
    let s : Entry := ⟨(chordEntry (p :: l)).1 * (chordEntry (q :: l)).1 * r.1,
      ((chordEntry _).2.1.mul (chordEntry _).2.1).mul r.2.1,
      mul_ne_zero (mul_ne_zero (chordEntry _).2.2 (chordEntry _).2.2) r.2.2⟩
    have hr : r.1 = (chordEntry (p :: l)).1 * sqNorm (C (Real.sqrt u : ℂ)) +
        (chordEntry (q :: l)).1 * sqNorm (C (Real.sqrt v : ℂ)) := by
      simp only [r, chordEntry, List.map_cons, List.prod_cons, hsq u hu, hsq v hv, ← e]
      ring
    have hsum := invariant_binary hr (s := s) rfl
    rw [invariant_sqNorm (f := chordEntry l) (g := r) rfl,
      invariant_sqNorm (f := chordEntry (p :: q :: l)) (g := s)
        (u := (chordEntry l).1 * g) ?_] at hsum
    · rw [eq_sub_of_add_eq' hsum.symm]
      exact sub_mem (add_mem h1 h2) h0
    · rw [sqNorm_mul, show sqNorm (chordEntry l).1 = (chordEntry l).1 * (chordEntry l).1 by
        rw [sqNorm, (chordEntry l).2.1]]
      simp only [s, r, chordEntry, List.map_cons, List.prod_cons]
      ring
  termination_by l => l.length

/-- Up to square norms, which include the positive constants, a product of chords of arcs. -/
def IsArcProduct (Θ : Finset ℝ) (f : ℂ[T;T⁻¹]) : Prop :=
  ∃ (n m : ℂ[T;T⁻¹]) (l : List (ℝ × ℝ)), n ≠ 0 ∧ m ≠ 0 ∧ (∀ p ∈ l, p ∈ arcs Θ) ∧
    f * sqNorm n = sqNorm m * (l.map fun p => chord p.1 p.2).prod

/-- Arc products are closed under products. -/
theorem IsArcProduct.mul {f g : ℂ[T;T⁻¹]} (hf : IsArcProduct Θ f) (hg : IsArcProduct Θ g) :
    IsArcProduct Θ (f * g) := by
  obtain ⟨n, m, l, hn, hm, hl, e⟩ := hf
  obtain ⟨n', m', l', hn', hm', hl', e'⟩ := hg
  refine ⟨n * n', m * m', l ++ l', mul_ne_zero hn hn', mul_ne_zero hm hm',
    List.forall_mem_append.2 ⟨hl, hl'⟩, ?_⟩
  rw [sqNorm_mul, sqNorm_mul, List.map_append, List.prod_append, mul_mul_mul_comm, e, e',
    mul_mul_mul_comm]

/-- The chord of two of the angles is an arc product. -/
theorem isArcProduct_chord {a b : ℝ} (ha : a ∈ Θ) (hb : b ∈ Θ) (hab : a ≤ b) :
    IsArcProduct Θ (chord a b) := by
  classical
  induction hN : (Θ.filter fun c => c ∈ Ioo a b).card using Nat.strong_induction_on
    generalizing a b with
  | _ N ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨1, T 1 - C (Complex.exp (a * Complex.I)), [], one_ne_zero,
        (mul_ne_zero_iff.1 (chord_self a ▸ chord_ne_zero a a)).1, by simp,
        by simp [chord_self, sqNorm_one]⟩
    by_cases h : ∀ c ∈ Θ, c ∉ Ioo a b
    · exact ⟨1, 1, [(a, b)], one_ne_zero, one_ne_zero,
        by simpa using mem_arcs.2 ⟨ha, hb, hlt, h⟩, by simp [sqNorm_one]⟩
    push Not at h
    obtain ⟨c, hc, hac, hcb⟩ := h
    have hlt₁ : (Θ.filter fun d => d ∈ Ioo a c).card < N := hN ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (fun d hd => by
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨hd.1, hd.2.1, hd.2.2.trans hcb⟩)).2 ⟨c, by simp [hc, hac, hcb], by simp⟩)
    have hlt₂ : (Θ.filter fun d => d ∈ Ioo c b).card < N := hN ▸ Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset (fun d hd => by
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨hd.1, hac.trans hd.2.1, hd.2.2⟩)).2 ⟨c, by simp [hc, hac, hcb], by simp⟩)
    obtain ⟨n, m, l, hn, hm, hl, e⟩ :=
      (ih _ hlt₁ ha hc hac.le rfl).mul (ih _ hlt₂ hc hb hcb.le rfl)
    rw [chord_mul_chord, chord_self c] at e
    refine ⟨(T 1 - C (Complex.exp (c * Complex.I))) * n, m, l, mul_ne_zero ?_ hn, hm, hl, ?_⟩
    · exact (mul_ne_zero_iff.1 (chord_self c ▸ chord_ne_zero c c)).1
    · rw [sqNorm_mul, ← mul_assoc, e]

/-- Finitely many angles cover the roots of finitely many entries. -/
theorem exists_angles {κ : Type} [Fintype κ] (e : κ → Entry) :
    ∃ Θ : Finset ℝ, (∀ a ∈ Θ, a ∈ Ioc (-Real.pi) Real.pi) ∧ ∀ i, invariant (e i) ∈ arcSpan Θ := by
  classical
  choose c g l hc hg hl he using fun i => exists_eq_prod_chord (e i).2.1 (e i).2.2
  refine ⟨Finset.univ.biUnion fun i => ((l i).map Prod.fst ++ (l i).map Prod.snd).toFinset,
    fun a ha => ?_, fun i => ?_⟩
  · simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_map] at ha
    obtain ⟨i, -, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩ := ha
    exacts [(hl i p hp).1, (hl i p hp).2]
  set Θ := Finset.univ.biUnion fun i => ((l i).map Prod.fst ++ (l i).map Prod.snd).toFinset
    with hΘ
  have hΘ' : ∀ a ∈ Θ, a ∈ Ioc (-Real.pi) Real.pi := fun a ha => by
    simp only [hΘ, Finset.mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_map] at ha
    obtain ⟨i, -, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩ := ha
    exacts [(hl i p hp).1, (hl i p hp).2]
  have hmem : ∀ p ∈ l i, p.1 ∈ Θ ∧ p.2 ∈ Θ := fun p hp => by
    simp only [hΘ, Finset.mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_map]
    exact ⟨⟨i, Finset.mem_univ i, Or.inl ⟨p, hp, rfl⟩⟩, ⟨i, Finset.mem_univ i, Or.inr ⟨p, hp, rfl⟩⟩⟩
  have hprod : ∀ l' : List (ℝ × ℝ), (∀ p ∈ l', p.1 ∈ Θ ∧ p.2 ∈ Θ) →
      IsArcProduct Θ (l'.map fun p => chord p.1 p.2).prod := by
    intro l' hl'
    induction l' with
    | nil => exact ⟨1, 1, [], one_ne_zero, one_ne_zero, by simp, by simp [sqNorm_one]⟩
    | cons p l' ih =>
      rw [List.map_cons, List.prod_cons]
      refine .mul ?_ (ih fun q hq => hl' q (List.mem_cons_of_mem _ hq))
      obtain ⟨h1, h2⟩ := hl' p List.mem_cons_self
      rcases le_total p.1 p.2 with h | h
      exacts [isArcProduct_chord h1 h2 h, chord_comm p.1 p.2 ▸ isArcProduct_chord h2 h1 h]
  obtain ⟨n, m, l', hn, hm, hl', hnm⟩ := hprod _ hmem
  have hmain : (e i).1 * sqNorm n =
      C (c i : ℂ) * ((chordEntry l').1 * sqNorm (g i * m)) := by
    rw [he i, sqNorm_mul, chordEntry]
    linear_combination (C (c i : ℂ) * sqNorm (g i)) * hnm
  let E : Entry := ⟨(e i).1 * sqNorm n, (e i).2.1.mul (isSelfConj_sqNorm n),
    mul_ne_zero (e i).2.2 (sqNorm_ne_zero hn)⟩
  rw [← invariant_sqNorm (f := e i) (g := E) rfl]
  have hroot : sqNorm (C (Real.sqrt |c i| : ℂ)) = C ((|c i| : ℝ) : ℂ) := by
    rw [sqNorm_C_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
  have hpos := invariant_chordEntry_mem hΘ' l' hl'
  rcases (hc i).lt_or_gt with hneg | hp
  · rw [← Entry.neg_neg E, invariant_neg,
      invariant_sqNorm (f := chordEntry l') (g := E.neg) (u := C (Real.sqrt |c i| : ℂ) * (g i * m))
        (by rw [Entry.neg, sqNorm_mul, hroot, abs_of_neg hneg]
            simp only [E, hmain, Complex.ofReal_neg, map_neg]
            ring)]
    exact neg_mem hpos
  · rwa [invariant_sqNorm (f := chordEntry l') (g := E) (u := C (Real.sqrt |c i| : ℂ) * (g i * m))
      (by rw [sqNorm_mul, hroot, abs_of_pos hp]
          simp only [E, hmain]
          ring)]

/-- The sign of a chord at a generic argument. -/
theorem sgn_chord {a b x : ℝ} (hab : a < b) (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (hx : x ∈ Ioc (-Real.pi) Real.pi) (hxa : x ≠ a)
    (hxb : x ≠ b) : sgn (ev x (chord a b)).re = if x ∈ Ioo a b then -1 else 1 := by
  rw [ev_chord, Complex.ofReal_re, sgn]
  have hpos : ∀ y ∈ Ioc (-Real.pi) Real.pi, y < x → 0 < Real.sin ((x - y) / 2) := fun y hy h =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.2, hy.1])
  have hneg : ∀ y ∈ Ioc (-Real.pi) Real.pi, x < y → Real.sin ((x - y) / 2) < 0 := fun y hy h =>
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hx.1, hy.2])
  rcases hxa.lt_or_gt with h1 | h1
  · have h2 : x < b := h1.trans hab
    rw [if_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg four_pos (hneg a ha h1))
      (hneg b hb h2)), if_neg fun h => (h.1.trans h1).false]
  · rcases hxb.lt_or_gt with h2 | h2
    · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg (mul_pos four_pos (hpos a ha h1))
        (hneg b hb h2)).le), if_pos (show x ∈ Ioo a b from ⟨h1, h2⟩)]
    · rw [if_pos (mul_pos (mul_pos four_pos (hpos a ha h1)) (hpos b hb h2)),
        if_neg fun h => (h.2.trans h2).false]

/-- **Signature zero gives class zero.** -/
theorem sum_cls_eq_zero {κ : Type} [Fintype κ] (e : κ → Entry)
    (h : ∀ᶠ x in circleArgs, ∑ i, sgn (ev x (e i).1).re = 0) : ∑ i, cls (e i) = 0 := by
  classical
  obtain ⟨Θ, hΘ, hmem⟩ := exists_angles e
  obtain ⟨w, hw⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1
    (Submodule.sum_mem (arcSpan Θ) fun i (_ : i ∈ Finset.univ) => hmem i)
  rw [Fintype.sum_option] at hw
  -- the second components
  have hg : ∀ᶠ x in circleArgs,
      w none + ∑ p : arcs Θ, w (some p) * sgn (ev x (chord p.1.1 p.1.2)).re = 0 := by
    have h2 := congrArg Prod.snd hw
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Option.elim_none, Option.elim_some,
      invariant] at h2
    have hcoe : ∀ {α : Type _} [Fintype α] (f : α → ℝ → ℤ),
        ∑ i, ((f i : ℝ → ℤ) : circleArgs.Germ ℤ) = ((∑ i, f i : ℝ → ℤ) : circleArgs.Germ ℤ) :=
      fun f => (map_sum (Germ.coeAddHom circleArgs : (ℝ → ℤ) →+ circleArgs.Germ ℤ) f _).symm
    have h3 : ((fun x => w none + ∑ p : arcs Θ, w (some p) * sgn (ev x (chord p.1.1 p.1.2)).re :
        ℝ → ℤ) : circleArgs.Germ ℤ) = ((fun x => ∑ i, sgn (ev x (e i).1).re : ℝ → ℤ) :) := by
      convert h2 using 1
      · simp only [← Germ.coe_smul, unitEntry, chordEntry, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        rw [hcoe, ← Germ.coe_add]
        refine congrArg _ (funext fun x => ?_)
        simp [sgn]
      · rw [hcoe]
        exact congrArg _ (funext fun x => by rw [Finset.sum_apply])
    filter_upwards [Germ.coe_eq.1 h3, h] with x hx hx'
    exact hx.trans hx'
  have heval : ∀ x ∈ Ioc (-Real.pi) Real.pi, x ∉ Θ →
      w none + ∑ p : arcs Θ, w (some p) * sgn (ev x (chord p.1.1 p.1.2)).re =
        w none + ∑ p : arcs Θ, w (some p) -
          2 * ∑ p : arcs Θ, if x ∈ Ioo p.1.1 p.1.2 then w (some p) else 0 := by
    intro x hx hxΘ
    rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    obtain ⟨h1, h2, h3, -⟩ := mem_arcs.1 p.2
    rw [sgn_chord h3 (hΘ _ h1) (hΘ _ h2) hx (fun h => hxΘ (h ▸ h1)) (fun h => hxΘ (h ▸ h2))]
    split_ifs <;> ring
  have hev : ∀ᶠ x in circleArgs, x ∈ Ioc (-Real.pi) Real.pi ∧ x ∉ Θ ∧
      w none + ∑ p : arcs Θ, w (some p) -
        2 * (∑ p : arcs Θ, if x ∈ Ioo p.1.1 p.1.2 then w (some p) else 0) = 0 := by
    have h1 : ∀ᶠ x in circleArgs, x ∈ Ioc (-Real.pi) Real.pi :=
      mem_inf_of_right (mem_principal_self _)
    have h2 : ∀ᶠ x in circleArgs, x ∉ Θ :=
      mem_inf_of_left (Θ.finite_toSet.compl_mem_cofinite)
    filter_upwards [h1, h2, hg] with x hx hxΘ hx0
    exact ⟨hx, hxΘ, heval x hx hxΘ ▸ hx0⟩
  have hout : w none + ∑ p : arcs Θ, w (some p) = 0 := by
    obtain ⟨a, ha, hle⟩ : ∃ a ∈ Ioc (-Real.pi) Real.pi, ∀ b ∈ Θ, a ≤ b := by
      rcases Θ.eq_empty_or_nonempty with rfl | hne
      · exact ⟨Real.pi, ⟨by linarith [Real.pi_pos], le_rfl⟩, by simp⟩
      · exact ⟨Θ.min' hne, hΘ _ (Θ.min'_mem hne), fun b => Θ.min'_le b⟩
    obtain ⟨x, hx, -, -, hx0⟩ := exists_mem_Ioo hev ha.1 le_rfl ha.2
    rwa [Finset.sum_eq_zero fun p _ => if_neg fun hxp => ?_, mul_zero, sub_zero] at hx0
    exact (hx.2.trans_le (hle _ (mem_arcs.1 p.2).1)).not_gt hxp.1
  have hzero : ∀ p : arcs Θ, w (some p) = 0 := fun p => by
    obtain ⟨h1, h2, h3, hc⟩ := mem_arcs.1 p.2
    obtain ⟨x, hx, -, -, hx0⟩ := exists_mem_Ioo hev h3 (hΘ _ h1).1.le (hΘ _ h2).2
    rw [Finset.sum_eq_single p (fun q _ hqp => if_neg fun hxq => hqp ?_)
      (fun hp => absurd (Finset.mem_univ p) hp), if_pos hx, hout] at hx0
    · omega
    obtain ⟨g1, g2, g3, gc⟩ := mem_arcs.1 q.2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rcases lt_trichotomy q.1.1 p.1.1 with h | h | h
      exacts [absurd ⟨h, hx.1.trans hxq.2⟩ (gc _ h1), h, absurd ⟨h, hxq.1.trans hx.2⟩ (hc _ g1)]
    · rcases lt_trichotomy q.1.2 p.1.2 with h | h | h
      exacts [absurd ⟨hx.1.trans hxq.2, h⟩ (hc _ g2), h, absurd ⟨hxq.1.trans hx.2, h⟩ (gc _ h2)]
  have hnone : w none = 0 := by simpa [hzero] using hout
  have h1 := congrArg Prod.fst hw
  simpa [hzero, hnone, Prod.fst_sum, invariant] using h1.symm

/-- **Balanced forms are metabolic.**  A nonsingular hermitian matrix over `ℂ[t, t⁻¹]` with as
many positive as negative eigenvalues at almost all points of the unit circle is metabolic over
`ℂ(t)`. -/
theorem isMetabolicForm_of_balanced {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ[T;T⁻¹]} (hB : ∀ i j, conjugate (B j i) = B i j) (hdet : B.det ≠ 0)
    (h : ∀ᶠ x in circleArgs,
      ((B.map (ev x)).charpoly.roots.filter fun y : ℂ => 0 < y.re).card =
        ((B.map (ev x)).charpoly.roots.filter fun y : ℂ => y.re < 0).card) :
    IsMetabolicForm B := by
  classical
  obtain ⟨u, e, he, hu⟩ := exists_orthogonal hB hdet
  let E : Fin (Fintype.card ι) → Entry := fun i => ⟨e i, by
    have := conjugate_hermitianValue hB (u i) (u i)
    rwa [hu, if_pos rfl] at this, he i⟩
  have hev : ∀ᶠ x in circleArgs, ∑ i, sgn (ev x (E i).1).re = 0 := by
    filter_upwards [h, eventually_ev_ne_zero hdet,
      eventually_all.2 fun i => eventually_re_ne_zero (E i)] with x hx hd hex
    have hBx : (B.map (ev x)).IsHermitian := Matrix.IsHermitian.ext fun i j => by
      rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, ev,
        ← Knot.IsTwistedIntersectionMatrix.eval_conjugate, hB]
    have hdx : (B.map (ev x)).det ≠ 0 := by
      rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    obtain ⟨hp, hn⟩ := card_pos_eq_of_orthogonal rfl hu hBx hdx hex
    simp only [hBx.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
      Function.comp_def, Fintype.card_subtype, one_mul, neg_one_mul, neg_pos] at hx hp hn ⊢
    change (Finset.univ.filter fun i => 0 < hBx.eigenvalues i).card =
      (Finset.univ.filter fun i => hBx.eigenvalues i < 0).card at hx
    simp only [sgn, E, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    rw [show Finset.univ.filter (fun i => ¬ 0 < (ev x (e i)).re) =
      Finset.univ.filter (fun i => (ev x (e i)).re < 0) from Finset.filter_congr fun i _ =>
        ⟨fun hi => (not_lt.1 hi).lt_of_ne (hex i), fun hi => not_lt.2 hi.le⟩]
    omega
  obtain ⟨d, v, hd, hv, hvv⟩ := isLagrangian_of_sum_cls_eq_zero E (sum_cls_eq_zero E hev)
  rw [Fintype.card_fin] at hd
  have hul : LinearIndependent ℂ[T;T⁻¹] u := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have h1 := hermitianValue_sum_left B c u (u i)
    rw [hc, Finset.sum_eq_single i (fun k _ hk => by rw [hu, if_neg hk, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), hu, if_pos rfl] at h1
    simp [hermitianValue, he i] at h1
    exact h1
  refine ⟨hdet, d, fun i => ∑ k, v i k • u k, hd,
    Fintype.linearIndependent_iff.2 fun c hc => ?_, fun i j => ?_⟩
  · simp only [Finset.smul_sum, smul_smul] at hc
    rw [Finset.sum_comm] at hc
    simp only [← Finset.sum_smul] at hc
    refine Fintype.linearIndependent_iff.1 hv c (funext fun k => ?_)
    simpa [Finset.sum_apply] using Fintype.linearIndependent_iff.1 hul _ hc k
  · rw [hermitianValue_sum_left, ← hvv i j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← conjugate_hermitianValue hB, hermitianValue_sum_left,
      Finset.sum_eq_single k (fun l _ hl => by rw [hu, if_neg hl, mul_zero])
        (fun h => absurd (Finset.mem_univ k) h), hu, if_pos rfl,
      Knot.IsTwistedIntersectionMatrix.conjugate_mul, show conjugate (e k) = e k from (E k).2.1]
    ring

/-- **The reduction of `τ = 0` to signatures.**  If a nonsingular hermitian matrix over
`ℂ[t, t⁻¹]` has the constant signature `s` at almost all points of the circle, every multiple of
its difference with a form of signature `s` is metabolic. -/
theorem isMetabolicForm_differenceMatrix {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : ∀ i j, conjugate (A j i) = A i j) (hdet : A.det ≠ 0) {s : ℤ}
    (h : ∀ᶠ x in circleArgs, hermitianSignature (A.map (ev x)) = s) (N : ℕ) :
    IsMetabolicForm (differenceMatrix A s N) := by
  have hneg : ∀ x : ℂ[T;T⁻¹], conjugate (-x) = -conjugate x := fun x => by
    rw [← zero_sub, Knot.IsTwistedIntersectionMatrix.conjugate_sub, conjugate_zero, zero_sub]
  refine isMetabolicForm_of_balanced ?_ ?_ ?_
  · rintro ⟨a, b⟩ ⟨c, e⟩
    by_cases hac : a = c
    · subst hac
      rcases b with b | b <;> rcases e with e | e
      · simpa [differenceMatrix] using hA b e
      · simp [differenceMatrix, conjugate_zero]
      · simp [differenceMatrix, conjugate_zero]
      · rcases eq_or_ne b e with rfl | hbe
        · simp [differenceMatrix, hneg, ← Knot.IsTwistedIntersectionMatrix.conjugateHom_apply]
        · simp [differenceMatrix, hbe, hbe.symm, conjugate_zero]
    · simp [differenceMatrix, hac, Ne.symm hac, conjugate_zero]
  · intro h0
    obtain ⟨x, -, hx⟩ := exists_mem_Ioo (eventually_ev_ne_zero hdet)
      (show -Real.pi < Real.pi by linarith [Real.pi_pos]) le_rfl le_rfl
    have h1 := congrArg (ev x) h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at h1
    have h2 := Matrix.eval_charpoly ((differenceMatrix A s N).map (ev x)) 0
    rw [Knot.HasZeroCassonGordonTau.charpoly_map_differenceMatrix, map_zero, zero_sub,
      Matrix.det_neg, h1, mul_zero, Polynomial.eval_pow, pow_eq_zero_iff',
      Polynomial.eval_mul, Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.eval_pow] at h2
    rcases mul_eq_zero.1 h2.1 with h3 | h3
    · exact hx (by simpa using h3)
    · rcases lt_trichotomy s 0 with h4 | rfl | h4
      · simp [Int.sign_eq_neg_one_of_neg h4] at h3
      · simp at h3
      · simp [Int.sign_eq_one_of_pos h4] at h3
  · filter_upwards [h] with x hx
    rw [Knot.HasZeroCassonGordonTau.charpoly_map_differenceMatrix]
    have hne : (A.map (ev x)).charpoly * (Polynomial.X + Polynomial.C
        ((s.sign : ℂ))) ^ s.natAbs ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (pow_ne_zero _ (Polynomial.monic_X_add_C _).ne_zero)
    rw [Polynomial.roots_pow, Polynomial.roots_mul hne, Polynomial.roots_pow,
      Polynomial.roots_X_add_C, Multiset.nsmul_singleton, Multiset.filter_nsmul,
      Multiset.filter_nsmul, Multiset.card_nsmul, Multiset.card_nsmul]
    congr 1
    simp only [hermitianSignature] at hx
    simp only [Multiset.filter_add, Multiset.card_add]
    have key : ∀ (c : ℂ) (P : ℂ → Prop) [DecidablePred P],
        ((Multiset.replicate s.natAbs c).filter P).card = if P c then s.natAbs else 0 := by
      intro c P _
      split_ifs with hc
      · rw [Multiset.filter_eq_self.2 fun y hy => Multiset.eq_of_mem_replicate hy ▸ hc,
          Multiset.card_replicate]
      · rw [Multiset.filter_eq_nil.2 fun y hy => Multiset.eq_of_mem_replicate hy ▸ hc,
          Multiset.card_zero]
    rw [key, key]
    rcases lt_trichotomy s 0 with h0 | rfl | h0
    · norm_num [Int.sign_eq_neg_one_of_neg h0]
      omega
    · simp
      omega
    · norm_num [Int.sign_eq_one_of_pos h0]
      omega

/-- **Signatures are read at roots of unity.**  If the signature is `s` at all roots of unity
off the zeros of some nonzero `q`, it is `s` at almost all points of the circle. -/
theorem eventually_hermitianSignature_eq_of_roots_of_unity {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} (hA : ∀ i j, conjugate (A j i) = A i j)
    (hdet : A.det ≠ 0) {q : ℂ[T;T⁻¹]} (hq : q ≠ 0) {s : ℤ}
    (h : ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      Knot.CassonGordon.evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (Knot.CassonGordon.evalUnit (Circle.toUnits ζ))) = s) :
    ∀ᶠ x in circleArgs, hermitianSignature (A.map (ev x)) = s := by
  filter_upwards [eventually_ev_ne_zero hdet] with x hx
  have hc : Continuous fun y => A.map (ev y) :=
    continuous_matrix fun i j => Knot.IsCassonGordonSignature.continuous_eval_exp (A i j)
  have h1 := Knot.IsCassonGordonSignature.eventually_hermitianSignature_eq
    (fun y => Knot.IsTwistedIntersectionMatrix.isHermitian_map_eval hA (Circle.exp y))
    hc.continuousAt (show (A.map
        (ev x)).det ≠ 0 by rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det])
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h1.filter_mono nhdsWithin_le_nhds).and
      ((Knot.IsCassonGordonSignature.eventually_eval_exp_ne_zero hq x).filter_mono
        (nhdsWithin_mono x fun y (hy : x < y) => hy.ne')))
  obtain ⟨y, hy, L, hL, hyL⟩ := Knot.CassonGordon.exists_pow_exp_eq_one (mem_Ioi.1 hb)
  obtain ⟨e1, e2⟩ := hsub hy
  exact e1.symm.trans (h L _ hL hyL e2)

end FarTopology.CG.WittCircle
