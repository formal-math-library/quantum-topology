/-
The signs of turned handles on even diagrams.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.EvenPairs
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SlideCircle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LiftedEnds

/-!
# Signs of turns on even diagrams

Two discs with the same ends turn the handles differently, by the coefficients of a null combination
of the curves. If these have even sums for each of the two families, then signs of the turns of the
handles, one for each family, are products of signs of the ends.

## Main results

* `SeibergWitten.HeegaardPlug.IsCollar.exists_turn`: the collar of a circle runs round it once.
* `FloerTheory.TorsionNonvanishing.IsEvenPair.even_sum`: closed ways turn the handles of each kind an
  even number of times.
* `FloerTheory.TorsionNonvanishing.IsEvenPair.exists_sign`: the signs of the ends.
-/

open FloerTheory.TorsionNonvanishing FloerAnalysis Function HeegaardFloer Set
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
theorem IsCollar.continuous_ofReal {C : Set S} {w δ : ℝ} {P : ℂ → S} (hP : IsCollar C w δ P)
    (hδ : 0 < δ) : Continuous fun t : ℝ => P t :=
  hP.contMDiffOn.continuousOn.comp_continuous Complex.continuous_ofReal fun t => by simpa using hδ

/-- **A collar runs round its circle once**: along a period of its coordinate the argument of each
map to the circle grows by the degree of the map, up to one sign. -/
theorem IsCollar.exists_turn {c : Circle → S} (hc : Continuous c) (hci : Injective c) {w δ : ℝ}
    (hw : 0 < w) (hδ : 0 < δ) {P : ℂ → S} (hP : IsCollar (range c) w δ P) :
    ∃ e : ℤ, e * e = 1 ∧ ∀ (u : C(S, Circle)) (U : ℝ → ℝ), Continuous U →
      (∀ t, Circle.exp (U t) = u (P t)) → ∀ (n : ℤ) (t : ℝ),
        U (t + n * w) = U t + (n * (e * Circle.degree (u.comp ⟨c, hc⟩)) : ℤ) * (2 * π) := by
  have h0 (t : ℝ) : |(t : ℂ).im| < δ := by simpa using hδ
  have hper : Periodic (fun t : ℝ => P t) w := fun t =>
    (hP.eq_iff _ _ (h0 _) (h0 _)).2 ⟨-1, by push_cast; ring⟩
  let E := AddCircle.homeomorphCircle hw.ne'
  let f : C(Circle, S) := ⟨hper.lift ∘ E.symm,
    ((hP.continuous_ofReal hδ).quotient_lift _).comp E.symm.continuous⟩
  have hf (t : ℝ) : f (Circle.exp t) = P (t / (2 * π) * w : ℝ) := by
    have : E.symm (Circle.exp t) = ((t / (2 * π) * w : ℝ) : AddCircle w) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      field_simp
    show hper.lift (E.symm _) = _
    rw [this, Periodic.lift_coe]
  have hfi : Injective f := fun z z' h => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
    rw [hf, hf, hP.eq_iff _ _ (h0 _) (h0 _)] at h
    obtain ⟨n, hn⟩ := h
    have h1 : t / (2 * π) * w = s / (2 * π) * w + n * w := by exact_mod_cast hn
    field_simp at h1
    exact (Circle.exp_eq_exp.2 ⟨n, h1.trans (by ring)⟩).symm
  have hfr : range f = range c := by
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact hf t ▸ (hP.mem_iff _ (h0 _)).2 (Complex.ofReal_im _)
    · obtain ⟨z, hz, rfl⟩ := hP.subset hp
      refine ⟨Circle.exp (z.re / w * (2 * π)), ?_⟩
      rw [hf, mul_div_cancel_right₀ _ (by positivity), div_mul_cancel₀ _ hw.ne']
      exact congrArg P (Complex.ext rfl hz.symm)
  obtain ⟨e, he, hd⟩ := exists_sign_degree_comp (γ := ⟨c, hc⟩) hci hfi hfr
  refine ⟨e, he, fun u U hU hu n t => ?_⟩
  have h1 := Surgery.IsCircleLift.add_int_mul (H := fun θ => U (θ / (2 * π) * w))
    (Circle.lift_add_two_pi (f := u.comp f) (F := fun θ => U (θ / (2 * π) * w)) (by fun_prop)
      fun θ => by rw [hu, ContinuousMap.comp_apply, hf]) (t / w * (2 * π)) n
  rw [← hd]
  convert h1 using 2
  · field_simp
  · field_simp

section Lifts

variable {g : ℕ} {a b : Fin g → Circle → S} {w δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {x y z : Fin g ⊕ Fin g → ℝ} {n m : Fin g ⊕ Fin g → ℤ} (ha : IsCurveFamily a)
  (hb : IsCurveFamily b) (hw : 0 < w) (hδ : 0 < δ)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j))
include ha hb hw hδ hP

/-- The collars of all curves run round them once, up to one sign for each curve. -/
theorem exists_turns : ∃ e : Fin g ⊕ Fin g → ℤ, (∀ j, e j * e j = 1) ∧
    ∀ j, ∃ hc : Continuous (Sum.elim a b j), ∀ (u : C(S, Circle)) (U : ℝ → ℝ), Continuous U →
      (∀ t, Circle.exp (U t) = u (P j t)) → ∀ (n : ℤ) (t : ℝ),
        U (t + n * w) = U t +
          (n * (e j * Circle.degree (u.comp ⟨Sum.elim a b j, hc⟩)) : ℤ) * (2 * π) := by
  have hc (j) : Continuous (Sum.elim a b j) := Sum.rec ha.continuous hb.continuous j
  choose e he hturn using fun j => (hP j).exists_turn (hc j)
    (Sum.rec ha.injective hb.injective j) hw hδ
  exact ⟨e, he, fun j => ⟨hc j, hturn j⟩⟩

theorem AreLiftedEnds.trans (h1 : AreLiftedEnds P x fun j => y j + n j * w)
    (h2 : AreLiftedEnds P y fun j => z j + m j * w) :
    AreLiftedEnds P x fun j => z j + (n + m) j * w := by
  intro u U hU hu
  obtain ⟨e, he, hturn⟩ := exists_turns ha hb hw hδ hP
  have hT j := (hturn j).choose_spec u (U j) (hU j) (hu j)
  have h3 := congrArg₂ (· + ·) (h1 u U hU hu) (h2 u U hU hu)
  simp only [hT, ← Finset.sum_add_distrib, add_zero] at h3 ⊢
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h3
  push_cast [Pi.add_apply]
  ring

theorem AreLiftedEnds.symm (h : AreLiftedEnds P x fun j => y j + n j * w) :
    AreLiftedEnds P y fun j => x j + (-n) j * w := by
  intro u U hU hu
  obtain ⟨e, he, hturn⟩ := exists_turns ha hb hw hδ hP
  have hT j := (hturn j).choose_spec u (U j) (hU j) (hu j)
  have h3 := congrArg Neg.neg (h u U hU hu)
  simp only [hT, ← Finset.sum_neg_distrib, neg_zero] at h3 ⊢
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h3
  push_cast [Pi.neg_apply]
  ring

/-- **Closed ways on even diagrams** turn the curves of each family an even number of times. -/
theorem _root_.FloerTheory.TorsionNonvanishing.IsEvenPair.even_sum (h : IsEvenPair a b)
    (h1 : AreLiftedEnds P x fun j => x j + n j * w) :
    Even (∑ i, n (.inl i)) ∧ Even (∑ i, n (.inr i)) := by
  obtain ⟨e, he, hturn⟩ := exists_turns ha hb hw hδ hP
  have h2 := h ha.continuous hb.continuous (fun i => e (.inl i) * n (.inl i))
    (fun i => -e (.inr i) * n (.inr i)) fun u => by
      choose U hU hu using fun j => Surgery.exists_continuous_exp_eq
        (φ := fun t : ℝ => u (P j t)) (u.continuous.comp ((hP j).continuous_ofReal hδ))
      have hT j := (hturn j).choose_spec u (U j) (hU j) (hu j)
      have h3 := h1 u U hU hu
      simp only [hT, add_sub_cancel_left, ← mul_assoc, ← Finset.sum_mul] at h3
      have h4 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right Real.pi_ne_zero)).resolve_right
        two_ne_zero
      rw [Fintype.sum_sum_type] at h4
      simp only [zeroSign, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul] at h4
      rw [← Int.cast_inj (α := ℝ), Int.cast_zero, ← h4]
      push_cast
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
  -- the signs do not matter
  have hsum {m l : Fin g → ℤ} (hm : ∀ k, m k * m k = 1) (h3 : Even (∑ k, m k * l k)) :
      Even (∑ k, l k) := by
    rw [← Int.even_sub.1 (?_ : Even (∑ k, m k * l k - ∑ k, l k))]
    · exact h3
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun k _ => ?_
    rcases mul_self_eq_one_iff.1 (hm k) with h | h <;> rw [h]
    · simp
    · exact ⟨-l k, by ring⟩
  exact ⟨hsum (fun k => he (.inl k)) h2.1,
    hsum (fun k => (neg_mul_neg _ _).trans (he (.inr k))) h2.2⟩

/-- **Signs of turns** on even diagrams are products of signs of the ends. -/
theorem _root_.FloerTheory.TorsionNonvanishing.IsEvenPair.exists_sign (h : IsEvenPair a b)
    {κ : Fin g ⊕ Fin g → ℤˣ} (hκ : ∀ i j, zeroSign i = zeroSign j → κ i = κ j) {X : Type*}
    (x' : X → Fin g ⊕ Fin g → ℝ) : ∃ c : X → ℤˣ, ∀ x y (n : Fin g ⊕ Fin g → ℤ),
      AreLiftedEnds P (x' x) (fun j => x' y j + n j * w) → ∏ j, κ j ^ n j = c x * c y := by
  -- turns from a lift to itself have the sign one
  have hone {x : Fin g ⊕ Fin g → ℝ} {n : Fin g ⊕ Fin g → ℤ}
      (h1 : AreLiftedEnds P x fun j => x j + n j * w) : ∏ j, κ j ^ n j = 1 := by
    have hsign {i : Fin g → Fin g ⊕ Fin g} (hi : ∀ k l, zeroSign (i k) = zeroSign (i l))
        (h3 : Even (∑ k, n (i k))) : ∏ k, κ (i k) ^ n (i k) = 1 := by
      rcases isEmpty_or_nonempty (Fin g) with _ | ⟨⟨l⟩⟩
      · simp
      have h5 (s : Finset (Fin g)) : ∏ k ∈ s, κ (i k) ^ n (i k) = κ (i l) ^ ∑ k ∈ s, n (i k) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons k s hk ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih, hκ _ _ (hi k l)]
      obtain ⟨t, ht⟩ := h3
      rw [h5, ht, zpow_add, Int.units_mul_self]
    have h2 := h.even_sum ha hb hw hδ hP h1
    rw [Fintype.prod_sum_type, hsign (fun _ _ => rfl) h2.1, hsign (fun _ _ => rfl) h2.2, one_mul]
  -- signs of the lifts against one lift of each class
  let r : Setoid X := ⟨fun x y => ∃ n : Fin g ⊕ Fin g → ℤ,
    AreLiftedEnds P (x' x) fun j => x' y j + n j * w, fun x => ⟨0, fun u U _ _ => by simp⟩,
    fun ⟨n, h⟩ => ⟨-n, h.symm ha hb hw hδ hP⟩,
    fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, h.trans ha hb hw hδ hP h'⟩⟩
  choose n hn using fun x : X => Quotient.exact (Quotient.out_eq (⟦x⟧ : Quotient r))
  refine ⟨fun x => ∏ j, κ j ^ n x j, fun x y m hm => ?_⟩
  have h1 : (⟦x⟧ : Quotient r) = ⟦y⟧ := Quotient.sound ⟨m, hm⟩
  have h2 := hone (((hn y).symm ha hb hw hδ hP).trans ha hb hw hδ hP
    (h1 ▸ (hn x).trans ha hb hw hδ hP hm))
  simp only [Pi.add_apply, Pi.neg_apply, zpow_add, zpow_neg, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib] at h2
  beta_reduce
  rw [inv_mul_eq_one.1 h2, ← mul_assoc, Int.units_mul_self, one_mul]

end Lifts

end SeibergWitten.HeegaardPlug
