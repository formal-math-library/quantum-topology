import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReparam

/-!
# The unoriented code of a projection

Reversing components of a tangle changes the code of its projection by half turns of the crossings
whose lower strands are reversed. So the code with its orientation forgotten depends only on the
points of the tangle.

## Main results

* `Canon.VirtualTangleDiagram.IsProjectionOf.isIso_reverseComponents`
* `Canon.VirtualTangleDiagram.IsProjectionOf.isIso_of_image_eq`
-/

noncomputable section

open Set Function
open Canon.Link (planeCross)

namespace Canon

namespace Tangle

variable {n m : ℕ} {T : Tangle n m}

/-- A parameter moved by a period is a double point exactly when the parameter is one. -/
lemma isDoublePoint_add_period {c : T.Component} {k : ℤ} (hk : T.IsPeriod c k) (t : ℝ) :
    T.IsDoublePoint (c, t + k) ↔ T.IsDoublePoint (c, t) := by
  rcases c with i | i
  · simp [show k = 0 from hk]
  · exact T.isDoublePoint_add_int i t k

end Tangle

namespace VirtualTangleDiagram

open Tangle

variable {n m : ℕ} {D D' : VirtualTangleDiagram (n + m)} {T : Tangle n m}

/-- An edge leads to the first double point or end after it. -/
theorem edge_eq_of_gap {s : Fin D.numCrossings × Bool → T.Component × ℝ} (hinj : Injective s)
    (hs : ∀ x, (s x).2 ∈ T.domain (s x).1 ∧ T.IsDoublePoint (s x))
    {x y : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m)} (hy : D.isOutgoing y = false)
    (hx : D.isOutgoing x = true)
    (hedge : (D.placeParam T s (D.edge x)).1 = (D.placeParam T s x).1 ∧
      ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ δ ≤ 1 ∧
        (D.placeParam T s x).2 + δ = (D.placeParam T s (D.edge x)).2 + k ∧
        (∀ a, (D.placeParam T s x).1 = Sum.inl a → k = 0) ∧
        ∀ u ∈ Ioo (D.placeParam T s x).2 ((D.placeParam T s x).2 + δ),
          ¬ T.IsDoublePoint ((D.placeParam T s x).1, u))
    (h₁' : (D.placeParam T s y).1 = (D.placeParam T s x).1) {δ' : ℝ} {k' : ℤ} (hδ' : 0 < δ')
    (hk' : (D.placeParam T s x).2 + δ' = (D.placeParam T s y).2 + k')
    (hk0' : ∀ a, (D.placeParam T s x).1 = Sum.inl a → k' = 0)
    (hno' : ∀ u ∈ Ioo (D.placeParam T s x).2 ((D.placeParam T s x).2 + δ'),
      ¬ T.IsDoublePoint ((D.placeParam T s x).1, u)) :
    D.edge x = y := by
  have hmem : ∀ z, (D.placeParam T s z).2 ∈ T.domain (D.placeParam T s z).1 ∧
      (T.IsDoublePoint (D.placeParam T s z) ∨ ∃ i, D.placeParam T s z = T.boundaryParam i) := by
    rintro (⟨c, b⟩ | i)
    · exact ⟨(hs _).1, Or.inl (hs _).2⟩
    · exact ⟨T.boundaryParam_mem_domain i, Or.inr ⟨i, rfl⟩⟩
  obtain ⟨h₁, δ, k, hδ, -, hk, hk0, hno⟩ := hedge
  obtain ⟨hz, hz'⟩ := hmem (D.edge x)
  obtain ⟨hw, hw'⟩ := hmem y
  have ht := (hmem x).1
  have hδδ : δ = δ' := le_antisymm
    (delta_eq hw hz h₁' h₁ hw' hδ' ht hk' hk hk0' hk0 hno)
    (delta_eq hz hw h₁ h₁' hz' hδ ht hk hk' hk0 hk0' hno')
  refine place_ext hinj (fun z => (hs z).2) ?_ (by rw [isOutgoing_edge, hx, hy]; rfl)
  refine Prod.ext (h₁.trans h₁'.symm) (Tangle.eq_of_mem_domain (k := k' - k) hz ?_ ?_ ?_)
  · rw [h₁, ← h₁']
    exact hw
  · push_cast
    linarith
  · intro a ha
    rw [hk0 a (h₁ ▸ ha), hk0' a (h₁ ▸ ha), sub_zero]

/-- The slots of a crossing after the reversal `f` of its branches, the lower one turning it. -/
private lemma isOutgoing_halfTurn : ∀ (p : Bool) (f : Bool → Bool) (b : Fin 4),
    (![false, p ^^ f true ^^ f false, true, !(p ^^ f true ^^ f false)] : Fin 4 → Bool)
      (b + if f false then 2 else 0) =
    ((![false, p, true, !p] : Fin 4 → Bool) b ^^ f (decide ((b : ℕ) % 2 = 1))) := by
  decide

/-- The sign of a crossing after reversals of its branches. -/
private lemma reversed_sign_iff {p o u : Bool} {X : ℝ} (hX : X ≠ 0) (hp : p = true ↔ 0 < X) :
    0 < (if o then -1 else 1 : ℝ) * (if u then -1 else 1) * X ↔ (p ^^ o ^^ u) = true := by
  rcases hX.lt_or_gt with h | h <;> cases o <;> cases u <;> cases p <;>
    simp_all <;> linarith

/-- Reversing components changes the code of a projection by half turns of crossings only. -/
theorem IsProjectionOf.isIso_reverseComponents (h : D.IsProjectionOf T)
    {r : Fin T.numArcs → Bool} {r' : Fin T.numCircles → Bool}
    (h' : D'.IsProjectionOf (T.reverseComponents r r')) :
    D.toUnorientedVirtualTangleDiagram.IsIso D'.toUnorientedVirtualTangleDiagram := by
  set T' := T.reverseComponents r r'
  obtain ⟨hg, s, hinj, hrange, hcross, hin, hedge, hfree⟩ := h
  obtain ⟨hg', s', hinj', hrange', hcross', hin', hedge', hfree'⟩ := h'
  -- a parameter `t` of a component becomes `ε t + β`
  let rev : T.Component → Bool := Sum.elim r r'
  let ε : T.Component → ℝ := fun c => if rev c then -1 else 1
  let β : T.Component → ℤ := Sum.elim (fun i => if r i then 1 else 0) fun _ => 0
  have hεε : ∀ c, ε c * ε c = 1 := fun c => by cases hc : rev c <;> simp [ε, hc]
  have hεl : ∀ i, ε (.inl i) = if r i then -1 else 1 := fun _ => rfl
  have hεr : ∀ i, ε (.inr i) = if r' i then -1 else 1 := fun _ => rfl
  have hβl : ∀ i, β (.inl i) = if r i then 1 else 0 := fun _ => rfl
  have hβr : ∀ i, β (.inr i) = 0 := fun _ => rfl
  have hcurve : ∀ (c : T.Component) t, T'.curve c (ε c * t + β c) = T.curve c t := by
    rintro (i | i) t
    · cases hi : r i <;> simp [T', reverseComponents, curve, hεl, hβl, hi]
    · cases hi : r' i <;> simp [T', reverseComponents, curve, hεr, hβr, hi]
  have hper : ∀ (c : T.Component) k, T'.IsPeriod c k ↔ T.IsPeriod c k := by
    rintro (i | i) k <;> rfl
  let N : T.Component × ℝ → T'.Component × ℝ := fun p =>
    (p.1, reduce (T := T') p.1 (ε p.1 * p.2 + β p.1))
  have hN : ∀ p : T.Component × ℝ, p.2 ∈ T.paramSet p.1 → (N p).2 ∈ T'.domain p.1 ∧
      ∃ j, T.IsPeriod p.1 j ∧ (N p).2 = ε p.1 * p.2 + β p.1 + j := by
    rintro ⟨i | i, t⟩ ht
    · refine ⟨?_, 0, rfl, ?_⟩
      swap
      · rw [Int.cast_zero, add_zero]
        rfl
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      show ε (.inl i) * t + β (.inl i) ∈ Icc (0 : ℝ) 1
      cases hi : r i <;> simp [hεl, hβl, hi, ht'.1, ht'.2]
    · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        exists_reduce_eq_add (T := T) (.inr i) (ε (.inr i) * t + β (.inr i))⟩
  have hpd : ∀ {p : T.Component × ℝ}, p.2 ∈ T.domain p.1 → p.2 ∈ T.paramSet p.1 := fun hp =>
    T.domain_subset_paramSet _ hp
  have hsh : ∀ (c : T.Component) t, T'.shadow c (ε c * t + β c) = T.shadow c t := fun c t => by
    simp only [Tangle.shadow, hcurve]
  have hNsh : ∀ p : T.Component × ℝ, p.2 ∈ T.paramSet p.1 →
      T'.shadow (N p).1 (N p).2 = T.shadow p.1 p.2 ∧
      deriv (T'.shadow (N p).1) (N p).2 = ε p.1 • deriv (T.shadow p.1) p.2 ∧
      T'.curve (N p).1 (N p).2 1 = T.curve p.1 p.2 1 := fun p hp => by
    obtain ⟨-, j, hj, e⟩ := hN p hp
    rw [e]
    refine ⟨(shadow_add_period ((hper _ _).2 hj) _).trans (hsh _ _),
      (deriv_shadow_add_period ((hper _ _).2 hj) _).trans ?_, ?_⟩
    · have hd : Differentiable ℝ (T'.shadow p.1) := T'.shadow_eq p.1 ▸
        frontProjection.differentiable.comp ((T'.contDiff_curve _).differentiable (by simp))
      have h1 := (hd _).hasDerivAt.scomp p.2
        (((hasDerivAt_id p.2).const_mul (ε p.1)).add_const (β p.1 : ℝ))
      simp only [id_eq, mul_one] at h1
      rw [show T.shadow p.1 = T'.shadow p.1 ∘ fun u => ε p.1 * u + β p.1 from
        funext fun u => (hsh _ u).symm, h1.deriv, smul_smul, hεε, one_smul]
    · rw [T'.curve_add_period ((hper _ _).2 hj), hcurve]
  have hNmeets : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
      (T'.Meets (N p) (N q) ↔ T.Meets p q) := fun p q hp hq => by
    show T'.shadow _ _ = T'.shadow _ _ ↔ _
    rw [(hNsh p (hpd hp)).1, (hNsh q (hpd hq)).1]
    rfl
  have hwhole : ∀ (c : T.Component) (a b : ℝ) (J L : ℤ),
      (∃ k : ℤ, ε c * a + J = ε c * b + L + k) ↔ ∃ k : ℤ, a = b + k := by
    intro c a b J L
    rcases Bool.eq_false_or_eq_true (rev c) with hc | hc <;> simp only [ε, hc] <;>
      refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
    · exact ⟨-(L + k - J), by push_cast; simp at hk; linarith⟩
    · exact ⟨J - L - k, by push_cast; simp; linarith⟩
    · exact ⟨L + k - J, by push_cast; simp at hk; linarith⟩
    · exact ⟨J - L + k, by push_cast; simp; linarith⟩
  have hNinj : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
      N p = N q → p = q := by
    rintro ⟨c, a⟩ ⟨d, b⟩ hp hq he
    obtain ⟨rfl, he⟩ : c = d ∧ (N (c, a)).2 = (N (d, b)).2 := Prod.ext_iff.1 he
    obtain ⟨-, j, hj, ej⟩ := hN (c, a) (hpd hp)
    obtain ⟨-, l, hl, el⟩ := hN (c, b) (hpd hq)
    obtain ⟨k, hk⟩ := (hwhole c a b (β c + j) (β c + l)).1 ⟨0, by push_cast; linarith⟩
    refine Prod.ext rfl (eq_of_mem_domain hp hq hk fun i hi => ?_)
    subst hi
    rw [show j = 0 from hj] at ej
    rw [show l = 0 from hl] at el
    have : ε (.inl i) * (a - b) = 0 := by rw [mul_sub]; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by cases hi : r i <;> simp [ε, rev, hi])
    · exact_mod_cast (show (k : ℝ) = 0 by linarith)
  have hNsurj : ∀ q : T'.Component × ℝ, q.2 ∈ T'.domain q.1 →
      ∃ p : T.Component × ℝ, p.2 ∈ T.domain p.1 ∧ N p = q := by
    rintro ⟨(i : Fin T.numArcs) | (i : Fin T.numCircles), u⟩ hu
    · have hu' : u ∈ Icc (0 : ℝ) 1 := hu
      refine ⟨(.inl i, ε (.inl i) * u + β (.inl i)), ?_, Prod.ext rfl ?_⟩
      · show ε (.inl i) * u + β (.inl i) ∈ Icc (0 : ℝ) 1
        cases hi : r i <;> simp [hεl, hβl, hi, hu'.1, hu'.2]
      · show ε (.inl i) * (ε (.inl i) * u + β (.inl i)) + β (.inl i) = u
        cases hi : r i <;> simp [hεl, hβl, hi]
    · obtain ⟨j, -, e⟩ := exists_reduce_eq_add (T := T) (.inr i) (ε (.inr i) * u)
      refine ⟨(.inr i, Int.fract (ε (.inr i) * u)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        Prod.ext rfl ?_⟩
      show Int.fract (ε (.inr i) * Int.fract (ε (.inr i) * u) + β (.inr i)) = u
      have e' : Int.fract (ε (.inr i) * u) = ε (.inr i) * u + j := e
      rw [e']
      cases hi : r' i <;> simp [hεr, hβr, hi] <;>
        first
          | exact hu
          | (rw [← Int.cast_neg, Int.fract_intCast_add]; exact Int.fract_eq_self.2 hu)
  have hdpN : ∀ p : T.Component × ℝ, p.2 ∈ T.domain p.1 →
      (T'.IsDoublePoint (N p) ↔ T.IsDoublePoint p) := by
    intro p hp
    obtain ⟨-, jp, -, ep⟩ := hN p (hpd hp)
    have key : ∀ q : T.Component × ℝ, q.2 ∈ T.domain q.1 →
        ((¬((N q).1 = (N p).1 ∧ ∃ k : ℤ, (N p).2 = (N q).2 + k) ∧ T'.Meets (N q) (N p)) ↔
          ¬(q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k) ∧ T.Meets q p) := fun q hq => by
      obtain ⟨-, jq, -, eq⟩ := hN q (hpd hq)
      refine and_congr (not_congr (and_congr_right fun hc => ?_)) (hNmeets q p hq hp)
      have hc' : q.1 = p.1 := hc
      rw [ep, eq, hc']
      have := hwhole p.1 p.2 q.2 (β p.1 + jp) (β p.1 + jq)
      push_cast at this ⊢
      simpa only [add_assoc] using this
    constructor
    · rintro ⟨q', hq', hh⟩
      obtain ⟨q, hq, rfl⟩ := hNsurj q' hq'
      exact ⟨q, hq, (key q hq).1 hh⟩
    · rintro ⟨q, hq, hh⟩
      exact ⟨N q, (hN q (hpd hq)).1, (key q hq).2 hh⟩
  have hdp : ∀ (c : T.Component) v, v ∈ T.paramSet c → ∀ j, T.IsPeriod c j →
      (T'.IsDoublePoint (c, ε c * v + β c + j) ↔ T.IsDoublePoint (c, v)) := by
    intro c v hv j hj
    obtain ⟨a, ha, ea⟩ := exists_reduce_eq_add (T := T) c v
    have hd := reduce_mem_domain hv
    obtain ⟨-, l, hl, el⟩ := hN (c, reduce (T := T) c v) (@hpd (c, reduce (T := T) c v) hd)
    refine Iff.trans ?_ ((hdpN (c, reduce (T := T) c v) hd).trans ?_)
    · rcases c with i | i
      · rw [show j = 0 from hj, Int.cast_zero, add_zero]
        rfl
      · obtain ⟨z, hz⟩ : ∃ z : ℤ,
            (N (.inr i, reduce (T := T) (.inr i) v)).2 = ε (.inr i) * v + β (.inr i) + j + z := by
          rcases Bool.eq_false_or_eq_true (r' i) with hi | hi
          · exact ⟨l - a - j, by rw [el, ea]; simp [ε, rev, hi]; ring⟩
          · exact ⟨l + a - j, by rw [el, ea]; simp [ε, rev, hi]; ring⟩
        refine ((T'.isDoublePoint_add_int i _ z).symm.trans (Iff.of_eq ?_))
        rw [← hz]
        rfl
    · rw [ea]
      exact isDoublePoint_add_period ha v
  have hs : ∀ x, (s x).2 ∈ T.domain (s x).1 ∧ T.IsDoublePoint (s x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  have hs' : ∀ x, (s' x).2 ∈ T'.domain (s' x).1 ∧ T'.IsDoublePoint (s' x) := fun x =>
    (hrange' _).1 ⟨x, rfl⟩
  obtain ⟨e, he⟩ := exists_crossingEquiv hg' (s := N ∘ s) (s' := s')
    (fun x y hxy => hinj (hNinj _ _ (hs x).1 (hs y).1 hxy)) hinj' (Set.ext fun p => by
      rw [hrange']
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(hN _ (hpd (hs x).1)).1, (hdpN _ (hs x).1).2 (hs x).2⟩
      · rintro ⟨hp, hp'⟩
        obtain ⟨q, hq, rfl⟩ := hNsurj p hp
        obtain ⟨x, rfl⟩ := (hrange q).2 ⟨hq, (hdpN q hq).1 hp'⟩
        exact ⟨x, rfl⟩)
    (fun x => (hN _ (hpd (hs x).1)).1)
    (fun c => ⟨(hNmeets _ _ (hs _).1 (hs _).1).2 (hcross c).1, by
      show T'.curve _ _ 1 < T'.curve _ _ 1
      simp only [comp_apply, (hNsh _ (hpd (hs _).1)).2.2]
      exact (hcross c).2.1⟩)
    fun c => ⟨(hcross' c).1, (hcross' c).2.1⟩
  simp only [comp_apply] at he
  let rc : Fin D.numCrossings → Bool := fun c => rev (s (c, false)).1
  refine UnorientedVirtualTangleDiagram.isIso_iff.2 ⟨?_, e, rc, ?_⟩
  · show D.numFreeCircles = D'.numFreeCircles
    rw [hfree, hfree']
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun H x hx => ?_, fun H x hx => ?_⟩)
    · obtain ⟨c, hc⟩ := e.surjective x.1
      refine H (c, x.2) ?_
      rw [show x = (e c, x.2) from Prod.ext hc.symm rfl, he] at hx
      exact hx
    · exact H (e x.1, x.2) (by rw [he]; exact hx)
  set φ := UnorientedVirtualTangleDiagram.placeEquiv (D := D.toUnorientedVirtualTangleDiagram)
    (D' := D'.toUnorientedVirtualTangleDiagram) e rc
  have hbound : ∀ i, T'.boundaryParam i = N (T.boundaryParam i) := by
    intro i
    set x := (stripBoundaryEquiv n m).symm i
    obtain ⟨a, b, hab⟩ : ∃ a b, T.endpoint.symm x = (a, b) := ⟨_, _, rfl⟩
    let b' : Fin 2 := (if r a then Equiv.swap 0 1 else Equiv.refl _) b
    have hab' : T'.endpoint.symm x = (a, b') := by
      refine (Equiv.symm_apply_eq T'.endpoint).2 ?_
      show x = T.endpoint (a, (if r a then Equiv.swap 0 1 else Equiv.refl _) b')
      rw [show (if r a then Equiv.swap 0 1 else Equiv.refl _) b' = b by
        cases hi : r a <;> simp [b', hi], ← hab, Equiv.apply_symm_apply]
    show ((Sum.inl (T'.endpoint.symm x).1, (((T'.endpoint.symm x).2 : ℕ) : ℝ)) :
      T'.Component × ℝ) = N (Sum.inl (T.endpoint.symm x).1, (((T.endpoint.symm x).2 : ℕ) : ℝ))
    rw [hab, hab']
    refine Prod.ext rfl ?_
    show ((b' : ℕ) : ℝ) = ε (.inl a) * ((b : ℕ) : ℝ) + β (.inl a)
    cases hi : r a <;> fin_cases b <;> simp [b', hεl, hβl, hi]
  have hpar : ∀ x, D'.placeParam T' s' (φ x) = N (D.placeParam T s x) := by
    rintro (⟨c, b⟩ | i)
    · show s' (e c, decide (((b + if rc c then 2 else 0 : Fin 4) : ℕ) % 2 = 1)) = _
      rw [show decide (((b + if rc c then 2 else 0 : Fin 4) : ℕ) % 2 = 1) =
        decide ((b : ℕ) % 2 = 1) by cases rc c <;> fin_cases b <;> rfl, he]
      rfl
    · exact hbound i
  have hpos : ∀ c, D'.isPositive (e c) = (D.isPositive c ^^ rev (s (c, true)).1 ^^ rc c) := by
    intro c
    obtain ⟨hm, -, hsign⟩ := hcross c
    have hsign' := (hcross' (e c)).2.2
    simp only [he, (hNsh _ (hpd (hs _).1)).2.1] at hsign'
    have hX := hg.transverse _ _ (hs (c, true)).1 (hs (c, false)).1 (hinj.ne (by simp)) hm
    change planeCross _ _ ≠ 0 at hX
    rw [Bool.eq_iff_iff, hsign']
    have hmul : ∀ (a b : ℝ) (u v : ℝ × ℝ),
        planeCross (a • u) (b • v) = a * b * planeCross u v := fun a b u v => by
      simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hmul]
    exact reversed_sign_iff hX hsign
  have hout : ∀ x, D'.isOutgoing (φ x) =
      (D.isOutgoing x ^^ rev (D.placeParam T s x).1) := by
    rintro (⟨c, b⟩ | i)
    · show (![false, D'.isPositive (e c), true, !D'.isPositive (e c)] :
          Fin 4 → Bool) (b + if rc c then 2 else 0) = _
      rw [hpos]
      exact isOutgoing_halfTurn (D.isPositive c) (fun b => rev (s (c, b)).1) b
    · obtain ⟨a, b, hab⟩ : ∃ (a : Fin T.numArcs) (b : Fin 2),
          T.boundaryParam i = (.inl a, ((b : ℕ) : ℝ)) :=
        ⟨_, _, rfl⟩
      show D'.isInward i = (D.isInward i ^^ rev (T.boundaryParam i).1)
      have h0 := hin i
      rw [hab] at h0
      rw [Bool.eq_iff_iff, hin', hbound, hab]
      show ε (.inl a) * ((b : ℕ) : ℝ) + β (.inl a) = 0 ↔ (D.isInward i ^^ r a) = true
      revert h0
      cases hi : r a <;> cases D.isInward i <;> fin_cases b <;> simp [hεl, hβl, hi]
  have hpsd : ∀ x, (D.placeParam T s x).2 ∈ T.domain (D.placeParam T s x).1 := by
    rintro (x | i)
    exacts [(hs _).1, T.boundaryParam_mem_domain i]
  have key : ∀ x, D.isOutgoing x = true → φ (D.edge x) = D'.edge (φ x) := by
    intro x hx
    obtain ⟨h₁, δ, l, hδ, -, hl, hl0, hno⟩ : (D.placeParam T s (D.edge x)).1 =
        (D.placeParam T s x).1 ∧ ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ δ ≤ 1 ∧
          (D.placeParam T s x).2 + δ = (D.placeParam T s (D.edge x)).2 + k ∧
          (∀ a, (D.placeParam T s x).1 = Sum.inl a → k = 0) ∧
          ∀ u ∈ Ioo (D.placeParam T s x).2 ((D.placeParam T s x).2 + δ),
            ¬ T.IsDoublePoint ((D.placeParam T s x).1, u) := hedge x hx
    obtain ⟨-, jx, hjx, ex⟩ := hN _ (hpd (hpsd x))
    obtain ⟨-, jy, hjy, ey⟩ := hN _ (hpd (hpsd (D.edge x)))
    have hxd := hpsd x
    have hyd := hpsd (D.edge x)
    have hox := hout x
    have hoy := hout (D.edge x)
    rw [h₁] at ey hjy hyd hoy
    set c := (D.placeParam T s x).1 with hc
    set t := (D.placeParam T s x).2
    set w := (D.placeParam T s (D.edge x)).2
    have hl' : T.IsPeriod c l := by
      rcases hcc : c with a | a
      exacts [hl0 a hcc, trivial]
    have hvp : ∀ v ∈ Ioo t (t + δ), v ∈ T.paramSet c := by
      intro v hv
      rcases hcc : c with a | a
      · rw [hcc] at hxd hyd
        have hx' : t ∈ Icc (0 : ℝ) 1 := hxd
        have hy' : w ∈ Icc (0 : ℝ) 1 := hyd
        rw [hl0 a hcc, Int.cast_zero, add_zero] at hl
        exact ⟨hx'.1.trans hv.1.le, by linarith [hv.2, hy'.2]⟩
      · trivial
    rw [isOutgoing_edge, hx] at hoy
    rw [hx] at hox
    cases hr : rev c <;> rw [hr] at hox hoy <;> simp at hox hoy
    · refine (edge_eq_of_gap hinj' hs' hoy hox (hedge' _ hox) ?_ hδ (k' := l + jx - jy)
        ?_ ?_ ?_).symm
      · rw [hpar, hpar]; exact h₁
      · rw [hpar, hpar, ex, ey, show ε c = 1 by simp [ε, hr]]
        push_cast; linarith
      · intro a ha
        rw [hpar] at ha
        have hca : c = Sum.inl a := ha
        rw [hca] at hjx hjy hl'
        simp [show jx = 0 from hjx, show jy = 0 from hjy, show l = 0 from hl']
      · rw [hpar, ex]
        intro u hu
        have e1 : ε c = 1 := by simp [ε, hr]
        rw [e1] at hu
        have hv : u - β c - jx ∈ Ioo t (t + δ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        show ¬ T'.IsDoublePoint (c, u)
        rw [show u = ε c * (u - β c - jx) + β c + jx by rw [e1]; ring, hdp c _ (hvp _ hv) jx hjx]
        exact hno _ hv
    · have := edge_eq_of_gap hinj' hs' hox hoy (hedge' _ hoy) (δ' := δ)
        (k' := l + jy - jx) (y := φ x) (by rw [hpar, hpar]; exact h₁.symm) hδ
        (by rw [hpar, hpar, ex, ey, show ε c = -1 by simp [ε, hr]]; push_cast; linarith)
        (fun a ha => by
          rw [hpar] at ha
          have hca : c = Sum.inl a := h₁.symm.trans ha
          rw [hca] at hjx hjy hl'
          simp [show jx = 0 from hjx, show jy = 0 from hjy, show l = 0 from hl'])
        (by
          rw [hpar, ey]
          intro u hu
          have e1 : ε c = -1 := by simp [ε, hr]
          rw [e1] at hu
          have hv : -u + β c + (jy + l : ℤ) ∈ Ioo t (t + δ) := by
            push_cast
            constructor <;> [linarith [hu.2]; linarith [hu.1]]
          show ¬ T'.IsDoublePoint ((D.placeParam T s (D.edge x)).1, u)
          rw [h₁, show u = ε c * (-u + β c + (jy + l : ℤ)) + β c + (jy + l : ℤ) by rw [e1]; ring,
            hdp c _ (hvp _ hv) _ (hjy.add hl')]
          exact hno _ hv)
      rw [← this, D'.edge_edge]
  intro x
  by_cases hx : D.isOutgoing x = true
  · exact key x hx
  · have hx' : D.isOutgoing (D.edge x) = true := by
      rw [isOutgoing_edge]
      simpa using hx
    have h2 := key _ hx'
    rw [D.edge_edge] at h2
    show φ (D.edge x) = D'.edge (φ x)
    rw [h2, D'.edge_edge]

/-- The code with its orientation forgotten depends only on the points of the tangle. -/
theorem IsProjectionOf.isIso_of_image_eq (h : D.IsProjectionOf T) {T' : Tangle n m}
    (h' : D'.IsProjectionOf T') (hi : T.image = T'.image) :
    D.toUnorientedVirtualTangleDiagram.IsIso D'.toUnorientedVirtualTangleDiagram := by
  obtain ⟨e, f, r, r', g, k, ha, hc⟩ := exists_match (T := T) (T' := T') .refl
    (fun _ _ _ => rfl) (by simp [AmbientIsotopy.refl, hi])
  refine h.isIso_reverseComponents (r := r) (r' := r') (h'.of_reparam (γ := id) differentiable_id
    (fun x => by simp) rfl rfl e.symm f.symm (fun j => (g (e.symm j)).symm)
    (fun j => (k (f.symm j)).symm) (fun j t ht => ?_) fun j t => ?_)
  · rw [mapHeight_eq_self _ (rfl)]
    have := ha (e.symm j) _ ((g (e.symm j)).symm.mem_Icc ht)
    rw [show (g (e.symm j)).toFun ((g (e.symm j)).symm.toFun t) = t from
      (g (e.symm j)).toFun_symm t, e.apply_symm_apply] at this
    refine Eq.trans ?_ this
    show (if r _ then T.arc _ (1 - _) else T.arc _ _) = T.arc _ (if r _ then 1 - _ else _)
    cases r (e.symm j) <;> rfl
  · rw [mapHeight_eq_self _ (rfl)]
    have := hc (f.symm j) ((k (f.symm j)).symm.toFun t)
    rw [show (k (f.symm j)).toFun ((k (f.symm j)).symm.toFun t) = t from
      (k (f.symm j)).toFun_symm t, f.apply_symm_apply] at this
    refine Eq.trans ?_ this
    show (if r' _ then T.circle _ (-_) else T.circle _ _) = T.circle _ (if r' _ then -_ else _)
    cases r' (f.symm j) <;> rfl

end VirtualTangleDiagram

end Canon
