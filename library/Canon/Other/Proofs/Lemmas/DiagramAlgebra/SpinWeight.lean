import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapCup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# The weights of the spin model on planar matchings

A colouring of the points of a matching of one line by two signs has weight zero unless every arc
joins opposite signs, and otherwise one factor `q` for every arc with `+` at its right end. These
are the coordinates of a nested product of quantum determinants. Capping two neighbouring points
contracts the weight with `q⁻¹` at `+-` and `1` at `-+`.
-/

namespace Canon.PlanarMatching

open Function Sum

variable {n l : ℕ} {R : Type*} [CommRing R]

/-- The other end of the arc at a point of a matching of one line. -/
def mate (D : PlanarMatching l 0) (a : Fin l) : Fin l :=
  (D.partner (inl a)).elim id Fin.elim0

/-- The partner of a point is its mate. -/
theorem partner_inl_eq (D : PlanarMatching l 0) (a : Fin l) :
    D.partner (inl a) = inl (D.mate a) := by
  unfold mate
  rcases D.partner (inl a) with b | b
  · rfl
  · exact b.elim0

/-- Taking mates is involutive. -/
@[simp] theorem mate_mate (D : PlanarMatching l 0) (a : Fin l) : D.mate (D.mate a) = a := by
  have h := D.partner_partner (inl a)
  rw [partner_inl_eq, partner_inl_eq] at h
  exact inl_injective h

/-- No point is its own mate. -/
theorem mate_ne (D : PlanarMatching l 0) (a : Fin l) : D.mate a ≠ a := fun h =>
  D.partner_ne (inl a) (by rw [partner_inl_eq, h])

/-- Being the mate of a point is symmetric. -/
theorem eq_mate_iff (D : PlanarMatching l 0) {a b : Fin l} : b = D.mate a ↔ D.mate b = a :=
  ⟨fun h => h ▸ mate_mate D a, fun h => by rw [← h, mate_mate]⟩

/-- The mate of a point between the ends of an arc lies between them. -/
theorem mate_mem_of_mem (D : PlanarMatching l 0) {a b : Fin l} (h₁ : a < b)
    (h₂ : b < D.mate a) : a < D.mate b ∧ D.mate b < D.mate a := by
  have h := D.boundaryPosition_partner_mem (x := inl a) (y := inl b) h₁
    (by rw [partner_inl_eq]; exact h₂)
  simpa [partner_inl_eq] using h

/-- Matchings of one line with the same mates are equal. -/
theorem ext_mate {D E : PlanarMatching l 0} (h : ∀ a, D.mate a = E.mate a) : D = E :=
  PlanarMatching.ext (funext fun x => by
    rcases x with a | a
    · rw [partner_inl_eq, partner_inl_eq, h]
    · exact a.elim0)

/-- Inside an arc some arc joins neighbouring points. -/
theorem exists_mate_eq_succ (D : PlanarMatching l 0) {a b : Fin l} (hab : a < b)
    (h : D.mate a = b) : ∃ i j : Fin l, a ≤ i ∧ j ≤ b ∧ (j : ℕ) = i + 1 ∧ D.mate i = j := by
  induction hd : (b : ℕ) - a using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    by_cases hs : (b : ℕ) = a + 1
    · exact ⟨a, b, le_rfl, le_rfl, hs, h⟩
    · have hab' : (a : ℕ) < b := hab
      obtain ⟨y, hy⟩ : ∃ y : Fin l, (y : ℕ) = a + 1 := ⟨⟨a + 1, by omega⟩, rfl⟩
      have hay : a < y := Fin.lt_def.2 (by omega)
      obtain ⟨hz₁, hz₂⟩ := D.mate_mem_of_mem hay (Fin.lt_def.2 (by rw [h]; omega))
      rw [h] at hz₂
      have hzy : (D.mate y : ℕ) ≠ y := Fin.val_injective.ne (D.mate_ne y)
      rw [Fin.lt_def] at hz₁ hz₂
      obtain ⟨i, j, hi, hj, hij, hD⟩ :=
        ih ((D.mate y : ℕ) - y) (by omega) (a := y) (b := D.mate y) (Fin.lt_def.2 (by omega)) rfl
          rfl
      exact ⟨i, j, hay.le.trans hi, hj.trans (Fin.le_def.2 (by omega)), hij, hD⟩

/-- Matchings of one line with the same left ends are equal. -/
theorem eq_of_left_ends {D E : PlanarMatching l 0}
    (h : ∀ a, a < D.mate a ↔ a < E.mate a) : D = E := by
  suffices H : ∀ a, D.mate a < a → D.mate a = E.mate a by
    refine ext_mate fun a => ?_
    rcases (D.mate_ne a).lt_or_gt with ha | ha
    · exact H a ha
    · have := H (D.mate a) (by rwa [mate_mate])
      rw [mate_mate] at this
      exact (eq_mate_iff E).2 this.symm
  suffices key : ∀ {D E : PlanarMatching l 0}, (∀ a, a < D.mate a ↔ a < E.mate a) → ∀ a : Fin l,
      (∀ b < a, D.mate b < b → D.mate b = E.mate b) → D.mate a < a → ¬E.mate a < D.mate a by
    intro a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
      intro ha
      have hEa : E.mate a < a :=
        (E.mate_ne a).lt_or_gt.resolve_right fun e => not_lt.2 ha.le ((h a).2 e)
      have hE : ∀ b < a, E.mate b < b → E.mate b = D.mate b := fun b hb hb' =>
        (ih b hb ((D.mate_ne b).lt_or_gt.resolve_right fun e => not_lt.2 hb'.le ((h b).1 e))).symm
      rcases lt_trichotomy (D.mate a) (E.mate a) with hlt | heq | hlt
      · exact absurd hlt (key (fun b => (h b).symm) a hE hEa)
      · exact heq
      · exact absurd hlt (key h a ih ha)
  intro D E h a ih ha hlt
  set y := D.mate a with hy
  obtain ⟨h₁, h₂⟩ := E.mate_mem_of_mem (a := E.mate a) hlt (by rwa [mate_mate])
  rw [mate_mate] at h₂
  have hyE : y < E.mate y := (h y).1 (by simpa [hy] using ha)
  have hz : D.mate (E.mate y) < E.mate y :=
    (D.mate_ne _).lt_or_gt.resolve_right fun e => by
      have := (h _).1 e
      rw [mate_mate] at this
      exact not_lt.2 hyE.le this
  have := ih _ h₂ hz
  rw [mate_mate, hy] at this
  exact h₂.ne ((eq_mate_iff D).2 this ▸ (mate_mate D a))

/-- The factor of a point in the weight of a colouring. -/
def spinFactor (q : R) (u v : Bool) (p : Prop) [Decidable p] : R :=
  if v = u then 0 else if u = true ∧ p then q else 1

/-- The weight of a colouring (`true` for `+`) of the points of a matching of one line. -/
def spinWeight (q : R) (D : PlanarMatching l 0) (w : Fin l → Bool) : R :=
  ∏ a, spinFactor q (w a) (w (D.mate a)) (D.mate a < a)

/-- A colouring of non-zero weight gives opposite signs to the ends of each arc. -/
theorem apply_mate_of_spinWeight_ne_zero {q : R} {D : PlanarMatching l 0} {w : Fin l → Bool}
    (h : spinWeight q D w ≠ 0) (a : Fin l) : w (D.mate a) = !w a := by
  by_contra hne
  refine h (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
  rw [spinFactor, if_pos]
  revert hne
  cases w a <;> cases w (D.mate a) <;> simp

/-- The colouring by `+` at left ends has weight one. -/
theorem spinWeight_leftEnds (q : R) (D : PlanarMatching l 0) :
    spinWeight q D (fun a => decide (a < D.mate a)) = 1 := by
  refine Finset.prod_eq_one fun a _ => ?_
  rcases (D.mate_ne a).lt_or_gt with h | h
  · simp [spinFactor, h, h.not_gt]
  · simp [spinFactor, h, h.not_gt]

/-- The sum of the places with `+`. -/
def plusSum (w : Fin l → Bool) : ℕ :=
  ∑ a, if w a then (a : ℕ) else 0

/-- A valid colouring has its signs `+` no further left than the left ends, with equality only
for the colouring of left ends. -/
theorem plusSum_leftEnds_le {q : R} {D : PlanarMatching l 0} {w : Fin l → Bool}
    (h : spinWeight q D w ≠ 0) :
    plusSum (fun a => decide (a < D.mate a)) ≤ plusSum w ∧
      (plusSum (fun a => decide (a < D.mate a)) = plusSum w →
        ∀ a, w a = decide (a < D.mate a)) := by
  have hw := apply_mate_of_spinWeight_ne_zero h
  let v : Fin l → Fin l := fun a => D.mate a
  let f : Fin l → ℕ := fun a =>
    (if w a then (a : ℕ) else 0) + if w (D.mate a) then (D.mate a : ℕ) else 0
  let g : Fin l → ℕ := fun a =>
    (if a < D.mate a then (a : ℕ) else 0) + if D.mate a < a then (D.mate a : ℕ) else 0
  have hsum : ∀ u : Fin l → ℕ, ∑ a, u (D.mate a) = ∑ a, u a :=
    Equiv.sum_comp (Involutive.toPerm _ D.mate_mate)
  have hf : ∑ a, f a = 2 * plusSum w := by
    rw [Finset.sum_add_distrib, hsum fun a => if w a then (a : ℕ) else 0, two_mul]
    rfl
  have hg : ∑ a, g a = 2 * plusSum fun a => decide (a < D.mate a) := by
    rw [Finset.sum_add_distrib, two_mul]
    refine congrArg₂ (· + ·) (by simp [plusSum]) ?_
    rw [← hsum fun a => if D.mate a < a then (D.mate a : ℕ) else 0]
    simp [plusSum]
  have hle : ∀ a, g a ≤ f a ∧ (g a = f a → w a = decide (a < D.mate a)) := by
    intro a
    have hne : (D.mate a : ℕ) ≠ a := Fin.val_injective.ne (D.mate_ne a)
    simp only [f, g, hw a, Fin.lt_def]
    cases w a <;> simp <;> split_ifs <;> omega
  refine ⟨?_, fun heq a => (hle a).2 ?_⟩
  · have := Finset.sum_le_sum (s := Finset.univ) fun a _ => (hle a).1
    omega
  · exact (Finset.sum_eq_sum_iff_of_le fun a _ => (hle a).1).1 (by omega) a (Finset.mem_univ a)

/-- The colouring of a line made from one of two neighbouring points and one of the others. -/
def insertPair (i : Fin (n + 1)) (b : Bool) (w : Fin n → Bool) : Fin (n + 2) → Bool :=
  fun a => Sum.elim ![b, !b] w ((skipEquiv i).symm a)

/-- The signs of a colouring with an inserted pair. -/
@[simp] theorem insertPair_skip (i : Fin (n + 1)) (b : Bool) (w : Fin n → Bool)
    (z : Fin 2 ⊕ Fin n) : insertPair i b w (skipEquiv i z) = Sum.elim ![b, !b] w z := by
  simp [insertPair]

/-- The order of the points that remain. -/
theorem skipEquiv_inr_lt_iff (i : Fin (n + 1)) {a b : Fin n} :
    skipEquiv i (inr a) < skipEquiv i (inr b) ↔ a < b := by
  simp only [Fin.lt_def, skipEquiv_inr]
  split_ifs <;> omega

/-- The product over all points, the two at `i` first. -/
theorem prod_skipEquiv (i : Fin (n + 1)) (f : Fin (n + 2) → R) :
    ∏ a, f a = f (skipEquiv i (inl 0)) * f (skipEquiv i (inl 1)) *
      ∏ x, f (skipEquiv i (inr x)) := by
  rw [← (skipEquiv i).prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]

/-- The weight of a matching with an inserted cap. -/
theorem spinWeight_insertCap (q : R) (i : Fin (n + 1)) (D : PlanarMatching n 0) (b : Bool)
    (w : Fin n → Bool) :
    spinWeight q (insertCap i D) (insertPair i b w) =
      (if b then 1 else q) * spinWeight q D w := by
  have hs : ∀ s : Fin 2, (insertCap i D).mate (skipEquiv i (inl s)) =
      skipEquiv i (inl s.rev) := fun s => inl_injective (by
    rw [← partner_inl_eq, insertCap_partner_inl])
  have hx : ∀ x, (insertCap i D).mate (skipEquiv i (inr x)) = skipEquiv i (inr (D.mate x)) :=
    fun x => inl_injective (by
      rw [← partner_inl_eq]
      have := insertCap_partner i D (inr (inl x))
      rw [Sum.map_inr, partner_inl_eq] at this
      exact this)
  rw [spinWeight, prod_skipEquiv i, spinWeight]
  simp only [hs, hx, insertPair_skip, Sum.elim_inl, Sum.elim_inr, spinFactor,
    skipEquiv_inr_lt_iff, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]
  congr 1
  cases b <;> simp [Fin.lt_def]

/-- The arcs of a matching capped at two neighbouring points that no arc joins, and the absence
of loops. -/
theorem cupAt_comp_mate (i : Fin (n + 1)) (D : PlanarMatching (n + 2) 0)
    (hi : D.mate (skipEquiv i (inl 0)) ≠ skipEquiv i (inl 1)) :
    loopCount (cupAt i) D = 0 ∧
    ∃ j k : Fin n, j ≠ k ∧
      D.mate (skipEquiv i (inl 0)) = skipEquiv i (inr j) ∧
      D.mate (skipEquiv i (inl 1)) = skipEquiv i (inr k) ∧
      ((cupAt i).comp D).mate j = k ∧
      ∀ x, x ≠ j → x ≠ k →
        D.mate (skipEquiv i (inr x)) = skipEquiv i (inr (((cupAt i).comp D).mate x)) := by
  have hne : ∀ s : Fin 2, ∃ x, D.mate (skipEquiv i (inl s)) = skipEquiv i (inr x) := by
    intro s
    obtain ⟨z, hz⟩ := (skipEquiv i).surjective (D.mate (skipEquiv i (inl s)))
    rcases z with t | x
    · exfalso
      have h := D.mate_ne (skipEquiv i (inl s))
      rw [← hz] at h
      fin_cases s <;> fin_cases t <;> simp at h
      · exact hi hz.symm
      · refine hi ?_
        conv_rhs => rw [← mate_mate D (skipEquiv i (inl 1))]
        exact congrArg D.mate hz
    · exact ⟨x, hz.symm⟩
  obtain ⟨j, hj⟩ := hne 0
  obtain ⟨k, hk⟩ := hne 1
  have hjk : j ≠ k := fun e => by
    have := congrArg D.mate (hj.trans ((congrArg (fun x => skipEquiv i (inr x)) e).trans hk.symm))
    rw [mate_mate, mate_mate] at this
    simp at this
  have low : ∀ x : Fin n, (stackSetoid (cupAt i) D).r (outer (inl x))
      (inr (inl (skipEquiv i (inr x)))) := fun x => by
    have h := stackSetoid_rel_lower (cupAt i) D (inl x)
    rw [cupAt_partner_inl] at h
    exact h
  have upp : ∀ a : Fin (n + 2), (stackSetoid (cupAt i) D).r (inr (inl a))
      (inr (inl (D.mate a))) := fun a => by
    have h := stackSetoid_rel_upper (cupAt i) D (inl a)
    rw [partner_inl_eq] at h
    exact h
  have mid : ∀ s : Fin 2, (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inl s))))
      (inr (inl (skipEquiv i (inl s.rev)))) := fun s => by
    have h := stackSetoid_rel_lower (cupAt i) D (inr (skipEquiv i (inl s)))
    rw [cupAt_partner_inr] at h
    exact h
  have hmate : ∀ {x y : Fin n}, x ≠ y →
      (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inr x))))
        (inr (inl (skipEquiv i (inr y)))) → ((cupAt i).comp D).mate x = y := by
    intro x y hxy h
    have h' : ((cupAt i).comp D).partner (inl x) = inl y := (stackPartner_eq_iff _ _).2
      ⟨inl_injective.ne hxy.symm, .trans _ _ _ (low x) (.trans _ _ _ h (.symm _ _ (low y)))⟩
    rw [partner_inl_eq] at h'
    exact inl_injective h'
  have h₀ : (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inl 0))))
      (inr (inl (skipEquiv i (inr j)))) := hj ▸ upp _
  have h₁ : (stackSetoid (cupAt i) D).r (inr (inl (skipEquiv i (inl 1))))
      (inr (inl (skipEquiv i (inr k)))) := hk ▸ upp _
  refine ⟨loopCount_eq_zero fun a => ?_, j, k, hjk, hj, hk, hmate hjk
    (.trans _ _ _ (.symm _ _ h₀) (.trans _ _ _ (mid 0) h₁)), fun x hxj hxk => ?_⟩
  · obtain ⟨z, rfl⟩ := (skipEquiv i).surjective a
    rcases z with s | x
    · fin_cases s
      · exact ⟨inl j, .trans _ _ _ h₀ (.symm _ _ (low j))⟩
      · exact ⟨inl k, .trans _ _ _ h₁ (.symm _ _ (low k))⟩
    · exact ⟨inl x, .symm _ _ (low x)⟩
  · obtain ⟨z, hz⟩ := (skipEquiv i).surjective (D.mate (skipEquiv i (inr x)))
    rcases z with s | y
    · have := congrArg D.mate hz
      rw [mate_mate] at this
      fin_cases s
      · exact absurd (inr_injective ((skipEquiv i).injective (hj.symm.trans this))) hxj.symm
      · exact absurd (inr_injective ((skipEquiv i).injective (hk.symm.trans this))) hxk.symm
    · have hxy : x ≠ y := fun e => D.mate_ne (skipEquiv i (inr x)) (by rw [← hz, e])
      rw [← hz, hmate hxy (hz ▸ upp _)]

/-- The product of two factors at the ends of an arc separated from all others. -/
theorem prod_eq_mul_prod_erase {j k : Fin n} (hjk : j ≠ k) (f : Fin n → R) :
    ∏ x, f x = f j * f k * ∏ x ∈ ((Finset.univ : Finset (Fin n)).erase j).erase k, f x := by
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ f (a := k) (by simp [hjk.symm]), mul_assoc]

/-- Contracting the weight at two neighbouring points is capping the diagram. -/
theorem spinWeight_cupAt_comp {q q' : R} (hq : q' * q = 1) (i : Fin (n + 1))
    (D : PlanarMatching (n + 2) 0) (w : Fin n → Bool) :
    q' * spinWeight q D (insertPair i true w) + spinWeight q D (insertPair i false w) =
      (q + q') ^ loopCount (cupAt i) D * spinWeight q ((cupAt i).comp D) w := by
  by_cases hi : D.mate (skipEquiv i (inl 0)) = skipEquiv i (inl 1)
  · obtain ⟨D', rfl⟩ := D.exists_eq_insertCap i (by
      rw [show i.castSucc = skipEquiv i (inl 0) from Fin.ext (by simp),
        show i.succ = skipEquiv i (inl 1) from Fin.ext (by simp), partner_inl_eq, hi])
    obtain ⟨hc, hl⟩ := cupAt_comp_capAt_self (n := n) i
    obtain ⟨hc', hl'⟩ := capAt_comp i D'
    have hloop := loopCount_assoc (cupAt i) (capAt i) D'
    rw [hc, hl, hl', hc'] at hloop
    have hid : loopCount (PlanarMatching.id n) D' = 0 := loopCount_eq_zero fun a =>
      ⟨inl a, .symm _ _ (stackSetoid_id_left D' a)⟩
    have hcomp : (cupAt i).comp (insertCap i D') = D' := by
      rw [← hc', ← comp_assoc, hc]
      exact comp_eq_of_forall fun x => by
        rcases x with x | x
        · have h₀ := stackSetoid_rel_upper (PlanarMatching.id n) D' (inl x)
          rw [partner_inl_eq] at h₀ ⊢
          exact .trans _ _ _ (stackSetoid_id_left D' x) (.trans _ _ _ h₀
            (.symm _ _ (stackSetoid_id_left D' _)))
        · exact x.elim0
    rw [hcomp, spinWeight_insertCap, spinWeight_insertCap, show loopCount (cupAt i) (insertCap i D')
      = 1 by omega]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  · obtain ⟨hl, j, k, hjk, hj, hk, hjk', hrest⟩ := cupAt_comp_mate i D hi
    set E := (cupAt i).comp D
    have hkj : E.mate k = j := by rw [← hjk', mate_mate]
    have hj' : D.mate (skipEquiv i (inr j)) = skipEquiv i (inl 0) := by rw [← hj, mate_mate]
    have hk' : D.mate (skipEquiv i (inr k)) = skipEquiv i (inl 1) := by rw [← hk, mate_mate]
    let P := ∏ x ∈ ((Finset.univ : Finset (Fin n)).erase j).erase k,
      spinFactor q (w x) (w (E.mate x)) (E.mate x < x)
    have hD : ∀ b, spinWeight q D (insertPair i b w) =
        (spinFactor q b (w j) (skipEquiv i (inr j) < skipEquiv i (inl 0)) *
          spinFactor q (!b) (w k) (skipEquiv i (inr k) < skipEquiv i (inl 1))) *
        (spinFactor q (w j) b (skipEquiv i (inl 0) < skipEquiv i (inr j)) *
          spinFactor q (w k) (!b) (skipEquiv i (inl 1) < skipEquiv i (inr k)) * P) := by
      intro b
      rw [spinWeight, prod_skipEquiv i]
      refine congrArg₂ (· * ·) ?_ ((prod_eq_mul_prod_erase hjk _).trans ?_)
      · simp [hj, hk]
      · refine congrArg₂ (· * ·) (by simp [hj', hk']) (Finset.prod_congr rfl fun x hx => ?_)
        simp only [Finset.mem_erase] at hx
        simp [hrest x hx.2.1 hx.1, spinFactor, skipEquiv_inr_lt_iff]
    have hE : spinWeight q E w =
        spinFactor q (w j) (w k) (k < j) * spinFactor q (w k) (w j) (j < k) * P := by
      rw [spinWeight, prod_eq_mul_prod_erase hjk]
      simp [hjk', hkj, P]
    rw [hl, hE, hD, hD, pow_zero, one_mul]
    have hjk'' : (j : ℕ) ≠ k := Fin.val_injective.ne hjk
    have hn₁ := D.noncrossing (inl (skipEquiv i (inl 0))) (inl (skipEquiv i (inl 1)))
    have hn₂ := D.noncrossing (inl (skipEquiv i (inr j))) (inl (skipEquiv i (inl 1)))
    have hn₃ := D.noncrossing (inl (skipEquiv i (inl 0))) (inl (skipEquiv i (inr k)))
    have hn₄ := D.noncrossing (inl (skipEquiv i (inr j))) (inl (skipEquiv i (inr k)))
    have hn₅ := D.noncrossing (inl (skipEquiv i (inr k))) (inl (skipEquiv i (inr j)))
    have hn₆ := D.noncrossing (inl (skipEquiv i (inr k))) (inl (skipEquiv i (inl 0)))
    have hn₇ := D.noncrossing (inl (skipEquiv i (inl 1))) (inl (skipEquiv i (inr j)))
    have hn₈ := D.noncrossing (inl (skipEquiv i (inl 1))) (inl (skipEquiv i (inl 0)))
    simp only [partner_inl_eq, hj, hk, hj', hk', boundaryPosition_inl, skipEquiv_inl,
      skipEquiv_inr, Fin.val_zero, Fin.val_one] at hn₁ hn₂ hn₃ hn₄ hn₅ hn₆ hn₇ hn₈
    suffices key : ∀ u v : Bool,
        q' * (spinFactor q true u (skipEquiv i (inr j) < skipEquiv i (inl 0)) *
            spinFactor q false v (skipEquiv i (inr k) < skipEquiv i (inl 1)) *
          (spinFactor q u true (skipEquiv i (inl 0) < skipEquiv i (inr j)) *
            spinFactor q v false (skipEquiv i (inl 1) < skipEquiv i (inr k)))) +
        spinFactor q false u (skipEquiv i (inr j) < skipEquiv i (inl 0)) *
            spinFactor q true v (skipEquiv i (inr k) < skipEquiv i (inl 1)) *
          (spinFactor q u false (skipEquiv i (inl 0) < skipEquiv i (inr j)) *
            spinFactor q v true (skipEquiv i (inl 1) < skipEquiv i (inr k))) =
        spinFactor q u v (k < j) * spinFactor q v u (j < k) by
      have := congrArg (· * P) (key (w j) (w k))
      simp only [Bool.not_true, Bool.not_false]
      linear_combination this
    have hside : ∀ (x : Fin n) (s : Fin 2),
        (skipEquiv i (inr x) < skipEquiv i (inl s) ↔ (x : ℕ) < i) ∧
        (skipEquiv i (inl s) < skipEquiv i (inr x) ↔ ¬(x : ℕ) < i) := by
      intro x s
      simp only [Fin.lt_def, skipEquiv_inl, skipEquiv_inr]
      split_ifs <;> omega
    have hkj' : (k : ℕ) < i → (j : ℕ) < i := by
      intro ck
      by_contra cj
      simp only [cj, ck, if_true, if_false] at hn₁ hn₂ hn₃ hn₄ hn₅ hn₆ hn₇ hn₈
      omega
    have horder : k < j ↔ ((j : ℕ) < i ↔ (k : ℕ) < i) := by
      rw [Fin.lt_def]
      by_cases cj : (j : ℕ) < i <;> by_cases ck : (k : ℕ) < i <;>
        simp only [cj, ck, if_true, if_false, iff_self, iff_false, iff_true, not_true]
          at hn₁ hn₂ hn₃ hn₄ ⊢ <;>
        simp only [cj, ck, if_true, if_false] at hn₅ hn₆ hn₇ hn₈ <;>
        (try have := hkj' (by omega)) <;> omega
    have hgt : j < k ↔ ¬k < j :=
      ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne hjk⟩
    intro u v
    simp only [spinFactor, hside, hgt, horder]
    by_cases cj : (j : ℕ) < i <;> by_cases ck : (k : ℕ) < i <;>
      first
      | exact absurd (hkj' ck) cj
      | (cases u <;> cases v <;> simp [cj, ck, hq] <;> linear_combination (q : R) * hq)

end Canon.PlanarMatching
