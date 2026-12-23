import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.HeightChange
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.PairingDiagram

/-!
# Changes of parameter

A change of parameter on every component carries horizontal chords to horizontal chords with the
same weights, and reads the same diagrams from other starting points on the circles. So the
integral is unchanged.
-/

noncomputable section

open scoped ContDiff
open Set Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The curves read through changes of parameter. -/
def reparamCurves (φ : Fin n → CircleReparam) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i => γ i ∘ (φ i).toFun

variable {φ : Fin n → CircleReparam}

/-- The old parameter, in `[0, 1)`, of a new one. -/
def oldParam (φ : Fin n → CircleReparam) (a : Fin n × ℝ) : Fin n × ℝ :=
  (a.1, Int.fract ((φ a.1).toFun a.2))

/-- Closed curves take the same value at a parameter and at its fractional part. -/
lemma comp_fract (hp : ∀ i, Periodic (γ i) 1) (i : Fin n) (x : ℝ) :
    γ i (Int.fract x) = γ i x := by
  have := (hp i).sub_int_mul_eq (x := x) ⌊x⌋
  rwa [mul_one] at this

/-- The height at a new parameter. -/
lemma heightAt_reparamCurves (hp : ∀ i, Periodic (γ i) 1) (a : Fin n × ℝ) :
    heightAt (reparamCurves φ γ) a = heightAt γ (oldParam φ a) := by
  simp [heightAt, reparamCurves, oldParam, comp_fract hp]

/-- The horizontal position at a new parameter. -/
lemma positionAt_reparamCurves (hp : ∀ i, Periodic (γ i) 1) (a : Fin n × ℝ) :
    positionAt (reparamCurves φ γ) a = positionAt γ (oldParam φ a) := by
  simp [positionAt, reparamCurves, oldParam, comp_fract hp]

/-- The speed of the height at a new parameter. -/
lemma heightSpeed_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (a : Fin n × ℝ) : heightSpeed (reparamCurves φ γ) a =
      deriv (φ a.1).toFun a.2 * heightSpeed γ (oldParam φ a) := by
  rw [heightSpeed, heightSpeed, show height ∘ reparamCurves φ γ a.1 =
    (height ∘ γ a.1) ∘ (φ a.1).toFun from rfl, deriv_comp a.2
      (show DifferentiableAt ℝ (height ∘ γ a.1) _ from
        (contDiff_euclidean.1 (hγ a.1) 2).differentiable (by simp) _) ((φ a.1).differentiable _),
    mul_comm]
  congr 1
  exact ((periodic_deriv ((hp a.1).comp height)).sub_int_mul_eq
    (x := (φ a.1).toFun a.2) ⌊(φ a.1).toFun a.2⌋).symm.trans (by rw [mul_one]; rfl)

/-- The rate along a branch does not depend on the parameter. -/
lemma branchDeriv_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (a : Fin n × ℝ) : branchDeriv (reparamCurves φ γ) a = branchDeriv γ (oldParam φ a) := by
  have hz : ContDiff ℝ ∞ (horizontal ∘ γ a.1) :=
    (funext fun s => horizontalCLM_apply (γ a.1 s) :
      horizontalCLM ∘ γ a.1 = horizontal ∘ γ a.1) ▸ horizontalCLM.contDiff.comp (hγ a.1)
  rw [branchDeriv, branchDeriv, heightSpeed_reparamCurves hγ hp,
    show horizontal ∘ reparamCurves φ γ a.1 = (horizontal ∘ γ a.1) ∘ (φ a.1).toFun from rfl,
    deriv.scomp a.2 (hz.differentiable (by simp) _) ((φ a.1).differentiable _)]
  have hd : deriv (horizontal ∘ γ a.1) ((φ a.1).toFun a.2) =
      deriv (horizontal ∘ γ (oldParam φ a).1) (oldParam φ a).2 := by
    refine ((periodic_deriv ((hp a.1).comp horizontal)).sub_int_mul_eq
      (x := (φ a.1).toFun a.2) ⌊(φ a.1).toFun a.2⌋).symm.trans ?_
    rw [mul_one]; rfl
  rw [hd, Complex.real_smul, Complex.ofReal_mul,
    mul_div_mul_left _ _ (by exact_mod_cast ((φ a.1).deriv_pos a.2).ne')]

/-- The sign of an end does not depend on the parameter. -/
lemma downSign_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (a : Fin n × ℝ) : downSign (reparamCurves φ γ) a = downSign γ (oldParam φ a) := by
  have h := (φ a.1).deriv_pos a.2
  simp only [downSign, heightSpeed_reparamCurves hγ hp, mul_neg_iff, h, h.not_gt, true_and,
    false_and, or_false]

/-- The old parameters determine the new ones in one period. -/
lemma injOn_oldParam : InjOn (oldParam φ) {a | a.2 ∈ Ico (0 : ℝ) 1} := by
  rintro ⟨i, s⟩ hs ⟨j, s'⟩ hs' h
  simp only [oldParam, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
  have e : (φ i).toFun s = (φ i).toFun (s' + k) := by rw [(φ i).map_add_int]; linarith
  have := (φ i).strictMono.injective e
  simp only [mem_ofPred_eq, mem_Ico] at hs hs'
  have hk0 : k = 0 := by
    have h1 : ((k : ℤ) : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < k := by linarith
    norm_cast at h1 h2
    omega
  subst hk0
  simpa using this

/-- Every old parameter in one period comes from a new one in one period. -/
lemma exists_oldParam_eq {b : Fin n × ℝ} (hb : b.2 ∈ Ico (0 : ℝ) 1) :
    ∃ a : Fin n × ℝ, a.2 ∈ Ico (0 : ℝ) 1 ∧ oldParam φ a = b := by
  obtain ⟨x, hx⟩ := (φ b.1).surjective b.2
  refine ⟨(b.1, Int.fract x), ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩
  have e : (φ b.1).toFun (Int.fract x) = b.2 + ((-⌊x⌋ : ℤ) : ℝ) := by
    rw [← hx, ← (φ b.1).map_add_int]
    congr 1
    push_cast
    rw [Int.fract]; ring
  simp only [oldParam, e]
  exact Prod.ext rfl (by rw [Int.fract_add_intCast, Int.fract_eq_self.2 hb])

/-- The levels do not depend on the parameters. -/
lemma levels_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1) :
    levels (reparamCurves φ γ) = levels γ := by
  have hs : ∀ b, ∃ a, heightAt (reparamCurves φ γ) a = heightAt γ b ∧
      heightSpeed (reparamCurves φ γ) a = deriv (φ a.1).toFun a.2 * heightSpeed γ b := by
    rintro ⟨i, x⟩
    obtain ⟨s, rfl⟩ := (φ i).surjective x
    refine ⟨(i, s), rfl, ?_⟩
    rw [heightSpeed, heightSpeed, show height ∘ reparamCurves φ γ i =
      (height ∘ γ i) ∘ (φ i).toFun from rfl, deriv_comp s
        (show DifferentiableAt ℝ (height ∘ γ i) _ from
          (contDiff_euclidean.1 (hγ i) 2).differentiable (by simp) _) ((φ i).differentiable _),
      mul_comm]
  ext t
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    refine ⟨⟨_, (heightAt_reparamCurves hp a).symm⟩, fun b hb h0 => ?_⟩
    obtain ⟨a', e, e'⟩ := hs b
    exact h a' (e.trans hb) (by rw [e', h0, mul_zero])
  · rintro ⟨⟨b, rfl⟩, h⟩
    obtain ⟨a', e, -⟩ := hs b
    refine ⟨⟨a', e⟩, fun a ha => ?_⟩
    rw [heightSpeed_reparamCurves hγ hp]
    exact mul_ne_zero ((φ a.1).deriv_pos a.2).ne' (h _ ((heightAt_reparamCurves hp a) ▸ ha))

/-- The order in which the two ends of a chord are listed. -/
def IsOrdered (c : (Fin n × ℝ) × (Fin n × ℝ)) : Prop :=
  c.1.1 < c.2.1 ∨ c.1.1 = c.2.1 ∧ c.1.2 < c.2.2

open scoped Classical in
/-- The old chord of a new one. -/
def oldChord (φ : Fin n → CircleReparam) (c : (Fin n × ℝ) × (Fin n × ℝ)) :
    (Fin n × ℝ) × (Fin n × ℝ) :=
  if IsOrdered (oldParam φ c.1, oldParam φ c.2) then (oldParam φ c.1, oldParam φ c.2)
  else (oldParam φ c.2, oldParam φ c.1)

/-- Two different points are listed in one of the two orders. -/
lemma isOrdered_swap {a b : Fin n × ℝ} (hne : a ≠ b) (h : ¬IsOrdered (a, b)) :
    IsOrdered (b, a) := by
  simp only [IsOrdered, not_or, not_and, not_lt] at h
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact absurd h1 (not_lt.2 h.1)
  · exact .inr ⟨h1.symm, (h.2 h1).lt_of_ne fun e => hne (Prod.ext h1 e.symm)⟩
  · exact .inl h1

/-- Two points are not listed in both orders. -/
lemma IsOrdered.not_swap {a b : Fin n × ℝ} (h : IsOrdered (a, b)) : ¬IsOrdered (b, a) := by
  rintro (h' | ⟨e, h'⟩) <;> rcases h with h'' | ⟨e', h''⟩
  · exact lt_asymm h' h''
  · exact absurd (h' : b.1 < a.1) (not_lt.2 (e' : a.1 = b.1).le)
  · exact lt_irrefl _ (e ▸ h'' : b.1 < b.1)
  · exact lt_asymm h' h''

/-- A chord at a level goes to a chord at that level. -/
lemma oldChord_mem (hp : ∀ i, Periodic (γ i) 1) {t : ℝ} {c : (Fin n × ℝ) × (Fin n × ℝ)}
    (hc : c ∈ chordsAt (reparamCurves φ γ) t) : oldChord φ c ∈ chordsAt γ t := by
  obtain ⟨h1, h2, e1, e2, ho⟩ := hc
  rw [heightAt_reparamCurves hp] at e1 e2
  have hne : oldParam φ c.1 ≠ oldParam φ c.2 := fun e => by
    have he : c.1 = c.2 := injOn_oldParam h1 h2 e
    rcases ho with h | ⟨-, h⟩ <;> simp [he] at h
  have hI : ∀ a, (oldParam φ a).2 ∈ Ico (0 : ℝ) 1 := fun a =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  unfold oldChord
  split_ifs with h
  · exact ⟨hI _, hI _, e1, e2, h⟩
  · exact ⟨hI _, hI _, e2, e1, isOrdered_swap hne h⟩

/-- The chords at a level correspond one to one. -/
lemma bijOn_oldChord (hp : ∀ i, Periodic (γ i) 1) (t : ℝ) :
    BijOn (oldChord φ) (chordsAt (reparamCurves φ γ) t) (chordsAt γ t) := by
  refine ⟨fun c hc => oldChord_mem hp hc, fun c hc c' hc' he => ?_, fun d hd => ?_⟩
  · obtain ⟨h1, h2, -, -, ho⟩ := hc
    obtain ⟨h1', h2', -, -, ho'⟩ := hc'
    have key : (oldParam φ c.1 = oldParam φ c'.1 ∧ oldParam φ c.2 = oldParam φ c'.2) ∨
        (oldParam φ c.1 = oldParam φ c'.2 ∧ oldParam φ c.2 = oldParam φ c'.1) := by
      unfold oldChord at he
      split_ifs at he <;> simp only [Prod.mk.injEq] at he
      exacts [.inl he, .inr he, .inr ⟨he.2, he.1⟩, .inl ⟨he.2, he.1⟩]
    rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Prod.ext (injOn_oldParam h1 h1' e1) (injOn_oldParam h2 h2' e2)
    · have d1 : c.1 = c'.2 := injOn_oldParam h1 h2' e1
      have d2 : c.2 = c'.1 := injOn_oldParam h2 h1' e2
      have hsw : IsOrdered (c'.2, c'.1) := by rw [← d1, ← d2]; exact ho
      exact absurd ho' hsw.not_swap
  · obtain ⟨h1, h2, e1, e2, ho⟩ := hd
    obtain ⟨a, ha, hao⟩ := exists_oldParam_eq (φ := φ) h1
    obtain ⟨b, hb, hbo⟩ := exists_oldParam_eq (φ := φ) h2
    have hne : a ≠ b := fun e => by
      have he : d.1 = d.2 := by rw [← hao, ← hbo, e]
      rcases ho with h | ⟨-, h⟩ <;> simp [he] at h
    by_cases h : IsOrdered (a, b)
    · refine ⟨(a, b), ⟨ha, hb, ?_, ?_, h⟩, ?_⟩
      · rw [heightAt_reparamCurves hp, hao, e1]
      · rw [heightAt_reparamCurves hp, hbo, e2]
      · rw [oldChord, hao, hbo]
        exact if_pos ho
    · refine ⟨(b, a), ⟨hb, ha, ?_, ?_, isOrdered_swap hne h⟩, ?_⟩
      · rw [heightAt_reparamCurves hp, hbo, e2]
      · rw [heightAt_reparamCurves hp, hao, e1]
      · rw [oldChord, hao, hbo]
        exact if_neg (IsOrdered.not_swap (a := d.1) (b := d.2) ho)

/-- The weight of a pairing does not depend on the parameters. -/
lemma pairingWeight_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    pairingWeight (reparamCurves φ γ) P = pairingWeight γ (oldChord φ ∘ P) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [downSign_reparamCurves hγ hp, chordRate, branchDeriv_reparamCurves hγ hp,
    positionAt_reparamCurves hp, comp_apply, oldChord]
  split_ifs with h
  · rfl
  · rw [← neg_sub (branchDeriv γ _), ← neg_sub (positionAt γ _), neg_div_neg_eq]; ring

/-- The end of an old chord that comes from a given end of the new one. -/
lemma exists_endpoints_oldChord (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    ∃ σ : Fin m × Bool → Fin m × Bool, Involutive σ ∧ (∀ e, (σ e).1 = e.1) ∧
      ∀ e, endpoints (oldChord φ ∘ P) (σ e) = oldParam φ (endpoints P e) := by
  classical
  refine ⟨fun e => (e.1, if IsOrdered (oldParam φ (P e.1).1, oldParam φ (P e.1).2) then e.2
    else !e.2), fun e => ?_, fun _ => rfl, fun e => ?_⟩
  · by_cases h : IsOrdered (oldParam φ (P e.1).1, oldParam φ (P e.1).2) <;> simp [h]
  · obtain ⟨j, b⟩ := e
    by_cases h : IsOrdered (oldParam φ (P j).1, oldParam φ (P j).2) <;> cases b <;>
      simp [endpoints, oldChord, h]

/-- The diagram of a pairing is read from another point of each circle. -/
lemma pairingDiagram_reparamCurves (hp : ∀ i, Periodic (γ i) 1) {t : Fin m → ℝ}
    (ht : Injective t) {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : P ∈ pairings (reparamCurves φ γ) t) :
    pairingDiagram (oldChord φ ∘ P) = pairingDiagram P := by
  have hi := endpoints_injective (reparamCurves φ γ) ht hP
  have hQ : oldChord φ ∘ P ∈ pairings γ t := fun j => oldChord_mem hp (hP j)
  have hiQ := endpoints_injective γ ht hQ
  have hI : ∀ e, (endpoints P e).2 ∈ Ico (0 : ℝ) 1 := fun e => by
    unfold endpoints; split
    exacts [(hP e.1).2.1, (hP e.1).1]
  obtain ⟨σ, hσ, hσ1, hσe⟩ := exists_endpoints_oldChord (φ := φ) P
  refine Quotient.sound ⟨Equiv.refl _, fun x => ?_⟩
  rw [pairingWord_word, pairingWord_word, Equiv.coe_refl, List.map_id]
  obtain ⟨i, rfl⟩ : ∃ i, Sum.inl i = x := by
    rcases x with i | i
    exacts [⟨i, rfl⟩, i.elim0]
  -- `k` is the integer that the old parameter passes in one turn of the new one
  set k : ℤ := ⌊(φ i).toFun 0⌋ + 1 with hk
  have hk1 : (φ i).toFun 0 < k := by rw [hk]; push_cast; exact Int.lt_floor_add_one _
  have hk2 : (k : ℝ) - 1 ≤ (φ i).toFun 0 := by
    rw [hk]; push_cast; linarith [Int.floor_le ((φ i).toFun 0)]
  set g : Fin m × Bool → ℝ := fun e => (φ i).toFun (endpoints P e).2 with hg
  have hgI : ∀ e, g e ∈ Ico ((φ i).toFun 0) ((φ i).toFun 0 + 1) := fun e =>
    ⟨(φ i).strictMono.monotone (hI e).1, by
      rw [← (φ i).map_add_one 0, zero_add]; exact (φ i).strictMono (hI e).2⟩
  have hmem : ∀ e ∈ sortedEnds P (.inl i), (endpoints P e).1 = i := fun e he =>
    Sum.inl_injective (mem_sortedEnds.1 he)
  -- the ends before and after that point
  set A := (sortedEnds P (.inl i)).filter fun e => decide (g e < k) with hA
  set B := (sortedEnds P (.inl i)).filter fun e => decide (¬g e < k) with hB
  have hpw := pairwise_sortedEnds hi (.inl i)
  have hAB : sortedEnds P (.inl i) = A ++ B := by
    refine sortedEnds_eq hi _ (fun e => ?_) ?_
    · simp only [hA, hB, List.mem_append, List.mem_filter, mem_sortedEnds, decide_eq_true_eq]
      tauto
    · refine List.pairwise_append.2 ⟨hpw.filter _, hpw.filter _, fun a ha b hb => ?_⟩
      simp only [hA, hB, List.mem_filter, decide_eq_true_eq, not_lt] at ha hb
      exact (φ i).strictMono.lt_iff_lt.1 (ha.2.trans_le hb.2)
  have hold : ∀ e ∈ sortedEnds P (.inl i), (endpoints (oldChord φ ∘ P) (σ e)).2 =
      if g e < k then g e - (k - 1) else g e - k := fun e he => by
    rw [hσe]
    simp only [oldParam, hmem e he]
    obtain ⟨l1, l2⟩ := hgI e
    split_ifs with h
    · refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, k - 1, by push_cast; simp [g]⟩
    · refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by simp [g]⟩
  have hnew : sortedEnds (oldChord φ ∘ P) (.inl i) = (B ++ A).map σ := by
    refine sortedEnds_eq hiQ _ (fun e => ?_) (List.pairwise_map.2 ?_)
    · rw [List.mem_map]
      constructor
      · rintro ⟨e', he', rfl⟩
        have hm : e' ∈ sortedEnds P (.inl i) := by
          rw [hAB]; simpa [or_comm] using he'
        rw [hσe]
        exact congrArg Sum.inl (hmem e' hm)
      · intro he
        refine ⟨σ e, ?_, hσ e⟩
        have hm : σ e ∈ sortedEnds P (.inl i) := by
          refine mem_sortedEnds.2 ?_
          have := hσe (σ e)
          rw [hσ e] at this
          rw [this] at he
          exact he
        rw [hAB] at hm; simpa [or_comm] using hm
    · refine List.pairwise_append.2 ⟨?_, ?_, fun b hb a ha => ?_⟩
      · refine (hpw.filter fun e => decide (¬g e < k)).imp_of_mem fun {a b} ha hb h => ?_
        simp only [hB, List.mem_filter, decide_eq_true_eq] at ha hb
        rw [hold a ha.1, hold b hb.1, if_neg ha.2, if_neg hb.2]
        exact sub_lt_sub_right ((φ i).strictMono h) _
      · refine (hpw.filter fun e => decide (g e < k)).imp_of_mem fun {a b} ha hb h => ?_
        simp only [hA, List.mem_filter, decide_eq_true_eq] at ha hb
        rw [hold a ha.1, hold b hb.1, if_pos ha.2, if_pos hb.2]
        exact sub_lt_sub_right ((φ i).strictMono h) _
      · simp only [hA, hB, List.mem_filter, decide_eq_true_eq] at ha hb
        rw [hold a ha.1, hold b hb.1, if_pos ha.2, if_neg hb.2]
        linarith [(hgI a).1, (hgI b).2]
  rw [hnew, hAB, List.map_map, show Prod.fst ∘ σ = Prod.fst from funext hσ1, List.map_append,
    List.map_append]
  exact List.isRotated_append

/-- The integrand does not depend on the parameters. -/
lemma integrand_reparamCurves (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    {t : Fin m → ℝ} (ht : Injective t) :
    integrand (reparamCurves φ γ) m t = integrand γ m t := by
  refine finsum_mem_eq_of_bijOn (oldChord φ ∘ ·) ⟨fun P hP j => oldChord_mem hp (hP j),
    fun P hP Q hQ h => funext fun j => (bijOn_oldChord hp (t j)).injOn (hP j) (hQ j)
      (congrFun h j), fun Q hQ => ?_⟩ fun P hP => ?_
  · choose P hP hPQ using fun j => (bijOn_oldChord (φ := φ) hp (t j)).surjOn (hQ j)
    exact ⟨P, hP, funext hPQ⟩
  · rw [pairingWeight_reparamCurves hγ hp, pairingDiagram_reparamCurves hp ht hP]

/-- A change of parameter preserves the integral. -/
theorem HasIntegral.reparamCurves {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ : HasIntegral γ Z) (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1) :
    HasIntegral (reparamCurves φ γ) Z := by
  intro m ψ
  have hS : simplex (Kontsevich.reparamCurves φ γ) m = simplex γ m := by
    simp [simplex, levels_reparamCurves hγ hp]
  have heq : EqOn (fun t => ψ (integrand γ m t))
      (fun t => ψ (integrand (Kontsevich.reparamCurves φ γ) m t)) (simplex γ m) := fun t ht => by
    simp [integrand_reparamCurves hγ hp ht.1.injective]
  rw [hS]
  exact ⟨(hZ m ψ).1.congr_fun heq (measurableSet_simplex hγ hp m), by
    rw [← setIntegral_congr_fun (measurableSet_simplex hγ hp m) heq]; exact (hZ m ψ).2⟩

end Canon.Kontsevich
