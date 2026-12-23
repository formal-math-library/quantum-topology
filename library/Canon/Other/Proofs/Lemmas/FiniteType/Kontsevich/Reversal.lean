import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Reparam
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionSplit
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseMoves.Curves
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.ChordSpace
import Canon.Other.Proofs.Knot.Link.Basic

/-!
# The Kontsevich integral of a link with reversed components

Running components backwards keeps the horizontal chords and their rates, changes the sign at each
end on a reversed component, and reads the words on these components backwards. So the preliminary
integral is carried by the reversal of chord diagrams with signs.

## Main results

* `Canon.Kontsevich.integrand_reverseCurves`: the integrand.
* `Canon.Kontsevich.HasIntegral.reverseCurves`, `Canon.Link.IsKontsevichIntegral.reverseComponents`.
-/

noncomputable section

open scoped ContDiff
open Set Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {r : Fin n → Bool}

/-- The curves with the marked ones run backwards. -/
def reverseCurves (r : Fin n → Bool) (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i t => if r i then γ i (-t) else γ i t

/-- The marked circles as components of the skeleton. -/
def reversedCircles (r : Fin n → Bool) : (Skeleton.circles n).Component → Bool :=
  Sum.elim r fun _ => false

/-- Running backwards twice gives the curves back. -/
lemma reverseCurves_reverseCurves : reverseCurves r (reverseCurves r γ) = γ := by
  funext i t
  simp only [reverseCurves]
  cases r i <;> simp

/-- The reversed parameter, in one period, of a point. -/
def flipEnd (r : Fin n → Bool) (a : Fin n × ℝ) : Fin n × ℝ :=
  (a.1, if r a.1 then Int.fract (-a.2) else a.2)

/-- The factor of an end: `-1` on a reversed curve. -/
def flipSign (r : Fin n → Bool) (a : Fin n × ℝ) : ℂ := if r a.1 then -1 else 1

/-- In one period reversing the parameter is an involution. -/
lemma flipEnd_flipEnd {a : Fin n × ℝ} (ha : a.2 ∈ Ico (0 : ℝ) 1) :
    flipEnd r (flipEnd r a) = a := by
  obtain ⟨i, x⟩ := a
  simp only [flipEnd]
  cases r i
  · simp
  · simp only [if_true]
    refine Prod.ext rfl ?_
    show Int.fract (-Int.fract (-x)) = x
    rcases ha.1.eq_or_lt with rfl | h0
    · simp
    · rw [show Int.fract (-x) = 1 - x from Int.fract_eq_iff.2 ⟨by linarith [ha.2], by linarith,
        -1, by push_cast; ring⟩]
      exact Int.fract_eq_iff.2 ⟨ha.1, ha.2, -1, by push_cast; ring⟩

/-- The reversed parameter lies in one period. -/
lemma flipEnd_mem {a : Fin n × ℝ} (ha : a.2 ∈ Ico (0 : ℝ) 1) :
    (flipEnd r a).2 ∈ Ico (0 : ℝ) 1 := by
  unfold flipEnd
  split_ifs
  · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · exact ha

/-- The height at a reversed parameter. -/
lemma heightAt_reverseCurves (hp : ∀ i, Periodic (γ i) 1) (a : Fin n × ℝ) :
    heightAt (reverseCurves r γ) a = heightAt γ (flipEnd r a) := by
  obtain ⟨i, x⟩ := a
  simp only [heightAt, reverseCurves, flipEnd]
  cases r i <;> simp [comp_fract hp]

/-- The horizontal position at a reversed parameter. -/
lemma positionAt_reverseCurves (hp : ∀ i, Periodic (γ i) 1) (a : Fin n × ℝ) :
    positionAt (reverseCurves r γ) a = positionAt γ (flipEnd r a) := by
  obtain ⟨i, x⟩ := a
  simp only [positionAt, reverseCurves, flipEnd]
  cases r i <;> simp [comp_fract hp]

/-- The derivative of a closed function read backwards. -/
lemma deriv_flip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hp : Periodic f 1) (x : ℝ) : deriv (fun t => f (-t)) x = -deriv f (Int.fract (-x)) := by
  have h := (periodic_deriv hp).sub_int_mul_eq (x := -x) ⌊-x⌋
  rw [mul_one] at h
  rw [deriv_comp_neg, Int.fract, h]

/-- The speed of the height at a reversed parameter. -/
lemma heightSpeed_reverseCurves (hp : ∀ i, Periodic (γ i) 1) (a : Fin n × ℝ) :
    heightSpeed (reverseCurves r γ) a =
      (if r a.1 then -1 else 1) * heightSpeed γ (flipEnd r a) := by
  obtain ⟨i, x⟩ := a
  simp only [heightSpeed, flipEnd]
  cases hr : r i
  · simp [reverseCurves, hr, comp_def]
  · simp only [if_true, neg_one_mul]
    rw [show height ∘ reverseCurves r γ i = fun t => (height ∘ γ i) (-t) from funext fun t => by
      simp [reverseCurves, hr]]
    exact deriv_flip ((hp i).comp height) x

/-- The rate along a branch does not depend on the orientation. -/
lemma branchDeriv_reverseCurves (hp : ∀ i, Periodic (γ i) 1) (a : Fin n × ℝ) :
    branchDeriv (reverseCurves r γ) a = branchDeriv γ (flipEnd r a) := by
  rw [branchDeriv, branchDeriv, heightSpeed_reverseCurves hp]
  obtain ⟨i, x⟩ := a
  simp only [flipEnd]
  cases hr : r i
  · simp [reverseCurves, hr, comp_def]
  · rw [show horizontal ∘ reverseCurves r γ i = fun t => (horizontal ∘ γ i) (-t) from
      funext fun t => by simp [reverseCurves, hr], deriv_flip ((hp i).comp horizontal) x]
    simp [neg_div_neg_eq]

/-- Where the height is not critical the sign of an end changes on a reversed curve. -/
lemma downSign_reverseCurves (hp : ∀ i, Periodic (γ i) 1) {a : Fin n × ℝ}
    (ha : heightSpeed γ (flipEnd r a) ≠ 0) :
    downSign (reverseCurves r γ) a = flipSign r a * downSign γ (flipEnd r a) := by
  rw [downSign, downSign, heightSpeed_reverseCurves hp, flipSign]
  rcases ha.lt_or_gt with h | h <;> cases r a.1 <;> simp [h, h.not_gt]

/-- The levels do not depend on the orientations. -/
lemma levels_reverseCurves (hp : ∀ i, Periodic (γ i) 1) :
    levels (reverseCurves r γ) = levels γ := by
  have hs : ∀ b, ∃ a, heightAt (reverseCurves r γ) a = heightAt γ b ∧
      heightSpeed (reverseCurves r γ) a = (if r b.1 then -1 else 1) * heightSpeed γ b := by
    rintro ⟨i, x⟩
    refine ⟨(i, if r i then -x else x), ?_⟩
    simp only [heightAt, heightSpeed, reverseCurves, comp_def]
    cases r i <;> simp [deriv_comp_neg (f := fun t => height (γ i t))]
  ext t
  constructor
  · rintro ⟨⟨a, rfl⟩, h⟩
    refine ⟨⟨_, (heightAt_reverseCurves hp a).symm⟩, fun b hb h0 => ?_⟩
    obtain ⟨a', e, e'⟩ := hs b
    exact h a' (e.trans hb) (by rw [e', h0, mul_zero])
  · rintro ⟨⟨b, rfl⟩, h⟩
    obtain ⟨a', e, -⟩ := hs b
    refine ⟨⟨a', e⟩, fun a ha => ?_⟩
    rw [heightSpeed_reverseCurves hp]
    exact mul_ne_zero (by split_ifs <;> norm_num) (h _ ((heightAt_reverseCurves hp a) ▸ ha))

open scoped Classical in
/-- The chord with both parameters reversed. -/
def flipChord (r : Fin n → Bool) (c : (Fin n × ℝ) × (Fin n × ℝ)) :
    (Fin n × ℝ) × (Fin n × ℝ) :=
  if IsOrdered (flipEnd r c.1, flipEnd r c.2) then (flipEnd r c.1, flipEnd r c.2)
  else (flipEnd r c.2, flipEnd r c.1)

/-- A chord goes to a chord of the reversed curves, and back to itself. -/
lemma flipChord_mem (hp : ∀ i, Periodic (γ i) 1) {t : ℝ} {c : (Fin n × ℝ) × (Fin n × ℝ)}
    (hc : c ∈ chordsAt (reverseCurves r γ) t) :
    flipChord r c ∈ chordsAt γ t ∧ flipChord r (flipChord r c) = c := by
  obtain ⟨h1, h2, e1, e2, ho⟩ := hc
  rw [heightAt_reverseCurves hp] at e1 e2
  have hne : c.1 ≠ c.2 := fun he => by
    rcases ho with h | ⟨-, h⟩ <;> simp [he] at h
  have hne' : flipEnd r c.1 ≠ flipEnd r c.2 := fun he => hne (by
    rw [← flipEnd_flipEnd (r := r) h1, he, flipEnd_flipEnd h2])
  by_cases h : IsOrdered (flipEnd r c.1, flipEnd r c.2)
  · rw [flipChord, if_pos h]
    refine ⟨⟨flipEnd_mem h1, flipEnd_mem h2, e1, e2, h⟩, ?_⟩
    rw [flipChord, flipEnd_flipEnd h1, flipEnd_flipEnd h2]
    exact if_pos ho
  · rw [flipChord, if_neg h]
    refine ⟨⟨flipEnd_mem h2, flipEnd_mem h1, e2, e1, isOrdered_swap hne' h⟩, ?_⟩
    rw [flipChord, flipEnd_flipEnd h1, flipEnd_flipEnd h2, if_neg]
    exact IsOrdered.not_swap (a := c.1) (b := c.2) ho

/-- The chords at a level correspond one to one. -/
lemma bijOn_flipChord (hp : ∀ i, Periodic (γ i) 1) (t : ℝ) :
    BijOn (flipChord r) (chordsAt (reverseCurves r γ) t) (chordsAt γ t) := by
  have hp' : ∀ i, Periodic (reverseCurves r γ i) 1 := fun i x => by
    simp only [reverseCurves]
    split_ifs
    · rw [neg_add, ← sub_eq_add_neg]; exact (hp i).sub_eq (-x)
    · exact hp i x
  refine InvOn.bijOn (f' := flipChord r) ⟨fun c hc => (flipChord_mem hp hc).2, fun c hc => ?_⟩
    (fun c hc => (flipChord_mem hp hc).1) fun c hc => ?_
  all_goals rw [← reverseCurves_reverseCurves (r := r) (γ := γ)] at hc
  exacts [(flipChord_mem hp' hc).2, (flipChord_mem hp' hc).1]

/-- The end of a flipped chord that comes from a given end. -/
lemma exists_endpoints_flipChord (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    ∃ σ : Fin m × Bool → Fin m × Bool, Involutive σ ∧ (∀ e, (σ e).1 = e.1) ∧
      ∀ e, endpoints (flipChord r ∘ P) (σ e) = flipEnd r (endpoints P e) := by
  classical
  refine ⟨fun e => (e.1, if IsOrdered (flipEnd r (P e.1).1, flipEnd r (P e.1).2) then e.2
    else !e.2), fun e => ?_, fun _ => rfl, fun e => ?_⟩
  · by_cases h : IsOrdered (flipEnd r (P e.1).1, flipEnd r (P e.1).2) <;> simp [h]
  · obtain ⟨j, b⟩ := e
    by_cases h : IsOrdered (flipEnd r (P j).1, flipEnd r (P j).2) <;> cases b <;>
      simp [endpoints, flipChord, h]

/-- The weight of a pairing changes by the signs of its ends on reversed curves. -/
lemma pairingWeight_reverseCurves (hp : ∀ i, Periodic (γ i) 1) {t : Fin m → ℝ}
    (ht : ∀ j, t j ∈ levels γ) {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (hP : P ∈ pairings (reverseCurves r γ) t) :
    pairingWeight (reverseCurves r γ) P =
      (∏ e, flipSign r (endpoints P e)) * pairingWeight γ (flipChord r ∘ P) := by
  rw [Fintype.prod_prod_type, pairingWeight, pairingWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨-, -, e1, e2, -⟩ := hP j
  rw [heightAt_reverseCurves hp] at e1 e2
  simp only [downSign_reverseCurves hp ((ht j).2 _ e1), downSign_reverseCurves hp ((ht j).2 _ e2),
    chordRate, branchDeriv_reverseCurves hp, positionAt_reverseCurves hp, comp_apply, flipChord,
    Fintype.prod_bool]
  simp only [endpoints, if_true, Bool.false_eq_true, if_false]
  split_ifs with h
  · ring
  · rw [← neg_sub (branchDeriv γ _), ← neg_sub (positionAt γ _), neg_div_neg_eq]; ring

/-- The sign of the word of a pairing is that of its ends. -/
lemma endsSign_pairingWord (r : Fin n → Bool) (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) :
    ChordWord.endsSign ℂ (reversedCircles r) (pairingWord P).word =
      ∏ e, flipSign r (endpoints P e) := by
  classical
  rw [ChordWord.endsSign, ← Finset.prod_fiberwise Finset.univ
    (fun e => (Sum.inl (endpoints P e).1 : (Skeleton.circles n).Component))
    (fun e => flipSign r (endpoints P e))]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [pairingWord_word, List.length_map]
  rcases x with i | i
  swap
  · exact i.elim0
  have hc : ∀ e ∈ Finset.univ.filter fun e => (Sum.inl (endpoints P e).1 :
      (Skeleton.circles n).Component) = Sum.inl i,
      flipSign r (endpoints P e) = if r i then -1 else 1 := fun e he => by
    rw [flipSign, Sum.inl_injective (Finset.mem_filter.1 he).2]
  rw [Finset.prod_congr rfl hc, Finset.prod_const, ← List.toFinset_card_of_nodup
    (nodup_sortedEnds _), show (sortedEnds P (Sum.inl i)).toFinset = Finset.univ.filter fun e =>
      (Sum.inl (endpoints P e).1 : (Skeleton.circles n).Component) = Sum.inl i from
    Finset.ext fun e => by simp [mem_sortedEnds]]
  cases hr : r i <;> simp [reversedCircles, hr]

/-- The diagram of a pairing reversed is that of the pairing with reversed parameters. -/
lemma mk_reverse_pairingWord {t : Fin m → ℝ} (ht : Injective t) (hp : ∀ i, Periodic (γ i) 1)
    {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)} (hP : P ∈ pairings (reverseCurves r γ) t) :
    ChordDiagram.mk ((pairingWord (flipChord r ∘ P)).reverseAt (reversedCircles r)) =
      pairingDiagram P := by
  classical
  have hi := endpoints_injective (reverseCurves r γ) ht hP
  have hQ : flipChord r ∘ P ∈ pairings γ t := fun j => (flipChord_mem hp (hP j)).1
  have hiQ := endpoints_injective γ ht hQ
  have hI : ∀ e, (endpoints P e).2 ∈ Ico (0 : ℝ) 1 := fun e => by
    unfold endpoints; split
    exacts [(hP e.1).2.1, (hP e.1).1]
  obtain ⟨σ, hσ, hσ1, hσe⟩ := exists_endpoints_flipChord (r := r) P
  refine Quotient.sound ⟨Equiv.refl _, fun x => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Sum.inl i = x := by
    rcases x with i | i
    exacts [⟨i, rfl⟩, i.elim0]
  show (ChordWord.reverseWords (reversedCircles r) (pairingWord (flipChord r ∘ P)).word
    (Sum.inl i)).map _ ~r _
  rw [Equiv.coe_refl, List.map_id, pairingWord_word]
  have hmem : ∀ e, e ∈ sortedEnds P (.inl i) ↔ (endpoints P e).1 = i := fun e =>
    mem_sortedEnds.trans ⟨fun h => Sum.inl_injective h, fun h => congrArg Sum.inl h⟩
  have hmemQ : ∀ {L : List (Fin m × Bool)}, (∀ e, e ∈ L ↔ (endpoints P e).1 = i) →
      ∀ e, e ∈ L.map σ ↔
        Sum.inl (endpoints (flipChord r ∘ P) e).1 =
            (Sum.inl i : (Skeleton.circles n).Component) := by
    intro L hL e
    have he : (endpoints (flipChord r ∘ P) e).1 = (endpoints P (σ e)).1 := by
      have := hσe (σ e)
      rw [hσ e] at this
      rw [this]; rfl
    rw [Sum.inl.injEq, he, ← hL, List.mem_map]
    exact ⟨fun ⟨e', he', ee⟩ => by rwa [← ee, hσ e'], fun h => ⟨σ e, h, hσ e⟩⟩
  have hpw := pairwise_sortedEnds hi (.inl i)
  cases hr : r i
  · have hnew : sortedEnds (flipChord r ∘ P) (.inl i) = (sortedEnds P (.inl i)).map σ := by
      refine sortedEnds_eq hiQ _ (hmemQ hmem)
          (List.pairwise_map.2 (hpw.imp_of_mem fun ha hb h => ?_))
      simpa [hσe, flipEnd, (hmem _).1 ha, (hmem _).1 hb, hr] using h
    simp only [ChordWord.reverseWords, reversedCircles, Sum.elim_inl, hr, Bool.false_eq_true,
      if_false, pairingWord_word, hnew, List.map_map, show Prod.fst ∘ σ = Prod.fst from funext hσ1]
    exact List.IsRotated.refl _
  · set A := (sortedEnds P (.inl i)).filter fun e => decide ((endpoints P e).2 = 0) with hA
    set B := (sortedEnds P (.inl i)).filter fun e => decide (¬(endpoints P e).2 = 0) with hB
    have hAB : sortedEnds P (.inl i) = A ++ B := by
      refine sortedEnds_eq hi _ (fun e => ?_) ?_
      · simp only [hA, hB, List.mem_append, List.mem_filter, mem_sortedEnds, decide_eq_true_eq]
        tauto
      · refine List.pairwise_append.2 ⟨hpw.filter _, hpw.filter _, fun a ha b hb => ?_⟩
        simp only [hA, hB, List.mem_filter, decide_eq_true_eq] at ha hb
        rw [ha.2]
        exact lt_of_le_of_ne (hI b).1 (Ne.symm hb.2)
    have hArev : A.reverse = A := by
      have hlen : A.length ≤ 1 := by
        by_contra hlt
        obtain ⟨a, b, l, hl⟩ : ∃ a b l, A = a :: b :: l := by
          rcases hd : A with _ | ⟨a, _ | ⟨b, l⟩⟩
          · simp [hd] at hlt
          · simp [hd] at hlt
          · exact ⟨a, b, l, rfl⟩
        have h1 : (sortedEnds P (.inl i)).filter _ = a :: b :: l := hA ▸ hl
        have h2 := (List.pairwise_cons.1 (h1 ▸ hpw.filter fun e =>
          decide ((endpoints P e).2 = 0))).1 b (by simp)
        have ha : a ∈ A := by simp [hl]
        have hb : b ∈ A := by simp [hl]
        simp only [hA, List.mem_filter, decide_eq_true_eq] at ha hb
        linarith [ha.2, hb.2]
      rcases hd : A with _ | ⟨a, _ | ⟨b, l⟩⟩
      · rfl
      · rfl
      · simp [hd] at hlen
    have hold : ∀ e ∈ sortedEnds P (.inl i), (endpoints (flipChord r ∘ P) (σ e)).2 =
        if (endpoints P e).2 = 0 then 0 else 1 - (endpoints P e).2 := fun e he => by
      rw [hσe]
      simp only [flipEnd, (hmem e).1 he, hr, if_true]
      split_ifs with h
      · simp [h]
      · exact Int.fract_eq_iff.2 ⟨by linarith [(hI e).2],
          by linarith [lt_of_le_of_ne (hI e).1 (Ne.symm h)], -1, by push_cast; ring⟩
    have hnew : sortedEnds (flipChord r ∘ P) (.inl i) = (A ++ B.reverse).map σ := by
      refine sortedEnds_eq hiQ _ (hmemQ fun e => ?_) (List.pairwise_map.2 ?_)
      · rw [← hmem, hAB]; simp
      refine List.pairwise_append.2 ⟨?_, List.pairwise_reverse.2 ?_, fun a ha b hb => ?_⟩
      · refine (hpw.filter fun e =>
            decide ((endpoints P e).2 = 0)).imp_of_mem fun {a b} ha hb h => ?_
        simp only [hA, List.mem_filter, decide_eq_true_eq] at ha hb
        linarith [ha.2, hb.2]
      · refine (hpw.filter fun e => decide (¬(endpoints P e).2 = 0)).imp_of_mem
          fun {a b} ha hb h => ?_
        simp only [hB, List.mem_filter, decide_eq_true_eq] at ha hb
        rw [hold a ha.1, hold b hb.1, if_neg ha.2, if_neg hb.2]
        linarith
      · simp only [hA, hB, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at ha hb
        rw [hold a ha.1, hold b hb.1, if_pos ha.2, if_neg hb.2]
        linarith [(hI b).2]
    simp only [ChordWord.reverseWords, reversedCircles, Sum.elim_inl, hr, if_true,
      pairingWord_word, hnew, List.map_map, show Prod.fst ∘ σ = Prod.fst from funext hσ1]
    rw [hAB, ← List.map_reverse, List.reverse_append, List.reverse_reverse, hArev]
    exact (List.isRotated_append).map _

/-- The integrand of reversed curves is the reversed integrand. -/
lemma integrand_reverseCurves (hs : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    {t : Fin m → ℝ} (ht : t ∈ simplex γ m) :
    integrand (reverseCurves r γ) m t =
      ChordSpace.reverse (reversedCircles r) (integrand γ m t) := by
  have hinj : Injective t := ht.1.injective
  rw [integrand, integrand, ← LinearMap.toAddMonoidHom_coe,
    AddMonoidHom.map_finsum_mem _ _ (finite_pairings hs ht.2)]
  simp only [LinearMap.toAddMonoidHom_coe]
  refine finsum_mem_eq_of_bijOn (flipChord r ∘ ·) ⟨fun P hP j => (flipChord_mem hp (hP j)).1,
    fun P hP Q hQ h => funext fun j => (bijOn_flipChord hp (t j)).injOn (hP j) (hQ j)
      (congrFun h j), fun Q hQ => ?_⟩ fun P hP => ?_
  · choose P hP hPQ using fun j => (bijOn_flipChord (r := r) hp (t j)).surjOn (hQ j)
    exact ⟨P, hP, funext hPQ⟩
  · obtain ⟨σ, hσ, -, hσe⟩ := exists_endpoints_flipChord (r := r) P
    have hsig : ∏ e, flipSign r (endpoints (flipChord r ∘ P) e) =
        ∏ e, flipSign r (endpoints P e) := by
      rw [← Equiv.prod_comp (hσ.toPerm σ)]
      exact Finset.prod_congr rfl fun e _ => by
        rw [show (hσ.toPerm σ) e = σ e from rfl, hσe]; rfl
    rw [map_smul, show pairingDiagram (flipChord r ∘ P) =
      ChordDiagram.mk (pairingWord (flipChord r ∘ P)) from rfl, ChordSpace.reverse_ofDiagram,
      endsSign_pairingWord, hsig, mk_reverse_pairingWord hinj hp hP,
      pairingWeight_reverseCurves hp ht.2 hP, smul_smul, mul_comm]

/-- Reversing curves reverses the integral. -/
theorem HasIntegral.reverseCurves {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ : HasIntegral γ Z) (hs : ∀ i, ContDiff ℝ ∞ (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (r : Fin n → Bool) :
    HasIntegral (reverseCurves r γ) fun m => ChordSpace.reverse (reversedCircles r) (Z m) := by
  intro m ψ
  have hS : simplex (Kontsevich.reverseCurves r γ) m = simplex γ m := by
    simp [simplex, levels_reverseCurves hp]
  have heq : EqOn (fun t => (ψ.comp (ChordSpace.reverse (reversedCircles r))) (integrand γ m t))
      (fun t => ψ (integrand (Kontsevich.reverseCurves r γ) m t)) (simplex γ m) := fun t ht => by
    simp [integrand_reverseCurves hs hp ht]
  rw [hS]
  have h := hZ m (ψ.comp (ChordSpace.reverse (reversedCircles r)))
  exact ⟨h.1.congr_fun heq (measurableSet_simplex hs hp m), by
    rw [← setIntegral_congr_fun (measurableSet_simplex hs hp m) heq]; exact h.2⟩

end Canon.Kontsevich

namespace Canon

open FiniteType Kontsevich

/-- A link with reversed components is Morse if the link is. -/
theorem Link.IsMorse.reverseComponents {L : Link} (hL : L.IsMorse)
    (r : Fin L.numComponents → Bool) : (L.reverseComponents r).IsMorse := by
  intro i s
  show deriv (height ∘ fun t => if r i then L.curve i (-t) else L.curve i t) s = 0 →
    deriv (deriv (height ∘ fun t => if r i then L.curve i (-t) else L.curve i t)) s ≠ 0
  cases r i
  · simpa [comp_def] using hL i s
  · have h1 : deriv (height ∘ fun t => L.curve i (-t)) = fun u =>
        -deriv (height ∘ L.curve i) (-u) :=
            funext fun u => deriv_comp_neg (f := height ∘ L.curve i) u
    simp only [if_true, h1, neg_eq_zero, ne_eq]
    rw [deriv.fun_neg, deriv_comp_neg (f := deriv (height ∘ L.curve i)), neg_neg]
    exact hL i (-s)

/-- The integral of a link with reversed components is the reversed integral. -/
theorem Link.IsKontsevichIntegral.reverseComponents {L : Link}
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m} (h : L.IsKontsevichIntegral Z)
    (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).IsKontsevichIntegral
      fun m => ChordSpace.reverse (reversedCircles r) (Z m) :=
  ⟨h.1.reverseComponents r, h.2.reverseCurves L.smooth L.periodic r⟩

end Canon
