import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Branches
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Relations between the classes of words in pairs of arcs

Ends on arcs are placed by real heights, so that diagrams of words can be compared. Interchanging
two neighbouring letters on four different arcs keeps the class. When no letter nearer to a critical
point is on its two arcs, a chord between them is isolated and an end may slide from one arc to
the other, which changes the sign only. Two neighbouring letters with a common arc satisfy the
infinitesimal braid relation, by the four-term relation.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ}

/-- Two choices of chords with the same sorted ends up to rotations and a renaming of the chords
give the same diagram. -/
lemma pairingDiagram_eq_of_sortedEnds {P P' : Fin m → (Fin n × ℝ) × (Fin n × ℝ)}
    (π : Equiv.Perm (Fin m)) (τ : Fin m × Bool ≃ Fin m × Bool) (hτ : ∀ e, (τ e).1 = π e.1)
    (h : ∀ x, (sortedEnds P' x).IsRotated ((sortedEnds P x).map τ)) :
    pairingDiagram P = pairingDiagram P' := by
  refine ChordDiagram.mk_eq_mk.2 ⟨π, fun x => ?_⟩
  have := ((h x).map Prod.fst).symm
  rw [pairingWord_word, pairingWord_word]
  rw [List.map_map, show Prod.fst ∘ τ = π ∘ Prod.fst from funext hτ, ← List.map_map] at this
  rcases x with i | i
  exacts [this, i.elim0]

namespace Mesh

variable (M : Mesh n) (up : M.Arc → Prop)

open scoped Classical in
/-- The point of an arc standing for a real height. -/
def levelPoint (b : M.Arc) (x : ℝ) : Fin n × ℝ :=
  (b.1, M.start b + (if up b then Real.sigmoid x else 1 - Real.sigmoid x) * (M.stop b - M.start b))

/-- The point is inside the arc. -/
lemma levelPoint_mem (b : M.Arc) (x : ℝ) :
    (M.levelPoint up b x).2 ∈ Ioo (M.start b) (M.stop b) := by
  have h0 := Real.sigmoid_pos x
  have h1 := Real.sigmoid_lt_one x
  have hl := sub_pos.2 (M.start_lt_stop b)
  simp only [levelPoint]
  constructor <;> split_ifs <;> nlinarith

/-- Along a rising arc the greater height comes later, along a falling one earlier. -/
lemma levelPoint_lt_iff (b : M.Arc) (x y : ℝ) :
    (M.levelPoint up b x).2 < (M.levelPoint up b y).2 ↔ (up b ∧ x < y) ∨ (¬up b ∧ y < x) := by
  have hl := sub_pos.2 (M.start_lt_stop b)
  simp only [levelPoint]
  rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_right hl]
  by_cases hb : up b <;> simp [hb, Real.sigmoid_strictMono.lt_iff_lt]

/-- Heights given to the ends on arcs, as chords. -/
def levelPairing (A : Fin m × Bool → M.Arc) (x : Fin m × Bool → ℝ) :
    Fin m → (Fin n × ℝ) × (Fin n × ℝ) :=
  fun j => (M.levelPoint up (A (j, false)) (x (j, false)),
    M.levelPoint up (A (j, true)) (x (j, true)))

/-- The ends of chords given by arcs and heights. -/
lemma endpoints_levelPairing (A : Fin m × Bool → M.Arc) (x : Fin m × Bool → ℝ) (e : Fin m × Bool) :
    endpoints (M.levelPairing up A x) e = M.levelPoint up (A e) (x e) := by
  obtain ⟨j, s⟩ := e; cases s <;> rfl

/-- No two ends have the same arc and height. -/
def Separated (A : Fin m × Bool → M.Arc) (x : Fin m × Bool → ℝ) : Prop :=
  ∀ e e', A e = A e' → x e = x e' → e = e'

variable {M up}

/-- Points on one component are in the order of their arcs, and on one arc by height. -/
lemma levelPoint_lt_levelPoint {i : Fin n} {k l : Fin (M.num i)} {x y : ℝ}
    (h : (M.levelPoint up ⟨i, k⟩ x).2 < (M.levelPoint up ⟨i, l⟩ y).2) :
    k < l ∨ k = l ∧ ((up ⟨i, k⟩ ∧ x < y) ∨ (¬up ⟨i, k⟩ ∧ y < x)) := by
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · exact .inl hkl
  · exact .inr ⟨rfl, (M.levelPoint_lt_iff up _ _ _).1 h⟩
  · exact absurd h
      (M.lt_of_precedes hkl (M.levelPoint_mem up _ _) (M.levelPoint_mem up _ _)).not_gt

/-- Separated ends are different points. -/
lemma levelPairing_injective {A : Fin m × Bool → M.Arc} {x : Fin m × Bool → ℝ}
    (h : M.Separated A x) : Injective (endpoints (M.levelPairing up A x)) := by
  intro e e' he
  rw [endpoints_levelPairing, endpoints_levelPairing] at he
  have hA : A e = A e' := by
    generalize A e = b at he
    generalize A e' = b' at he
    obtain ⟨i, k⟩ := b
    obtain ⟨i', l⟩ := b'
    obtain rfl : i = i' := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact absurd h2 (M.lt_of_precedes hkl (M.levelPoint_mem up _ _) (M.levelPoint_mem up _ _)).ne
    · rfl
    · exact absurd h2
        (M.lt_of_precedes hkl (M.levelPoint_mem up _ _) (M.levelPoint_mem up _ _)).ne'
  refine h e e' hA ?_
  rw [hA] at he
  have h2 := congrArg Prod.snd he
  rcases lt_trichotomy (x e) (x e') with hx | hx | hx
  · by_cases hu : up (A e')
    · exact absurd h2 ((M.levelPoint_lt_iff up _ _ _).2 (.inl ⟨hu, hx⟩)).ne
    · exact absurd h2 ((M.levelPoint_lt_iff up _ _ _).2 (.inr ⟨hu, hx⟩)).ne'
  · exact hx
  · by_cases hu : up (A e')
    · exact absurd h2 ((M.levelPoint_lt_iff up _ _ _).2 (.inl ⟨hu, hx⟩)).ne'
    · exact absurd h2 ((M.levelPoint_lt_iff up _ _ _).2 (.inr ⟨hu, hx⟩)).ne

/-- A renaming of the ends that keeps their arcs and the order of heights on each arc keeps the
diagram. -/
theorem levelPairing_congr {A A' : Fin m × Bool → M.Arc} {x x' : Fin m × Bool → ℝ}
    (h : M.Separated A x) (π : Equiv.Perm (Fin m)) (τ : Fin m × Bool ≃ Fin m × Bool)
    (hτ : ∀ e, (τ e).1 = π e.1) (hA : ∀ e, A' (τ e) = A e)
    (hx : ∀ e e', A e = A e' → x e < x e' → x' (τ e) < x' (τ e')) :
    pairingDiagram (M.levelPairing up A x) = pairingDiagram (M.levelPairing up A' x') := by
  have h' : M.Separated A' x' := by
    intro e e' ha hxx
    obtain ⟨e, rfl⟩ := τ.surjective e
    obtain ⟨e', rfl⟩ := τ.surjective e'
    rw [hA, hA] at ha
    rcases lt_trichotomy (x e) (x e') with hh | hh | hh
    · exact absurd hxx (hx e e' ha hh).ne
    · rw [h e e' ha hh]
    · exact absurd hxx (hx e' e ha.symm hh).ne'
  refine pairingDiagram_eq_of_sortedEnds π τ hτ fun c => ⟨0, ?_⟩
  rw [List.rotate_zero]
  refine sortedEnds_eq (levelPairing_injective h') c (fun e => ?_) (List.pairwise_map.2 ?_)
  · obtain ⟨e, rfl⟩ := τ.surjective e
    rw [List.mem_map_of_injective τ.injective, mem_sortedEnds, endpoints_levelPairing,
      endpoints_levelPairing, hA]
    rfl
  · refine (pairwise_sortedEnds (levelPairing_injective h) c).imp_of_mem fun {a b} ha hb hlt => ?_
    have hc := Sum.inl_injective ((mem_sortedEnds.1 ha).trans (mem_sortedEnds.1 hb).symm)
    simp only [endpoints_levelPairing, hA] at hc hlt ⊢
    have hx1 := hx a b
    have hx2 := hx b a
    generalize A a = p at hc hlt hx1 hx2 ⊢
    generalize A b = q at hc hlt hx1 hx2 ⊢
    obtain ⟨i, k⟩ := p
    obtain ⟨i', l⟩ := q
    obtain rfl : i = i' := hc
    rcases levelPoint_lt_levelPoint hlt with hkl | ⟨rfl, ⟨hu, hxy⟩ | ⟨hu, hxy⟩⟩
    · exact M.lt_of_precedes hkl (M.levelPoint_mem up _ _) (M.levelPoint_mem up _ _)
    · exact (M.levelPoint_lt_iff up _ _ _).2 (.inl ⟨hu, hx1 rfl hxy⟩)
    · exact (M.levelPoint_lt_iff up _ _ _).2 (.inr ⟨hu, hx2 rfl hxy⟩)

variable (M up)

/-- The height of an end in a word: the first letter is on top. -/
def wordHeight (e : Fin m × Bool) : ℝ := -((e.1 : ℕ) : ℝ)

/-- The signed class of the diagram of ends on arcs at the heights of a word. -/
def arcsClass (A : Fin m × Bool → M.Arc) : ChordSpace ℂ (Skeleton.circles n) m :=
  (∏ j, M.arcSign up (A (j, false)) * M.arcSign up (A (j, true))) •
    ChordSpace.ofDiagram ℂ (pairingDiagram (M.levelPairing up A wordHeight))

variable {M up}

/-- The ends of letters between different arcs are separated. -/
lemma separated_wordHeight {A : Fin m × Bool → M.Arc} (hA : ∀ j, A (j, false) ≠ A (j, true)) :
    M.Separated A wordHeight := by
  rintro ⟨j, s⟩ ⟨j', s'⟩ ha hx
  obtain rfl : j = j' := by simpa [wordHeight, Fin.ext_iff] using hx
  cases s <;> cases s'
  exacts [rfl, absurd ha (hA j), absurd ha.symm (hA j), rfl]

/-- The class of a word is that of its ends on arcs. -/
theorem wordClass_eq_arcsClass (c : Fin m → M.Pair) :
    M.wordClass up c = M.arcsClass up (M.endArc c) := by
  have hA : ∀ j, M.endArc c (j, false) ≠ M.endArc c (j, true) := fun j => (c j).fst_ne_snd
  rw [wordClass, arcsClass]
  congr 2
  refine (pairingDiagram_congr (levelPairing_injective (up := up) (separated_wordHeight hA))
    (M.wordPairing_injective up c) (fun e => ?_) fun e e' h1 h2 => ?_)
  · rw [endpoints_wordPairing, endpoints_levelPairing]; rfl
  · rw [endpoints_levelPairing, endpoints_levelPairing] at h1 h2
    rw [endpoints_wordPairing, endpoints_wordPairing]
    generalize M.endArc c e = p at h1 h2 ⊢
    generalize M.endArc c e' = q at h1 h2 ⊢
    obtain ⟨i, k⟩ := p
    obtain ⟨i', l⟩ := q
    obtain rfl : i = i' := h1
    rcases levelPoint_lt_levelPoint h2 with hkl | ⟨rfl, ⟨hu, hxy⟩ | ⟨hu, hxy⟩⟩
    · exact M.lt_of_precedes hkl (M.wordPoint_mem up _ _) (M.wordPoint_mem up _ _)
    all_goals
      simp only [wordHeight, neg_lt_neg_iff, Nat.cast_lt, Fin.val_fin_lt] at hxy
      refine (M.wordPoint_lt_iff up _ _ _).2 ?_
    exacts [.inl ⟨hu, hxy⟩, .inr ⟨hu, hxy⟩]

/-- The order of the two ends within the letters does not matter. -/
theorem arcsClass_flip {A : Fin m × Bool → M.Arc} (hA : ∀ j, A (j, false) ≠ A (j, true))
    (s : Fin m → Bool) : M.arcsClass up (fun e => A (e.1, xor (s e.1) e.2)) = M.arcsClass up A := by
  have hτ : Involutive fun e : Fin m × Bool => (e.1, xor (s e.1) e.2) := fun e => by
    cases hs : s e.1 <;> simp [hs]
  rw [arcsClass, arcsClass]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    cases s j <;> simp [mul_comm]
  · refine congrArg _ (levelPairing_congr (separated_wordHeight hA) 1 hτ.toPerm (fun e => rfl)
      (fun e => ?_) fun e e' _ h => h).symm
    exact congrArg A (hτ e)

/-- Two neighbouring letters on four different arcs may be interchanged. -/
theorem arcsClass_swap {A : Fin m × Bool → M.Arc} (hA : ∀ j, A (j, false) ≠ A (j, true))
    {j k : Fin m} (hjk : (k : ℕ) = j + 1) (hd : ∀ s s', A (j, s) ≠ A (k, s')) :
    M.arcsClass up (fun e => A (Equiv.swap j k e.1, e.2)) = M.arcsClass up A := by
  rw [arcsClass, arcsClass]
  congr 1
  · exact Equiv.prod_comp (Equiv.swap j k)
      fun i => M.arcSign up (A (i, false)) * M.arcSign up (A (i, true))
  · refine congrArg _ (levelPairing_congr (separated_wordHeight hA) (Equiv.swap j k)
      ((Equiv.swap j k).prodCongr (Equiv.refl Bool)) (fun e => rfl) (fun e => ?_) ?_).symm
    · simp
    · rintro ⟨i, s⟩ ⟨i', s'⟩ ha h
      simp only [wordHeight, neg_lt_neg_iff, Nat.cast_lt, Equiv.prodCongr_apply, Prod.map_apply]
        at h ⊢
      have h1 : ¬((i = j ∧ i' = k) ∨ (i = k ∧ i' = j)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hd s s' ha, hd s' s ha.symm]
      simp only [Equiv.swap_apply_def, Fin.ext_iff] at h1 ⊢
      split_ifs <;> omega

variable (up) in
/-- The level of the letter `j'` is nearer than that of `j` to the critical point at which the arc
`a` stops. -/
def Nearer (a : M.Arc) (j' j : Fin m) : Prop := (up a ∧ j' < j) ∨ (¬up a ∧ j < j')

/-- The sign changes at a critical point. -/
lemma arcSign_next {a : M.Arc} (hup : up (M.next a) ↔ ¬up a) :
    M.arcSign up (M.next a) = -M.arcSign up a := by
  by_cases h : up a <;> simp [arcSign, hup, h]

/-- A last arc is followed by the first one. -/
lemma next_cases (a : M.Arc) :
    ((M.next a).2 : ℕ) = a.2 + 1 ∨ ((M.next a).2 : ℕ) = 0 ∧ (a.2 : ℕ) + 1 = M.num a.1 := by
  rcases (Nat.succ_le_of_lt a.2.isLt).lt_or_eq with h | h
  · exact .inl (Nat.mod_eq_of_lt h)
  · exact .inr ⟨by show ((a.2 : ℕ) + 1) % M.num a.1 = 0; rw [show (a.2 : ℕ) + 1 = M.num a.1 from h,
      Nat.mod_self], h⟩

section Junction

variable {A : Fin m × Bool → M.Arc} {a : M.Arc} {e₀ : Fin m × Bool}

/-- An end on an arc with nothing nearer the critical point lies after the other ends on the arc
and the earlier ones. -/
lemma param_lt_of_not_nearer (ha : A e₀ = a)
    (hn : ∀ e, e ≠ e₀ → A e = a → e.1 ≠ e₀.1 ∧ ¬Nearer up a e.1 e₀.1) {e : Fin m × Bool}
    (he : e ≠ e₀) {k : Fin (M.num a.1)} (hk : A e = ⟨a.1, k⟩) (hka : (k : ℕ) ≤ a.2) :
    (M.levelPoint up (A e) (wordHeight e)).2 <
      (M.levelPoint up (A e₀) (wordHeight e₀)).2 := by
  rw [ha, hk]
  rcases hka.lt_or_eq with hlt | heq
  · exact M.lt_of_precedes (i := a.1) (Fin.lt_def.2 hlt) (M.levelPoint_mem up _ _)
      (M.levelPoint_mem up ⟨a.1, a.2⟩ _)
  · obtain rfl : k = a.2 := Fin.ext heq
    obtain ⟨hne, hnn⟩ := hn e he hk
    refine (M.levelPoint_lt_iff up _ _ _).2 ?_
    simp only [Nearer, not_or, not_and, not_lt, wordHeight, neg_lt_neg_iff, Nat.cast_lt,
      Fin.val_fin_lt] at hnn ⊢
    by_cases hu : up a
    · exact .inl ⟨hu, lt_of_le_of_ne (hnn.1 hu) (Ne.symm hne)⟩
    · exact .inr ⟨hu, lt_of_le_of_ne (hnn.2 hu) hne⟩

/-- An end on the arc after a critical point with nothing nearer to it lies before the other ends
on the arc and the later ones. -/
lemma lt_param_of_not_nearer (hup : up (M.next a) ↔ ¬up a) (ha : A e₀ = M.next a)
    (hn : ∀ e, e ≠ e₀ → A e = M.next a → e.1 ≠ e₀.1 ∧ ¬Nearer up a e.1 e₀.1) {e : Fin m × Bool}
    (he : e ≠ e₀) {k : Fin (M.num a.1)} (hk : A e = ⟨a.1, k⟩)
    (hka : ((M.next a).2 : ℕ) ≤ k) :
    (M.levelPoint up (A e₀) (wordHeight e₀)).2 <
      (M.levelPoint up (A e) (wordHeight e)).2 := by
  rw [ha, hk]
  rcases hka.lt_or_eq with hlt | heq
  · exact M.lt_of_precedes (i := a.1) (Fin.lt_def.2 hlt) (M.levelPoint_mem up (M.next a) _)
      (M.levelPoint_mem up _ _)
  · obtain rfl : k = (M.next a).2 := Fin.ext heq.symm
    obtain ⟨hne, hnn⟩ := hn e he hk
    refine (M.levelPoint_lt_iff up _ _ _).2 ?_
    simp only [Nearer, not_or, not_and, not_lt, wordHeight, neg_lt_neg_iff, Nat.cast_lt,
      Fin.val_fin_lt] at hnn ⊢
    by_cases hu : up a
    · exact .inr ⟨fun h => (hup.1 h) hu, lt_of_le_of_ne (hnn.1 hu) (Ne.symm hne)⟩
    · exact .inl ⟨hup.2 hu, lt_of_le_of_ne (hnn.2 hu) hne⟩

/-- An end may slide over a critical point when nothing is nearer to it on the two arcs; the sign
of the class changes. -/
theorem arcsClass_slide (hA : ∀ j, A (j, false) ≠ A (j, true)) (hup : up (M.next a) ↔ ¬up a)
    (ha : A e₀ = a) (hother : A (e₀.1, !e₀.2) ≠ M.next a)
    (hn : ∀ e, e ≠ e₀ → A e = a ∨ A e = M.next a → ¬Nearer up a e.1 e₀.1) :
    M.arcsClass up (update A e₀ (M.next a)) = -M.arcsClass up A := by
  classical
  set A' := update A e₀ (M.next a)
  have hA' : ∀ j, A' (j, false) ≠ A' (j, true) := fun j => by
    rcases eq_or_ne j e₀.1 with rfl | hj
    · obtain ⟨j, s⟩ := e₀
      cases s <;> simp_all [A', Ne.symm]
    · simp [A', update_of_ne (fun h => hj (congrArg Prod.fst h) : (j, false) ≠ e₀),
        update_of_ne (fun h => hj (congrArg Prod.fst h) : (j, true) ≠ e₀), hA j]
  have h1 : ∀ e, e ≠ e₀ → A e = a → e.1 ≠ e₀.1 ∧ ¬Nearer up a e.1 e₀.1 := fun e he hea =>
    ⟨fun h => he (separated_wordHeight hA e e₀ (hea.trans ha.symm) (by simp [wordHeight, h])),
      hn e he (.inl hea)⟩
  have h2 : ∀ e, e ≠ e₀ → A' e = M.next a → e.1 ≠ e₀.1 ∧ ¬Nearer up a e.1 e₀.1 :=
    fun e he hea => ⟨fun h => he (separated_wordHeight hA' e e₀
      (hea.trans (update_self (f := A) e₀ (M.next a)).symm) (by simp [wordHeight, h])),
        hn e he (.inr ((update_of_ne he (M.next a) A).symm.trans hea))⟩
  have hsame : ∀ e, e ≠ e₀ → endpoints (M.levelPairing up A' wordHeight) e =
      endpoints (M.levelPairing up A wordHeight) e := fun e he => by
    simp [endpoints_levelPairing, A', update_of_ne he]
  have hcomp : ∀ e, (endpoints (M.levelPairing up A' wordHeight) e).1 =
      (endpoints (M.levelPairing up A wordHeight) e).1 := fun e => by
    rcases eq_or_ne e e₀ with rfl | he
    · simp only [endpoints_levelPairing, A', update_self]
      exact congrArg (·.1) ha.symm
    · rw [hsame e he]
  set P := M.levelPairing up A wordHeight
  set P' := M.levelPairing up A' wordHeight
  have hinj := levelPairing_injective (up := up) (separated_wordHeight hA)
  have hinj' := levelPairing_injective (up := up) (separated_wordHeight hA')
  have hup' : ∀ {e : Fin m × Bool}, e ≠ e₀ → ∀ {k : Fin (M.num a.1)}, A e = ⟨a.1, k⟩ →
      (k : ℕ) ≤ a.2 → (endpoints P e).2 < (endpoints P e₀).2 := fun he k hk hka => by
    rw [endpoints_levelPairing, endpoints_levelPairing]
    exact param_lt_of_not_nearer ha h1 he hk hka
  have hdown : ∀ {e : Fin m × Bool}, e ≠ e₀ → ∀ {k : Fin (M.num a.1)}, A e = ⟨a.1, k⟩ →
      ((M.next a).2 : ℕ) ≤ k → (endpoints P' e₀).2 < (endpoints P e).2 := fun he k hk hka => by
    rw [← hsame _ he, endpoints_levelPairing, endpoints_levelPairing]
    exact lt_param_of_not_nearer hup (update_self ..) h2 he
      ((update_of_ne he ..).trans hk) hka
  have hD : pairingDiagram P' = pairingDiagram P := by
    rcases next_cases a with hnext | ⟨hfirst, hlast⟩
    · refine pairingDiagram_congr hinj hinj' hcomp fun e e' hc hlt => ?_
      rcases eq_or_ne e e₀ with rfl | he
      · rcases eq_or_ne e' e with rfl | he'
        · exact absurd hlt (lt_irrefl _)
        rw [hsame e' he']
        simp only [P, endpoints_levelPairing] at hc
        rw [ha] at hc
        obtain ⟨k, hk⟩ : ∃ k : Fin (M.num a.1), A e' = ⟨a.1, k⟩ := by
          generalize A e' = p at hc
          obtain ⟨i, k⟩ := p
          obtain rfl : a.1 = i := hc
          exact ⟨k, rfl⟩
        refine hdown he' hk (not_lt.1 fun h => lt_asymm hlt (hup' he' hk ?_))
        omega
      · rcases eq_or_ne e' e₀ with rfl | he'
        · rw [hsame e he]
          simp only [P, endpoints_levelPairing] at hc
          rw [ha] at hc
          obtain ⟨k, hk⟩ : ∃ k : Fin (M.num a.1), A e = ⟨a.1, k⟩ := by
            generalize A e = p at hc
            obtain ⟨i, k⟩ := p
            obtain rfl : i = a.1 := hc
            exact ⟨k, rfl⟩
          have hka : (k : ℕ) ≤ a.2 := by
            by_contra hka
            have hl := M.lt_of_precedes (i := a.1) (k := a.2) (l := k) (Fin.lt_def.2 (not_le.1 hka))
              (M.levelPoint_mem up ⟨a.1, a.2⟩ (wordHeight e'))
                  (M.levelPoint_mem up _ (wordHeight e))
            simp only [P, endpoints_levelPairing, ha, hk] at hlt
            exact lt_asymm hlt hl
          simp only [P, P', endpoints_levelPairing, A', update_self, hk]
          exact M.lt_of_precedes (i := a.1)
            (Fin.lt_def.2 (show (k : ℕ) < ((M.next a).2 : ℕ) by omega))
            (M.levelPoint_mem up _ _) (M.levelPoint_mem up (M.next a) _)
        · rwa [hsame e he, hsame e' he']
    · refine (pairingDiagram_eq_of_sortedEnds 1 (Equiv.refl _) (fun _ => rfl) fun x => ?_).symm
      rw [Equiv.coe_refl, List.map_id]
      by_cases hx : Sum.inl (endpoints P e₀).1 = x
      · set L := (sortedEnds P x).filter fun e => decide (e ≠ e₀)
        have hL : ∀ e, e ∈ L ↔ e ≠ e₀ ∧ Sum.inl (endpoints P e).1 = x := fun e => by
          simp [L, mem_sortedEnds, and_comm]
        have hk : ∀ e ∈ L, ∃ k : Fin (M.num a.1), A e = ⟨a.1, k⟩ := fun e he => by
          have hc := Sum.inl_injective (((hL e).1 he).2.trans hx.symm)
          simp only [P, endpoints_levelPairing] at hc
          rw [ha] at hc
          generalize A e = p at hc
          obtain ⟨i, k⟩ := p
          obtain rfl : i = a.1 := hc
          exact ⟨k, rfl⟩
        have hpw := (pairwise_sortedEnds hinj x).filter fun e => decide (e ≠ e₀)
        have e1 : sortedEnds P x = L ++ [e₀] := by
          refine sortedEnds_eq hinj x (fun e => ?_) (List.pairwise_append.2
            ⟨hpw, List.pairwise_singleton _ _, fun e he f hf => ?_⟩)
          · rcases eq_or_ne e e₀ with rfl | he <;> simp [P, *]
          · obtain rfl := List.mem_singleton.1 hf
            obtain ⟨k, hk⟩ := hk e he
            exact hup' ((hL e).1 he).1 hk (by omega)
        have e2 : sortedEnds P' x = e₀ :: L := by
          refine sortedEnds_eq hinj' x (fun e => ?_) (List.pairwise_cons.2 ⟨fun e he => ?_,
            hpw.imp_of_mem fun {u v} hu hv h => ?_⟩)
          · show _ ↔ Sum.inl (endpoints P' e).1 = x
            rw [hcomp e, List.mem_cons, hL]
            rcases eq_or_ne e e₀ with rfl | he
            · simp only [true_or, true_iff]; exact hx
            · simp [he]
          · obtain ⟨k, hk⟩ := hk e he
            rw [hsame e ((hL e).1 he).1]
            exact hdown ((hL e).1 he).1 hk (by omega)
          · rwa [hsame u ((hL u).1 hu).1, hsame v ((hL v).1 hv).1]
        rw [e1, e2]
        exact List.isRotated_append (l := [e₀]) (l' := L)
      · refine ⟨0, ?_⟩
        rw [List.rotate_zero]
        refine (sortedEnds_eq hinj' x (fun e => by
          show _ ↔ Sum.inl (endpoints P' e).1 = x
          rw [mem_sortedEnds, hcomp e]) ?_)
        refine (pairwise_sortedEnds hinj x).imp_of_mem fun {u v} hu hv h => ?_
        have hu' : u ≠ e₀ := fun hh => hx (hh ▸ mem_sortedEnds.1 hu)
        have hv' : v ≠ e₀ := fun hh => hx (hh ▸ mem_sortedEnds.1 hv)
        rwa [hsame u hu', hsame v hv']
  rw [arcsClass, arcsClass, ← neg_smul]
  congr 1
  · have hrest : ∀ j ∈ Finset.univ.erase e₀.1,
        M.arcSign up (A' (j, false)) * M.arcSign up (A' (j, true)) =
          M.arcSign up (A (j, false)) * M.arcSign up (A (j, true)) := fun j hj => by
      have hj' := Finset.ne_of_mem_erase hj
      simp [A', update_of_ne (fun h => hj' (congrArg Prod.fst h) : (j, false) ≠ e₀),
        update_of_ne (fun h => hj' (congrArg Prod.fst h) : (j, true) ≠ e₀)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀.1), Finset.prod_congr rfl hrest,
      ← Finset.mul_prod_erase _ (fun j => M.arcSign up (A (j, false)) * M.arcSign up (A (j, true)))
        (Finset.mem_univ e₀.1), ← neg_mul]
    congr 1
    obtain ⟨j, s⟩ := e₀
    cases s <;> simp [A', ha, arcSign_next hup]
  · rw [show M.levelPairing up (update A e₀ (M.next a)) wordHeight = P' from rfl, hD]

/-- A chord between the two arcs at a critical point with nothing nearer to it is isolated. -/
theorem arcsClass_eq_zero_of_junction (hA : ∀ j, A (j, false) ≠ A (j, true))
    (hup : up (M.next a) ↔ ¬up a) {j : Fin m} (ha : A (j, false) = a) (hb : A (j, true) = M.next a)
    (hn : ∀ e, A e = a ∨ A e = M.next a → ¬Nearer up a e.1 j) : M.arcsClass up A = 0 := by
  classical
  set P := M.levelPairing up A wordHeight
  have hinj := levelPairing_injective (up := up) (separated_wordHeight hA)
  have hsep : ∀ e, e ≠ (j, false) → e ≠ (j, true) → e.1 ≠ j := by
    rintro ⟨i, s⟩ h h' rfl
    cases s <;> simp_all
  have h1 : ∀ e, e ≠ (j, false) → A e = a → e.1 ≠ j ∧ ¬Nearer up a e.1 j := fun e he hea =>
    ⟨fun h => he (separated_wordHeight hA e (j, false) (hea.trans ha.symm)
      (by simp [wordHeight, h])), hn e (.inl hea)⟩
  have h2 : ∀ e, e ≠ (j, true) → A e = M.next a → e.1 ≠ j ∧ ¬Nearer up a e.1 j := fun e he hea =>
    ⟨fun h => he (separated_wordHeight hA e (j, true) (hea.trans hb.symm)
      (by simp [wordHeight, h])), hn e (.inr hea)⟩
  have hiso : (pairingDiagram P).HasIsolatedChord := by
    rcases next_cases a with hnext | ⟨hfirst, hlast⟩
    · refine hasIsolatedChord_pairingDiagram hinj j ?_ ?_ fun i hi => ?_
      · show (A (j, false)).1 = (A (j, true)).1
        rw [ha, hb]; rfl
      · show (M.levelPoint up (A (j, false)) _).2 < (M.levelPoint up (A (j, true)) _).2
        rw [ha, hb]
        exact M.lt_of_precedes (i := a.1)
          (Fin.lt_def.2 (show (a.2 : ℕ) < ((M.next a).2 : ℕ) by omega))
          (M.levelPoint_mem up ⟨a.1, a.2⟩ _) (M.levelPoint_mem up (M.next a) _)
      · have hout : ∀ e : Fin m × Bool, e.1 = i → (endpoints P e).1 = a.1 →
            ¬((endpoints P e).2 ∈ Ioo (endpoints P (j, false)).2 (endpoints P (j, true)).2) := by
          intro e hei hec hmem
          have hne1 : e ≠ (j, false) := fun h => hi (by rw [← hei, h])
          have hne2 : e ≠ (j, true) := fun h => hi (by rw [← hei, h])
          simp only [P, endpoints_levelPairing] at hec hmem
          obtain ⟨k, hk⟩ : ∃ k : Fin (M.num a.1), A e = ⟨a.1, k⟩ := by
            generalize A e = p at hec
            obtain ⟨i', k⟩ := p
            obtain rfl : i' = a.1 := hec
            exact ⟨k, rfl⟩
          rcases le_or_gt (k : ℕ) a.2 with hka | hka
          · exact lt_asymm hmem.1 (param_lt_of_not_nearer (A := A) (e₀ := (j, false)) ha h1 hne1
              hk hka)
          · exact lt_asymm hmem.2 (lt_param_of_not_nearer (A := A) (e₀ := (j, true)) hup hb h2 hne2
              hk (by omega))
        have hja : (P j).1.1 = a.1 := by show (A (j, false)).1 = a.1; rw [ha]
        exact ⟨fun h => absurd h.2 (hout (i, false) rfl (h.1.trans hja)),
          fun h => absurd h.2 (hout (i, true) rfl (h.1.trans hja))⟩
    · set x : (Skeleton.circles n).Component := Sum.inl a.1
      set L := (sortedEnds P x).filter fun e => decide (e ≠ (j, false) ∧ e ≠ (j, true))
      have hk : ∀ e ∈ L, e ≠ (j, false) ∧ e ≠ (j, true) ∧
          ∃ k : Fin (M.num a.1), A e = ⟨a.1, k⟩ := fun e he => by
        simp only [L, List.mem_filter, mem_sortedEnds, decide_eq_true_eq] at he
        refine ⟨he.2.1, he.2.2, ?_⟩
        have hc := Sum.inl_injective he.1
        simp only [P, endpoints_levelPairing] at hc
        generalize A e = p at hc
        obtain ⟨i', k⟩ := p
        obtain rfl : i' = a.1 := hc
        exact ⟨k, rfl⟩
      have hba : ((M.next a).2 : ℕ) < a.2 := by
        have hne : (M.next a).2 ≠ a.2 := fun h => hA j (by
          rw [ha, hb]
          exact Sigma.ext (β := fun i => Fin (M.num i)) rfl (heq_of_eq h.symm))
        have : (M.next a).2.val ≠ a.2.val := fun h => hne (Fin.ext h)
        omega
      have e1 : sortedEnds P x = (j, true) :: L ++ [(j, false)] := by
        refine sortedEnds_eq hinj x (fun e => ?_) ?_
        · rcases eq_or_ne e (j, false) with rfl | he
          · simp [x, endpoints_levelPairing, levelPoint, ha]
          rcases eq_or_ne e (j, true) with rfl | he'
          · simp [x, endpoints_levelPairing, levelPoint, hb, Mesh.next]
          simp [L, mem_sortedEnds, he, he', P]
        · refine List.pairwise_append.2 ⟨List.pairwise_cons.2 ⟨fun e he => ?_,
            (pairwise_sortedEnds hinj x).filter _⟩, List.pairwise_singleton _ _, fun e he f hf =>
                ?_⟩
          · obtain ⟨-, hne, k, hke⟩ := hk e he
            rw [endpoints_levelPairing, endpoints_levelPairing]
            exact lt_param_of_not_nearer (A := A) (e₀ := (j, true)) hup hb h2 hne hke (by omega)
          · obtain rfl := List.mem_singleton.1 hf
            rw [endpoints_levelPairing, endpoints_levelPairing]
            rcases List.mem_cons.1 he with rfl | he
            · exact param_lt_of_not_nearer (A := A) (e₀ := (j, false)) (e := (j, true)) ha h1
                (by simp) (k := (M.next a).2) hb hba.le
            · obtain ⟨hne, -, k, hke⟩ := hk e he
              exact param_lt_of_not_nearer (A := A) (e₀ := (j, false)) ha h1 hne hke (by omega)
      refine ChordDiagram.hasIsolatedChord_mk.2 ⟨j, x, [], [], L.map Prod.fst, ?_, by simp⟩
      show List.IsRotated _ _
      rw [pairingWord_word, e1, List.map_append, List.map_cons]
      exact (List.isRotated_append (l' := [j])).trans ⟨0, by simp⟩
  rw [arcsClass, ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ hiso, smul_zero]

end Junction

end Mesh

end Canon.Kontsevich
