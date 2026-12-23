import Canon.Other.Proofs.Lemmas.Knot.ClassCount
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.BoxSum

/-!
# Straightening bigons in state sums with boxes

Two crossings that form a bigon with a turn-back can be made straight without changing the state
sum of a picture with boxes.
-/

noncomputable section

namespace Canon.BoxSum

open Finset

variable {C Q P : Type*} [Fintype C] [DecidableEq C] {R : Type*} [CommRing R]

/-- The ways in which the eight slots of a bigon are joined outside it, when two sides of it are
known. -/
def windowTable (r : Fin 4) (v : Fin 3) (x : Bool × Fin 4) : Bool × Fin 4 :=
  let y := if x.1 then
      ![(false, (0 : Fin 4)), ![(true, 2), (false, 2), (false, 3)] v,
        ![(true, 1), (false, 3), (false, 2)] v, (false, 1)] (x.2 - r)
    else
      ![(true, (0 : Fin 4)), (true, 3), ![(false, 3), (true, 1), (true, 2)] v,
        ![(false, 2), (true, 2), (true, 1)] v] (x.2 - r)
  (y.1, y.2 + r)

/-- The pairing of the eight slots for given pairings at the two crossings. -/
def windowPairing (j k : Fin 3) (x : Bool × Fin 4) : Bool × Fin 4 :=
  (x.1, UnorientedDiagram.pairing (if x.1 then k else j) x.2)

theorem windowTable_spec : ∀ (r : Fin 4) (v : Fin 3),
    Function.Involutive (windowTable r v) ∧ (∀ x, windowTable r v x ≠ x) ∧
      windowTable r v (false, r) = (true, r) ∧
      windowTable r v (false, r + 1) = (true, r + 3) := by
  unfold Function.Involutive
  decide +kernel

theorem windowTable_cases : ∀ (r : Fin 4) (z : Bool × Fin 4),
    z ≠ (false, r) → z ≠ (true, r) → z ≠ (false, r + 1) → z ≠ (true, r + 3) →
    z ≠ (false, r + 2) → ∃ v, windowTable r v (false, r + 2) = z := by
  decide +kernel

theorem windowTable_rest : ∀ (r : Fin 4) (v : Fin 3) (y z : Bool × Fin 4),
    y ∉ [(false, r), (true, r), (false, r + 1), (true, r + 3), (false, r + 2),
      windowTable r v (false, r + 2)] →
    z ∉ [(false, r), (true, r), (false, r + 1), (true, r + 3), (false, r + 2),
      windowTable r v (false, r + 2)] →
    z ≠ y → z = windowTable r v y := by
  decide +kernel

/-- A numbering of the eight slots. -/
def windowIndex (x : Bool × Fin 4) : ℕ := (if x.1 then 4 else 0) + x.2

/-- The number of circles among the eight slots, counted by their least slots. -/
def windowCircles (r : Fin 4) (v : Fin 3) (j k : Fin 3) : ℕ :=
  (univ.filter fun x : Bool × Fin 4 => ∀ i : Fin (Fintype.card (Bool × Fin 4)),
    windowIndex x ≤ windowIndex ((windowPairing j k ∘ windowTable r v)^[i] x) ∧
      windowIndex x ≤
        windowIndex (windowTable r v ((windowPairing j k ∘ windowTable r v)^[i] x))).card

theorem windowTable_counts : ∀ (r : Fin 4) (v : Fin 3),
    windowCircles r v 0 0 = windowCircles r v 1 1 ∧
      (if (r : ℕ) % 2 = 0 then
        windowCircles r v 0 1 = windowCircles r v 0 0 + 1 ∧
          windowCircles r v 1 0 = windowCircles r v 2 2
      else
        windowCircles r v 1 0 = windowCircles r v 0 0 + 1 ∧
          windowCircles r v 0 1 = windowCircles r v 2 2) := by
  decide +kernel

omit [Fintype C] in
/-- The four smoothings of a bigon with a turn-back, compared with straight passage. -/
theorem circles_window [Finite C] [Finite Q] [Finite P]
    {f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P} (hf : Function.Involutive f)
    (hf₀ : ∀ x, f x ≠ x) {π₀ : Q → Q} (hπ₀ : Function.Involutive π₀) (hπ₀' : ∀ x, π₀ x ≠ x)
    {π : P → P} (hπ : Function.Involutive π) (hπ' : ∀ x, π x ≠ x) {S : Finset C} {c c' : C}
    (hne : c ≠ c') (hc : c ∉ S) (hc' : c' ∉ S) (r : Fin 4) {σm : C → Fin 3}
    (hσ : ∀ x ∈ S, σm x = 2)
    (hcup : through f S π₀ π (.inl (.inl (c, r))) (.inl (.inl (c', r))))
    (hside : through f S π₀ π (.inl (.inl (c, r + 1))) (.inl (.inl (c', r + 3)))) :
    let X := fun j k => circles f (Function.update (Function.update σm c j) c' k) π₀ π
    X 0 0 = X 1 1 ∧
      (if (r : ℕ) % 2 = 0 then X 0 1 = X 0 0 + 1 ∧ X 1 0 = X 2 2
        else X 1 0 = X 0 0 + 1 ∧ X 0 1 = X 2 2) := by
  classical
  intro X
  let ι : Bool × Fin 4 → ((C × Fin 4) ⊕ Q) ⊕ P :=
    fun x => .inl (.inl (if x.1 then c' else c, x.2))
  have hι : Function.Injective ι := by
    rintro ⟨x, q⟩ ⟨y, q'⟩ hxy
    cases x <;> cases y <;> simp [ι, hne, hne.symm] at hxy ⊢ <;> exact hxy
  let g := fun j k => pairs (Function.update (Function.update σm c j) c' k) π₀ π
  let h : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P :=
    Sum.map (Sum.map (fun x => if x.1 = c ∨ x.1 = c' then x else slotPairing σm x) π₀) π
  have hg : ∀ j k, Function.Involutive (g j k) := fun j k => by
    have hp : ∀ (i : Fin 3) q,
        UnorientedDiagram.pairing i (UnorientedDiagram.pairing i q) = q := by decide
    rintro ((x | x) | x) <;> simp [g, slotPairing, hp, hπ₀ _, hπ _]
  have hg₀ : ∀ j k x, g j k x ≠ x := fun j k => by
    rintro ((⟨x, q⟩ | x) | x) <;>
      simp [g, slotPairing, UnorientedDiagram.pairing_ne, hπ₀', hπ']
  have H : ∀ j k, IsStopAt (g j k) h ι := fun j k =>
    { kept := fun y => by cases h' : y.1 <;> simp [h, ι, h']
      other := by
        rintro ((⟨x, q⟩ | x) | x) hx
        · have h1 : x ≠ c := fun e => hx ⟨(false, q), by simp [ι, e]⟩
          have h2 : x ≠ c' := fun e => hx ⟨(true, q), by simp [ι, e]⟩
          simp [g, h, slotPairing, h1, h2]
        · rfl
        · rfl
      map_kept := fun y => ⟨windowPairing j k y, by
        cases h' : y.1 <;> simp [g, ι, windowPairing, slotPairing, h', hne]⟩ }
  have hle : through f S π₀ π ≤ generatedSetoid f h := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .rel _ _ (.inl rfl)
    · rcases x with (⟨x, q⟩ | x) | x
      · by_cases hx : x ∈ S
        · have h1 : x ≠ c := fun e => hc (e ▸ hx)
          have h2 : x ≠ c' := fun e => hc' (e ▸ hx)
          exact .rel _ _ (.inr (by simp [h, hx, h1, h2, slotPairing, hσ x hx, pairing_two]))
        · simp only [Sum.map_inl, hx, if_false]
          exact .refl _
      · exact .rel _ _ (.inr rfl)
      · exact .rel _ _ (.inr rfl)
  have hex := fun y => (H 0 0).existsUnique_exit hι hf hf₀ (hg 0 0) (hg₀ 0 0) y
  choose e he huniq using hex
  have e_eq : ∀ y z, z ≠ y → generatedSetoid f h (ι y) (ι z) → e y = z :=
    fun y z hz hyz => (huniq y z ⟨hz, hyz⟩).symm
  have e_inv : Function.Involutive e := fun y =>
    e_eq _ _ (he y).1.symm (.symm _ _ (he y).2)
  obtain ⟨e₀, e₁⟩ : e (false, r) = (true, r) ∧ e (false, r + 1) = (true, r + 3) :=
    ⟨e_eq _ _ (by simp) (hle (by simpa [ι] using hcup)),
      e_eq _ _ (by simp) (hle (by simpa [ι] using hside))⟩
  have used : ∀ y, y ≠ (false, r) → y ≠ (true, r) → y ≠ (false, r + 1) → y ≠ (true, r + 3) →
      e y ≠ (false, r) ∧ e y ≠ (true, r) ∧ e y ≠ (false, r + 1) ∧ e y ≠ (true, r + 3) := by
    intro y y₀ y₁ y₂ y₃
    refine ⟨fun h => y₁ ?_, fun h => y₀ ?_, fun h => y₃ ?_, fun h => y₂ ?_⟩
    · rw [← e_inv y, h, e₀]
    · rw [← e_inv y, h, ← e₀, e_inv]
    · rw [← e_inv y, h, e₁]
    · rw [← e_inv y, h, ← e₁, e_inv]
  obtain ⟨r32, r30, r31, r20, r21, r10⟩ := slot_ne r
  obtain ⟨u₀, u₁, u₂, u₃⟩ := used (false, r + 2) (by simp [r20]) (by simp) (by simp [r21]) (by simp)
  obtain ⟨v, hv⟩ := windowTable_cases r (e (false, r + 2)) u₀ u₁ u₂ u₃ (he _).1
  obtain ⟨hti, -, ht₀, ht₁⟩ := windowTable_spec r v
  have htab : e = windowTable r v := by
    funext y
    by_cases y₀ : y = (false, r)
    · rw [y₀, e₀, ht₀]
    by_cases y₁ : y = (true, r)
    · rw [y₁, ← ht₀, hti, ht₀, ← e₀, e_inv]
    by_cases y₂ : y = (false, r + 1)
    · rw [y₂, e₁, ht₁]
    by_cases y₃ : y = (true, r + 3)
    · rw [y₃, ← ht₁, hti, ht₁, ← e₁, e_inv]
    by_cases y₄ : y = (false, r + 2)
    · rw [y₄, hv]
    by_cases y₅ : y = windowTable r v (false, r + 2)
    · rw [y₅, hti, hv, e_inv]
    obtain ⟨w₀, w₁, w₂, w₃⟩ := used y y₀ y₁ y₂ y₃
    have w₄ : e y ≠ (false, r + 2) := fun h => y₅ (by rw [← e_inv y, h, hv])
    have w₅ : e y ≠ windowTable r v (false, r + 2) := fun h => y₄ (by
      rw [← e_inv y, h, hv, e_inv])
    refine windowTable_rest r v y (e y) ?_ ?_ (he y).1 <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exacts [⟨y₀, y₁, y₂, y₃, y₄, y₅⟩, ⟨w₀, w₁, w₂, w₃, w₄, w₅⟩]
  have count : ∀ j k, X j k =
      windowCircles r v j k + (H 0 0).numLost f := by
    intro j k
    have hp : ∀ j k, Function.Involutive (windowPairing j k) := by
      unfold Function.Involutive; decide
    rw [windowCircles, ← numClassesUnder_eq_card_least hti (hp j k) windowIndex (by decide),
      numClassesUnder_eq_card_quotient hti.injective (hp j k).injective, ← htab]
    exact (H j k).card_quotient_eq hι hf hf₀ (hg j k) (hg₀ j k) (f' := e)
      (g' := windowPairing j k) (fun y => (he y).2) (fun y => (he y).1)
      (fun y => by cases h' : y.1 <;> simp [g, ι, windowPairing, slotPairing, h', hne])
  have key := windowTable_counts r v
  simp only [count] at key ⊢
  split_ifs at key ⊢ <;> omega

variable {a b d : R}

/-- A bigon with a turn-back is made straight without changing the state sum. -/
theorem boxSum_straighten [Finite Q] [Finite P] (hab : a * b = 1) (hd : d + a ^ 2 + b ^ 2 = 0)
    {f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P} (hf : Function.Involutive f)
    (hf₀ : ∀ x, f x ≠ x) {π₀ : Q → Q} (hπ₀ : Function.Involutive π₀) (hπ₀' : ∀ x, π₀ x ≠ x)
    {π : P → P} (hπ : Function.Involutive π) (hπ' : ∀ x, π x ≠ x) {S : Finset C} {c c' : C}
    (hne : c ≠ c') (hc : c ∉ S) (hc' : c' ∉ S) (r : Fin 4)
    (hcup : through f S π₀ π (.inl (.inl (c, r))) (.inl (.inl (c', r))))
    (hside : through f S π₀ π (.inl (.inl (c, r + 1))) (.inl (.inl (c', r + 3)))) :
    boxSum a b d f S π₀ π = boxSum a b d f (insert c (insert c' S)) π₀ π := by
  have hcs : c ∉ insert c' S := by simp [hne, hc]
  rw [boxSum_split hc', boxSum]
  have hT : (insert c' S)ᶜ = insert c (insert c (insert c' S))ᶜ := by
    ext x; by_cases hx : x = c <;> simp [hx, hne, hc]
  set T := (insert c (insert c' S))ᶜ
  rw [hT, sum_powerset_insert (by simp [T]), ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  rw [mem_powerset] at hB
  have hcB : c ∉ B := fun h => by simpa [T] using hB h
  have hle : B.card ≤ T.card := card_le_card hB
  obtain ⟨m0, m1⟩ := stateMark_insert hcs hcB
  set σm := stateMark (insert c (insert c' S)) B
  have hσ : ∀ x ∈ S, σm x = 2 := fun x hx => by simp [σm, stateMark, hx]
  obtain ⟨hAB, hcase⟩ := circles_window hf hf₀ hπ₀ hπ₀' hπ hπ' hne hc hc' r hσ hcup hside
  have h22 : Function.update (Function.update σm c 2) c' 2 = σm := funext fun x => by
    by_cases h : x = c <;> by_cases h' : x = c' <;> simp_all [σm, stateMark]
  simp only [h22] at hAB hcase
  rw [m0, m1, card_insert_of_notMem (by simp [T]), card_insert_of_notMem hcB,
    show T.card + 1 - B.card = T.card - B.card + 1 by omega, Nat.succ_sub_succ_eq_sub,
    pow_succ, pow_succ]
  set X := fun j k => circles f (Function.update (Function.update σm c j) c' k) π₀ π
  have hsum : a * (a * d ^ X 0 0 + b * d ^ X 0 1) + b * (a * d ^ X 1 0 + b * d ^ X 1 1) =
      d ^ circles f σm π₀ π := by
    simp only [X]
    split_ifs at hcase
    · rw [hcase.1, hcase.2, ← hAB, pow_succ]
      linear_combination d ^ X 0 0 * hd + (d ^ X 0 0 * d + d ^ circles f σm π₀ π) * hab
    · rw [hcase.1, hcase.2, ← hAB, pow_succ]
      linear_combination d ^ X 0 0 * hd + (d ^ X 0 0 * d + d ^ circles f σm π₀ π) * hab
  linear_combination a ^ (T.card - B.card) * b ^ B.card * hsum

end Canon.BoxSum
