/-
The folds of the nested associators of a plat.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.Middle
import Canon.Lemmas.StrandChord.ClosedPlat.Cut
import Canon.Lemmas.StrandChord.MarkovValue
import Canon.Lemmas.StrandChord.ZigzagDoubling
import Canon.Lemmas.StrandChord.ZigzagStabilise
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The folds of a nested plat

The associators of a nested plat, the descending strand of each pair glued on top of the ascending
one, become the folds `ω` cabled on the ascending strands, and their inverses, glued at the cups,
the folds `ω'`.  By the doubling identity the product of all of them is the inverse of the zigzag
cabled on all strands times one zigzag on each strand
(`StrandChord.ClosedPlat.cupFolds_mul_capFolds`).
-/

namespace StrandChord

namespace ClosedPlat

open CompletedChordAlgebra Plat

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) (n : ℕ)

/-- The strands before `p` over `0`, the strand `p` over `1`. -/
def foldStrands (p : ℕ) : Fin n → Option (Fin 2) := fun j =>
  if j.val < p then some 0 else if j.val = p then some 1 else none

/-- The strands before `p`, all over one strand. -/
def beforeStrand (p : ℕ) : Fin n → Option (Fin 1) := fun j =>
  if j.val < p then some 0 else none

/-- The single strand `p`. -/
def singleStrand (p : ℕ) : Fin n → Option (Fin 1) := fun j =>
  if j.val = p then some 0 else none

/-- The nested associators of the first `p` pairs, folded at the caps. -/
noncomputable def capFolds (p : ℕ) : CompletedChordAlgebra R (Fin n) :=
  glue R (capPiece n) (pairTurned n) (nestFactor h (2 * n) p).val

/-- The inverse nested associators of the first `p` pairs, folded at the cups. -/
noncomputable def cupFolds (p : ℕ) : CompletedChordAlgebra R (Fin n) :=
  glue R (cupPiece n) (pairTurned n) (nestFactor h (2 * n) p)⁻¹.val

variable {n}

/-- The nested associators of the first pairs are supported on these pairs. -/
theorem supportedOn_nestFactor (p : ℕ) :
    SupportedOn R {a : Fin (2 * n) | a.val < 2 * p} (nestFactor h (2 * n) p).val ∧
      SupportedOn R {a : Fin (2 * n) | a.val < 2 * p} (nestFactor h (2 * n) p)⁻¹.val := by
  have hone : ∀ S : Set (Fin (2 * n)), SupportedOn R S (1 : CompletedChordAlgebra R _) := by
    intro S
    rw [← map_one (pull R (fun _ : Fin (2 * n) => (none : Option (Fin 1))))]
    exact (supportedOn_pull _ _).mono fun a ha => absurd rfl ha
  induction p with
  | zero => exact ⟨hone _, by rw [show nestFactor h (2 * n) 0 = 1 from rfl, inv_one]; exact hone _⟩
  | succ p ih =>
    have hsub : {a : Fin (2 * n) | nestStrands (2 * n) p a ≠ none} ⊆
        {a | a.val < 2 * (p + 1)} := by
      intro a ha
      simp only [nestStrands, Set.mem_ofPred_eq] at ha ⊢
      split_ifs at ha <;> first | omega | exact absurd rfl ha
    have hmono : {a : Fin (2 * n) | a.val < 2 * p} ⊆ {a | a.val < 2 * (p + 1)} := fun a ha => by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      omega
    refine ⟨?_, ?_⟩
    · rw [nestFactor, Units.val_mul, val_pullU]
      exact (ih.1.mono hmono).mul ((supportedOn_pull _ _).mono hsub)
    · rw [nestFactor, mul_inv_rev, Units.val_mul, ← map_inv, val_pullU]
      exact ((supportedOn_pull _ _).mono hsub).mul (ih.2.mono hmono)

omit [Algebra ℚ R] in
/-- The piece map of a cap is matched by the cabled fold. -/
theorem glue_pull_nestStrands {p : ℕ} (q : Fin 3 → Fin 2 × ℕ) (hq : Function.Injective q)
    (P : Fin (2 * n) → Fin n × ℕ) (hP : Function.Injective P) (u v : ℕ)
    (hq' : q = ![((0 : Fin 2), u), (1, u), (1, v)])
    (hP' : ∀ a, P a = (slot a, if isUp a then u else v)) (x : CompletedChordAlgebra R (Fin 3)) :
    glue R P (pairTurned n) (pull R (nestStrands (2 * n) p) x) =
      pull R (foldStrands n p) (glue R q ![false, false, true] x) := by
  subst hq'
  refine (pull_glue R hq hP (fun a s ha => ?_) (fun s k hk => ?_) x).symm
  · simp only [nestStrands] at ha
    split_ifs at ha with h1 h2 h3 h4 <;> cases ha
    · simp [hP', foldStrands, pairTurned, isUp, h1, show a.val / 2 < p by omega]
    · simp [hP', foldStrands, pairTurned, isUp, h1, show a.val / 2 = p by omega]
    · simp [hP', foldStrands, pairTurned, isUp, show ¬ a.val % 2 = 0 by omega,
        show a.val / 2 = p by omega]
  · have hk0 : ∀ b : Fin 2, foldStrands n p k = some b →
        (b = 0 → k.val < p) ∧ (b = 1 → k.val = p) := by
      intro b hb
      simp only [foldStrands] at hb
      split_ifs at hb <;> cases hb <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;> omega
    obtain ⟨h0, h1⟩ := hk0 _ hk
    fin_cases s
    · refine ⟨even k, ?_, by rw [hP', slot_even]⟩
      have := h0 rfl
      simp [nestStrands, this]
    · refine ⟨even k, ?_, by rw [hP', slot_even]⟩
      have := h1 rfl
      simp [nestStrands, this]
    · refine ⟨odd k, ?_, by rw [hP', slot_odd]⟩
      have := h1 rfl
      simp [nestStrands, this, Nat.add_mod]

/-- The folds at the caps, pair by pair. -/
theorem capFolds_succ (p : ℕ) :
    capFolds h n (p + 1) = pull R (foldStrands n p) (capFold R Φ) * capFolds h n p := by
  unfold capFolds
  rw [nestFactor, Units.val_mul, val_pullU, IsAssociator.val_unit,
    glue_mul_of_cable_first capPiece_injective
      (C := {a | nestStrands (2 * n) p a = some 0}) (S := {a | a.val < 2 * p})
      (U := {a | nestStrands (2 * n) p a ≠ none}) ?_ ?_ ?_ ?_ (supportedOn_nestFactor h p).1
      ((supportedOn_pull _ _).mono Set.subset_union_right) (commutesOn_pull _ 0 _)]
  · congr 1
    exact glue_pull_nestStrands _ (by decide) _ capPiece_injective 0 1 rfl (fun _ => rfl) Φ
  · intro c hc
    have hc' : c.val % 2 = 0 := by
      simp only [nestStrands, Set.mem_ofPred_eq] at hc
      split_ifs at hc <;> first | assumption | exact absurd hc (by decide)
    refine ⟨by simp [pairTurned, isUp, hc'], fun a hne hsl => ?_⟩
    have hv : a.val / 2 = c.val / 2 := congrArg Fin.val hsl
    have : a.val ≠ c.val := fun e => hne (Fin.ext e)
    simp only [capPiece, isUp, decide_eq_true_eq]
    split_ifs <;> omega
  · intro s hs
    refine ⟨even (slot s), ?_, Fin.ext (by simp [capPiece])⟩
    simp only [Set.mem_ofPred_eq] at hs ⊢
    show nestStrands (2 * n) p (even (slot s)) = some 0
    have hv : (even (slot s)).val = 2 * (s.val / 2) := rfl
    unfold nestStrands
    rw [if_pos (by omega), if_pos (by omega)]
  all_goals
    intro s hs hsC
    simp only [Set.mem_ofPred_eq, nestStrands] at hs hsC
  · intro a ha haC _ hsl
    have hv : a.val / 2 = s.val / 2 := congrArg Fin.val hsl
    simp only [Set.mem_ofPred_eq, nestStrands] at ha haC
    split_ifs at ha haC <;> first | omega | exact absurd rfl ha | exact absurd rfl haC
  · intro hsU
    simp only [Set.mem_ofPred_eq, nestStrands] at hsU
    split_ifs at hsU hsC <;> first | omega | exact absurd rfl hsU | exact absurd rfl hsC

/-- The folds at the cups, pair by pair. -/
theorem cupFolds_succ (p : ℕ) :
    cupFolds h n (p + 1) = cupFolds h n p * pull R (foldStrands n p) (cupFold R Φ) := by
  unfold cupFolds
  rw [nestFactor, mul_inv_rev, Units.val_mul, ← map_inv, val_pullU,
    glue_mul_of_cable_last cupPiece_injective
      (C := {a | nestStrands (2 * n) p a = some 0}) (S := {a | a.val < 2 * p})
      (U := {a | nestStrands (2 * n) p a ≠ none}) ?_ ?_ ?_ ?_ (supportedOn_nestFactor h p).2
      ((supportedOn_pull _ _).mono Set.subset_union_right) (commutesOn_pull _ 0 _)]
  · congr 1
    have e : cupFold R Φ = glue R ![((0 : Fin 2), 1), (1, 1), (1, 0)] ![false, false, true]
        (permute R (Equiv.swap 0 2) Φ) :=
      glue_congr_of_supportedOn (by decide) (by decide) (S := Set.univ) (by decide) (by decide)
        (by decide) (fun d => ChordAlgebra.mem_supportedOn_univ _)
    rw [e]
    exact glue_pull_nestStrands _ (by decide) _ cupPiece_injective 1 0 rfl (fun _ => rfl) _
  · intro c hc
    have hc' : c.val % 2 = 0 := by
      simp only [nestStrands, Set.mem_ofPred_eq] at hc
      split_ifs at hc <;> first | assumption | exact absurd hc (by decide)
    refine ⟨by simp [pairTurned, isUp, hc'], fun a hne hsl => ?_⟩
    have hv : a.val / 2 = c.val / 2 := congrArg Fin.val hsl
    have : a.val ≠ c.val := fun e => hne (Fin.ext e)
    simp only [cupPiece, isUp, decide_eq_true_eq]
    split_ifs <;> omega
  · intro s hs
    refine ⟨even (slot s), ?_, Fin.ext (by simp [cupPiece])⟩
    simp only [Set.mem_ofPred_eq] at hs ⊢
    show nestStrands (2 * n) p (even (slot s)) = some 0
    have hv : (even (slot s)).val = 2 * (s.val / 2) := rfl
    unfold nestStrands
    rw [if_pos (by omega), if_pos (by omega)]
  all_goals
    intro s hs hsC
    simp only [Set.mem_ofPred_eq, nestStrands] at hs hsC
  · intro a ha haC _ hsl
    have hv : a.val / 2 = s.val / 2 := congrArg Fin.val hsl
    simp only [Set.mem_ofPred_eq, nestStrands] at ha haC
    split_ifs at ha haC <;> first | omega | exact absurd rfl ha | exact absurd rfl haC
  · intro hsU
    simp only [Set.mem_ofPred_eq, nestStrands] at hsU
    split_ifs at hsU hsC <;> first | omega | exact absurd rfl hsU | exact absurd rfl hsC

/-- A later fold commutes with the folds at the caps of the earlier pairs. -/
theorem commute_pull_foldStrands_capFolds {p q : ℕ} (hpq : p ≤ q)
    (z : CompletedChordAlgebra R (Fin 2)) :
    Commute (pull R (foldStrands n q) z) (capFolds h n p) := by
  induction p with
  | zero =>
    have : capFolds h n 0 = 1 := glue_one capPiece_injective _
    rw [this]
    exact Commute.one_right _
  | succ p ih =>
    rw [capFolds_succ]
    refine (commute_pull_pull_of_fibre R _ _ 0 (fun a ha => ?_) z _).mul_right (ih (by omega))
    simp only [foldStrands] at ha ⊢
    split_ifs at ha ⊢ <;> first | rfl | omega | exact absurd rfl ha

/-- **The doubling identity, iterated.**  The folds of the first `p` pairs, times the zigzag
cabled on their strands, are one zigzag on each of these strands. -/
theorem cupFolds_mul_capFolds_mul (p : ℕ) :
    cupFolds h n p * capFolds h n p * pull R (beforeStrand n p) (zigzag R Φ) =
      ((List.range p).map fun j => pull R (singleStrand n j) (zigzag R Φ)).prod := by
  induction p with
  | zero =>
    have e1 : capFolds h n 0 = 1 := glue_one capPiece_injective _
    have e2 : cupFolds h n 0 = 1 := by
      unfold cupFolds
      rw [show nestFactor h (2 * n) 0 = 1 from rfl, inv_one]
      exact glue_one cupPiece_injective _
    have hb : beforeStrand n 0 = fun _ => none := funext fun j => if_neg (Nat.not_lt_zero _)
    rw [e1, e2, one_mul, one_mul, List.range_zero, List.map_nil, List.prod_nil, hb]
    refine eq_one_of_eq_pull_none R ?_ _ rfl
    rw [component_pull, component_zero_zigzag h, map_one]
  | succ p ih =>
    have hD : pull R (beforeStrand n (p + 1)) (zigzag R Φ) =
        pull R (foldStrands n p) (pull R ![some 0, some 0] (zigzag R Φ)) := by
      rw [pull_pull]
      refine congrArg (fun g => pull R g (zigzag R Φ)) (funext fun j => ?_)
      simp only [beforeStrand, foldStrands]
      split_ifs <;> first | rfl | omega
    have hl : pull R (foldStrands n p) (pull R ![some 0, none] (zigzag R Φ)) =
        pull R (beforeStrand n p) (zigzag R Φ) := by
      rw [pull_pull]
      refine congrArg (fun g => pull R g (zigzag R Φ)) (funext fun j => ?_)
      simp only [beforeStrand, foldStrands]
      split_ifs <;> rfl
    have hs : pull R (foldStrands n p) (pull R ![none, some 0] (zigzag R Φ)) =
        pull R (singleStrand n p) (zigzag R Φ) := by
      rw [pull_pull]
      refine congrArg (fun g => pull R g (zigzag R Φ)) (funext fun j => ?_)
      simp only [singleStrand, foldStrands]
      split_ifs <;> first | rfl | omega
    have hw := congrArg (pull R (foldStrands n p)) (cupFold_mul_capFold h)
    rw [map_mul, map_mul, map_mul, hl, hs] at hw
    rw [capFolds_succ, cupFolds_succ, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ← ih, hD,
      mul_assoc _ (pull R (beforeStrand n p) _), ← hw]
    have h1 := commute_pull_foldStrands_capFolds (n := n) h (le_refl p) (cupFold R Φ)
    have h2 := commute_pull_foldStrands_capFolds (n := n) h (le_refl p) (capFold R Φ)
    have e : pull R (foldStrands n p) (cupFold R Φ) *
        (pull R (foldStrands n p) (capFold R Φ) * capFolds h n p) =
        capFolds h n p * (pull R (foldStrands n p) (cupFold R Φ) *
          pull R (foldStrands n p) (capFold R Φ)) := by
      rw [h2.eq, ← mul_assoc, h1.eq, mul_assoc]
    rw [mul_assoc (cupFolds h n p), e]
    simp only [mul_assoc]

/-- **The folds of a nested plat.**  Their product is the inverse of the zigzag cabled on all
strands times one zigzag on each strand. -/
theorem cupFolds_mul_capFolds :
    cupFolds h n n * capFolds h n n = pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ)) *
      (List.ofFn fun s : Fin n =>
        pull R (fun a => if a = s then some 0 else none) (zigzag R Φ)).prod := by
  have hall : beforeStrand n n = fun _ => some 0 := funext fun j => if_pos j.isLt
  have hmul := cupFolds_mul_capFolds_mul (n := n) h n
  rw [hall] at hmul
  have hlist : (List.range n).map (fun j => pull R (singleStrand n j) (zigzag R Φ)) =
      List.ofFn fun s : Fin n => pull R (fun a => if a = s then some 0 else none) (zigzag R Φ) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrArg (fun g => pull R g (zigzag R Φ))
      (funext fun a => if_congr (by rw [Fin.ext_iff]) rfl rfl)
  rw [hlist] at hmul
  rw [← hmul, (commute_pull_const R (0 : Fin 1) (Ring.inverse (zigzag R Φ)) _).eq, mul_assoc,
    ← map_mul, Ring.mul_inverse_cancel _ (isUnit_zigzag h), map_one, mul_one]

end ClosedPlat

end StrandChord
