import Canon.Other.Proofs.Lemmas.Knot.Cable.One
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable

/-!
# The bracket of a closed braid as a weighted trace

The crossing weights of the two-letter vertex model give each letter of a braid word a matrix,
inverse letters inverse matrices. The bracket of the closed-up diagram of any word is the trace
of the product of these matrices weighted on each position by `(-A²) ^ (∓1)`: cancelling letters
in front make a word on two or more strands ascending without changing the bracket.

## Main results

* `Canon.ClosureTrace.letterMatrix_mul_inverse`: inverse letters have inverse matrices;
* `Canon.ClosureTrace.kauffmanBracket_closureDiagram`: the bracket is the weighted trace.
-/

noncomputable section

open Finset

namespace Canon.ClosureTrace

open BraidWord BraidGroup QHolonomicity MelvinMorton

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}

/-- The matrix of a word in the vertex model of the bracket. -/
abbrev bracketMatrix (w : BraidWord n) : Matrix (Fin n → Bool) (Fin n → Bool) R :=
  wordMatrix w (crossingWeight A)

/-- The trace of a matrix on the letters of the positions, weighted round the axis. -/
def axisTrace (M : Matrix (Fin n → Bool) (Fin n → Bool) R) : R :=
  ∑ t, (∏ q, (Loops.turnWeight A (t q) : R)) * M t t

/-- The weights of two inverse crossings of one pair of letters compose to the identity. -/
theorem sum_crossingWeight_inverse (pos : Bool) (a b a' b' : Bool) :
    ∑ x : Bool, ∑ y : Bool,
      (if pos then crossingWeight A pos b a x y else crossingWeight A pos a b y x) *
        (if !pos then crossingWeight A (!pos) y x a' b' else crossingWeight A (!pos) x y b' a') =
      if a' = a ∧ b' = b then 1 else 0 := by
  have h1 := A.mul_inv
  cases pos <;> cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [crossingWeight] <;> grind

/-- The matrices of inverse letters are inverse. -/
theorem letterMatrix_mul_inverse (i : Fin (n - 1)) (pos : Bool) :
    letterMatrix (n := n) (crossingWeight A) (i, pos) *
      letterMatrix (n := n) (crossingWeight A) (i, !pos) = 1 := by
  classical
  set l := BraidGroup.left (n := n) i with hl
  set r := BraidGroup.right (n := n) i with hr
  have hlr : l ≠ r := left_ne_right i
  ext s t
  rw [Matrix.mul_apply]
  let put : Bool × Bool → Fin n → Bool := fun z =>
    Function.update (Function.update s l z.1) r z.2
  have hputl : ∀ z, put z l = z.1 := fun z => by
    simp [put, Function.update_of_ne hlr]
  have hputr : ∀ z, put z r = z.2 := fun z => by simp [put]
  have hput : ∀ z p, p ≠ l → p ≠ r → put z p = s p := fun z p h₁ h₂ => by
    simp [put, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hinj : Function.Injective put := fun z z' h =>
    Prod.ext (by rw [← hputl z, h, hputl]) (by rw [← hputr z, h, hputr])
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image put)) fun u _ hu => ?_,
    Finset.sum_image fun z _ z' _ h => hinj h, Fintype.sum_prod_type]
  · by_cases hts : ∀ p, p ≠ l → p ≠ r → t p = s p
    · have e : ∀ z, ∀ p, p ≠ l → p ≠ r → t p = put z p := fun z p h₁ h₂ => by
        rw [hput z p h₁ h₂, hts p h₁ h₂]
      simp only [letterMatrix, Matrix.of_apply, ← hl, ← hr]
      simp only [if_pos (hput (_, _)), if_pos (e (_, _)), hputl, hputr]
      rw [sum_crossingWeight_inverse A pos (s l) (s r) (t l) (t r), Matrix.one_apply]
      refine if_congr ⟨fun h => funext fun p => ?_, fun h => by simp [h]⟩ rfl rfl
      by_cases h₁ : p = l
      · rw [h₁, h.1]
      · by_cases h₂ : p = r
        · rw [h₂, h.2]
        · exact (hts p h₁ h₂).symm
    · rw [Matrix.one_apply, if_neg fun h => hts fun p _ _ => by rw [h]]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      refine mul_eq_zero_of_right _ (if_neg fun h => hts fun p h₁ h₂ => ?_)
      rw [h p h₁ h₂, hput _ p h₁ h₂]
  · refine mul_eq_zero_of_left (if_neg fun h => hu ?_) _
    refine Finset.mem_image.2 ⟨(u l, u r), Finset.mem_univ _, funext fun p => ?_⟩
    by_cases h₁ : p = l
    · rw [h₁, hputl]
    · by_cases h₂ : p = r
      · rw [h₂, hputr]
      · rw [hput _ p h₁ h₂, h p h₁ h₂]

/-- The matrix of a word with a cancelling pair in front is that of the word. -/
theorem bracketMatrix_cancel (i : Fin (n - 1)) (pos : Bool) (w : BraidWord n) :
    bracketMatrix A ((i, pos) :: (i, !pos) :: w) = bracketMatrix A w := by
  rw [bracketMatrix, wordMatrix, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
    ← mul_assoc, letterMatrix_mul_inverse, one_mul]
  rfl

/-- Cancelling pairs on the given positions. -/
def cancelPairs (l : List (Fin (n - 1))) : BraidWord n :=
  l.flatMap fun i => [(i, true), (i, false)]

/-- Cancelling pairs in front change neither the bracket of the closure nor the matrix. -/
theorem cancelPairs_append (l : List (Fin (n - 1))) (w : BraidWord n) :
    (closureDiagram (cancelPairs l ++ w)).kauffmanBracket = w.closureDiagram.kauffmanBracket ∧
      bracketMatrix A (cancelPairs l ++ w) = bracketMatrix A w := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons i l ih =>
    have e : cancelPairs (i :: l) ++ w = (i, !false) :: (i, false) :: (cancelPairs l ++ w) := by
      simp [cancelPairs]
    rw [e]
    exact ⟨(UnorientedDiagram.RegularEquiv.kauffmanBracket_eq
        (regularEquiv_of_isReidemeisterTwo (isReidemeisterTwo_cancel i false _))).trans ih.1,
      (bracketMatrix_cancel A i true _).trans ih.2⟩

/-- After cancelling pairs on all positions every word is ascending and moves every position. -/
theorem isAscending_cancelPairs (hn : 2 ≤ n) (w : BraidWord n) :
    IsAscending (cancelPairs (List.finRange (n - 1)) ++ w) ∧
      ∀ p, IsTouched (cancelPairs (List.finRange (n - 1)) ++ w) p := by
  set v := cancelPairs (List.finRange (n - 1)) ++ w with hv
  have hmem : ∀ i : Fin (n - 1), (i, true) ∈ v := fun i => by
    simp [hv, cancelPairs]
  refine ⟨fun a x b hab => ?_, fun p => ?_⟩
  · by_cases hx : (x.1 : ℕ) = 0
    · exact .inl hx
    refine .inr ?_
    set i : Fin (n - 1) := ⟨x.1 - 1, by omega⟩ with hi
    refine ⟨(i, true), ?_, by show (x.1 : ℕ) ≤ (x.1 : ℕ) - 1 + 1; omega⟩
    set l₁ := (List.finRange (n - 1)).take x.1
    set l₂ := (List.finRange (n - 1)).drop x.1
    have hl : List.finRange (n - 1) = l₁ ++ l₂ := (List.take_append_drop _ _).symm
    have hi₁ : i ∈ l₁ := List.mem_take_iff_getElem.2 ⟨x.1 - 1, by simp; omega, by simp [hi]⟩
    have hx₁ : x.1 ∉ l₁ := fun h => by
      obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 h
      simp [Fin.ext_iff] at hj e
      omega
    have hsplit : v = cancelPairs l₁ ++ (cancelPairs l₂ ++ w) := by
      rw [hv, hl, cancelPairs, List.flatMap_append, List.append_assoc]; rfl
    have hxP : x ∉ cancelPairs l₁ := fun h => hx₁ (by
      simp only [cancelPairs, List.mem_flatMap] at h
      obtain ⟨j, hj, hjx⟩ := h
      simp at hjx
      rcases hjx with rfl | rfl <;> exact hj)
    have hiP : (i, true) ∈ cancelPairs l₁ := by simp [cancelPairs, hi₁]
    rcases List.append_eq_append_iff.1 (hsplit.symm.trans hab) with ⟨c, rfl, -⟩ | ⟨c, hc, hc'⟩
    · exact List.mem_append_left _ hiP
    · rcases c with _ | ⟨y, c⟩
      · rw [List.append_nil] at hc; exact hc ▸ hiP
      · obtain ⟨rfl, -⟩ := List.cons.inj hc'
        exact absurd (hc ▸ List.mem_append_right _ (List.mem_cons_self)) hxP
  · obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), BraidGroup.left i = p ∨ BraidGroup.right i = p := by
      by_cases hp : (p : ℕ) = 0
      · exact ⟨⟨0, by omega⟩, .inl (Fin.ext (by simp [BraidGroup.left, hp]))⟩
      · exact ⟨⟨p - 1, by omega⟩, .inr (Fin.ext (by simp [BraidGroup.right]; omega))⟩
    obtain ⟨c, hc⟩ := List.get_of_mem (hmem i)
    refine ⟨c, ?_⟩
    rw [Touches, hc]
    exact hi.imp Eq.symm Eq.symm

/-- The grid of two single strands is a crossing. -/
theorem gridWeight_one_one (pos : Bool) (u l u' l' : Fin 1 → Bool) :
    gridWeight A pos u l u' l' = crossingWeight A pos (u 0) (l 0) (u' 0) (l' 0) := by
  cases pos <;> simp [gridWeight, rowWeight]

/-- One parallel of each component: the bracket of a diagram with the turning of its edges is
the state sum of the vertex model. -/
theorem cableStateSum_one (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) :
    cableStateSum A D s (fun _ => 1) = D.stateWeightSum (crossingWeight A)
      fun v u => (Loops.turnWeight A u ^ (-s v) : Rˣ) := by
  classical
  let e : Letters D (fun _ => 1) ≃ (Fin D.numCrossings × Bool → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.funUnique (Fin 1) Bool
  refine Fintype.sum_equiv e _ _ fun w => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
    (Finset.prod_congr rfl fun v _ => ?_)
  · exact gridWeight_one_one A (D.isPositive c) _ _ _ _
  · have hw : wordWeight (w v) = if e w v then 1 else -1 := by
      show (∑ i : Fin 1, if w v i = true then (1 : ℤ) else -1) = _
      rw [Fin.sum_univ_one]
      rfl
    rw [hw]
    cases e w v <;> simp [Loops.turnWeight, ← inv_zpow, inv_neg]

/-- The bracket of the closure of a word is the weighted trace of its matrix. -/
theorem kauffmanBracket_closureDiagram (w : BraidWord n) :
    w.closureDiagram.kauffmanBracket =
      axisTrace laurentVariable (bracketMatrix laurentVariable w) := by
  classical
  rcases le_or_gt 2 n with hn | hn
  case inr =>
    -- on fewer strands there are no letters and every strand closes to a circle
    obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => by have := x.1.isLt; omega
    have : IsEmpty (Fin (closureDiagram ([] : BraidWord n)).numCrossings) := Fin.isEmpty
    have hfree : (closureDiagram ([] : BraidWord n)).numFreeCircles = n := by
      show (Finset.univ.filter fun p => ∀ c, ¬ Touches ([] : BraidWord n) c p).card = n
      rw [Finset.filter_true_of_mem fun p _ c => Fin.elim0 c, Finset.card_univ, Fintype.card_fin]
    have hc : (closureDiagram ([] : BraidWord n)).stateCircles ∅ = n := by
      simp [UnorientedDiagram.stateCircles, numClassesUnder, hfree]
    rw [UnorientedDiagram.kauffmanBracket, Fintype.sum_subsingleton _ ∅, hc]
    simp only [show (closureDiagram ([] : BraidWord n)).numCrossings = 0 from rfl,
      Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, LaurentPolynomial.T_zero, one_mul,
      axisTrace,
      bracketMatrix, wordMatrix, List.map_nil, List.prod_nil, Matrix.one_apply_eq, mul_one]
    rw [← Fintype.sum_pow (fun u => (Loops.turnWeight laurentVariable u : LaurentPolynomial ℤ)) n,
      Fintype.sum_bool, circleValue_eq_laurentVariable]
    refine congrArg (fun x : LaurentPolynomial ℤ => x ^ n) ?_
    simp only [Loops.turnWeight, if_true, Bool.false_eq_true, if_false, inv_neg, Units.val_neg,
      Units.val_pow_eq_pow_val, ← inv_pow]
    ring
  obtain ⟨hasc, hv⟩ := isAscending_cancelPairs hn w
  obtain ⟨hbr, hmat⟩ := cancelPairs_append laurentVariable (List.finRange (n - 1)) w
  set v := cancelPairs (List.finRange (n - 1)) ++ w
  rw [← hbr, ← hmat, ← v.closureDiagram.isIso_cable_one.kauffmanBracket_eq,
    kauffmanBracket_cable_closureDiagram hv (by omega) hasc]
  erw [cableStateSum_one]
  have hfree : v.closureDiagram.numFreeCircles = 0 := by
    show (Finset.univ.filter fun p => ∀ c, ¬ v.Touches c p).card = 0
    exact Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun p _ h => (hv p).elim h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfree, smul_eq_mul, zero_mul,
    pow_zero, one_mul]
  rw [axisTrace, bracketMatrix, ← stateWeightSum_closureDiagram v hv (crossingWeight
      laurentVariable)
    fun u => ((Loops.turnWeight laurentVariable u : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)]
  congr 1
  funext x u
  simp only [axisWeight, axisTurning]
  split_ifs <;> simp

/-- A ring map takes the matrix of a word at a parameter to that at the image parameter. -/
theorem map_bracketMatrix {S : Type*} [CommRing S] (φ : R →+* S) (w : BraidWord n) :
    (bracketMatrix A w).map φ = bracketMatrix (Units.map (φ : R →* S) A) w := by
  show φ.mapMatrix _ = _
  rw [bracketMatrix, wordMatrix, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => Matrix.ext fun s t => ?_)
  simp [letterMatrix, apply_ite φ, map_crossingWeight φ A]

/-- A ring map takes the weighted trace of a matrix to that of its image. -/
theorem map_axisTrace {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) R) :
    φ (axisTrace A M) = axisTrace (Units.map (φ : R →* S) A) (M.map φ) := by
  simp only [axisTrace, map_sum, map_mul, map_prod, Matrix.map_apply]
  refine Finset.sum_congr rfl fun t _ => congrArg (· * _) (Finset.prod_congr rfl fun q _ => ?_)
  cases t q <;> simp [Loops.turnWeight]

/-- The bracket of the closure at the image of the variable under a ring map. -/
theorem map_kauffmanBracket_closureDiagram {S : Type*} [CommRing S]
    (φ : LaurentPolynomial ℤ →+* S) (w : BraidWord n) :
    φ w.closureDiagram.kauffmanBracket =
      axisTrace (Units.map (φ : LaurentPolynomial ℤ →* S) laurentVariable)
        (bracketMatrix (Units.map (φ : LaurentPolynomial ℤ →* S) laurentVariable) w) := by
  rw [kauffmanBracket_closureDiagram, map_axisTrace, map_bracketMatrix]

end Canon.ClosureTrace
