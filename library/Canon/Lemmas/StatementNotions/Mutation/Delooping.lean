/-
Splitting the loops of a smoothing off in Wehrli's category.
-/
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.StatementNotions.Mutation.Faithful

/-!
# Delooping in Wehrli's category

For a smoothing `O` without boundary points and a state `P`, a set of its loops, the disks below
`O` dotted off `P` and the disks above `O` dotted on `P` evaluate to the columns and the rows of a
unitriangular matrix `U`, with entries powers of `u`.  Its part `E` in the even powers of `u` is
its own inverse and has coefficients among the powers of the sphere with three dots.  Taking the
disks with these coefficients splits `O` into one empty smoothing for each state, and in this
splitting a morphism whose matrix has entries in `𝔽₂` keeps its matrix.

## Main results

* `KhovanovB.Wehrli.sum_splitDown_comp_splitUp`: the splitting is an isomorphism.
* `KhovanovB.Wehrli.splitUp_comp_comp_splitDown`: constant matrices are kept.
* `KhovanovB.Wehrli.splitDown_mem_homogeneous`, `splitUp_mem_homogeneous`: the degrees.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace KhovanovB.Wehrli

variable {O O' : Smoothing 0}

/-! ### Disks -/

/-- The disks below the smoothing, dotted on the loops outside the state `P`. -/
def disksDown (O : Smoothing 0) (P : Finset O.Loop) : DottedCobordism O (Smoothing.circles 0) :=
  DottedCobordism.disks O (Smoothing.circles 0) (fun x => match x with
      | Sum.inr (Sum.inl l) => if l ∈ P then 0 else 1
      | _ => 0) (by
    intro x y h
    rw [(DottedCobordism.onCircle_iff_eq x y).1 h])

/-- The disks above the smoothing, dotted on the loops of the state `P`. -/
def disksUp (O : Smoothing 0) (P : Finset O.Loop) : DottedCobordism (Smoothing.circles 0) O :=
  DottedCobordism.disks (Smoothing.circles 0) O (fun x => match x with
      | Sum.inr (Sum.inr l) => if l ∈ P then 1 else 0
      | _ => 0) (by
    intro x y h
    rw [(DottedCobordism.onCircle_iff_eq x y).1 h])

/-- A cobordism made of one disk at each loop has degree the number of disks minus twice that of
the dots. -/
theorem deg_eq_sum_of_disks (C : DottedCobordism O O') (hrel : ∀ x y, C.rel.r x y ↔ x = y)
    (hgenus : ∀ x, C.genus x = 0) (hclosed : C.closed = 0) :
    C.deg = ∑ x, (1 - 2 * (C.dots x : ℤ)) := by
  have hcls : ∀ x, (C.weigh 1).cls x = {x} := fun x => by
    ext y
    rw [Cobordism.mem_cls, mem_singleton, eq_comm]
    exact hrel x y
  rw [DottedCobordism.deg_eq_degree]
  change ∑ r ∈ univ.image (C.weigh 1).cls, partWeight O O' (r.sup (C.weigh 1).genus) r +
    ((C.closed.map fun c : ℕ × ℕ => c.1 + 1 * c.2).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum = _
  rw [hclosed, Multiset.map_zero, Multiset.map_zero, Multiset.sum_zero, add_zero, sum_image
    fun x _ y _ h => singleton_injective ((hcls x).symm.trans (h.trans (hcls y)))]
  refine sum_congr rfl fun x _ => ?_
  have h0 : pointCount ({x} : Finset (Port O O')) = 0 := by
    unfold pointCount
    rw [card_eq_zero]
    exact Finset.eq_empty_of_isEmpty _
  unfold partWeight
  rw [hcls, Cobordism.circleCount_eq, filter_mem_eq_inter, univ_inter, card_singleton, h0,
    sup_singleton]
  change 2 - 2 * ((C.genus x + 1 * C.dots x : ℕ) : ℤ) - (1 : ℕ) - ((0 / 2 : ℕ) : ℤ) = _
  rw [hgenus]
  push_cast
  ring

/-- The degree of the disks below is the opposite of the degree of the state. -/
theorem deg_disksDown (P : Finset O.Loop) : (disksDown O P).deg = -O.stateDegree P := by
  rw [deg_eq_sum_of_disks _ DottedCobordism.onCircle_iff_eq (fun _ => rfl) rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [univ_eq_empty, sum_empty, add_zero, zero_add]
  change ∑ l : O.Loop, (1 - 2 * ((if l ∈ P then 0 else 1 : ℕ) : ℤ)) = _
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_ite, sum_const_zero, zero_add,
    filter_not, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, card_univ_sdiff,
    Nat.cast_sub (card_le_univ P)]
  simp [Smoothing.stateDegree]
  ring

/-- The degree of the disks above is the degree of the state. -/
theorem deg_disksUp (P : Finset O.Loop) : (disksUp O P).deg = O.stateDegree P := by
  rw [deg_eq_sum_of_disks _ DottedCobordism.onCircle_iff_eq (fun _ => rfl) rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [univ_eq_empty, sum_empty, zero_add]
  change ∑ l : O.Loop, (1 - 2 * ((if l ∈ P then 1 else 0 : ℕ) : ℤ)) = _
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_boole, filter_mem_eq_inter, univ_inter]
  simp [Smoothing.stateDegree]

section Entries

variable {R : Type} [CommRing R] [Algebra (ZMod 2) R] (u : Rˣ)

/-- The matrix of the disks: `u` to the number of loops of `S` outside `T` when `T ⊆ S`. -/
def diskMatrix (O : Smoothing 0) : Matrix (Finset O.Loop) (Finset O.Loop) R :=
  Matrix.of fun S T => if T ⊆ S then (u : R) ^ (S \ T).card else 0

/-- The part of `diskMatrix` in the even powers of `u`. -/
def evenMatrix (O : Smoothing 0) : Matrix (Finset O.Loop) (Finset O.Loop) R :=
  Matrix.of fun S T => if T ⊆ S ∧ Even (S \ T).card then (u : R) ^ (S \ T).card else 0

omit [Algebra (ZMod 2) R] in
/-- The factor of a disk with `d ≤ 1` dots and `m ≤ 1` marks. -/
theorem dotValue_disk (p q : Prop) [Decidable p] [Decidable q] :
    dotValue u 0 (if p then 1 else 0) (if q then 1 else 0) =
      if p then (if q then (u : R) else 1) else (if q then 1 else 0) := by
  split_ifs <;> simp [dotValue, loadValue]

omit [Algebra (ZMod 2) R] in
/-- A product of such factors over the loops. -/
theorem prod_disk (S T : Finset O.Loop) :
    (∏ l : O.Loop, if l ∈ S then (if l ∉ T then (u : R) else 1) else (if l ∉ T then 1 else 0)) =
      diskMatrix u O S T := by
  by_cases h : T ⊆ S
  · rw [diskMatrix, Matrix.of_apply, if_pos h, ← prod_const,
      ← prod_subset (subset_univ (S \ T)) fun l _ hl => ?_]
    · refine prod_congr rfl fun l hl => ?_
      rw [mem_sdiff] at hl
      rw [if_pos hl.1, if_pos hl.2]
    · rw [mem_sdiff, not_and_not_right] at hl
      by_cases hS : l ∈ S
      · rw [if_pos hS, if_neg (not_not.2 (hl hS))]
      · rw [if_neg hS, if_pos fun hT => hS (h hT)]
  · obtain ⟨l, hT, hS⟩ := Finset.not_subset.1 h
    rw [diskMatrix, Matrix.of_apply, if_neg h]
    refine prod_eq_zero (mem_univ l) ?_
    rw [if_neg hS, if_neg (not_not.2 hT)]

/-- The matrix of the disks above is a row of `diskMatrix`. -/
theorem evalMatrix_disksUp (P T : Finset O.Loop) (x : Finset (Smoothing.circles 0).Loop) :
    evalMatrix u _ O (CobEll.homMk (disksUp O P)) x T = diskMatrix u O P T := by
  obtain rfl : x = ∅ := Finset.ext fun a => isEmptyElim a
  rw [evalMatrix_homMk, Matrix.of_apply, dotEntry_eq_prod_label u (disksUp O P) id (fun _ => 0)
    (disksUp O P).dots (DottedCobordism.onCircle_iff_eq) (fun _ => rfl) (fun _ => rfl),
    show (disksUp O P).closed = 0 from rfl, Multiset.map_zero, Multiset.prod_zero, mul_one,
    image_id, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [univ_eq_empty, prod_empty, one_mul, id_eq]
  rw [← prod_disk]
  refine prod_congr rfl fun l _ => ?_
  rw [filter_empty, card_empty, zero_add]
  have hm : #{m ∈ Tᶜ | (Sum.inr (Sum.inr m) : Port (Smoothing.circles 0) O) = Sum.inr (Sum.inr l)} =
      if l ∉ T then 1 else 0 := by
    simp only [Sum.inr.injEq, filter_eq', mem_compl]
    split_ifs <;> simp
  rw [hm]
  exact dotValue_disk u _ _

/-- The matrix of the disks below is a column of `diskMatrix`. -/
theorem evalMatrix_disksDown (P S : Finset O.Loop) (x : Finset (Smoothing.circles 0).Loop) :
    evalMatrix u O _ (CobEll.homMk (disksDown O P)) S x = diskMatrix u O S P := by
  obtain rfl : x = ∅ := Finset.ext fun a => isEmptyElim a
  rw [evalMatrix_homMk, Matrix.of_apply, dotEntry_eq_prod_label u (disksDown O P) id (fun _ => 0)
    (disksDown O P).dots (DottedCobordism.onCircle_iff_eq) (fun _ => rfl) (fun _ => rfl),
    show (disksDown O P).closed = 0 from rfl, Multiset.map_zero, Multiset.prod_zero, mul_one,
    image_id, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [univ_eq_empty, prod_empty, one_mul, mul_one, id_eq]
  rw [← prod_disk]
  refine prod_congr rfl fun l _ => ?_
  have hm : #{m ∈ S | (Sum.inr (Sum.inl m) : Port O (Smoothing.circles 0)) = Sum.inr (Sum.inl l)} =
      if l ∈ S then 1 else 0 := by
    simp only [Sum.inr.injEq, Sum.inl.injEq, filter_eq']
    split_ifs <;> simp
  rw [hm, filter_eq_empty_iff.2 fun m _ h => isEmptyElim m, card_empty, add_zero]
  change dotValue u 0 (if l ∈ P then 0 else 1) _ = _
  rw [show (if l ∈ P then 0 else 1) = if l ∉ P then 1 else 0 by split_ifs <;> rfl,
    dotValue_disk]
  split_ifs <;> rfl

variable (O)

/-- In characteristic two a sum over the sets between `T` and `P` that is invariant under a
change inside `P \ T` without fixed point vanishes. -/
theorem sum_subset_eq_zero {T P : Finset O.Loop} (g : Finset O.Loop → R) (D : Finset O.Loop)
    (hD : D ⊆ P \ T) (hD0 : D.Nonempty) (hg : ∀ Q, g (symmDiff Q D) = g Q) :
    ∑ Q ∈ univ.filter (fun Q => T ⊆ Q ∧ Q ⊆ P), g Q = 0 := by
  have hD' : ∀ x ∈ D, x ∈ P ∧ x ∉ T := fun x hx => mem_sdiff.1 (hD hx)
  refine sum_involution (fun Q _ => symmDiff Q D) (fun Q _ => ?_) (fun Q _ _ h => ?_)
    (fun Q hQ => ?_) fun Q _ => symmDiff_symmDiff_cancel_right D Q
  · rw [hg, ← two_mul, two_eq_zero_of_algebra, zero_mul]
  · obtain ⟨x, hx⟩ := hD0
    have := Finset.ext_iff.1 h x
    simp only [mem_symmDiff, hx] at this
    tauto
  · simp only [mem_filter, mem_univ, true_and] at hQ ⊢
    refine ⟨fun x hx => mem_symmDiff.2 (Or.inl ⟨hQ.1 hx, fun h => (hD' x h).2 hx⟩),
      fun x hx => ?_⟩
    rcases mem_symmDiff.1 hx with h | h
    · exact hQ.2 h.1
    · exact (hD' x h.1).1

/-- The matrix of the disks is its own inverse. -/
theorem diskMatrix_mul_self : diskMatrix u O * diskMatrix u O = 1 := by
  ext P T
  rw [Matrix.mul_apply]
  by_cases hPT : T = P
  · subst hPT
    rw [Matrix.one_apply_eq, sum_eq_single T]
    · simp [diskMatrix]
    · intro Q _ hQ
      simp only [diskMatrix, Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd (h1.antisymm h2) hQ
      all_goals simp
    · simp
  · rw [Matrix.one_apply_ne (Ne.symm hPT)]
    have hterm : ∀ Q, diskMatrix u O P Q * diskMatrix u O Q T =
        if T ⊆ Q ∧ Q ⊆ P then (u : R) ^ (P \ T).card else 0 := fun Q => by
      simp only [diskMatrix, Matrix.of_apply]
      by_cases h1 : Q ⊆ P <;> by_cases h2 : T ⊆ Q <;> simp only [h1, h2, and_self, if_true,
        if_false, mul_zero, zero_mul, and_false, false_and]
      rw [← pow_add]
      congr 1
      have := card_sdiff_add_card_eq_card h1
      have := card_sdiff_add_card_eq_card h2
      have := card_sdiff_add_card_eq_card (h2.trans h1)
      omega
    rw [sum_congr rfl fun Q _ => hterm Q, ← sum_filter]
    by_cases hsub : T ⊆ P
    · obtain ⟨l, hl⟩ : (P \ T).Nonempty := sdiff_nonempty.2 fun h => hPT (hsub.antisymm h)
      exact sum_subset_eq_zero O _ {l} (singleton_subset_iff.2 hl) (singleton_nonempty l)
        fun _ => rfl
    · exact sum_eq_zero fun Q hQ =>
        absurd ((mem_filter.1 hQ).2.1.trans (mem_filter.1 hQ).2.2) hsub

/-- The even part of the matrix of the disks is its own inverse. -/
theorem evenMatrix_mul_self : evenMatrix u O * evenMatrix u O = 1 := by
  ext P T
  rw [Matrix.mul_apply]
  by_cases hPT : T = P
  · subst hPT
    rw [Matrix.one_apply_eq, sum_eq_single T]
    · simp [evenMatrix]
    · intro Q _ hQ
      simp only [evenMatrix, Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd (h1.1.antisymm h2.1) hQ
      all_goals simp
    · simp
  · rw [Matrix.one_apply_ne (Ne.symm hPT)]
    have hterm : ∀ Q, evenMatrix u O P Q * evenMatrix u O Q T =
        if T ⊆ Q ∧ Q ⊆ P then
          (if Even (P \ T).card ∧ Even (P \ Q).card then (u : R) ^ (P \ T).card else 0)
        else 0 := fun Q => by
      simp only [evenMatrix, Matrix.of_apply]
      by_cases h1 : Q ⊆ P <;> by_cases h2 : T ⊆ Q <;> simp only [h1, h2, and_self, if_true,
        if_false, mul_zero, zero_mul, and_false, false_and, true_and]
      have e : (P \ T).card = (P \ Q).card + (Q \ T).card := by
        have := card_sdiff_add_card_eq_card h1
        have := card_sdiff_add_card_eq_card h2
        have := card_sdiff_add_card_eq_card (h2.trans h1)
        omega
      rw [e]
      by_cases h3 : Even (P \ Q).card <;>
        simp [h3, Nat.even_add, ← pow_add]
    rw [sum_congr rfl fun Q _ => hterm Q, ← sum_filter]
    by_cases hsub : T ⊆ P
    · by_cases heven : Even (P \ T).card
      · have h0 : (P \ T).Nonempty := sdiff_nonempty.2 fun h => hPT (hsub.antisymm h)
        obtain ⟨a, ha, b, hb, hab⟩ : (P \ T).Nontrivial := by
          rw [← one_lt_card_iff_nontrivial]
          obtain ⟨n, hn⟩ := heven
          have := h0.card_pos
          omega
        refine sum_subset_eq_zero O _ {a, b} (insert_subset_iff.2 ⟨ha, singleton_subset_iff.2 hb⟩)
          (insert_nonempty a _) fun Q => ?_
        have haP := (mem_sdiff.1 ha).1
        have hbP := (mem_sdiff.1 hb).1
        have hiff : Even (P \ symmDiff Q {a, b}).card ↔ Even (P \ Q).card := by
          have hd : P \ symmDiff Q {a, b} = symmDiff (P \ Q) {a, b} := by
            ext x
            simp only [mem_sdiff, mem_symmDiff, mem_insert, mem_singleton]
            by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
          rw [hd]
          have hcard : (symmDiff (P \ Q) {a, b}).card + 2 * ((P \ Q) ∩ {a, b}).card =
              (P \ Q).card + 2 := by
            have e1 : (symmDiff (P \ Q) {a, b}) ∪ ((P \ Q) ∩ {a, b}) = (P \ Q) ∪ {a, b} := by
              ext x
              simp only [mem_union, mem_inter, mem_symmDiff]
              tauto
            have e2 : Disjoint (symmDiff (P \ Q) {a, b}) ((P \ Q) ∩ {a, b}) := by
              rw [Finset.disjoint_left]
              intro x hx hx'
              simp only [mem_inter, mem_symmDiff] at hx hx'
              tauto
            have e3 := card_union_add_card_inter (P \ Q) {a, b}
            rw [← e1, card_union_of_disjoint e2, card_pair hab] at e3
            omega
          rw [Nat.even_iff, Nat.even_iff]
          omega
        simp only [hiff]
      · exact sum_eq_zero fun Q _ => if_neg fun h => heven h.1
    · exact sum_eq_zero fun Q hQ =>
        absurd ((mem_filter.1 hQ).2.1.trans (mem_filter.1 hQ).2.2) hsub

end Entries

/-! ### The splitting -/

/-- The coefficient of the state `Q` in the splitting at the state `P`: the sphere with three
dots, once for every two loops of `P` outside `Q`. -/
def evenCoeff (P Q : Finset O.Loop) :
    CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0) :=
  if Q ⊆ P ∧ Even (P \ Q).card then CobEll.threePow ((P \ Q).card / 2) else 0

/-- The projection to the empty smoothing of the state `P`. -/
def splitDown (O : Smoothing 0) (P : Finset O.Loop) :
    CobEll.of O ⟶ CobEll.of (Smoothing.circles 0) :=
  ∑ Q : Finset O.Loop, CobEll.homMk (disksDown O Q) ≫ evenCoeff Q P

/-- The inclusion of the empty smoothing of the state `P`. -/
def splitUp (O : Smoothing 0) (P : Finset O.Loop) :
    CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O :=
  ∑ Q : Finset O.Loop, evenCoeff P Q ≫ CobEll.homMk (disksUp O Q)

/-- The matrix of a coefficient. -/
theorem evalMatrix_evenCoeff (P Q : Finset O.Loop) (x y : Finset (Smoothing.circles 0).Loop) :
    evalMatrix rootVar _ _ (evenCoeff P Q) x y = evenMatrix rootVar O P Q := by
  rw [evenCoeff, evenMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [evalMatrix_threePow, Nat.two_mul_div_two_of_even h.2]
  · rw [evalMatrix_zero, Matrix.zero_apply]

/-- A sum of morphisms has the sum of the matrices. -/
theorem evalMatrix_sum {A B : Smoothing 0} {ι : Type*} (s : Finset ι)
    (f : ι → (CobEll.of A ⟶ CobEll.of B)) :
    evalMatrix rootVar A B (∑ i ∈ s, f i) = ∑ i ∈ s, evalMatrix rootVar A B (f i) :=
  map_sum (evalLinear rootVar A B) f s

/-- A sum over the states of the empty smoothing has one term. -/
theorem sum_states_empty {M : Type*} [AddCommMonoid M]
    (f : Finset (Smoothing.circles 0).Loop → M) : ∑ x, f x = f ∅ :=
  sum_eq_single ∅ (fun _ _ hx => absurd (Finset.ext fun a => isEmptyElim a) hx)
    fun h => absurd (mem_univ _) h

/-- The matrix of a projection. -/
theorem evalMatrix_splitDown (P S : Finset O.Loop) (x : Finset (Smoothing.circles 0).Loop) :
    evalMatrix rootVar O _ (splitDown O P) S x =
      (diskMatrix rootVar O * evenMatrix rootVar O) S P := by
  rw [splitDown, evalMatrix_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun Q _ => ?_
  rw [evalMatrix_comp, Matrix.mul_apply, sum_states_empty, evalMatrix_disksDown,
    evalMatrix_evenCoeff]

/-- The matrix of an inclusion. -/
theorem evalMatrix_splitUp (P T : Finset O.Loop) (x : Finset (Smoothing.circles 0).Loop) :
    evalMatrix rootVar _ O (splitUp O P) x T =
      (evenMatrix rootVar O * diskMatrix rootVar O) P T := by
  rw [splitUp, evalMatrix_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun Q _ => ?_
  rw [evalMatrix_comp, Matrix.mul_apply, sum_states_empty, evalMatrix_disksUp,
    evalMatrix_evenCoeff]

/-- **A smoothing is split into the empty smoothings of its states.** -/
theorem sum_splitDown_comp_splitUp :
    ∑ P, splitDown O P ≫ splitUp O P = 𝟙 (CobEll.of O) := by
  refine evalMatrix_injective ?_
  rw [evalMatrix_sum, evalMatrix_id]
  refine Matrix.ext fun S T => ?_
  have h : diskMatrix rootVar O * evenMatrix rootVar O *
      (evenMatrix rootVar O * diskMatrix rootVar O) = (1 : Matrix _ _ RootRing) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (evenMatrix rootVar O), evenMatrix_mul_self,
      Matrix.one_mul, diskMatrix_mul_self]
  rw [Matrix.sum_apply, ← h, Matrix.mul_apply]
  refine sum_congr rfl fun P _ => ?_
  rw [evalMatrix_comp, Matrix.mul_apply, sum_states_empty, evalMatrix_splitDown,
    evalMatrix_splitUp]

/-- **Constant matrices are kept.**  If the entries of the matrix of `f` lie in `𝔽₂`, they are
the coefficients of `f` in the splittings. -/
theorem splitUp_comp_comp_splitDown (f : CobEll.of O ⟶ CobEll.of O')
    (K : Matrix (Finset O.Loop) (Finset O'.Loop) (ZMod 2))
    (hf : evalMatrix rootVar O O' f = K.map (algebraMap (ZMod 2) RootRing))
    (P : Finset O.Loop) (Q : Finset O'.Loop) :
    splitUp O P ≫ f ≫ splitDown O' Q = K P Q • 𝟙 (CobEll.of (Smoothing.circles 0)) := by
  let φ := algebraMap (LaurentPolynomial (ZMod 2)) RootRing
  let A : Matrix (Finset O.Loop) (Finset O.Loop) RootRing := diskMatrix rootVar O
  let A' : Matrix (Finset O'.Loop) (Finset O'.Loop) RootRing := diskMatrix rootVar O'
  let E : Matrix (Finset O.Loop) (Finset O.Loop) RootRing := evenMatrix rootVar O
  let E' : Matrix (Finset O'.Loop) (Finset O'.Loop) RootRing := evenMatrix rootVar O'
  let L := K.map (algebraMap (ZMod 2) RootRing)
  let D := A * L * A'
  -- the disks below and above give the matrix `D`, whose entries have no odd powers
  have hD : ∀ P Q, (D P Q).im = 0 := fun P Q => by
    have h1 : evalMatrix rootVar _ _
        (CobEll.homMk (disksUp O P) ≫ f ≫ CobEll.homMk (disksDown O' Q)) ∅ ∅ = D P Q := by
      rw [← Category.assoc, evalMatrix_comp, evalMatrix_comp, hf]
      simp only [D, A, A', L, Matrix.mul_apply, evalMatrix_disksUp, evalMatrix_disksDown]
    rw [← h1]
    generalize CobEll.homMk (disksUp O P) ≫ f ≫ CobEll.homMk (disksDown O' Q) = g
    induction CobEll.mem_span_threePow g using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rw [evalMatrix_threePow, rootVar_pow, QuadraticAlgebra.algebraMap_im]
    | zero => rw [evalMatrix_zero, Matrix.zero_apply, QuadraticAlgebra.im_zero]
    | add x y _ _ hx hy =>
      rw [evalMatrix_map_add, Matrix.add_apply, QuadraticAlgebra.im_add, hx, hy, add_zero]
    | smul r x _ hx =>
      rw [evalMatrix_map_smul, Matrix.smul_apply, QuadraticAlgebra.im_smul, hx, smul_zero]
  -- so the even part of `D A' = A L` reads `D E' = E L`
  have hE : ∀ (U : Smoothing 0) (S T : Finset U.Loop),
      φ (diskMatrix rootVar U S T).re = (evenMatrix rootVar U S T : RootRing) := fun U S T => by
    simp only [diskMatrix, evenMatrix, Matrix.of_apply]
    by_cases hsub : T ⊆ S
    · rcases Nat.even_or_odd' (S \ T).card with ⟨m, hm | hm⟩
      · rw [if_pos hsub, if_pos ⟨hsub, hm ▸ even_two_mul m⟩, hm, rootVar_pow,
          QuadraticAlgebra.algebraMap_re]
      · rw [if_pos hsub, if_neg fun h => Nat.not_even_two_mul_add_one m (hm ▸ h.2), hm, pow_succ,
          rootVar_pow, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im]
        simp [φ, rootVar]
    · rw [if_neg hsub, if_neg fun h => hsub h.1, QuadraticAlgebra.re_zero, map_zero]
  have hL : ∀ P Q, L P Q = φ (algebraMap (ZMod 2) _ (K P Q)) := fun P Q =>
    IsScalarTower.algebraMap_apply (ZMod 2) (LaurentPolynomial (ZMod 2)) RootRing _
  have hDA : D * A' = A * L := by
    simp only [D, A', Matrix.mul_assoc, diskMatrix_mul_self, Matrix.mul_one]
  have hkey : D * E' = E * L := by
    refine Matrix.ext fun P Q => ?_
    have h := congrArg (fun z => φ z.re) (congrFun (congrFun hDA P) Q)
    simp only [Matrix.mul_apply, ← QuadraticAlgebra.reₗ_apply, map_sum] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (h.trans ?_)
    · refine sum_congr rfl fun T _ => ?_
      have hd : D P T = φ (D P T).re := QuadraticAlgebra.ext rfl (hD P T)
      rw [QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.re_mul, hD, mul_zero, zero_mul, add_zero,
        map_mul, ← hd, hE]
    · refine sum_congr rfl fun T _ => ?_
      rw [QuadraticAlgebra.reₗ_apply, QuadraticAlgebra.re_mul, hL, QuadraticAlgebra.algebraMap_re,
        QuadraticAlgebra.algebraMap_im, mul_zero, add_zero, map_mul, hE]
  refine evalMatrix_injective ?_
  refine Matrix.ext fun x y => ?_
  obtain rfl : x = ∅ := Finset.ext fun a => isEmptyElim a
  obtain rfl : y = ∅ := Finset.ext fun a => isEmptyElim a
  rw [← Category.assoc, evalMatrix_comp, evalMatrix_comp, hf, evalMatrix_map_smul, evalMatrix_id,
    Matrix.smul_apply, Matrix.one_apply_eq, Algebra.smul_def, mul_one]
  calc ((evalMatrix rootVar _ O (splitUp O P) * L) * evalMatrix rootVar O' _ (splitDown O' Q)) ∅ ∅
      = ((E * A) * L * (A' * E')) P Q := by
        simp only [E, E', A, A', L,
          Matrix.mul_apply (M := evalMatrix rootVar _ O (splitUp O P) * _),
          Matrix.mul_apply (M := evalMatrix rootVar _ O (splitUp O P)), evalMatrix_splitUp,
          evalMatrix_splitDown]
        simp only [Matrix.mul_apply]
    _ = L P Q := by
        rw [show (E * A) * L * (A' * E') = E * (D * E') by simp only [D, Matrix.mul_assoc], hkey,
          ← Matrix.mul_assoc, show E * E = 1 from evenMatrix_mul_self O rootVar, Matrix.one_mul]
    _ = _ := rfl

/-- The splittings of one smoothing are orthogonal. -/
theorem splitUp_comp_splitDown (P Q : Finset O.Loop) :
    splitUp O P ≫ splitDown O Q =
      (if P = Q then (1 : ZMod 2) else 0) • 𝟙 (CobEll.of (Smoothing.circles 0)) := by
  have h := splitUp_comp_comp_splitDown (𝟙 (CobEll.of O)) 1
    (by rw [evalMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]) P Q
  rwa [Category.id_comp, Matrix.one_apply] at h

/-! ### Degrees -/

/-- The powers of the sphere with three dots have the degrees `-4 n`. -/
theorem threePow_mem_homogeneous (n : ℕ) :
    CobEll.threePow n ∈ CobEll.homogeneous _ _ (-4 * (n : ℤ)) := by
  induction n with
  | zero =>
    rw [show CobEll.threePow 0 = 𝟙 _ from CobEll.scalar_zero, Nat.cast_zero, mul_zero]
    exact CobEll.id_mem_homogeneous _
  | succ n ih =>
    rw [← CobEll.threePow_comp n 1,
      show (-4 * ((n + 1 : ℕ) : ℤ)) = -4 * (n : ℤ) + (-4) by push_cast; ring]
    refine CobEll.comp_mem_homogeneous ih (Submodule.subset_span
      ⟨(DottedCobordism.id (Smoothing.circles 0)).addClosed 0 3, ?_, rfl⟩)
    rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_addClosed,
      DottedCobordism.degree_id]
    rfl

/-- A projection has the opposite degree of its state. -/
theorem splitDown_mem_homogeneous (P : Finset O.Loop) :
    splitDown O P ∈ CobEll.homogeneous O _ (-O.stateDegree P) := by
  refine sum_mem fun Q _ => ?_
  unfold evenCoeff
  split_ifs with h
  · have hdeg : -O.stateDegree P = -O.stateDegree Q + -4 * (((Q \ P).card / 2 : ℕ) : ℤ) := by
      have h1 := card_sdiff_add_card_eq_card h.1
      have h2 := Nat.two_mul_div_two_of_even h.2
      simp only [Smoothing.stateDegree]
      omega
    rw [hdeg]
    exact CobEll.comp_mem_homogeneous (Submodule.subset_span ⟨_, deg_disksDown Q, rfl⟩)
      (threePow_mem_homogeneous _)
  · rw [Limits.comp_zero]
    exact zero_mem _

/-- An inclusion has the degree of its state. -/
theorem splitUp_mem_homogeneous (P : Finset O.Loop) :
    splitUp O P ∈ CobEll.homogeneous _ O (O.stateDegree P) := by
  refine sum_mem fun Q _ => ?_
  unfold evenCoeff
  split_ifs with h
  · have hdeg : O.stateDegree P = -4 * (((P \ Q).card / 2 : ℕ) : ℤ) + O.stateDegree Q := by
      have h1 := card_sdiff_add_card_eq_card h.1
      have h2 := Nat.two_mul_div_two_of_even h.2
      simp only [Smoothing.stateDegree]
      omega
    rw [hdeg]
    exact CobEll.comp_mem_homogeneous (threePow_mem_homogeneous _)
      (Submodule.subset_span ⟨_, deg_disksUp Q, rfl⟩)
  · rw [Limits.zero_comp]
    exact zero_mem _

end KhovanovB.Wehrli
