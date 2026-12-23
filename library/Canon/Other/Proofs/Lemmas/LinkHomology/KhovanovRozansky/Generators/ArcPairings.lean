import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.RenamingColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.ShiftedMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.TopImage

/-!
# The maps between the factorizations of two pairings of the boundary points

A pairing joins each inward boundary point to an outward one by an arc, with one row for each arc.
Up to homotopy the maps between the factorizations of a pairing and itself of degree `0` and even
parity form a line, as do those between two pairings that differ as the two sides of a saddle of
degree `n - 1` and odd parity; of smaller degree there are none.

## Main results

* `ArcPairing.hasLine_self`, `ArcPairing.hasNone_self`, `ArcPairing.hasNone_self_odd`;
* `ArcPairing.hasLine_saddle`, `ArcPairing.hasNone_saddle`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open GradedFreeModule MatrixFactorization

variable {b m : ℕ} {ε : Fin b → Bool}

/-- Arcs from the inward boundary points to the outward ones. -/
structure ArcPairing (ε : Fin b → Bool) (m : ℕ) where
  /-- The outward end of an arc. -/
  head : Fin m → Fin b
  /-- The inward end of an arc. -/
  tail : Fin m → Fin b
  bijective : Function.Bijective (Sum.elim head tail)
  isInward_tail : ∀ r, ε (tail r) = true
  isInward_head : ∀ r, ε (head r) = false

namespace ArcPairing

variable (P P' : ArcPairing ε m) (n : ℕ)

/-- The arc at a boundary point. -/
def arcAt (i : Fin b) : Fin m :=
  Sum.elim id id ((Equiv.ofBijective _ P.bijective).symm i)

lemma arcAt_head (r : Fin m) : P.arcAt (P.head r) = r := by
  rw [arcAt, show P.head r = Equiv.ofBijective _ P.bijective (.inl r) from rfl,
    Equiv.symm_apply_apply]
  rfl

lemma arcAt_tail (r : Fin m) : P.arcAt (P.tail r) = r := by
  rw [arcAt, show P.tail r = Equiv.ofBijective _ P.bijective (.inr r) from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- The variable of a boundary point. -/
abbrev point (i : Fin b) : MarkPolynomial Empty (Fin b) := C (X i)

/-- The first column: `π` of the two ends of each arc. -/
def first (r : Fin m) : MarkPolynomial Empty (Fin b) :=
  arcPolynomial n (point (P.head r)) (point (P.tail r))

/-- The second column: the difference of the two ends of each arc. -/
def second (r : Fin m) : MarkPolynomial Empty (Fin b) := point (P.head r) - point (P.tail r)

lemma sum_first_mul_second :
    ∑ r, P.first n r * P.second r =
      C (boundaryPotential n ε : MvPolynomial (Fin b) ℚ) := by
  classical
  rw [boundaryPotential, map_sum, ← (Equiv.ofBijective _ P.bijective).sum_comp,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, P.isInward_head, P.isInward_tail,
    if_true, if_false, Bool.false_eq_true, first, second, map_mul, map_neg, map_one, map_pow]
  linear_combination sub_mul_arcPolynomial n (point (P.head r)) (point (P.tail r))

lemma hasTotalDegree_first (r : Fin m) :
    HasTotalDegree (P.first n r) (n + 1 - (1 - (n : ℤ))) := by
  refine HasTotalDegree.sum _ fun k hk =>
    (((hasTotalDegree_C_X _).pow k).mul ((hasTotalDegree_C_X _).pow (n - k))).congr ?_
  have := Finset.mem_range.1 hk
  omega

lemma hasTotalDegree_second (r : Fin m) :
    HasTotalDegree (P.second r) ((n : ℤ) + 1 + (1 - n)) :=
  ((hasTotalDegree_C_X _).sub (hasTotalDegree_C_X _)).congr (by ring)

/-- The factorization of the arcs. -/
def factorization : MatrixFactorization n (boundaryPotential n ε) :=
  koszulFactorization (P.first n) P.second (fun _ => 1 - (n : ℤ)) 0 (P.sum_first_mul_second n)
    (P.hasTotalDegree_first n) (P.hasTotalDegree_second n)

/-- The differences of the ends form a regular column. -/
lemma isRegularColumn_second : IsRegularColumn P.second := by
  classical
  have hout : ∀ i, i ∈ Set.range P.head ↔ i ∉ Set.range P.tail := by
    intro i
    obtain ⟨x, rfl⟩ := P.bijective.2 i
    cases x with
    | inl r =>
      exact ⟨fun _ ⟨l, hl⟩ =>
        absurd (P.bijective.1 (a₁ := .inr l) (a₂ := .inl r) hl) Sum.inr_ne_inl, fun _ => ⟨r, rfl⟩⟩
    | inr r =>
      exact ⟨fun ⟨l, hl⟩ => absurd (P.bijective.1 (a₁ := .inl l) (a₂ := .inr r) hl) Sum.inl_ne_inr,
        fun h => absurd ⟨r, rfl⟩ h⟩
  have h := (regular_and_ker_of_identifications (R := ℚ) (π := P.arcAt) P.tail P.arcAt_tail
    (e := P.head) (fun _ _ hr => Sum.inl_injective (P.bijective.1 hr)) hout
    (b := fun r => X (P.head r) - X (P.tail r)) (q := P.tail) (fun _ => .inl rfl)
    fun r => .inl (by rw [P.arcAt_head])).1
  convert h.map_equiv (isEmptyAlgEquiv (MvPolynomial (Fin b) ℚ) Empty).symm.toRingEquiv using 2
  simp [second]

lemma constantTerm_second (r : Fin m) : constantTerm (P.second r) = 0 := by
  simp [second, constantTerm]

/-- The ideal of the differences of the ends. -/
abbrev ideal : Ideal (MarkPolynomial Empty (Fin b)) := Ideal.span (Set.range P.second)

lemma second_mem_ideal (r : Fin m) : P.second r ∈ P.ideal := Ideal.subset_span ⟨r, rfl⟩

/-- The value at the point `1` on the arc `j` and `0` on the others. -/
def evalArc (j : Fin m) : MarkPolynomial Empty (Fin b) →+* ℚ :=
  eval₂Hom (eval fun i => if P.arcAt i = j then 1 else 0) isEmptyElim

lemma evalArc_point (j : Fin m) (i : Fin b) :
    P.evalArc j (point i) = if P.arcAt i = j then 1 else 0 := by
  simp [evalArc]

lemma evalArc_eq_zero {x : MarkPolynomial Empty (Fin b)} (hx : x ∈ P.ideal) (j : Fin m) :
    P.evalArc j x = 0 :=
  (Ideal.span_le (I := RingHom.ker (P.evalArc j))).2 (by
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, second, map_sub, evalArc_point, evalArc_point,
      P.arcAt_head, P.arcAt_tail, sub_self]) hx

/-- Constants in the degree of a map of degree `k` and parity `p` that form a cycle modulo the
ideal of the source. -/
structure IsTopCycle (k : ℤ) (p : ZMod 2) (c : Finset (Fin m) → ℚ) : Prop where
  parity : ∀ T, c T ≠ 0 → (T.card : ZMod 2) = m + p
  degree : ∀ T, c T ≠ 0 → (m : ℤ) * (1 - n) + k = T.card * (1 - n)
  cycle : ∀ T, koszulDifferential (P'.first n) P'.second (fun T => C (C (c T))) T ∈ P.ideal

section Lines

variable {P P' n} {p₁ p₂ p₃ : ZMod 2} {q₁ q₂ q₃ k : ℤ} {p : ZMod 2}

lemma sum_rowShift (T : Finset (Fin m)) :
    (0 : ℤ) + ∑ _i ∈ T, (1 - (n : ℤ)) = T.card * (1 - n) := by
  rw [Finset.sum_const, zero_add, nsmul_eq_mul]

lemma sum_topShift : (0 : ℤ) + ∑ _i : Fin m, (1 - (n : ℤ)) = m * (1 - n) := by
  rw [sum_rowShift, Finset.card_univ, Fintype.card_fin]

/-- Where the top vector goes to constants, those of a cycle form a cycle. -/
lemma isTopCycle_topConstants
    (hlow : ∀ T : Finset (Fin m), (T.card : ZMod 2) = m + p →
      (m : ℤ) * (1 - n) + k ≤ T.card * (1 - n))
    {f : RowMap Empty (Fin b) m m}
    (hf : IsHomogeneousMap (M := (P.factorization n).toGradedFreeModule)
      (N := (P'.factorization n).toGradedFreeModule) f k p)
    (hc : externalDifferential (P'.first n) P'.second ∘ₗ f =
      (-1 : MvPolynomial (Fin b) ℚ) ^ p.val • (f ∘ₗ externalDifferential (P.first n) P.second)) :
    IsTopCycle P P' n k p (topConstants f) := by
  obtain ⟨hp, hd⟩ := isHomogeneousMap_entry hf
  refine ⟨fun T hT => ?_, fun T hT => ?_, fun T =>
    differential_top_mem hf
      (fun T hT => by rw [sum_topShift, sum_rowShift]; exact hlow T hT) hc T⟩
  · have hne : f (Pi.single Finset.univ 1) T ≠ 0 := fun h0 => hT (by simp [topConstants, h0])
    simpa using hp _ _ hne
  · have h := hd Finset.univ T 0 0 hT
    simp only [map_zero, Nat.cast_zero, sum_rowShift, Finset.card_univ, Fintype.card_fin] at h
    linarith

/-- The maps form a line when the constants at the top that form a cycle do, read at `T₀`. -/
theorem hasLine_of_isTopCycle (T₀ : Finset (Fin m)) (hk : q₁ - q₂ - q₃ = k)
    (hp : p₁ + p₂ + p₃ = p)
    (hlow : ∀ T : Finset (Fin m), (T.card : ZMod 2) = m + p →
      (m : ℤ) * (1 - n) + k ≤ T.card * (1 - n))
    (hlow' : ∀ T : Finset (Fin m), (T.card : ZMod 2) = m + (p + 1) →
      (m : ℤ) * (1 - n) + (k - (n + 1)) < T.card * (1 - n))
    (hexists : ∀ r, ∃ c, IsTopCycle P P' n k p c ∧ c T₀ = r)
    (hinj : ∀ c, IsTopCycle P P' n k p c → c T₀ = 0 → c = 0) :
    HasLine ((P.factorization n).shift p₁ q₁)
      (((P'.factorization n).shift p₂ q₂).shift p₃ q₃) := by
  subst hk hp
  let top : ((P.factorization n).shift p₁ q₁ ⟶
      ((P'.factorization n).shift p₂ q₂).shift p₃ q₃) →+ ℚ :=
    AddMonoidHom.mk' (fun f => topConstants (f.1 : RowMap Empty (Fin b) m m) T₀)
      fun f g => map_add constantTerm _ _
  have hhom : ∀ f : (P.factorization n).shift p₁ q₁ ⟶
      ((P'.factorization n).shift p₂ q₂).shift p₃ q₃,
      IsHomogeneousMap (M := (P.factorization n).toGradedFreeModule)
        (N := (P'.factorization n).toGradedFreeModule) f.1 (q₁ - q₂ - q₃) (p₁ + p₂ + p₃) :=
    fun f => by
      have := (isHomogeneousMap_shift_shift_iff (M := P.factorization n) (N := P'.factorization n)
        f.1 0 0).1 f.2.1
      rwa [zero_add, zero_add] at this
  refine ⟨top, fun r => ?_, fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := hexists r
    obtain ⟨f, hf, hfc, rfl⟩ := exists_map_of_constants (P.sum_first_mul_second n)
      (P.hasTotalDegree_first n) (P.hasTotalDegree_second n) (offset := 0)
      (P'.sum_first_mul_second n) (P'.hasTotalDegree_first n) (P'.hasTotalDegree_second n)
      (offset' := 0) P.isRegularColumn_second P.constantTerm_second c
      (fun T hT => ⟨hc.parity T hT, by
        rw [sum_topShift, sum_rowShift]; exact hc.degree T hT⟩) hc.cycle
    exact ⟨homOfComm f hf hfc, rfl⟩
  · have hc := isTopCycle_topConstants hlow (hhom f) (comm_of_shift_shift f)
    obtain ⟨h, hh, he⟩ := exists_homotopy_of_constants (P.sum_first_mul_second n)
      (P.hasTotalDegree_first n) (P.hasTotalDegree_second n) (offset := 0)
      (P'.sum_first_mul_second n) (P'.hasTotalDegree_first n) (P'.hasTotalDegree_second n)
      (offset' := 0) P.isRegularColumn_second (hhom f)
      (fun T hT => by rw [sum_topShift, sum_rowShift]; exact hlow T hT)
      (comm_of_shift_shift f) (hinj _ hc hf)
    exact (isNullHomotopic_shift_shift_iff f).2 ⟨h, hh, he⟩
  · obtain ⟨h, hh, he⟩ := (isNullHomotopic_shift_shift_iff f).1 hf
    exact congrFun (constants_eq_zero_of_homotopy P.constantTerm_second
      (f := (f.1 : RowMap Empty (Fin b) m m)) (a := P.first n) hh
      (fun T hT => by rw [sum_topShift, sum_rowShift]; exact hlow' T hT) he) T₀

/-- There are no maps when no constants at the top form a cycle. -/
theorem hasNone_of_isTopCycle (hk : q₁ - q₂ - q₃ = k) (hp : p₁ + p₂ + p₃ = p)
    (hlow : ∀ T : Finset (Fin m), (T.card : ZMod 2) = m + p →
      (m : ℤ) * (1 - n) + k ≤ T.card * (1 - n))
    (hzero : ∀ c, IsTopCycle P P' n k p c → c = 0) :
    HasNone ((P.factorization n).shift p₁ q₁)
      (((P'.factorization n).shift p₂ q₂).shift p₃ q₃) := by
  subst hk hp
  intro f
  have hf := (isHomogeneousMap_shift_shift_iff (M := P.factorization n) (N := P'.factorization n)
    f.1 0 0).1 f.2.1
  rw [zero_add, zero_add] at hf
  obtain ⟨h, hh, he⟩ := exists_homotopy_of_constants (P.sum_first_mul_second n)
    (P.hasTotalDegree_first n) (P.hasTotalDegree_second n) (offset := 0)
    (P'.sum_first_mul_second n) (P'.hasTotalDegree_first n) (P'.hasTotalDegree_second n)
    (offset' := 0) P.isRegularColumn_second hf
    (fun T hT => by rw [sum_topShift, sum_rowShift]; exact hlow T hT)
    (comm_of_shift_shift f) (hzero _ (isTopCycle_topConstants hlow hf (comm_of_shift_shift f)))
  exact (isNullHomotopic_shift_shift_iff f).2 ⟨h, hh, he⟩

end Lines

/-! ### The constants that form a cycle -/

section Cycles

variable {P P' n}

lemma differential_constants (c : Finset (Fin m) → ℚ) (T : Finset (Fin m)) :
    koszulDifferential (P'.first n) P'.second (fun T => C (C (c T))) T =
      ∑ i, koszulSign T i * (if i ∈ T then P'.first n i else P'.second i) *
        C (C (c (symmDiff T {i}))) := by
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  rfl

lemma evalArc_C_C (j : Fin m) (r : ℚ) : P.evalArc j (C (C r)) = r := by simp [evalArc]

lemma evalArc_koszulSign_ne_zero (j : Fin m) (T : Finset (Fin m)) (i : Fin m) :
    P.evalArc j (koszulSign T i) ≠ 0 := by
  rw [map_koszulSign]
  exact left_ne_zero_of_mul_eq_one (koszulSign_mul_self (R := ℚ) T i)

lemma arcPolynomial_zero_zero (hn : 1 ≤ n) : arcPolynomial n (0 : ℚ) 0 = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [zero_pow (show n ≠ 0 by omega)]
    · simp [zero_pow hk.ne']

/-- The value on the arc `j` of the columns of a pairing with the same ends of this arc. -/
lemma evalArc_first (hn : 1 ≤ n) {i j : Fin m} (hi : P.arcAt (P'.head i) = j ↔ i = j)
    (hi' : P.arcAt (P'.tail i) = j ↔ i = j) :
    P.evalArc j (P'.first n i) = if i = j then (n : ℚ) + 1 else 0 := by
  rw [first, map_arcPolynomial, evalArc_point, evalArc_point]
  by_cases h : i = j
  · rw [if_pos (hi.2 h), if_pos (hi'.2 h), if_pos h, arcPolynomial_self, one_pow, mul_one]
  · rw [if_neg (fun h' => h (hi.1 h')), if_neg (fun h' => h (hi'.1 h')), if_neg h,
      arcPolynomial_zero_zero hn]

lemma evalArc_second {i j : Fin m} (hi : P.arcAt (P'.head i) = j ↔ P.arcAt (P'.tail i) = j) :
    P.evalArc j (P'.second i) = 0 := by
  rw [second, map_sub, evalArc_point, evalArc_point]
  simp [hi]

/-- A cycle has no constants at a set without an arc `j` that the two pairings share. -/
lemma IsTopCycle.mem_of_ne_zero (hn : 1 ≤ n) {k : ℤ} {p : ZMod 2} {c : Finset (Fin m) → ℚ}
    (hc : IsTopCycle P P' n k p c) {j : Fin m}
    (hj : ∀ i, (P.arcAt (P'.head i) = j ↔ i = j) ∧ (P.arcAt (P'.tail i) = j ↔ i = j))
    {S : Finset (Fin m)} (hS : c S ≠ 0) : j ∈ S := by
  by_contra hjS
  have h := P.evalArc_eq_zero (hc.cycle (insert j S)) j
  rw [differential_constants, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    fun i _ hij => ?_] at h
  · rw [if_pos (Finset.mem_insert_self j S), map_mul, map_mul,
      evalArc_first hn (hj j).1 (hj j).2, if_pos rfl, evalArc_C_C,
      show symmDiff (insert j S) {j} = S by
        ext r
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        by_cases hr : r = j <;> simp [hr, hjS]] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact evalArc_koszulSign_ne_zero j _ _ h
      · exact absurd h (by positivity)
    · exact hS h
  · rw [map_mul, map_mul]
    split_ifs
    · rw [evalArc_first hn (hj i).1 (hj i).2, if_neg hij, mul_zero, zero_mul]
    · rw [evalArc_second ((hj i).1.trans (hj i).2.symm), mul_zero, zero_mul]

end Cycles

/-! ### The same arcs -/

section Self

variable {P n} (hn : 1 ≤ n)
variable {p₁ p₂ p₃ : ZMod 2} {q₁ q₂ q₃ : ℤ}

include hn in
lemma IsTopCycle.eq_zero_of_ne_univ {k : ℤ} {p : ZMod 2} {c : Finset (Fin m) → ℚ}
    (hc : IsTopCycle P P n k p c) {S : Finset (Fin m)} (hS : S ≠ Finset.univ) : c S = 0 := by
  by_contra h
  refine hS (Finset.eq_univ_iff_forall.2 fun j => hc.mem_of_ne_zero hn (fun i => ?_) h)
  simp [arcAt_head, arcAt_tail]

lemma isTopCycle_single (r : ℚ) :
    IsTopCycle P P n 0 0 (Pi.single (Finset.univ : Finset (Fin m)) r) := by
  refine ⟨fun T hT => ?_, fun T hT => ?_, fun T => ?_⟩
  iterate 2
    obtain rfl : T = Finset.univ := by
      by_contra h
      exact hT (Pi.single_eq_of_ne (M := fun _ : Finset (Fin m) => ℚ) h r)
    simp
  rw [differential_constants]
  refine Ideal.sum_mem _ fun i _ => ?_
  by_cases h : symmDiff T {i} = Finset.univ
  · have hi : i ∉ T := fun hi => by
      have := Finset.eq_univ_iff_forall.1 h i
      simp [Finset.mem_symmDiff, hi] at this
    rw [if_neg hi]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (P.second_mem_ideal i))
  · rw [Pi.single_eq_of_ne h]
    simp

include hn in
lemma low_self {k : ℤ} (hk : k ≤ 0) (T : Finset (Fin m)) :
    (m : ℤ) * (1 - n) + k ≤ T.card * (1 - n) := by
  have : T.card ≤ m := (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
  nlinarith [mul_le_mul_of_nonpos_right (Int.ofNat_le.2 this) (show (1 : ℤ) - n ≤ 0 by omega)]

include hn in
/-- The maps of degree `0` from arcs to themselves form a line. -/
theorem hasLine_self (hk : q₁ - q₂ - q₃ = 0) (hp : p₁ + p₂ + p₃ = 0) :
    HasLine ((P.factorization n).shift p₁ q₁) (((P.factorization n).shift p₂ q₂).shift p₃ q₃) :=
  hasLine_of_isTopCycle Finset.univ hk hp (fun T _ => low_self hn le_rfl T)
    (fun T _ => by linarith [low_self (m := m) hn le_rfl T, (Int.natCast_nonneg n)])
    (fun r => ⟨_, isTopCycle_single r, Pi.single_eq_same _ _⟩)
    fun c hc h0 => funext fun S => by
      by_cases hS : S = Finset.univ
      · exact hS ▸ h0
      · exact hc.eq_zero_of_ne_univ hn hS

include hn in
/-- There are no maps of smaller degree from arcs to themselves. -/
theorem hasNone_self (hk : q₁ - q₂ - q₃ < 0) (hp : p₁ + p₂ + p₃ = 0) :
    HasNone ((P.factorization n).shift p₁ q₁) (((P.factorization n).shift p₂ q₂).shift p₃ q₃) :=
  hasNone_of_isTopCycle rfl hp (fun T _ => low_self hn hk.le T) fun c hc => funext fun S => by
    by_cases hS : S = Finset.univ
    · subst hS
      by_contra h
      have := hc.degree _ h
      simp at this
      omega
    · exact hc.eq_zero_of_ne_univ hn hS

include hn in
/-- From one arc to itself there are no maps of odd parity and degree at most `n - 1`. -/
theorem hasNone_self_odd (hm : m = 1) (hk : q₁ - q₂ - q₃ ≤ (n : ℤ) - 1)
    (hp : p₁ + p₂ + p₃ = 1) :
    HasNone ((P.factorization n).shift p₁ q₁) (((P.factorization n).shift p₂ q₂).shift p₃ q₃) :=
  hasNone_of_isTopCycle rfl hp (fun T hT => by
    have hle : T.card ≤ 1 := hm ▸ (Finset.card_le_univ T).trans_eq (Fintype.card_fin m)
    have h0 : T.card = 0 := by
      subst hm
      interval_cases T.card <;> revert hT <;> decide
    rw [h0, hm]
    push_cast
    linarith) fun c hc => funext fun S => by
    by_cases hS : S = Finset.univ
    · by_contra h
      have := hc.parity S h
      rw [hS, Finset.card_univ, Fintype.card_fin] at this
      exact absurd (left_eq_add.1 this) one_ne_zero
    · exact hc.eq_zero_of_ne_univ hn hS

end Self

/-! ### The two sides of a saddle -/

section Saddle

/-- The two pairings differ as the two sides of a saddle at the arcs `u` and `v`. -/
structure IsSaddle (u v : Fin m) : Prop where
  ne : u ≠ v
  tail_eq : P'.tail = P.tail
  head_eq : P'.head = P.head ∘ Equiv.swap u v

variable {P P' n} {u v : Fin m} (hn : 1 ≤ n) (h : P.IsSaddle P' u v)
variable {p₁ p₂ p₃ : ZMod 2} {q₁ q₂ q₃ k : ℤ}

include h in
lemma IsSaddle.arcAt_iff {j : Fin m} (hju : j ≠ u) (hjv : j ≠ v) (i : Fin m) :
    (P.arcAt (P'.head i) = j ↔ i = j) ∧ (P.arcAt (P'.tail i) = j ↔ i = j) := by
  rw [h.head_eq, h.tail_eq, Function.comp_apply, arcAt_head, arcAt_tail]
  exact ⟨⟨fun hi => by
    have := congrArg (Equiv.swap u v) hi
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hju hjv] at this,
    fun hi => by rw [hi, Equiv.swap_apply_of_ne_of_ne hju hjv]⟩, Iff.rfl⟩

include h hn in
/-- Only the two sets without one of the arcs of the saddle can carry constants of odd cycles. -/
lemma IsTopCycle.eq_erase {c : Finset (Fin m) → ℚ} (hc : IsTopCycle P P' n k 1 c)
    {S : Finset (Fin m)} (hS : c S ≠ 0) :
    S = Finset.univ.erase u ∨ S = Finset.univ.erase v := by
  have hmem : ∀ j, j ≠ u → j ≠ v → j ∈ S := fun j hu hv =>
    hc.mem_of_ne_zero hn (h.arcAt_iff hu hv) hS
  have hp := hc.parity S hS
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · obtain rfl : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun j => by
      by_cases h₁ : j = u
      · exact h₁ ▸ hu
      by_cases h₂ : j = v
      · exact h₂ ▸ hv
      exact hmem j h₁ h₂
    simp at hp
  · exact .inr (Finset.ext fun j => by
      by_cases h₂ : j = v
      · simp [h₂, hv]
      · by_cases h₁ : j = u
        · simp [h₁, hu, h.ne]
        · simp [h₂, hmem j h₁ h₂])
  · exact .inl (Finset.ext fun j => by
      by_cases h₁ : j = u
      · simp [h₁, hu]
      · by_cases h₂ : j = v
        · simp [h₂, hv, h.ne.symm]
        · simp [h₁, hmem j h₁ h₂])
  · obtain rfl : S = (Finset.univ.erase u).erase v := Finset.ext fun j => by
      by_cases h₁ : j = u
      · simp [h₁, hu]
      · by_cases h₂ : j = v
        · simp [h₂, hv]
        · simp [h₁, h₂, hmem j h₁ h₂]
    have e : ((Finset.univ.erase u).erase v).card + 2 = m := by
      rw [Finset.card_erase_of_mem (by simp [h.ne.symm]), Finset.card_erase_of_mem (by simp),
        Finset.card_univ, Fintype.card_fin]
      have hu' := u.isLt
      have hv' := v.isLt
      have := Fin.val_ne_of_ne h.ne
      omega
    have e' := congrArg (fun x : ℕ => (x : ZMod 2)) e
    push_cast at e'
    rw [show (2 : ZMod 2) = 0 by decide, add_zero] at e'
    rw [e'] at hp
    simp at hp

include h in
/-- The two cross arcs have the same first entry modulo the ideal. -/
lemma IsSaddle.first_sub_first_mem :
    P'.first n u - P'.first n v ∈ P.ideal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, first, first, map_arcPolynomial,
    map_arcPolynomial, h.head_eq, h.tail_eq, Function.comp_apply, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  have he : ∀ r, Ideal.Quotient.mk P.ideal (point (P.head r)) =
      Ideal.Quotient.mk P.ideal (point (P.tail r)) := fun r =>
    Ideal.Quotient.eq.2 (P.second_mem_ideal r)
  rw [he, he, arcPolynomial_comm, sub_self]

include h in
/-- The second entries of the cross arcs are opposite modulo the ideal. -/
lemma IsSaddle.second_add_second_mem : P'.second u + P'.second v ∈ P.ideal := by
  have e : P'.second u + P'.second v = P.second u + P.second v := by
    rw [second, second, second, second, h.head_eq, h.tail_eq, Function.comp_apply,
      Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [e]
  exact add_mem (P.second_mem_ideal u) (P.second_mem_ideal v)

include h in
lemma IsSaddle.second_mem {i : Fin m} (hu : i ≠ u) (hv : i ≠ v) : P'.second i ∈ P.ideal := by
  have e : P'.second i = P.second i := by
    rw [second, second, h.head_eq, h.tail_eq, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hu hv]
  exact e ▸ P.second_mem_ideal i

/-- The value on all arcs at once, which kills the ideal. -/
def evalAll : MarkPolynomial Empty (Fin b) →+* ℚ := eval₂Hom (eval fun _ => 1) isEmptyElim

lemma evalAll_point (i : Fin b) : evalAll (point i) = 1 := by simp [evalAll]

include h hn in
/-- The relation of the constants of a cycle at the two sets. -/
lemma IsTopCycle.saddle_relation {c : Finset (Fin m) → ℚ} (hc : IsTopCycle P P' n k 1 c) :
    (koszulSign Finset.univ u : ℚ) * c (Finset.univ.erase u) +
      koszulSign Finset.univ v * c (Finset.univ.erase v) = 0 := by
  have hker : ∀ x ∈ P.ideal, evalAll (b := b) x = 0 := fun x hx =>
    (Ideal.span_le (I := RingHom.ker (evalAll (b := b)))).2 (by
      rintro _ ⟨r, rfl⟩
      simp [second, evalAll_point]) hx
  have hsd : ∀ i : Fin m, symmDiff Finset.univ {i} = Finset.univ.erase i := fun i => by
    ext r
    simp [Finset.mem_symmDiff]
  have h0 := hker _ (hc.cycle Finset.univ)
  rw [differential_constants, map_sum,
    Finset.sum_eq_add_of_mem u v (Finset.mem_univ u) (Finset.mem_univ v) h.ne fun i _ hi => ?_]
    at h0
  · simp only [Finset.mem_univ, if_true, hsd, map_mul, map_koszulSign, first, map_arcPolynomial,
      evalAll_point, arcPolynomial_self, one_pow, mul_one] at h0
    simp only [evalAll, eval₂Hom_C, eval_C] at h0
    refine (mul_eq_zero.1 (Eq.trans (show ((n : ℚ) + 1) * _ = _ by ring) h0)).resolve_left
      (by positivity)
  · rw [hsd, show c (Finset.univ.erase i) = 0 by
      by_contra hne
      rcases hc.eq_erase hn h hne with e | e
      · exact hi.1 (Finset.erase_inj (s := Finset.univ) (Finset.mem_univ i) |>.1 e)
      · exact hi.2 (Finset.erase_inj (s := Finset.univ) (Finset.mem_univ i) |>.1 e)]
    simp

include h in
/-- The constants of the saddle. -/
lemma IsSaddle.exists_isTopCycle (r : ℚ) :
    ∃ c, IsTopCycle P P' n (n - 1) 1 c ∧ c (Finset.univ.erase u) = r := by
  classical
  set su : ℚ := koszulSign Finset.univ u with hsu
  set sv : ℚ := koszulSign Finset.univ v with hsv
  let c : Finset (Fin m) → ℚ := fun T =>
    if T = Finset.univ.erase u then r else if T = Finset.univ.erase v then -(su * sv * r) else 0
  have hne : Finset.univ.erase v ≠ Finset.univ.erase u := fun e =>
    h.ne ((Finset.erase_inj (s := Finset.univ) (Finset.mem_univ v)).1 e).symm
  have hsupp : ∀ T, c T ≠ 0 → T.card + 1 = m := by
    intro T hT
    obtain ⟨j, rfl⟩ : ∃ j, T = Finset.univ.erase j := by
      by_cases h₁ : T = Finset.univ.erase u
      · exact ⟨u, h₁⟩
      by_cases h₂ : T = Finset.univ.erase v
      · exact ⟨v, h₂⟩
      exact absurd (by simp [c, h₁, h₂]) hT
    rw [Finset.card_erase_add_one (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  refine ⟨c, ⟨fun T hT => ?_, fun T hT => ?_, fun T => ?_⟩, if_pos rfl⟩
  · have e : (T.card : ZMod 2) + 1 = m := by exact_mod_cast congrArg (Nat.cast) (hsupp T hT)
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination e - h2
  · have e : (T.card : ℤ) + 1 = m := by exact_mod_cast hsupp T hT
    linear_combination (-(1 - (n : ℤ))) * e
  rw [differential_constants]
  have hu : Finset.univ.erase u = symmDiff Finset.univ {u} := by ext i; simp [Finset.mem_symmDiff]
  have hv : Finset.univ.erase v = symmDiff Finset.univ {v} := by ext i; simp [Finset.mem_symmDiff]
  by_cases hT : T = Finset.univ
  · subst hT
    rw [Finset.sum_eq_add_of_mem u v (Finset.mem_univ u) (Finset.mem_univ v) h.ne fun i _ hi => ?_]
    · simp only [Finset.mem_univ, if_true, ← hu, ← hv]
      simp only [c, if_neg hne, if_pos, hsu, hsv]
      have : koszulSign Finset.univ u * P'.first n u * C (C r) +
          koszulSign Finset.univ v * P'.first n v *
            C (C (-(koszulSign Finset.univ u * koszulSign Finset.univ v * r))) =
          (koszulSign Finset.univ u * C (C r) : MarkPolynomial Empty (Fin b)) *
            (P'.first n u - P'.first n v) := by
        simp only [map_neg, map_mul, map_koszulSign]
        linear_combination (-(koszulSign Finset.univ u * P'.first n v * C (C r) :
          MarkPolynomial Empty (Fin b))) * koszulSign_mul_self
            (R := MarkPolynomial Empty (Fin b)) Finset.univ v
      rw [this]
      exact Ideal.mul_mem_left _ _ h.first_sub_first_mem
    · have e : symmDiff Finset.univ {i} = Finset.univ.erase i := by
        ext l; simp [Finset.mem_symmDiff]
      have e₁ : Finset.univ.erase i ≠ Finset.univ.erase u := fun e =>
        hi.1 ((Finset.erase_inj (s := Finset.univ) (Finset.mem_univ i)).1 e)
      have e₂ : Finset.univ.erase i ≠ Finset.univ.erase v := fun e =>
        hi.2 ((Finset.erase_inj (s := Finset.univ) (Finset.mem_univ i)).1 e)
      simp [c, e, e₁, e₂]
  by_cases hT₂ : T = (Finset.univ.erase u).erase v
  · subst hT₂
    rw [Finset.sum_eq_add_of_mem u v (Finset.mem_univ u) (Finset.mem_univ v) h.ne fun i _ hi => ?_]
    · set T := (Finset.univ.erase u).erase v with hT
      have e₁ : symmDiff T {u} = Finset.univ.erase v := by
        ext i; by_cases i = u <;> simp_all [Finset.mem_symmDiff, h.ne]
      have e₂ : symmDiff T {v} = Finset.univ.erase u := by
        ext i; by_cases i = v <;> simp_all [Finset.mem_symmDiff, h.ne.symm]
      have hs : (koszulSign T u : ℚ) * su * sv = koszulSign T v * -1 * 1 := by
        have key : ∀ i j : Fin m, i ≠ j → T = symmDiff (symmDiff Finset.univ {j}) {i} →
            (koszulSign T i : ℚ) = (if i < j then -1 else 1) * koszulSign Finset.univ i := by
          intro i j _ hij
          rw [hij, koszulSign_symmDiff, if_neg (lt_irrefl i), one_mul, koszulSign_symmDiff]
        rw [key u v h.ne (by rw [← hv]; ext i; by_cases i = u <;>
            simp_all [Finset.mem_symmDiff, h.ne]),
          key v u h.ne.symm (by rw [← hu]; ext i; by_cases i = v <;>
            simp_all [Finset.mem_symmDiff, h.ne.symm]), hsu, hsv]
        have h₁ := koszulSign_mul_self (R := ℚ) (Finset.univ : Finset (Fin m)) u
        rcases lt_or_gt_of_ne h.ne with hlt | hlt
        · rw [if_pos hlt, if_neg hlt.asymm]
          linear_combination (-(koszulSign Finset.univ v : ℚ)) * h₁
        · rw [if_neg hlt.asymm, if_pos hlt]
          linear_combination (koszulSign Finset.univ v : ℚ) * h₁
      rw [if_neg (by simp [hT]), if_neg (by simp [hT]), e₁, e₂]
      simp only [c, if_neg hne, if_pos]
      have : koszulSign T u * P'.second u * C (C (-(su * sv * r))) +
          koszulSign T v * P'.second v * C (C r) =
          (koszulSign T v * C (C r) : MarkPolynomial Empty (Fin b)) *
            (P'.second u + P'.second v) := by
        have hs' := congrArg (fun x : ℚ =>
          (C (C x) : MarkPolynomial Empty (Fin b))) hs
        simp only [hsu, hsv, map_neg, map_mul, map_one, map_koszulSign] at hs' ⊢
        linear_combination (-(P'.second u * C (C r) : MarkPolynomial Empty (Fin b))) * hs'
      rw [this]
      exact Ideal.mul_mem_left _ _ h.second_add_second_mem
    · have : c (symmDiff ((Finset.univ.erase u).erase v) {i}) = 0 := by
        by_contra hne'
        have := hsupp _ hne'
        have e : symmDiff ((Finset.univ.erase u).erase v) {i} =
            ((Finset.univ.erase u).erase v).erase i := by
          ext l; by_cases l = i <;> simp_all [Finset.mem_symmDiff]
        rw [e, Finset.card_erase_of_mem (by simp [hi.1, hi.2]),
          Finset.card_erase_of_mem (by simp [h.ne.symm]),
          Finset.card_erase_of_mem (by simp), Finset.card_univ, Fintype.card_fin] at this
        have hu' := u.isLt
        omega
      simp [this]
  refine Ideal.sum_mem _ fun i _ => ?_
  by_cases hci : c (symmDiff T {i}) = 0
  · simp [hci]
  by_cases hiT : i ∈ T
  · -- then `T` is all rows
    refine absurd (Finset.eq_univ_of_card _ ?_) hT
    have e : symmDiff T {i} = T.erase i := by
      ext l; by_cases l = i <;> simp_all [Finset.mem_symmDiff]
    have := hsupp _ hci
    rw [e, Finset.card_erase_add_one hiT] at this
    exact this.trans (Fintype.card_fin m).symm
  · rw [if_neg hiT]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    have hmem : ∀ l, symmDiff T {i} = Finset.univ.erase l → T = (Finset.univ.erase l).erase i := by
      intro l e
      rw [← symmDiff_symmDiff_cancel_right ({i} : Finset (Fin m)) T, e]
      have hil : i ≠ l := fun hil => by
        have := Finset.ext_iff.1 e i
        simp [Finset.mem_symmDiff, hil] at this
        exact hiT (hil ▸ this)
      ext x; by_cases x = i <;> simp_all [Finset.mem_symmDiff]
    by_cases h₁ : symmDiff T {i} = Finset.univ.erase u
    · refine h.second_mem (fun hiu => ?_) fun hiv => hT₂ (hiv ▸ hmem u h₁)
      subst hiu
      simp [Finset.ext_iff, Finset.mem_symmDiff] at h₁
      exact absurd (h₁ i) (by simp [hiT])
    · have h₂ : symmDiff T {i} = Finset.univ.erase v := by
        by_contra h₂
        exact hci (by simp [c, h₁, h₂])
      refine h.second_mem (fun hiu => hT₂ ?_) fun hiv => ?_
      · rw [hmem v h₂, hiu, Finset.erase_right_comm]
      · subst hiv
        simp [Finset.ext_iff, Finset.mem_symmDiff] at h₂
        exact absurd (h₂ i) (by simp [hiT])

include hn in
lemma low_saddle (hk : k ≤ n - 1) (T : Finset (Fin m)) (hT : (T.card : ZMod 2) = m + 1) :
    (m : ℤ) * (1 - n) + k ≤ T.card * (1 - n) := by
  have hlt : T.card < m := by
    refine lt_of_le_of_ne ((Finset.card_le_univ T).trans_eq (Fintype.card_fin m)) fun e => ?_
    simp [e] at hT
  nlinarith [mul_le_mul_of_nonpos_right
    (show (T.card : ℤ) + 1 ≤ m by exact_mod_cast hlt) (show (1 : ℤ) - n ≤ 0 by omega)]

include hn h in
/-- The maps of degree `n - 1` across a saddle form a line. -/
theorem hasLine_saddle (hk : q₁ - q₂ - q₃ = n - 1) (hp : p₁ + p₂ + p₃ = 1) :
    HasLine ((P.factorization n).shift p₁ q₁) (((P'.factorization n).shift p₂ q₂).shift p₃ q₃) :=
  hasLine_of_isTopCycle (Finset.univ.erase u) hk hp (low_saddle hn le_rfl)
    (fun T _ => by linarith [low_self (m := m) hn le_rfl T, (Int.natCast_nonneg n)])
    h.exists_isTopCycle fun c hc h0 => funext fun S => by
      by_contra hS
      rcases hc.eq_erase hn h hS with rfl | rfl
      · exact hS h0
      · have := hc.saddle_relation hn h
        rw [h0, mul_zero, zero_add] at this
        exact hS ((mul_eq_zero.1 this).resolve_left
          (left_ne_zero_of_mul_eq_one (koszulSign_mul_self (R := ℚ) Finset.univ v)))

include hn h in
/-- There are no maps of smaller degree across a saddle. -/
theorem hasNone_saddle (hk : q₁ - q₂ - q₃ < n - 1) (hp : p₁ + p₂ + p₃ = 1) :
    HasNone ((P.factorization n).shift p₁ q₁) (((P'.factorization n).shift p₂ q₂).shift p₃ q₃) :=
  hasNone_of_isTopCycle rfl hp (low_saddle hn hk.le) fun c hc => funext fun S => by
    by_contra hS
    have hd := hc.degree S hS
    have hcard : S.card + 1 = m := by
      rcases hc.eq_erase hn h hS with rfl | rfl <;>
        rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have e : (S.card : ℤ) + 1 = m := by exact_mod_cast hcard
    have : q₁ - q₂ - q₃ = n - 1 := by linear_combination hd + (1 - (n : ℤ)) * e
    omega

end Saddle

end ArcPairing

end Canon.LinkHomology.KhovanovRozansky

end
