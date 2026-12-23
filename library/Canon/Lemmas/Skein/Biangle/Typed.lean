/-
Operators between the states of edges with given numbers of ends: composition and juxtaposition.
-/
import Canon.Lemmas.Skein.Biangle.Basic

/-!
# Typed operators on the states of an edge

The operator of a picture of a biangle (`Skein.Biangle.op`) acts on the free module over all
lists of signs.  This file singles out the operators that go from the lists of length `m` to the
lists of length `n` (`Skein.Biangle.IsTyped m n`), and gives them the two operations of a strict
monoidal category: the composite, and the juxtaposition `Skein.Biangle.tensorMap`, which lets
one operator act on the `m` lowest ends and another on the ends above them.

## Main definitions and results

* `Skein.Biangle.lengthProj n`: the projection onto the span of the lists of length `n`.
* `Skein.Biangle.IsTyped m n f`: the operator `f` kills the lists whose length is not `m` and
  takes its values in the span of the lists of length `n`.
* `Skein.Biangle.concat`: the bilinear extension of the concatenation of lists.
* `Skein.Biangle.tensorMap m f g`: the juxtaposition of `f`, on the `m` lowest ends, and `g`.
* `Skein.Biangle.isTyped_op_comp_lengthProj`: the operator of a word of slices, on the lists of
  length `n`, goes to the lists of length `n + shift W`.
* `Skein.Biangle.sliceOp_comp_lengthProj`: a slice is its piece between through strands.
-/

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-- The projection of the free module over the states of an edge onto the span of the states
of an edge with `n` ends. -/
def lengthProj (n : ℕ) : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) :=
  Finsupp.lift (List ℤˣ →₀ R) R (List ℤˣ) fun s => if s.length = n then Finsupp.single s 1 else 0

theorem lengthProj_single (n : ℕ) (s : List ℤˣ) (c : R) :
    lengthProj n (Finsupp.single s c) = if s.length = n then Finsupp.single s c else 0 := by
  simp only [lengthProj, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul]
  split_ifs <;> simp

@[simp] theorem lengthProj_single_of_length (n : ℕ) (s : List ℤˣ) (c : R) (h : s.length = n) :
    lengthProj n (Finsupp.single s c) = Finsupp.single s c := by
  rw [lengthProj_single, if_pos h]

theorem lengthProj_single_of_ne (n : ℕ) (s : List ℤˣ) (c : R) (h : s.length ≠ n) :
    lengthProj (R := R) n (Finsupp.single s c) = 0 := by
  rw [lengthProj_single, if_neg h]

@[simp] theorem lengthProj_lengthProj (n : ℕ) (x : List ℤˣ →₀ R) :
    lengthProj n (lengthProj n x) = lengthProj n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s c =>
    by_cases h : s.length = n
    · simp [h]
    · simp [lengthProj_single_of_ne n s c h]

theorem lengthProj_lengthProj_of_ne {m n : ℕ} (h : m ≠ n) (x : List ℤˣ →₀ R) :
    lengthProj m (lengthProj n x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s c =>
    by_cases h' : s.length = n
    · rw [lengthProj_single_of_length n s c h', lengthProj_single_of_ne m s c (h' ▸ h.symm)]
    · simp [lengthProj_single_of_ne n s c h']

/-- The operator `f` goes from the states of an edge with `m` ends to the states of an edge with
`n` ends: it kills the lists whose length is not `m`, and its values are combinations of lists
of length `n`. -/
def IsTyped (m n : ℕ) (f : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) : Prop :=
  f ∘ₗ lengthProj m = f ∧ lengthProj n ∘ₗ f = f

namespace IsTyped

variable {m n p : ℕ} {f g : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)}

theorem apply_lengthProj (h : IsTyped m n f) (x : List ℤˣ →₀ R) : f (lengthProj m x) = f x :=
  LinearMap.congr_fun h.1 x

theorem lengthProj_apply (h : IsTyped m n f) (x : List ℤˣ →₀ R) : lengthProj n (f x) = f x :=
  LinearMap.congr_fun h.2 x

/-- A typed operator kills the lists of the wrong length. -/
theorem apply_single_of_ne (h : IsTyped m n f) (s : List ℤˣ) (c : R) (hs : s.length ≠ m) :
    f (Finsupp.single s c) = 0 := by
  rw [← h.apply_lengthProj, lengthProj_single_of_ne m s c hs, map_zero]

theorem comp (hf : IsTyped m n f) (hg : IsTyped n p g) : IsTyped m p (g ∘ₗ f) :=
  ⟨by rw [LinearMap.comp_assoc, hf.1], by rw [← LinearMap.comp_assoc, hg.2]⟩

theorem zero : IsTyped m n (0 : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) :=
  ⟨by simp, by simp⟩

theorem smul (c : R) (hf : IsTyped m n f) : IsTyped m n (c • f) :=
  ⟨by rw [LinearMap.smul_comp, hf.1], by rw [LinearMap.comp_smul, hf.2]⟩

theorem add (hf : IsTyped m n f) (hg : IsTyped m n g) : IsTyped m n (f + g) :=
  ⟨by rw [LinearMap.add_comp, hf.1, hg.1], by rw [LinearMap.comp_add, hf.2, hg.2]⟩

/-- Two typed operators with the same values on the lists of the source length are equal. -/
theorem ext (hf : IsTyped m n f) (hg : IsTyped m n g)
    (h : ∀ s : List ℤˣ, s.length = m → f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  refine Finsupp.lhom_ext fun s c => ?_
  by_cases hs : s.length = m
  · have h1 : Finsupp.single s c = c • Finsupp.single s (1 : R) := by simp
    rw [h1, map_smul, map_smul, h s hs]
  · rw [hf.apply_single_of_ne s c hs, hg.apply_single_of_ne s c hs]

end IsTyped

theorem isTyped_lengthProj (n : ℕ) : IsTyped n n (lengthProj (R := R) n) :=
  ⟨LinearMap.ext fun x => lengthProj_lengthProj n x,
    LinearMap.ext fun x => lengthProj_lengthProj n x⟩

/-- An operator restricted to the lists of length `m` is typed as soon as it sends these lists
to combinations of lists of length `n`. -/
theorem isTyped_comp_lengthProj {m n : ℕ} {f : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)}
    (h : ∀ s : List ℤˣ, s.length = m →
      lengthProj n (f (Finsupp.single s 1)) = f (Finsupp.single s 1)) :
    IsTyped m n (f ∘ₗ lengthProj m) := by
  refine ⟨by rw [LinearMap.comp_assoc, (isTyped_lengthProj m).1], ?_⟩
  refine Finsupp.lhom_ext fun s c => ?_
  have h1 : Finsupp.single s c = c • Finsupp.single s (1 : R) := by simp
  by_cases hs : s.length = m
  · simp only [LinearMap.comp_apply, lengthProj_single_of_length m s c hs]
    rw [h1, map_smul, map_smul, h s hs]
  · simp [lengthProj_single_of_ne m s c hs]

/-! ### Concatenation -/

/-- The bilinear extension of the concatenation of lists to the free module over the states of
an edge: the states of the lower ends, then those of the higher ends. -/
def concat : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) :=
  Finsupp.lift ((List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) R (List ℤˣ)
    fun a => Finsupp.lmapDomain R R (a ++ ·)

@[simp] theorem concat_single_single (a b : List ℤˣ) (c d : R) :
    concat (Finsupp.single a c) (Finsupp.single b d) = Finsupp.single (a ++ b) (c * d) := by
  simp [concat, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]

theorem concat_assoc (x y z : List ℤˣ →₀ R) :
    concat (concat x y) z = concat x (concat y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | single b d =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | single e k => simp [mul_assoc]

@[simp] theorem concat_single_nil_left (y : List ℤˣ →₀ R) :
    concat (Finsupp.single [] 1) y = y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | single b d => simp

@[simp] theorem concat_single_nil_right (x : List ℤˣ →₀ R) :
    concat x (Finsupp.single [] 1) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single a c => simp

/-- The concatenation of combinations of lists of lengths `m` and `n` is a combination of lists
of length `m + n`. -/
theorem lengthProj_concat (m n : ℕ) (x y : List ℤˣ →₀ R) :
    lengthProj (m + n) (concat (lengthProj m x) (lengthProj n y)) =
      concat (lengthProj m x) (lengthProj n y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | single b d =>
      by_cases ha : a.length = m
      · by_cases hb : b.length = n
        · simp [ha, hb]
        · simp [lengthProj_single_of_ne n b d hb]
      · simp [lengthProj_single_of_ne m a c ha]

/-! ### Juxtaposition -/

/-- The juxtaposition of two operators: `f` acts on the `m` lowest ends and `g` on the ends
above them. -/
def tensorMap (m : ℕ) (f g : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) :
    (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) :=
  Finsupp.lift (List ℤˣ →₀ R) R (List ℤˣ) fun s =>
    concat (f (Finsupp.single (s.take m) 1)) (g (Finsupp.single (s.drop m) 1))

theorem tensorMap_single (m : ℕ) (f g : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) (s : List ℤˣ)
    (c : R) :
    tensorMap m f g (Finsupp.single s c) =
      c • concat (f (Finsupp.single (s.take m) 1)) (g (Finsupp.single (s.drop m) 1)) := by
  simp [tensorMap]

theorem tensorMap_single_append (m : ℕ) (f g : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R))
    (a b : List ℤˣ) (ha : a.length = m) :
    tensorMap m f g (Finsupp.single (a ++ b) 1) =
      concat (f (Finsupp.single a 1)) (g (Finsupp.single b 1)) := by
  subst ha
  simp [tensorMap_single]

/-- The juxtaposition on a concatenation whose lower part is a combination of lists of length
`m`. -/
theorem tensorMap_concat (m : ℕ) (f g : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R))
    (x y : List ℤˣ →₀ R) :
    tensorMap m f g (concat (lengthProj m x) y) = concat (f (lengthProj m x)) (g y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single a c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | single b d =>
      by_cases ha : a.length = m
      · have h1 : Finsupp.single (a ++ b) (c * d) = (c * d) • Finsupp.single (a ++ b) (1 : R) := by
          simp
        have h2 : Finsupp.single a c = c • Finsupp.single a (1 : R) := by simp
        have h3 : Finsupp.single b d = d • Finsupp.single b (1 : R) := by simp
        rw [lengthProj_single_of_length m a c ha, concat_single_single, h1, map_smul,
          tensorMap_single_append m f g a b ha]
        conv_rhs => rw [h2, h3]
        simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm d c]
      · simp [lengthProj_single_of_ne m a c ha]

theorem IsTyped.tensorMap {m n m' n' : ℕ} {f g : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)}
    (hf : IsTyped m n f) (hg : IsTyped m' n' g) :
    IsTyped (m + m') (n + n') (tensorMap m f g) := by
  constructor
  · refine Finsupp.lhom_ext fun s c => ?_
    by_cases hs : s.length = m + m'
    · simp [lengthProj_single_of_length _ s c hs]
    · rw [LinearMap.comp_apply, lengthProj_single_of_ne _ s c hs, map_zero, tensorMap_single]
      by_cases h1 : (s.take m).length = m
      · have h2 : (s.drop m).length ≠ m' := by
          intro h2
          apply hs
          rw [← List.take_append_drop m s, List.length_append, h1, h2]
        rw [hg.apply_single_of_ne _ _ h2]
        simp
      · rw [hf.apply_single_of_ne _ _ h1]
        simp
  · refine Finsupp.lhom_ext fun s c => ?_
    rw [LinearMap.comp_apply, tensorMap_single, map_smul, ← hf.lengthProj_apply,
      ← hg.lengthProj_apply, lengthProj_concat]

/-- The juxtaposition of two projections is a projection. -/
theorem tensorMap_lengthProj (m m' : ℕ) :
    tensorMap m (lengthProj (R := R) m) (lengthProj m') = lengthProj (m + m') := by
  refine ((isTyped_lengthProj m).tensorMap (isTyped_lengthProj m')).ext
    (isTyped_lengthProj (m + m')) fun s hs => ?_
  have h1 : (s.take m).length = m := by simp [hs]
  have h2 : (s.drop m).length = m' := by simp [hs]
  rw [tensorMap_single, one_smul, lengthProj_single_of_length m _ _ h1,
    lengthProj_single_of_length m' _ _ h2, lengthProj_single_of_length _ _ _ hs,
    concat_single_single, List.take_append_drop, one_mul]

/-- The interchange law: a juxtaposition of composites is the composite of the
juxtapositions. -/
theorem tensorMap_comp {m n : ℕ} {f : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)} (hf : IsTyped m n f)
    (f' g g' : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) :
    tensorMap m (f' ∘ₗ f) (g' ∘ₗ g) = tensorMap n f' g' ∘ₗ tensorMap m f g := by
  refine Finsupp.lhom_ext fun s c => ?_
  rw [LinearMap.comp_apply, tensorMap_single, tensorMap_single, map_smul,
    ← hf.lengthProj_apply, tensorMap_concat, hf.lengthProj_apply]
  rfl

/-- Juxtaposition is associative. -/
theorem tensorMap_assoc (m m' : ℕ) (f g h : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) :
    tensorMap (m + m') (tensorMap m f g) h = tensorMap m f (tensorMap m' g h) := by
  refine Finsupp.lhom_ext fun s c => ?_
  have h1 : (s.take (m + m')).take m = s.take m := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_add_right m m')]
  have h2 : (s.take (m + m')).drop m = (s.drop m).take m' := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  have h3 : (s.drop m).drop m' = s.drop (m + m') := by
    rw [List.drop_drop]
  simp only [tensorMap_single, one_smul, h1, h2, h3, concat_assoc]

/-- No ends below an operator. -/
theorem tensorMap_zero_left (f : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)) :
    tensorMap 0 (lengthProj 0) f = f := by
  refine Finsupp.lhom_ext fun s c => ?_
  have h1 : Finsupp.single s c = c • Finsupp.single s (1 : R) := by simp
  rw [tensorMap_single, List.take_zero, List.drop_zero,
    lengthProj_single_of_length 0 [] 1 rfl, concat_single_nil_left, h1, map_smul]

/-- No ends above a typed operator. -/
theorem tensorMap_zero_right {m n : ℕ} {f : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R)}
    (hf : IsTyped m n f) : tensorMap m f (lengthProj 0) = f := by
  have h := hf.tensorMap (isTyped_lengthProj (R := R) 0)
  rw [Nat.add_zero, Nat.add_zero] at h
  refine h.ext hf fun s hs => ?_
  have h1 : s.take m = s := List.take_of_length_le hs.le
  have h2 : s.drop m = [] := List.drop_eq_nil_of_le hs.le
  rw [tensorMap_single, one_smul, h1, h2, lengthProj_single_of_length 0 [] 1 rfl,
    concat_single_nil_right]

/-! ### The operators of slices and of words -/

/-- A slice sends a list of signs to a combination of lists with the ends of the piece on the
left edge replaced by its ends on the right edge. -/
theorem lengthProj_sliceApply (w : Rˣ) (x : Slice) (s : List ℤˣ) :
    lengthProj (s.length - x.piece.source + x.piece.target) (x.apply (R := R) w s) =
      x.apply w s := by
  obtain ⟨k, p⟩ := x
  by_cases h : k + p.source ≤ s.length
  · obtain ⟨a, u, c, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source h
    rw [Slice.apply_append w k p a u c ha hu, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
    have hv' : v.length = p.target := (p.mem_outStates v).1 hv
    refine lengthProj_single_of_length _ _ _ ?_
    simp only [List.length_append, hu, hv']
    omega
  · rw [Slice.apply_of_length_lt w _ s (Nat.not_le.mp h), map_zero]

/-- The operator of a slice, on the lists of length `n`, goes to the lists of length
`n - source + target`. -/
theorem isTyped_sliceOp_comp_lengthProj (w : Rˣ) (x : Slice) (n : ℕ) :
    IsTyped n (n - x.piece.source + x.piece.target) (x.op (R := R) w ∘ₗ lengthProj n) := by
  refine isTyped_comp_lengthProj fun s hs => ?_
  rw [Slice.op_single, one_smul, ← hs, lengthProj_sliceApply]

/-- The operator of a slice kills the lists on which the slice does not fit. -/
theorem sliceOp_comp_lengthProj_of_lt (w : Rˣ) (x : Slice) (n : ℕ)
    (h : n < x.below + x.piece.source) : x.op (R := R) w ∘ₗ lengthProj n = 0 := by
  refine Finsupp.lhom_ext fun s c => ?_
  by_cases hs : s.length = n
  · rw [LinearMap.comp_apply, lengthProj_single_of_length n s c hs, Slice.op_single,
      Slice.apply_of_length_lt w x s (hs ▸ h), smul_zero, LinearMap.zero_apply]
  · rw [LinearMap.comp_apply, lengthProj_single_of_ne n s c hs, map_zero, LinearMap.zero_apply]

/-- The operator of a word of slices, on the lists of length `n`, goes to the lists of length
`n + shift W`. -/
theorem isTyped_op_comp_lengthProj (w : Rˣ) (W : List Slice) (n n' : ℕ)
    (h : (n' : ℤ) = n + shift W) : IsTyped n n' (op (R := R) w W ∘ₗ lengthProj n) := by
  induction W generalizing n with
  | nil =>
    obtain rfl : n' = n := by simpa using h
    simpa using isTyped_lengthProj (R := R) n'
  | cons x W ih =>
    by_cases hx : x.below + x.piece.source ≤ n
    · have h1 := isTyped_sliceOp_comp_lengthProj (R := R) w x n
      have h2 := ih (n - x.piece.source + x.piece.target) (by
        rw [shift_cons] at h
        have : x.piece.source ≤ n := le_trans (Nat.le_add_left _ _) hx
        push_cast [Nat.cast_sub this]
        omega)
      have h3 : op (R := R) w (x :: W) ∘ₗ lengthProj n =
          (op w W ∘ₗ lengthProj (n - x.piece.source + x.piece.target)) ∘ₗ
            (x.op w ∘ₗ lengthProj n) := by
        rw [op_cons, LinearMap.comp_assoc, LinearMap.comp_assoc]
        congr 1
        exact h1.2.symm
      rw [h3]
      exact h1.comp h2
    · have h3 : op (R := R) w (x :: W) ∘ₗ lengthProj n = 0 := by
        rw [op_cons, LinearMap.comp_assoc,
          sliceOp_comp_lengthProj_of_lt w x n (Nat.not_le.mp hx), LinearMap.comp_zero]
      rw [h3]
      exact IsTyped.zero

/-- A slice is its piece between through strands: the operator of the slice `⟨k, p⟩` on the
lists with `j` more ends than the slice needs is the juxtaposition of `k` through strands, the
piece, and `j` through strands. -/
theorem sliceOp_comp_lengthProj (w : Rˣ) (k j : ℕ) (p : Piece) :
    Slice.op (R := R) w ⟨k, p⟩ ∘ₗ lengthProj (k + (p.source + j)) =
      tensorMap k (lengthProj k)
        (tensorMap p.source (Slice.op w ⟨0, p⟩ ∘ₗ lengthProj p.source) (lengthProj j)) := by
  have hL := isTyped_sliceOp_comp_lengthProj (R := R) w ⟨k, p⟩ (k + (p.source + j))
  have hR := (isTyped_lengthProj (R := R) k).tensorMap
    ((isTyped_sliceOp_comp_lengthProj (R := R) w ⟨0, p⟩ p.source).tensorMap
      (isTyped_lengthProj (R := R) j))
  have e : k + (p.source + j) - p.source + p.target = k + (p.source - p.source + p.target + j) := by
    omega
  simp only at hL hR
  rw [e] at hL
  refine hL.ext hR fun s hs => ?_
  obtain ⟨a, u, c, rfl, ha, hu⟩ := exists_eq_append_of_le s k p.source (by omega)
  have hc : c.length = j := by
    simp only [List.length_append, ha, hu] at hs
    omega
  have h0 : Slice.apply (R := R) w ⟨0, p⟩ u =
      (p.outStates.map fun v => Finsupp.single v (p.weight w u v)).sum := by
    have := Slice.apply_append (R := R) w 0 p [] u [] rfl hu
    simpa using this
  have hflip : ∀ y : List ℤˣ →₀ R,
      concat y (Finsupp.single c 1) = concat.flip (Finsupp.single c 1) y := fun _ => rfl
  rw [LinearMap.comp_apply, lengthProj_single_of_length _ _ _ hs, Slice.op_single, one_smul,
    Slice.apply_append w k p a u c ha hu, List.append_assoc,
    tensorMap_single_append _ _ _ a (u ++ c) ha, lengthProj_single_of_length k a 1 ha,
    tensorMap_single_append _ _ _ u c hu, lengthProj_single_of_length j c 1 hc,
    LinearMap.comp_apply, lengthProj_single_of_length _ u 1 hu, Slice.op_single, one_smul, h0,
    hflip, map_list_sum, map_list_sum]
  simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
  simp

end Biangle

end Skein
