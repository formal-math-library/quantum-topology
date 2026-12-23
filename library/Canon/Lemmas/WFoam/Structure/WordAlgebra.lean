import Canon.Lemmas.WFoam.Structure.StrandWords

/-!
# The relations of arrow diagrams in the algebra of tuples of strand words

The class map extends linearly to the monoid algebra of tuples of words on `n` strands. With
`head i a` and `tail i a` for an end of the arrow `a` standing alone on strand `i`, the
relations TC, RI and 4T of `𝒜ˢʷ(↑ₙ)` become identities for the class of products in this
algebra, linear in the surroundings.

## Main results

* `WFoamB.StrandWords.cls`: the class map on the algebra of tuples of words.
* `WFoamB.StrandWords.cls_tc`, `cls_ri`, `cls_fourT`, `cls_fourT'`: the relations.
-/

namespace WFoamB

namespace StrandWords

variable {n : ℕ} (K : Type*) [Field K]

/-- The algebra of formal combinations of tuples of words on `n` strands. -/
abbrev WordAlg (n : ℕ) : Type _ := MonoidAlgebra K (Words n)

/-- The class of a combination of tuples of words, linear in it. -/
noncomputable def cls : WordAlg K n →ₗ[K] ArrowAlgebra K n :=
  Finsupp.linearCombination K (wordClass K) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem cls_single (w : Words n) (c : K) :
    cls K (MonoidAlgebra.single w c) = c • wordClass K w := by
  unfold cls
  rw [LinearMap.comp_apply]
  exact Finsupp.linearCombination_single K c w

/-- The end `x` standing alone on strand `i`. -/
def point (i : Fin n) (x : Letter) : Words n := Pi.mulSingle i (FreeMonoid.of x)

/-- The head of the arrow `a` standing alone on strand `i`. -/
noncomputable def head (i : Fin n) (a : ℕ) : WordAlg K n :=
  MonoidAlgebra.single (point i (Sum.inr a)) 1

/-- The tail of the arrow `a` standing alone on strand `i`. -/
noncomputable def tail (i : Fin n) (a : ℕ) : WordAlg K n :=
  MonoidAlgebra.single (point i (Sum.inl a)) 1

/-- The tail and the head standing alone on different strands commute. -/
theorem commute_point {i j : Fin n} (h : i ≠ j) (x y : Letter) :
    Commute (point i x) (point j y) :=
  Pi.mulSingle_commute (f := fun _ => FreeMonoid Letter) h (FreeMonoid.of x) (FreeMonoid.of y)

theorem letters_point (i : Fin n) (x : Letter) : letters (point i x) = [x] := by
  have hl : ∀ k, toLists (point i x) k = if k = i then [x] else [] := by
    intro k
    unfold toLists point
    by_cases hk : k = i
    · subst hk
      rw [Pi.mulSingle_eq_same, if_pos rfl]
      rfl
    · rw [Pi.mulSingle_eq_of_ne hk, if_neg hk]
      rfl
  have h : ∀ L : List (Fin n), L.Nodup →
      L.flatMap (toLists (point i x)) = if i ∈ L then [x] else [] := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons k L ih =>
      intro hL
      rw [List.flatMap_cons, hl, ih (List.nodup_cons.1 hL).2]
      by_cases hk : k = i
      · subst hk
        simp [(List.nodup_cons.1 hL).1]
      · simp [hk, Ne.symm hk]
  exact (h _ (List.nodup_finRange n)).trans (if_pos (List.mem_finRange i))

/-- Moving an end next to another one, as an endomorphism of the monoid of tuples of words. -/
def moveHom (m m' : Letter) (below : Bool) : Words n →* Words n where
  toFun := moveTuple m m' below
  map_one' := funext fun _ => rfl
  map_mul' w w' := funext fun i => by
    change FreeMonoid.ofList ((toLists w i ++ toLists w' i).flatMap _) = _
    rw [List.flatMap_append, FreeMonoid.ofList_append]
    rfl

theorem moveHom_of_not_mem {m m' : Letter} (below : Bool) {w : Words n}
    (hm : m ∉ letters w) (hm' : m' ∉ letters w) : moveHom m m' below w = w := by
  funext i
  change FreeMonoid.ofList ((toLists w i).flatMap (ArrowWord.move m m' below)) = w i
  have h : (toLists w i).flatMap (ArrowWord.move m m' below) = toLists w i := by
    conv_rhs => rw [← List.flatMap_singleton' (toLists w i)]
    refine List.flatMap_congr fun e he => ?_
    unfold ArrowWord.move
    rw [if_neg, if_neg]
    · rintro rfl
      exact hm' (mem_letters_of_mem he)
    · rintro rfl
      exact hm (mem_letters_of_mem he)
  rw [h]
  rfl

theorem moveHom_point (i : Fin n) {m m' : Letter} (below : Bool) (x : Letter) :
    moveHom m m' below (point i x) =
      Pi.mulSingle i (FreeMonoid.ofList (ArrowWord.move m m' below x)) := by
  funext k
  change FreeMonoid.ofList ((toLists (point i x) k).flatMap (ArrowWord.move m m' below)) = _
  unfold toLists point
  by_cases hk : k = i
  · subst hk
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, FreeMonoid.toList_of, List.flatMap_singleton]
  · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk]
    rfl

theorem moveHom_point_self (i : Fin n) (m m' : Letter) (below : Bool) :
    moveHom m m' below (point i m) = 1 := by
  rw [moveHom_point, ArrowWord.move, if_pos rfl]
  exact Pi.mulSingle_one i

theorem moveHom_point_target (i : Fin n) {m m' : Letter} (h : m ≠ m') (below : Bool) :
    moveHom m m' below (point i m') =
      if below then point i m * point i m' else point i m' * point i m := by
  rw [moveHom_point, ArrowWord.move, if_neg h.symm, if_pos rfl]
  unfold point
  cases below <;> simp only [if_true, Bool.false_eq_true, if_false, ← Pi.mulSingle_mul] <;> rfl

theorem moveHom_point_other (i : Fin n) {m m' x : Letter} (below : Bool) (h : x ≠ m)
    (h' : x ≠ m') : moveHom m m' below (point i x) = point i x :=
  moveHom_of_not_mem below (by simpa [letters_point] using h.symm)
    (by simpa [letters_point] using h'.symm)

theorem complete_iff_of_letters_perm {w w' : Words n} {l : List Letter}
    (h : (letters w).Perm l) (h' : (letters w').Perm l) : Complete w ↔ Complete w' :=
  complete_iff_of_perm (h.trans h'.symm)

theorem letters_five (p q r : Words n) (i j k : Fin n) (x y z : Letter) :
    (letters (p * (point i x * point j y) * q * point k z * r)).Perm
      (x :: y :: z :: (letters p ++ letters q ++ letters r)) := by
  rw [← Multiset.coe_eq_coe]
  simp only [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_point,
    ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
  abel

theorem letters_five' (p q r : Words n) (i j k : Fin n) (x y z : Letter) :
    (letters (p * point i z * q * (point j x * point k y) * r)).Perm
      (x :: y :: z :: (letters p ++ letters q ++ letters r)) := by
  rw [← Multiset.coe_eq_coe]
  simp only [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_point,
    ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
  abel

theorem letters_four (p q : Words n) (i j : Fin n) (x y : Letter) :
    (letters (p * (point i x * point j y) * q)).Perm (x :: y :: (letters p ++ letters q)) := by
  rw [← Multiset.coe_eq_coe]
  simp only [Multiset.coe_eq_coe.2 (letters_mul_perm _ _), ← Multiset.coe_add, letters_point,
    ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
  abel

/-- TC for tuples of words. -/
theorem wordClass_comm_tails (p q : Words n) (i : Fin n) (a b : ℕ) :
    wordClass K (p * (point i (Sum.inl a) * point i (Sum.inl b)) * q) =
      wordClass K (p * (point i (Sum.inl b) * point i (Sum.inl a)) * q) := by
  by_cases hab : a = b
  · rw [hab]
  set wA := p * (point i (Sum.inl a) * point i (Sum.inl b)) * q
  have hA := letters_four p q i i (Sum.inl a) (Sum.inl b)
  have hB := (letters_four p q i i (Sum.inl b) (Sum.inl a)).trans (List.Perm.swap _ _ _)
  by_cases hc : Complete wA
  swap
  · rw [wordClass_of_not_complete K hc,
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA hB).2 h)]
  have hn := hA.nodup_iff.1 hc.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨-, hap, haq⟩, ⟨hbp, hbq⟩, -⟩ := hn
  have h := wordClass_tc K hc hab (hA.mem_iff.2 (by simp)) (hA.mem_iff.2 (by simp))
  have hm : ∀ below, moveTuple (Sum.inl a) (Sum.inl b) below wA =
      p * (if below then point i (Sum.inl a) * point i (Sum.inl b)
        else point i (Sum.inl b) * point i (Sum.inl a)) * q := by
    intro below
    change moveHom (Sum.inl a) (Sum.inl b) below wA = _
    simp only [wA, map_mul, moveHom_of_not_mem below hap hbp, moveHom_of_not_mem below haq hbq,
      moveHom_point_self, moveHom_point_target i (m := Sum.inl a) (m' := Sum.inl b)
        (by simpa using hab), one_mul]
  rw [hm, hm] at h
  exact h

/-- RI for tuples of words. -/
theorem wordClass_comm_short (p q : Words n) (i : Fin n) (a : ℕ) :
    wordClass K (p * (point i (Sum.inr a) * point i (Sum.inl a)) * q) =
      wordClass K (p * (point i (Sum.inl a) * point i (Sum.inr a)) * q) := by
  set wA := p * (point i (Sum.inr a) * point i (Sum.inl a)) * q
  have hA := letters_four p q i i (Sum.inr a) (Sum.inl a)
  have hB := (letters_four p q i i (Sum.inl a) (Sum.inr a)).trans (List.Perm.swap _ _ _)
  by_cases hc : Complete wA
  swap
  · rw [wordClass_of_not_complete K hc,
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA hB).2 h)]
  have hn := hA.nodup_iff.1 hc.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨-, hap, haq⟩, ⟨hbp, hbq⟩, -⟩ := hn
  have h := wordClass_ri K hc (hA.mem_iff.2 (by simp) : Sum.inl a ∈ letters wA)
  have hm : ∀ below, moveTuple (Sum.inr a) (Sum.inl a) below wA =
      p * (if below then point i (Sum.inr a) * point i (Sum.inl a)
        else point i (Sum.inl a) * point i (Sum.inr a)) * q := by
    intro below
    change moveHom (Sum.inr a) (Sum.inl a) below wA = _
    simp only [wA, map_mul, moveHom_of_not_mem below hap hbp, moveHom_of_not_mem below haq hbq,
      moveHom_point_self, moveHom_point_target i (m := Sum.inr a) (m' := Sum.inl a) (by simp),
      one_mul]
  rw [hm, hm] at h
  exact h

/-- 4T for tuples of words, the tail of `b` below its head. -/
theorem wordClass_fourT_words (p q r : Words n) (i j : Fin n) {a b : ℕ} (hab : a ≠ b) :
    (wordClass K (p * (point i (Sum.inr a) * point i (Sum.inl b)) * q * point j (Sum.inr b) * r) -
        wordClass K
          (p * (point i (Sum.inl b) * point i (Sum.inr a)) * q * point j (Sum.inr b) * r)) +
      (wordClass K (p * point i (Sum.inl b) * q * (point j (Sum.inr a) * point j (Sum.inr b)) * r) -
        wordClass K
          (p * point i (Sum.inl b) * q * (point j (Sum.inr b) * point j (Sum.inr a)) * r)) = 0 := by
  set wA := p * (point i (Sum.inr a) * point i (Sum.inl b)) * q * point j (Sum.inr b) * r
  have hA := letters_five p q r i i j (Sum.inr a) (Sum.inl b) (Sum.inr b)
  by_cases hc : Complete wA
  swap
  · rw [wordClass_of_not_complete K hc,
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA
        ((letters_five p q r i i j (Sum.inl b) (Sum.inr a) (Sum.inr b)).trans
          (List.Perm.swap _ _ _))).2 h),
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA
        ((letters_five' p q r i j j (Sum.inr a) (Sum.inr b) (Sum.inl b)).trans
          ((List.Perm.swap _ _ _).cons _))).2 h),
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA
        (((letters_five' p q r i j j (Sum.inr b) (Sum.inr a) (Sum.inl b)).trans
          (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).cons _))).2 h)]
    simp
  have hn := hA.nodup_iff.1 hc.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨-, -, ⟨ap, aq⟩, ar⟩, ⟨-, ⟨tp, tq⟩, tr⟩, ⟨⟨bp, bq⟩, br⟩, -⟩ := hn
  have h := wordClass_fourT K hc hab ((hc.2 a).2 (hA.mem_iff.2 (by simp)))
    (hA.mem_iff.2 (by simp))
  have hm1 : ∀ below, moveTuple (Sum.inr a) (Sum.inl b) below wA =
      p * (if below then point i (Sum.inr a) * point i (Sum.inl b)
        else point i (Sum.inl b) * point i (Sum.inr a)) * q * point j (Sum.inr b) * r := by
    intro below
    change moveHom (Sum.inr a) (Sum.inl b) below wA = _
    simp only [wA, map_mul, moveHom_of_not_mem below ap tp, moveHom_of_not_mem below aq tq,
      moveHom_of_not_mem below ar tr, moveHom_point_self,
      moveHom_point_target i (m := Sum.inr a) (m' := Sum.inl b) (by simp),
      moveHom_point_other j below (x := Sum.inr b) (m := Sum.inr a) (m' := Sum.inl b)
        (by simpa using hab.symm) (by simp), one_mul]
  have hm2 : ∀ below, moveTuple (Sum.inr a) (Sum.inr b) below wA =
      p * point i (Sum.inl b) * q * (if below then point j (Sum.inr a) * point j (Sum.inr b)
        else point j (Sum.inr b) * point j (Sum.inr a)) * r := by
    intro below
    change moveHom (Sum.inr a) (Sum.inr b) below wA = _
    simp only [wA, map_mul, moveHom_of_not_mem below ap bp, moveHom_of_not_mem below aq bq,
      moveHom_of_not_mem below ar br, moveHom_point_self,
      moveHom_point_target j (m := Sum.inr a) (m' := Sum.inr b) (by simpa using hab),
      moveHom_point_other i below (x := Sum.inl b) (m := Sum.inr a) (m' := Sum.inr b)
        (by simp) (by simp), one_mul]
  rw [hm1, hm1, hm2, hm2] at h
  exact h

/-- 4T for tuples of words, the head of `b` below its tail. -/
theorem wordClass_fourT_words' (p q r : Words n) (i j : Fin n) {a b : ℕ} (hab : a ≠ b) :
    (wordClass K (p * point j (Sum.inr b) * q * (point i (Sum.inr a) * point i (Sum.inl b)) * r) -
        wordClass K
          (p * point j (Sum.inr b) * q * (point i (Sum.inl b) * point i (Sum.inr a)) * r)) +
      (wordClass K (p * (point j (Sum.inr a) * point j (Sum.inr b)) * q * point i (Sum.inl b) * r) -
        wordClass K
          (p * (point j (Sum.inr b) * point j (Sum.inr a)) * q * point i (Sum.inl b) * r)) = 0 := by
  set wA := p * point j (Sum.inr b) * q * (point i (Sum.inr a) * point i (Sum.inl b)) * r
  have hA := letters_five' p q r j i i (Sum.inr a) (Sum.inl b) (Sum.inr b)
  by_cases hc : Complete wA
  swap
  · rw [wordClass_of_not_complete K hc,
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA
        ((letters_five' p q r j i i (Sum.inl b) (Sum.inr a) (Sum.inr b)).trans
          (List.Perm.swap _ _ _))).2 h),
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA
        ((letters_five p q r j j i (Sum.inr a) (Sum.inr b) (Sum.inl b)).trans
          ((List.Perm.swap _ _ _).cons _))).2 h),
      wordClass_of_not_complete K fun h => hc ((complete_iff_of_letters_perm hA
        (((letters_five p q r j j i (Sum.inr b) (Sum.inr a) (Sum.inl b)).trans
          (List.Perm.swap _ _ _)).trans ((List.Perm.swap _ _ _).cons _))).2 h)]
    simp
  have hn := hA.nodup_iff.1 hc.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hn
  obtain ⟨⟨-, -, ⟨ap, aq⟩, ar⟩, ⟨-, ⟨tp, tq⟩, tr⟩, ⟨⟨bp, bq⟩, br⟩, -⟩ := hn
  have h := wordClass_fourT K hc hab ((hc.2 a).2 (hA.mem_iff.2 (by simp)))
    (hA.mem_iff.2 (by simp))
  have hm1 : ∀ below, moveTuple (Sum.inr a) (Sum.inl b) below wA =
      p * point j (Sum.inr b) * q * (if below then point i (Sum.inr a) * point i (Sum.inl b)
        else point i (Sum.inl b) * point i (Sum.inr a)) * r := by
    intro below
    change moveHom (Sum.inr a) (Sum.inl b) below wA = _
    simp only [wA, map_mul, moveHom_of_not_mem below ap tp, moveHom_of_not_mem below aq tq,
      moveHom_of_not_mem below ar tr, moveHom_point_self,
      moveHom_point_target i (m := Sum.inr a) (m' := Sum.inl b) (by simp),
      moveHom_point_other j below (x := Sum.inr b) (m := Sum.inr a) (m' := Sum.inl b)
        (by simpa using hab.symm) (by simp), one_mul]
  have hm2 : ∀ below, moveTuple (Sum.inr a) (Sum.inr b) below wA =
      p * (if below then point j (Sum.inr a) * point j (Sum.inr b)
        else point j (Sum.inr b) * point j (Sum.inr a)) * q * point i (Sum.inl b) * r := by
    intro below
    change moveHom (Sum.inr a) (Sum.inr b) below wA = _
    simp only [wA, map_mul, moveHom_of_not_mem below ap bp, moveHom_of_not_mem below aq bq,
      moveHom_of_not_mem below ar br, moveHom_point_self,
      moveHom_point_target j (m := Sum.inr a) (m' := Sum.inr b) (by simpa using hab),
      moveHom_point_other i below (x := Sum.inl b) (m := Sum.inr a) (m' := Sum.inr b)
        (by simp) (by simp), one_mul]
  rw [hm1, hm1, hm2, hm2] at h
  exact h

/-! ### Linear surroundings -/

variable {K}

/-- An identity for the classes of products with monomials as surroundings extends to all
surroundings. -/
theorem cls_sandwich {x : WordAlg K n}
    (h : ∀ p q : Words n,
      cls K (MonoidAlgebra.single p 1 * x * MonoidAlgebra.single q 1) = 0)
    (P Q : WordAlg K n) : cls K (P * x * Q) = 0 := by
  induction P using MonoidAlgebra.induction_linear with
  | zero => simp
  | add P P' hP hP' => rw [add_mul, add_mul, map_add, hP, hP', add_zero]
  | single p c =>
    induction Q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add Q Q' hQ hQ' => rw [mul_add, map_add, hQ, hQ', add_zero]
    | single q d =>
      have e1 : MonoidAlgebra.single p c = c • (MonoidAlgebra.single p 1 : WordAlg K n) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      have e2 : MonoidAlgebra.single q d = d • (MonoidAlgebra.single q 1 : WordAlg K n) := by
        rw [MonoidAlgebra.smul_single', mul_one]
      rw [e1, e2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h, smul_zero,
        smul_zero]

/-- TC: two tails on one strand commute. -/
theorem cls_tc (P Q : WordAlg K n) (i : Fin n) (a b : ℕ) :
    cls K (P * (tail K i a * tail K i b - tail K i b * tail K i a) * Q) = 0 := by
  refine cls_sandwich (fun p q => ?_) P Q
  simp only [tail, mul_sub, sub_mul, MonoidAlgebra.single_mul_single, mul_one, map_sub, cls_single,
    one_smul]
  exact sub_eq_zero.2 (wordClass_comm_tails K p q i a b)

/-- RI: the head of an arrow commutes with its own tail on one strand. -/
theorem cls_ri (P Q : WordAlg K n) (i : Fin n) (a : ℕ) :
    cls K (P * (head K i a * tail K i a - tail K i a * head K i a) * Q) = 0 := by
  refine cls_sandwich (fun p q => ?_) P Q
  simp only [head, tail, mul_sub, sub_mul, MonoidAlgebra.single_mul_single, mul_one, map_sub,
    cls_single, one_smul]
  exact sub_eq_zero.2 (wordClass_comm_short K p q i a)

/-- 4T: the commutator of the head of `a` with the tail of `b`, the head of `b` standing above,
and the commutator of the head of `a` with the head of `b` add up to zero. -/
theorem cls_fourT (P Q R : WordAlg K n) (i j : Fin n) {a b : ℕ} (hab : a ≠ b) :
    cls K (P * (head K i a * tail K i b - tail K i b * head K i a) * Q * head K j b * R) +
      cls K (P * tail K i b * Q * (head K j a * head K j b - head K j b * head K j a) * R) = 0 := by
  induction Q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add Q Q' hQ hQ' =>
    simp only [mul_add, add_mul, map_add]
    rw [add_add_add_comm, hQ, hQ', add_zero]
  | single q c =>
    rw [← map_add]
    have e : P * (head K i a * tail K i b - tail K i b * head K i a) * MonoidAlgebra.single q c *
        head K j b * R + P * tail K i b * MonoidAlgebra.single q c *
          (head K j a * head K j b - head K j b * head K j a) * R =
        P * ((head K i a * tail K i b - tail K i b * head K i a) * MonoidAlgebra.single q c *
          head K j b + tail K i b * MonoidAlgebra.single q c *
            (head K j a * head K j b - head K j b * head K j a)) * R := by
      simp only [mul_add, add_mul, mul_assoc]
    rw [e]
    refine cls_sandwich (fun p r => ?_) P R
    simp only [head, tail, mul_sub, sub_mul, mul_add, add_mul, MonoidAlgebra.single_mul_single,
      mul_one, one_mul, map_sub, map_add, cls_single]
    have h := congrArg (c • ·) (wordClass_fourT_words K p q r i j hab)
    simp only [smul_add, smul_sub, smul_zero, mul_assoc] at h ⊢
    exact h

/-- 4T with the head of `b` standing below. -/
theorem cls_fourT' (P Q R : WordAlg K n) (i j : Fin n) {a b : ℕ} (hab : a ≠ b) :
    cls K (P * head K j b * Q * (head K i a * tail K i b - tail K i b * head K i a) * R) +
      cls K (P * (head K j a * head K j b - head K j b * head K j a) * Q * tail K i b * R) = 0 := by
  induction Q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add Q Q' hQ hQ' =>
    simp only [mul_add, add_mul, map_add]
    rw [add_add_add_comm, hQ, hQ', add_zero]
  | single q c =>
    rw [← map_add]
    have e : P * head K j b * MonoidAlgebra.single q c *
        (head K i a * tail K i b - tail K i b * head K i a) * R +
          P * (head K j a * head K j b - head K j b * head K j a) * MonoidAlgebra.single q c *
            tail K i b * R =
        P * (head K j b * MonoidAlgebra.single q c *
          (head K i a * tail K i b - tail K i b * head K i a) +
            (head K j a * head K j b - head K j b * head K j a) * MonoidAlgebra.single q c *
              tail K i b) * R := by
      simp only [mul_add, add_mul, mul_assoc]
    rw [e]
    refine cls_sandwich (fun p r => ?_) P R
    simp only [head, tail, mul_sub, sub_mul, mul_add, add_mul, MonoidAlgebra.single_mul_single,
      mul_one, one_mul, map_sub, map_add, cls_single]
    have h := congrArg (c • ·) (wordClass_fourT_words' K p q r i j hab)
    simp only [smul_add, smul_sub, smul_zero, mul_assoc] at h ⊢
    exact h

end StrandWords

end WFoamB
