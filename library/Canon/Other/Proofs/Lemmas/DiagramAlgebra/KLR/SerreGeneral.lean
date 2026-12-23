import Canon.Other.Proofs.Lemmas.Category.SerreChain
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.ColourBlocks
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairExchange
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.SingleObj

/-!
# The split complex of the quantum Serre relation

Let `i ≠ j` with `a i j = -d`, and let `E a` be the idempotent of `i^(a) j i^(d + 1 - a)`. The
strand of colour `j` crossing `d + 1` strands of colour `i` is a `Canon.SerreChain` in the category
of colour sequences of `R(ν)`: crossing twice is `Q i j`, monic of degree `d` in the dot of `i`
after division by its top coefficient. So there are maps `U`, `V` between neighbouring `E a` with
`U * U = 0` and `U * V + V * U = E a`.

## Main statements

* `Canon.KLR.exists_serreSplitting`: the idempotents and maps, with their degrees.
-/

noncomputable section

open CategoryTheory Idempotents Finset

namespace Canon.KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ν : I →₀ ℕ}

section seqHom

/-- A colour sequence as an object: the image of its idempotent on the algebra. -/
def seqObj (s : Seq ν) : Karoubi (SingleObj (KLRAlgebra P ν)) :=
  ⟨SingleObj.star _, e P s, e_mul_self P s⟩

variable {P} {s t r : Seq ν}

/-- The element of the algebra underlying a morphism between colour sequences. -/
def seqVal : (seqObj P s ⟶ seqObj P t) →+ KLRAlgebra P ν := Karoubi.inclusionHom _ _

lemma seqVal_injective {z w : seqObj P s ⟶ seqObj P t} (h : seqVal z = seqVal w) :
    z = w := Karoubi.hom_ext _ _ h

lemma seqVal_comp (z : seqObj P s ⟶ seqObj P t) (w : seqObj P t ⟶ seqObj P r) :
    seqVal (z ≫ w) = seqVal w * seqVal z := rfl

lemma seqVal_mul (z w : End (seqObj P s)) :
    seqVal (z * w : End (seqObj P s)) = seqVal z * seqVal w := rfl

lemma seqVal_one : seqVal (1 : End (seqObj P s)) = e P s := rfl

lemma e_mul_seqVal (z : seqObj P s ⟶ seqObj P t) : e P t * seqVal z = seqVal z :=
  Karoubi.comp_p z

variable (P s t) in
/-- The morphism cut out of an element of the algebra. -/
def seqHom (u : KLRAlgebra P ν) : seqObj P s ⟶ seqObj P t :=
  ⟨e P t * u * e P s, show e P t * (e P t * u * e P s) * e P s = e P t * u * e P s by
    simp only [mul_assoc, e_mul_self]; rw [← mul_assoc (e P t), e_mul_self]⟩

/-- A morphism is given by an element that carries the one idempotent to the other. -/
def IsSeqWord (z : seqObj P s ⟶ seqObj P t) (u : KLRAlgebra P ν) : Prop :=
  seqVal z = u * e P s ∧ SemiconjBy u (e P s) (e P t)

lemma isSeqWord_seqHom {u : KLRAlgebra P ν} (h : SemiconjBy u (e P s) (e P t)) :
    IsSeqWord (seqHom P s t u) u := by
  refine ⟨?_, h⟩
  show e P t * u * e P s = u * e P s
  rw [← h.eq, mul_assoc, e_mul_self]

namespace IsSeqWord

variable {z z' : seqObj P s ⟶ seqObj P t} {w : seqObj P t ⟶ seqObj P r}
  {u u' v : KLRAlgebra P ν}

lemma congr (h : IsSeqWord z u) (h' : IsSeqWord z' u') (hu : u * e P s = u' * e P s) : z = z' :=
  seqVal_injective (by rw [h.1, h'.1, hu])

lemma comp (h : IsSeqWord z u) (h' : IsSeqWord w v) : IsSeqWord (z ≫ w) (v * u) := by
  refine ⟨?_, h'.2.mul_left h.2⟩
  rw [seqVal_comp, h.1, h'.1, mul_assoc, ← mul_assoc (e P t), ← h.2.eq, mul_assoc u,
    e_mul_self, mul_assoc]

lemma sub (h : IsSeqWord z u) (h' : IsSeqWord z' u') : IsSeqWord (z - z') (u - u') :=
  ⟨by rw [map_sub, h.1, h'.1, sub_mul], h.2.sub_left h'.2⟩

lemma zsmul (h : IsSeqWord z u) (n : ℤ) : IsSeqWord (n • z) (n • u) := by
  refine ⟨by rw [map_zsmul, h.1, smul_mul_assoc], ?_⟩
  show n • u * e P s = e P t * n • u
  rw [smul_mul_assoc, h.2.eq, mul_smul_comm]

protected lemma zero : IsSeqWord (0 : seqObj P s ⟶ seqObj P t) 0 :=
  ⟨by rw [map_zero, zero_mul], SemiconjBy.zero_left _ _⟩

lemma add (h : IsSeqWord z u) (h' : IsSeqWord z' u') : IsSeqWord (z + z') (u + u') :=
  ⟨by rw [map_add, h.1, h'.1, add_mul], h.2.add_left h'.2⟩

lemma sum {ι : Type*} {A : Finset ι} {z : ι → (seqObj P s ⟶ seqObj P t)}
    {u : ι → KLRAlgebra P ν} (h : ∀ n ∈ A, IsSeqWord (z n) (u n)) :
    IsSeqWord (∑ n ∈ A, z n) (∑ n ∈ A, u n) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using IsSeqWord.zero
  | insert n A hn ih =>
    rw [sum_insert hn, sum_insert hn]
    exact (h n (mem_insert_self n A)).add (ih fun m hm => h m (mem_insert_of_mem hm))

protected lemma one : IsSeqWord (1 : End (seqObj P s)) 1 :=
  ⟨seqVal_one.trans (one_mul _).symm, SemiconjBy.one_left _⟩

lemma mul {z z' : End (seqObj P s)} (h : IsSeqWord z u) (h' : IsSeqWord z' u') :
    IsSeqWord (z * z' : End (seqObj P s)) (u * u') :=
  h'.comp h

lemma pow {z : End (seqObj P s)} (h : IsSeqWord z u) :
    ∀ n : ℕ, IsSeqWord (z ^ n : End (seqObj P s)) (u ^ n)
  | 0 => by simpa only [pow_zero] using IsSeqWord.one
  | n + 1 => by simpa only [pow_succ] using (h.pow n).mul h

lemma commute {z z' : End (seqObj P s)} (h : IsSeqWord z u) (h' : IsSeqWord z' u')
    (hu : Commute u u') : Commute z z' :=
  (h.mul h').congr (h'.mul h) (by rw [hu.eq])

lemma longestWord {T : ℕ → End (seqObj P s)} {f : ℕ → KLRAlgebra P ν} {n : ℕ}
    (h : ∀ p, p + 1 < n → IsSeqWord (T p) (f p)) :
    IsSeqWord (Canon.longestWord T n : End (seqObj P s)) (Canon.longestWord f n) := by
  refine ⟨?_, semiconjBy_longestWord (fun p hp => (h p hp).2.symm) |>.symm⟩
  have := map_longestWord_mul (A := End (seqObj P s)) (f := T) (u := f) seqVal (fun p hp z => by
    rw [seqVal_mul, (h p hp).1, mul_assoc, e_mul_seqVal]) 1
  rwa [mul_one, seqVal_one] at this

lemma staircase {X : ℕ → End (seqObj P s)} {f : ℕ → KLRAlgebra P ν} {n : ℕ}
    (h : ∀ p < n, IsSeqWord (X p) (f p)) :
    IsSeqWord (Canon.staircase X n : End (seqObj P s)) (Canon.staircase f n) := by
  refine ⟨?_, semiconjBy_staircase (fun p hp => (h p (by omega)).2.symm) |>.symm⟩
  have := map_staircase_mul (A := End (seqObj P s)) (f := X) (u := f) seqVal (fun p hp z => by
    rw [seqVal_mul, (h p hp).1, mul_assoc, e_mul_seqVal]) 1
  rwa [mul_one, seqVal_one] at this

end IsSeqWord

/-- The crossings and dots of a block of strands satisfy the nilHecke relations. -/
lemma nilHeckeRelations_block {i : I} {c b : ℕ} (hs : s.IsBlock i c b)
    {T X : ℕ → End (seqObj P s)} (hT : ∀ p, p + 1 < b → IsSeqWord (T p) (tau P ν (c + p)))
    (hX : ∀ p < b, IsSeqWord (X p) (x P ν (c + p))) : NilHeckeRelations b T X := by
  classical
  have hdec : ∀ p n, p + n ≤ b → ∃ l₁ l₂ : List I, c + p = l₁.length ∧
      s.1 = l₁ ++ (List.replicate n i ++ l₂) := fun p n h => by
    obtain ⟨l₁, l₂, hl, h'⟩ := hs.sub (c' := c + p) (m' := n) (by omega) (by omega)
    exact ⟨l₁, l₂, hl.symm, h'⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p q h hq => ?_, fun p q hp hq => ?_,
    fun p q hp hq h h' => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨l₁, l₂, hl, h⟩ := hdec p 2 (by omega)
    exact ((hT p hp).mul (hT p hp)).congr IsSeqWord.zero
      (by rw [tau_sq P h hl, P.Q_self, evalPair_zero])
  · obtain ⟨l₁, l₂, hl, h⟩ := hdec p 3 (by omega)
    refine (((hT p (by omega)).mul (hT (p + 1) (by omega))).mul (hT p (by omega))).congr
      (((hT (p + 1) (by omega)).mul (hT p (by omega))).mul (hT (p + 1) (by omega))) ?_
    have := braid P h hl
    rw [if_pos rfl, P.Q_self, dividedDiff_zero, zero_mul, sub_mul, sub_eq_zero] at this
    rw [← Nat.add_assoc c p 1]
    exact this
  · exact (hT p (by omega)).commute (hT q hq) (tau_mul_tau P (by omega))
  · exact (hX p hp).commute (hX q hq) (x_mul_x P _ _)
  · exact (hT p hp).commute (hX q hq) (tau_mul_x P (by omega) (by omega))
  · obtain ⟨l₁, l₂, hl, h⟩ := hdec p 2 (by omega)
    refine (((hX p (by omega)).mul (hT p hp)).sub ((hT p hp).mul (hX (p + 1) hp))).congr
      IsSeqWord.one ?_
    rw [← Nat.add_assoc c p 1, x_mul_tau_left P h hl, if_pos rfl, one_mul]
  · obtain ⟨l₁, l₂, hl, h⟩ := hdec p 2 (by omega)
    refine (((hT p hp).mul (hX p (by omega))).sub ((hX (p + 1) hp).mul (hT p hp))).congr
      IsSeqWord.one ?_
    rw [← Nat.add_assoc c p 1, tau_mul_x_left P h hl, if_pos rfl, one_mul]

end seqHom

variable {P} in
/-- Of the exponents of `Q i j` only `(d, 0)` has as much as `d` in `u`, where `a i j = -d`. -/
lemma exponent_Q {i j : I} (hij : i ≠ j) {d : ℕ} (hd : D.a i j = -d) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (P.Q i j).support) : m 0 ≤ d ∧ (m 0 = d → m = Finsupp.single 0 d) := by
  have h := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, CartanDatum.dot, hd,
    D.a_self] at h
  have hi : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  refine ⟨by nlinarith, fun h0 => ?_⟩
  have h1 : m 1 = 0 := by
    rw [h0] at h
    have : (D.d j : ℤ) * m 1 = 0 := by linarith
    simpa [(D.d_pos j).ne'] using this
  exact Finsupp.ext fun n => by fin_cases n <;> simp [h0, h1]

/-- The nilHecke idempotents of disjoint blocks commute. -/
lemma commute_blockIdempotent_blockIdempotent {c m c' m' : ℕ} (h : c + m ≤ c' ∨ c' + m' ≤ c) :
    Commute (blockIdempotent P ν c m) (blockIdempotent P ν c' m') := by
  refine (commute_blockLongest P fun p hp => ((commute_blockLongest P fun q hq => ?_).mul_right
      (commute_blockStaircase P fun q hq => tau_mul_x P (by omega) (by omega))).symm).mul_right
    (commute_blockStaircase P fun p hp => ((commute_blockLongest P fun q hq =>
      (tau_mul_x P (by omega) (by omega)).symm).mul_right
      (commute_blockStaircase P fun q hq => x_mul_x P _ _)).symm)
  rcases h with h | h
  exacts [(tau_mul_tau P (by omega)).symm, tau_mul_tau P (by omega)]

variable {i j : I}

section sectors

variable {s s' : Seq ν} {a b : ℕ}

lemma isBlock_left (hs : s.1 = List.replicate a i ++ j :: List.replicate b i) {c m : ℕ}
    (h : c + m ≤ a) : s.IsBlock i c m :=
  Seq.IsBlock.sub (c := 0) (m := a) ⟨[], _, rfl, hs⟩ (Nat.zero_le c) (by omega)

lemma isBlock_right (hs : s.1 = List.replicate a i ++ j :: List.replicate b i) {c m : ℕ}
    (h : a < c) (h' : c + m ≤ a + 1 + b) : s.IsBlock i c m :=
  Seq.IsBlock.sub (c := a + 1) (m := b)
    ⟨List.replicate a i ++ [j], [], by simp, by simp [hs]⟩ h (by omega)

lemma semiconjBy_tau_down (hs' : s'.1 = List.replicate (a + 1) i ++ j :: List.replicate b i)
    (hs : s.1 = List.replicate a i ++ j :: List.replicate (b + 1) i) :
    SemiconjBy (tau P ν a) (e P s) (e P s') := by
  show tau P ν a * e P s = e P s' * tau P ν a
  rw [tau_mul_e]
  congr 2
  refine Seq.ext ((Seq.swap_val_append (i := j) (j := i) (l₂ := List.replicate b i) hs
    (List.length_replicate).symm).trans ?_)
  rw [hs', List.replicate_succ', List.append_assoc]
  rfl

lemma semiconjBy_tau_up (hs' : s'.1 = List.replicate (a + 1) i ++ j :: List.replicate b i)
    (hs : s.1 = List.replicate a i ++ j :: List.replicate (b + 1) i) :
    SemiconjBy (tau P ν a) (e P s') (e P s) := by
  show tau P ν a * e P s' = e P s * tau P ν a
  rw [tau_mul_e]
  congr 2
  refine Seq.ext ((Seq.swap_val_append (i := i) (j := j) (l₁ := List.replicate a i)
    (l₂ := List.replicate b i) ?_ (List.length_replicate).symm).trans ?_)
  · rw [hs', List.replicate_succ', List.append_assoc]
    rfl
  · rw [hs, List.replicate_succ]

lemma mul_mem_of_semiconjBy {u r : KLRAlgebra P ν} {p q : ℤ}
    (hu : u * e P s' ∈ degreePiece P ν p) (hr' : r * e P s ∈ degreePiece P ν q)
    (hr : SemiconjBy r (e P s) (e P s')) : u * r * e P s ∈ degreePiece P ν (p + q) := by
  have h := SetLike.GradedMul.mul_mem hu hr'
  rw [mul_assoc u (e P s'), ← mul_assoc (e P s'), ← hr.eq, mul_assoc r, e_mul_self] at h
  rwa [mul_assoc]

lemma blockIdempotent_mem_degreePiece {c m : ℕ} (hs : s.IsBlock i c m) :
    blockIdempotent P ν c m * e P s ∈ degreePiece P ν 0 := by
  have h := mul_mem_of_semiconjBy P (hs.blockLongest_mem_degreePiece P rfl)
    (hs.blockStaircase_mem_degreePiece P rfl) (commute_e_blockStaircase P s c m).symm
  rwa [← add_mul, neg_add_cancel, zero_mul] at h

end sectors

/-- The position of the `p`-th strand of colour `i` when the strand of colour `j` stands in
position `a`. -/
def serreStrand (a p : ℕ) : ℕ := if p < a then p else p + 1

lemma serreStrand_spec (a p : ℕ) :
    p < a ∧ serreStrand a p = p ∨ a ≤ p ∧ serreStrand a p = p + 1 := by
  unfold serreStrand
  split_ifs <;> omega

section chain

variable {d : ℕ} {s : ℕ → Seq ν}

lemma serreSeq_eq (hs : ∀ a ≤ d + 1, (s a).1 = List.replicate a i ++ j ::
    List.replicate (d + 1 - a) i) {a b : ℕ} (h : a + b = d + 1) :
    (s a).1 = List.replicate a i ++ j :: List.replicate b i := by
  rw [hs a (by omega), show d + 1 - a = b by omega]

lemma serreSeq_succ_eq (hs : ∀ a ≤ d + 1, (s a).1 = List.replicate a i ++ j ::
    List.replicate (d + 1 - a) i) {a b : ℕ} (h : a + b = d) :
    (s (a + 1)).1 = List.replicate a i ++ i :: j :: List.replicate b i := by
  rw [serreSeq_eq hs (b := b) (by omega), List.replicate_succ', List.append_assoc]
  rfl

variable (hij : i ≠ j) (hd : D.a i j = -d)
  (hs : ∀ a ≤ d + 1, (s a).1 = List.replicate a i ++ j :: List.replicate (d + 1 - a) i)

include hs in
lemma isSeqWord_cross {a p q : ℕ} (ha : a ≤ d + 1) (hp : p + 1 < d + 1)
    (h : p + 1 < a ∧ q = p ∨ a ≤ p ∧ q = p + 1) :
    IsSeqWord (seqHom P (s a) (s a) (tau P ν (serreStrand a p))) (tau P ν q) := by
  obtain rfl : serreStrand a p = q := by have := serreStrand_spec a p; omega
  refine isSeqWord_seqHom ?_
  show tau P ν _ * e P (s a) = e P (s a) * tau P ν _
  rw [tau_mul_e]
  have h' := serreSeq_eq hs (Nat.add_sub_of_le ha)
  rcases h with h | h
  · rw [h.2, (isBlock_left (c := p) (m := 2) h' (by omega)).swap_eq le_rfl (by omega)]
  · rw [h.2, (isBlock_right (c := p + 1) (m := 2) h' (by omega) (by omega)).swap_eq le_rfl
      (by omega)]

lemma isSeqWord_dot {a p q : ℕ} (h : p < a ∧ q = p ∨ a ≤ p ∧ q = p + 1) :
    IsSeqWord (seqHom P (s a) (s a) (x P ν (serreStrand a p))) (x P ν q) := by
  obtain rfl : serreStrand a p = q := by have := serreStrand_spec a p; omega
  exact isSeqWord_seqHom (x_mul_e P _ _)

include hs in
lemma semiconjBy_up {a : ℕ} (ha : a < d + 1) :
    SemiconjBy (tau P ν a) (e P (s a)) (e P (s (a + 1))) :=
  semiconjBy_tau_down P (serreSeq_eq hs (b := d - a) (by omega)) (serreSeq_eq hs (by omega))

include hs in
lemma semiconjBy_down {a : ℕ} (ha : a < d + 1) :
    SemiconjBy (tau P ν a) (e P (s (a + 1))) (e P (s a)) :=
  semiconjBy_tau_up P (serreSeq_eq hs (b := d - a) (by omega)) (serreSeq_eq hs (by omega))

include hs in
lemma isSeqWord_up {a : ℕ} (ha : a < d + 1) :
    IsSeqWord (seqHom P (s a) (s (a + 1)) (tau P ν a)) (tau P ν a) :=
  isSeqWord_seqHom (semiconjBy_up P hs ha)

include hs in
lemma isSeqWord_down {a : ℕ} (ha : a < d + 1) (c : k) :
    IsSeqWord (seqHom P (s (a + 1)) (s a) (c • tau P ν a)) (c • tau P ν a) := by
  refine isSeqWord_seqHom ?_
  show c • tau P ν a * e P (s (a + 1)) = e P (s a) * c • tau P ν a
  rw [smul_mul_assoc, mul_smul_comm, (semiconjBy_down P hs ha).eq]

variable (i j) in
/-- The coefficient of `u ^ l` in `Q i j (u, y)`, at the dot `y` in position `a`. -/
def serreCoeff (a l : ℕ) : KLRAlgebra P ν :=
  ∑ m ∈ (P.Q i j).support.filter (fun m => m 0 = l),
    MvPolynomial.coeff m (P.Q i j) • x P ν a ^ m 1

lemma commute_serreCoeff {a l : ℕ} {z : KLRAlgebra P ν} (h : Commute (x P ν a) z) :
    Commute (serreCoeff P i j a l) z :=
  Commute.sum_left _ _ _ fun _ _ => (h.pow_left _).smul_left _

lemma isSeqWord_coeff (c : k) (t : Seq ν) (a l : ℕ) :
    IsSeqWord (seqHom P t t (c • serreCoeff P i j a l)) (c • serreCoeff P i j a l) :=
  isSeqWord_seqHom ((commute_serreCoeff P (x_mul_e P a t)).smul_left c)

include hij hd in
/-- A polynomial in `u` with coefficients in `y`, sorted by the powers of `u`. -/
lemma sum_serreCoeff_mul (c : k) (a : ℕ) (F : ℕ → KLRAlgebra P ν) :
    ∑ l ∈ range (d + 1), c • serreCoeff P i j a l * F l =
      c • ∑ m ∈ (P.Q i j).support, MvPolynomial.coeff m (P.Q i j) •
        (x P ν a ^ m 1 * F (m 0)) := by
  rw [← sum_fiberwise_of_maps_to (s := (P.Q i j).support) (g := fun m => m 0) (t := range (d + 1))
    fun m hm => mem_range.2 (by have := (exponent_Q hij hd hm).1; omega), smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [serreCoeff, smul_mul_assoc, sum_mul]
  refine congrArg _ (sum_congr rfl fun m hm => ?_)
  rw [smul_mul_assoc, (mem_filter.1 hm).2]

include hij hd in
lemma serreCoeff_top (a : ℕ) : serreCoeff P i j a d =
    MvPolynomial.coeff (Finsupp.single 0 d) (P.Q i j) • (1 : KLRAlgebra P ν) := by
  classical
  refine (sum_eq_single (Finsupp.single 0 d) (fun m hm hne => ?_) fun hm => ?_).trans (by simp)
  · rw [mem_filter] at hm
    exact absurd ((exponent_Q hij hd hm.1).2 hm.2) hne
  · rw [MvPolynomial.notMem_support_iff.1 fun h =>
        hm (mem_filter.2 ⟨h, Finsupp.single_eq_same⟩),
      zero_smul]

variable {c : k} (hc : c * MvPolynomial.coeff (Finsupp.single 0 d) (P.Q i j) = 1)

/-- The strand of colour `j` crossing `d + 1` strands of colour `i`. -/
def serreChain : SerreChain (Karoubi (SingleObj (KLRAlgebra P ν))) (d + 1) d where
  obj a := seqObj P (s a)
  dot a p := seqHom P (s a) (s a) (x P ν (serreStrand a p))
  cross a p := seqHom P (s a) (s a) (tau P ν (serreStrand a p))
  up a := seqHom P (s a) (s (a + 1)) (tau P ν a)
  down a := seqHom P (s (a + 1)) (s a) (c • tau P ν a)
  coeff a l := seqHom P (s a) (s a) (c • serreCoeff P i j a l)
  left a ha := nilHeckeRelations_block (c := 0)
    (isBlock_left (serreSeq_eq hs (Nat.add_sub_of_le ha)) (Nat.zero_add a).le)
    (fun p hp => isSeqWord_cross P hs ha (by omega) (by omega))
    fun p hp => isSeqWord_dot P (by omega)
  right a b hab := nilHeckeRelations_block (c := a + 1)
    (isBlock_right (serreSeq_eq hs hab) (Nat.lt_succ_self a) le_rfl)
    (fun p hp => isSeqWord_cross P hs (by omega) (by omega) (by omega))
    fun p hp => isSeqWord_dot P (by omega)
  cross_cross {a p q} ha hp hq hq' :=
    (isSeqWord_cross P hs ha (by omega) (.inl ⟨hp, rfl⟩)).commute
      (isSeqWord_cross P hs ha hq' (.inr ⟨hq, rfl⟩)) (tau_mul_tau P (by omega))
  dot_dot {a p q} _ _ _ := (isSeqWord_dot P (serreStrand_spec a p)).commute
    (isSeqWord_dot P (serreStrand_spec a q)) (x_mul_x P _ _)
  cross_dot {a p q} ha h := by
    have := serreStrand_spec a p
    have := serreStrand_spec a q
    exact (isSeqWord_cross P hs ha (q := serreStrand a p) (by omega) (by omega)).commute
      (isSeqWord_dot P (serreStrand_spec a q)) (tau_mul_x P (by omega) (by omega))
  coeff_cross {a p l} ha hp h := by
    have := serreStrand_spec a p
    exact (isSeqWord_coeff P c (s a) a l).commute
      (isSeqWord_cross P hs ha (q := serreStrand a p) hp (by omega))
      ((commute_serreCoeff P (tau_mul_x P (by omega) (by omega)).symm).smul_left c)
  coeff_dot {a p l} _ _ := (isSeqWord_coeff P c (s a) a l).commute
    (isSeqWord_dot P (serreStrand_spec a p)) ((commute_serreCoeff P (x_mul_x P _ _)).smul_left c)
  coeff_top a _ := (isSeqWord_coeff P c (s a) a d).congr IsSeqWord.one
    (by rw [serreCoeff_top P hij hd, smul_smul, hc, one_smul])
  dot_up {a p} ha _ := by
    classical
    have h₁ := serreStrand_spec a p
    have h₂ := serreStrand_spec (a + 1) p
    refine ((isSeqWord_dot P h₁).comp (isSeqWord_up P hs ha)).congr
      ((isSeqWord_up P hs ha).comp (isSeqWord_dot P h₂)) ?_
    rcases eq_or_ne p a with rfl | h
    · have h := x_mul_tau_left P (serreSeq_eq hs (a := p) (b := d - p + 1) (by omega))
        (List.length_replicate).symm
      rw [if_neg hij.symm, sub_mul, sub_eq_zero] at h
      rw [show serreStrand p p = p + 1 by omega, show serreStrand (p + 1) p = p by omega, h]
    · rw [show serreStrand (a + 1) p = serreStrand a p by omega, tau_mul_x P (by omega) (by omega)]
  dot_down {a p} ha _ := by
    classical
    have h₁ := serreStrand_spec a p
    have h₂ := serreStrand_spec (a + 1) p
    refine ((isSeqWord_dot P h₂).comp (isSeqWord_down P hs ha c)).congr
      ((isSeqWord_down P hs ha c).comp (isSeqWord_dot P h₁)) ?_
    rw [smul_mul_assoc, mul_smul_comm]
    rcases eq_or_ne p a with rfl | h
    · have h := tau_mul_x_left P (serreSeq_succ_eq hs (a := p) (b := d - p) (by omega))
        (List.length_replicate).symm
      rw [if_neg hij, sub_mul, sub_eq_zero] at h
      rw [show serreStrand p p = p + 1 by omega, show serreStrand (p + 1) p = p by omega,
        smul_mul_assoc, smul_mul_assoc, h]
    · rw [show serreStrand (a + 1) p = serreStrand a p by omega, tau_mul_x P (by omega) (by omega)]
  cross_up {a p} ha hp h := by
    have := serreStrand_spec a p
    refine ((isSeqWord_cross P hs (q := serreStrand a p) ha.le hp (by omega)).comp
      (isSeqWord_up P hs ha)).congr ((isSeqWord_up P hs ha).comp
      (isSeqWord_cross P hs (q := serreStrand a p) ha hp (by omega))) ?_
    rcases h with h | h
    · rw [tau_mul_tau P (show serreStrand a p + 1 < a by omega)]
    · rw [tau_mul_tau P (show a + 1 < serreStrand a p by omega)]
  cross_down {a p} ha hp h := by
    have := serreStrand_spec a p
    refine ((isSeqWord_cross P hs (q := serreStrand a p) ha hp (by omega)).comp
      (isSeqWord_down P hs ha c)).congr ((isSeqWord_down P hs ha c).comp
      (isSeqWord_cross P hs (q := serreStrand a p) ha.le hp (by omega))) ?_
    rw [smul_mul_assoc, mul_smul_comm]
    rcases h with h | h
    · rw [tau_mul_tau P (show serreStrand a p + 1 < a by omega)]
    · rw [tau_mul_tau P (show a + 1 < serreStrand a p by omega)]
  up_up {a} ha := by
    classical
    refine ((isSeqWord_cross P hs (q := a + 1) (show a ≤ d + 1 by omega) ha (by omega)).comp
      ((isSeqWord_up P hs (show a < d + 1 by omega)).comp (isSeqWord_up P hs ha))).congr
      ((isSeqWord_up P hs (show a < d + 1 by omega)).comp ((isSeqWord_up P hs ha).comp
        (isSeqWord_cross P hs (q := a) (show a + 1 + 1 ≤ d + 1 by omega) ha (by omega)))) ?_
    have h := braid P (show (s a).1 = List.replicate a i ++ j :: i :: i ::
      List.replicate (d - a - 1) i from serreSeq_eq hs (b := d - a - 1 + 2) (by omega))
      (List.length_replicate).symm
    rw [if_neg hij.symm, sub_mul, sub_eq_zero] at h
    exact h.symm
  up_down {a} ha := by
    refine ((isSeqWord_up P hs ha).comp (isSeqWord_down P hs ha c)).congr
      (IsSeqWord.sum fun l _ => (isSeqWord_coeff P c (s a) a l).mul
        ((isSeqWord_dot P (a := a) (p := a) (q := a + 1) (by omega)).pow l)) ?_
    rw [sum_serreCoeff_mul P hij hd, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, tau_sq P (serreSeq_eq hs (a := a) (b := d - a + 1) (by omega))
        (List.length_replicate).symm, ← P.Q_swap i j, evalPair_rename_swap _ (x_mul_x P _ _),
      evalPair]
    refine congrArg _ (congrArg (· * _) (sum_congr rfl fun m _ => congrArg _ ?_))
    exact ((show Commute (x P ν (a + 1)) (x P ν a) from x_mul_x P _ _).pow_pow _ _).eq
  down_up {a} ha := by
    refine ((isSeqWord_down P hs ha c).comp (isSeqWord_up P hs ha)).congr
      (IsSeqWord.sum fun l _ => (isSeqWord_coeff P c (s (a + 1)) (a + 1) l).mul
        ((isSeqWord_dot P (a := a + 1) (p := a) (q := a) (by omega)).pow l)) ?_
    have hs' := serreSeq_succ_eq hs (a := a) (b := d - a) (by omega)
    rw [sum_serreCoeff_mul P hij hd, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, tau_sq P hs' (List.length_replicate).symm, evalPair]
    refine congrArg _ (congrArg (· * _) (sum_congr rfl fun m _ => congrArg _ ?_))
    exact ((show Commute (x P ν a) (x P ν (a + 1)) from x_mul_x P _ _).pow_pow _ _).eq
  braid {a} ha := by
    classical
    refine (((isSeqWord_down P hs (show a < d + 1 by omega) c).comp
      ((isSeqWord_cross P hs (q := a + 1) (show a ≤ d + 1 by omega) ha (by omega)).comp
        (isSeqWord_up P hs (show a < d + 1 by omega)))).sub
      ((isSeqWord_up P hs ha).comp
        ((isSeqWord_cross P hs (q := a) (show a + 1 + 1 ≤ d + 1 by omega) ha (by omega)).comp
          (isSeqWord_down P hs ha c)))).congr
      (IsSeqWord.sum fun l _ => (isSeqWord_coeff P c (s (a + 1)) (a + 1) l).mul
        (IsSeqWord.sum fun r _ =>
          ((isSeqWord_dot P (a := a + 1) (p := a) (q := a) (by omega)).pow r).mul
            ((isSeqWord_dot P (a := a + 1) (p := a + 1) (q := a + 2) (by omega)).pow
              (l - 1 - r)))) ?_
    have hs' : (s (a + 1)).1 = List.replicate a i ++ i :: j :: i ::
        List.replicate (d - a - 1) i :=
      serreSeq_succ_eq hs (b := d - a - 1 + 1) (by omega)
    have h := braid P hs' (List.length_replicate).symm
    rw [if_pos rfl, dividedDiff] at h
    rw [sum_serreCoeff_mul P hij hd]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, h]
    refine congrArg _ (congrArg (· * _) (sum_congr rfl fun m _ => congrArg _ ?_))
    exact (Commute.sum_left _ _ _ fun n _ =>
      ((show Commute (x P ν a) (x P ν (a + 1)) from x_mul_x P _ _).pow_pow _ _).mul_left
        ((show Commute (x P ν (a + 2)) (x P ν (a + 1)) from x_mul_x P _ _).pow_pow _ _)).eq

include hs in
lemma isSeqWord_sideIdempotent {a b : ℕ} (hab : a + b = d + 1) :
    IsSeqWord (P := P) (s := s a) (t := s a) ((serreChain P hij hd hs hc).sideIdempotent a b)
      (blockIdempotent P ν 0 a * blockIdempotent P ν (a + 1) b) := by
  refine IsSeqWord.mul (IsSeqWord.mul (IsSeqWord.longestWord fun p hp => ?_)
    (IsSeqWord.staircase fun p hp => ?_)) (IsSeqWord.mul (IsSeqWord.longestWord fun p hp => ?_)
    (IsSeqWord.staircase fun p hp => ?_))
  any_goals exact isSeqWord_cross P hs (by omega) (by omega) (by omega)
  all_goals exact isSeqWord_dot P (by omega)

include hs in
lemma isSeqWord_splitUp {a b : ℕ} (hab : a + b = d) :
    IsSeqWord (P := P) (s := s a) (t := s (a + 1)) ((serreChain P hij hd hs hc).splitUp a b)
      (blockLongest P ν 0 (a + 1) * blockStaircase P ν 0 a * tau P ν a *
        blockIdempotent P ν (a + 1) (b + 1)) := by
  refine IsSeqWord.comp (t := s a) (IsSeqWord.mul (IsSeqWord.longestWord fun p hp => ?_)
    (IsSeqWord.staircase fun p hp => ?_)) ((isSeqWord_up P hs (by omega)).comp
      (IsSeqWord.mul (IsSeqWord.longestWord fun p hp => ?_) (IsSeqWord.staircase fun p hp => ?_)))
  any_goals exact isSeqWord_cross P hs (by omega) (by omega) (by omega)
  all_goals exact isSeqWord_dot P (by omega)

include hs in
lemma isSeqWord_splitDown {a b : ℕ} (hab : a + b = d) :
    IsSeqWord (P := P) (s := s (a + 1)) (t := s a) ((serreChain P hij hd hs hc).splitDown a b)
      (blockLongest P ν (a + 1) (b + 1) * blockStaircase P ν (a + 1 + 1) b * (c • tau P ν a) *
        blockIdempotent P ν 0 (a + 1)) := by
  refine IsSeqWord.comp (t := s (a + 1)) (IsSeqWord.mul (IsSeqWord.longestWord fun p hp => ?_)
    (IsSeqWord.staircase fun p hp => ?_)) ((isSeqWord_down P hs (by omega) c).comp
      (IsSeqWord.mul (IsSeqWord.longestWord fun p hp => ?_) (IsSeqWord.staircase fun p hp => ?_)))
  any_goals exact isSeqWord_cross P hs (by omega) (by omega) (by omega)
  all_goals exact isSeqWord_dot P (by omega)

include hd in
lemma tau_mem_degreePiece_of_dot {t : Seq ν} {a : ℕ} {i' j' : I} {l₁ l₂ : List I}
    (h : t.1 = l₁ ++ i' :: j' :: l₂) (ha : l₁.length = a) (hdot : D.dot i' j' = D.dot i j) :
    tau P ν a * e P t ∈ degreePiece P ν (D.d i * d) := by
  have h' := tau_mul_e_mem_degreePiece P a t
  rwa [show crossingDegree D t.1 a = D.d i * d by
    subst ha
    rw [show crossingDegree D t.1 l₁.length = -D.dot i' j' by simp [crossingDegree, h], hdot,
      CartanDatum.dot, hd]
    ring] at h'

include hs hd in
lemma splitUp_mem_degreePiece {a b : ℕ} (hab : a + b = d) :
    blockLongest P ν 0 (a + 1) * blockStaircase P ν 0 a * tau P ν a *
        blockIdempotent P ν (a + 1) (b + 1) * e P (s a) ∈
      degreePiece P ν (D.d i * ((d : ℤ) - 2 * a)) := by
  have h₁ := serreSeq_eq hs (show a + 1 + b = d + 1 by omega)
  have h₀ := serreSeq_eq hs (show a + (b + 1) = d + 1 by omega)
  have hL := isBlock_left h₁ (Nat.zero_add (a + 1)).le
  have hR := isBlock_right h₀ (c := a + 1) (m := b + 1) (Nat.lt_succ_self a) le_rfl
  have h2 := mul_mem_of_semiconjBy P (hL.blockLongest_mem_degreePiece P rfl)
    ((hL.sub le_rfl (by omega : 0 + a ≤ 0 + (a + 1))).blockStaircase_mem_degreePiece P rfl)
    (commute_e_blockStaircase P _ _ _).symm
  have h3 := mul_mem_of_semiconjBy P h2
    (tau_mem_degreePiece_of_dot P hd (l₁ := List.replicate a i) h₀ List.length_replicate
      (D.dot_comm j i)) (semiconjBy_up P hs (by omega))
  have h4 := mul_mem_of_semiconjBy P h3 (blockIdempotent_mem_degreePiece P hR)
    (hR.commute_blockIdempotent P).symm
  convert h4 using 2
  rw [Finset.sum_range_succ, CartanDatum.dot_self]
  ring

include hs hd in
lemma splitDown_mem_degreePiece {a b : ℕ} (hab : a + b = d) :
    blockLongest P ν (a + 1) (b + 1) * blockStaircase P ν (a + 1 + 1) b * tau P ν a *
        blockIdempotent P ν 0 (a + 1) * e P (s (a + 1)) ∈
      degreePiece P ν (D.d i * ((d : ℤ) - 2 * b)) := by
  have h₁ := serreSeq_eq hs (show a + 1 + b = d + 1 by omega)
  have h₀ := serreSeq_eq hs (show a + (b + 1) = d + 1 by omega)
  have hL := isBlock_left h₁ (Nat.zero_add (a + 1)).le
  have hR := isBlock_right h₀ (c := a + 1) (m := b + 1) (Nat.lt_succ_self a) le_rfl
  have h2 := mul_mem_of_semiconjBy P (hR.blockLongest_mem_degreePiece P rfl)
    ((hR.sub (c' := a + 1 + 1) (m' := b) (by omega) (by omega)).blockStaircase_mem_degreePiece P
      rfl) (commute_e_blockStaircase P _ _ _).symm
  have h3 := mul_mem_of_semiconjBy P h2
    (tau_mem_degreePiece_of_dot P hd (serreSeq_succ_eq hs hab) List.length_replicate rfl)
    (semiconjBy_down P hs (by omega))
  have h4 := mul_mem_of_semiconjBy P h3 (blockIdempotent_mem_degreePiece P hL)
    (hL.commute_blockIdempotent P).symm
  convert h4 using 2
  rw [Finset.sum_range_succ, CartanDatum.dot_self]
  ring

end chain

/-- The split complex of the quantum Serre relation: with `n = d + 1` strands of colour `i` and
one of colour `j`, the idempotents `E a` of `i^(a) j i^(n - a)` are joined by maps `U`, `V` with
`U * U = 0` and `U * V + V * U = E a`. -/
theorem exists_serreSplitting (hij : i ≠ j) {d : ℕ} (hd : D.a i j = -d) (s : ℕ → Seq ν)
    (hs : ∀ a ≤ d + 1, (s a).1 = List.replicate a i ++ j :: List.replicate (d + 1 - a) i) :
    let n := d + 1
    let E a := blockIdempotent P ν 0 a * blockIdempotent P ν (a + 1) (n - a) * e P (s a)
    (∀ a ≤ n, IsIdempotentElem (E a) ∧ E a ∈ degreePiece P ν 0) ∧
      ∃ U V : ℕ → KLRAlgebra P ν, U 0 = 0 ∧ V 0 = 0 ∧ U (n + 1) = 0 ∧ V (n + 1) = 0 ∧
        (∀ a < n, E (a + 1) * U (a + 1) = U (a + 1) ∧ U (a + 1) * E a = U (a + 1) ∧
          E a * V (a + 1) = V (a + 1) ∧ V (a + 1) * E (a + 1) = V (a + 1) ∧
          U (a + 1) ∈ degreePiece P ν (D.d i * ((n : ℤ) - 1 - 2 * a)) ∧
          V (a + 1) ∈ degreePiece P ν (-(D.d i * ((n : ℤ) - 1 - 2 * a)))) ∧
        (∀ a ≤ n, U (a + 1) * U a = 0) ∧
        ∀ a ≤ n, U a * V a + V (a + 1) * U (a + 1) = E a := by
  intro n E
  obtain ⟨c, hc⟩ : ∃ c : k, c * MvPolynomial.coeff (Finsupp.single 0 d) (P.Q i j) = 1 := by
    have h := P.isUnit_coeff hij
    rw [show (-D.a i j).toNat = d by omega] at h
    exact ⟨↑h.unit⁻¹, h.val_inv_mul⟩
  let S := serreChain P hij hd hs hc
  let upMap (a : ℕ) : seqObj P (s a) ⟶ seqObj P (s (a + 1)) := S.splitUp a (d - a)
  let downMap (a : ℕ) : seqObj P (s (a + 1)) ⟶ seqObj P (s a) :=
    ((-1 : ℤ) ^ a) • S.splitDown a (d - a)
  let U : ℕ → KLRAlgebra P ν := fun a => match a with
    | 0 => 0
    | a + 1 => if a < n then seqVal (upMap a) else 0
  let V : ℕ → KLRAlgebra P ν := fun a => match a with
    | 0 => 0
    | a + 1 => if a < n then seqVal (downMap a) else 0
  let side (a : ℕ) : End (seqObj P (s a)) := S.sideIdempotent a (n - a)
  have hE : ∀ a ≤ n, E a = seqVal (side a) := fun a ha =>
    ((isSeqWord_sideIdempotent P hij hd hs hc (Nat.add_sub_of_le ha)).1).symm
  have hU : ∀ a < n, U (a + 1) = seqVal (upMap a) := fun a ha => if_pos ha
  have hV : ∀ a < n, V (a + 1) = seqVal (downMap a) := fun a ha => if_pos ha
  refine ⟨fun a ha => ⟨?_, ?_⟩, U, V, rfl, rfl, by simp [U], by simp [V], fun a ha => ?_,
    fun a ha => ?_, fun a ha => ?_⟩
  · show E a * E a = E a
    rw [hE a ha, ← seqVal_mul]
    exact congrArg seqVal (S.sideIdempotent_mul_self (Nat.add_sub_of_le ha))
  · have h := serreSeq_eq hs (Nat.add_sub_of_le ha)
    simp only [E]
    have hR := isBlock_right h (c := a + 1) (m := n - a) (Nat.lt_succ_self a) le_rfl
    simpa using mul_mem_of_semiconjBy P
      (blockIdempotent_mem_degreePiece P (isBlock_left h (Nat.zero_add a).le))
      (blockIdempotent_mem_degreePiece P hR) (hR.commute_blockIdempotent P).symm
  · have hb : n - a = d - a + 1 ∧ n - (a + 1) = d - a := by omega
    rw [hE a ha.le, hE (a + 1) ha, hU a ha, hV a ha, ← seqVal_comp, ← seqVal_comp,
      ← seqVal_comp, ← seqVal_comp]
    simp only [side, hb.1, hb.2]
    refine ⟨congrArg seqVal (S.splitUp_comp_sideIdempotent (by omega)),
      congrArg seqVal (S.sideIdempotent_comp_splitUp (by omega)),
      congrArg seqVal ((Preadditive.zsmul_comp _ _ _).trans
        (congrArg (_ • ·) (S.splitDown_comp_sideIdempotent (by omega)))),
      congrArg seqVal ((Preadditive.comp_zsmul _ _ _).trans
        (congrArg (_ • ·) (S.sideIdempotent_comp_splitDown (by omega)))), ?_, ?_⟩
    · rw [(isSeqWord_splitUp P hij hd hs hc (Nat.add_sub_of_le (by omega))).1]
      convert splitUp_mem_degreePiece P hd hs (Nat.add_sub_of_le (by omega : a ≤ d)) using 2
      simp [n]
    · obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le (show a ≤ d by omega)
      simp only [downMap]
      erw [((isSeqWord_splitDown P hij hd hs hc
        (Nat.add_sub_of_le (show a ≤ d by omega))).zsmul _).1,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
      refine zsmul_mem (Submodule.smul_mem _ c ?_) _
      rw [show d - a = b by omega, show (n : ℤ) = d + 1 by simp [n]]
      convert splitDown_mem_degreePiece P hd hs hb'.symm using 2
      rw [show (d : ℤ) = a + b by omega]
      ring
  · rcases a with - | a
    · exact mul_zero _
    rcases Nat.lt_or_ge (a + 1) n with hlt | hge
    · obtain ⟨b, hb⟩ : ∃ b, d - a = b + 1 := ⟨d - a - 1, by omega⟩
      rw [hU (a + 1) hlt, hU a (by omega), ← seqVal_comp]
      simp only [upMap, hb, show d - (a + 1) = b by omega]
      exact (congrArg seqVal (S.splitUp_comp_splitUp (by omega))).trans (map_zero _)
    · rw [show U (a + 1 + 1) = 0 from if_neg (by omega), zero_mul]
  · rw [hE a ha]
    rcases a with - | a
    · rw [show U 0 = 0 from rfl, zero_mul, zero_add, hV 0 (by omega), hU 0 (by omega),
        ← seqVal_comp]
      simp only [upMap, downMap, side, pow_zero, one_zsmul, Nat.sub_zero]
      exact congrArg seqVal S.splitUp_comp_splitDown_first
    rw [hU a (by omega), hV a (by omega), ← seqVal_comp]
    rcases Nat.lt_or_ge (a + 1) n with hlt | hge
    · obtain ⟨b, hb⟩ : ∃ b, d - a = b + 1 := ⟨d - a - 1, by omega⟩
      rw [hV (a + 1) hlt, hU (a + 1) hlt, ← seqVal_comp, ← map_add]
      simp only [upMap, downMap, side, hb, show d - (a + 1) = b by omega,
        show n - (a + 1) = b + 1 by omega]
      exact congrArg seqVal ((congrArg₂ (· + ·) (Preadditive.zsmul_comp _ _ _)
        (Preadditive.comp_zsmul _ _ _)).trans (S.splitDown_comp_splitUp_add (by omega)))
    obtain rfl : a = d := by omega
    rw [show V (a + 1 + 1) = 0 from if_neg (by omega), zero_mul, add_zero]
    simp only [upMap, downMap, side, Nat.sub_self, show n - (a + 1) = 0 by omega]
    exact congrArg seqVal ((Preadditive.zsmul_comp _ _ _).trans S.splitDown_comp_splitUp_last)

omit [CommRing k] in
/-- The sequences `i^a j i^(n - a)`, `a ≤ n`. -/
lemma exists_serre_sequences (n : ℕ) (i j : I) :
    ∃ s : ℕ → Seq (Finsupp.single i n + Finsupp.single j 1),
      ∀ a ≤ n, (s a).1 = List.replicate a i ++ j :: List.replicate (n - a) i := by
  have h : ∀ a ≤ n,
      ((List.replicate a i ++ j :: List.replicate (n - a) i : List I) : Multiset I) =
      Finsupp.toMultiset (Finsupp.single i n + Finsupp.single j 1) := fun a ha => by
    rw [map_add, Finsupp.toMultiset_single, Finsupp.toMultiset_single, one_nsmul,
      Multiset.nsmul_singleton, Multiset.coe_eq_coe.2 List.perm_middle, ← Multiset.cons_coe,
      ← List.replicate_add, Nat.add_sub_cancel' ha, Multiset.add_comm, Multiset.singleton_add]
    rfl
  exact ⟨fun a => if ha : a ≤ n then ⟨_, h a ha⟩ else ⟨_, h 0 n.zero_le⟩, fun a ha => by
    simp only [dif_pos ha]⟩

end Canon.KLR
