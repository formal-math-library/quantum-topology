import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Grading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Spanning

/-!
# Red strands as black strands of new colours

A list of dominant weights extends the Cartan datum by one vertex for each weight, joined to the
old vertices by the values of that weight and to no new one, and the parameters by
`Q i r = u ^ n + v ^ (d i * n)`, `n` the value of the weight at `i`, or `1` when `n = 0`. A Stendhal
triple becomes a colour sequence in which each new colour occurs once.

## Main definitions

* `Canon.Stendhal.redDatum D L`, `Canon.Stendhal.redParameters P L`: the extended datum and
  parameters, for weights `L m` numbered by natural numbers.
* `Canon.Stendhal.redContent ν ℓ`, `Canon.Stendhal.Triple.toSeq`: colour sequences of triples.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open MvPolynomial

variable {I : Type u} {k : Type v} [CommRing k] {D : CartanDatum I}

open scoped Classical in
/-- The Cartan datum with a further vertex for each weight `L m`. -/
def redDatum (D : CartanDatum I) (L : ℕ → I → ℕ) : CartanDatum (I ⊕ ℕ) where
  a
    | .inl i, .inl j => D.a i j
    | .inl i, .inr m => -(L m i : ℤ)
    | .inr m, .inl i => -((D.d i * L m i : ℕ) : ℤ)
    | .inr m, .inr m' => if m = m' then 2 else 0
  d
    | .inl i => D.d i
    | .inr _ => 1
  d_pos
    | .inl i => D.d_pos i
    | .inr _ => one_pos
  a_self
    | .inl i => D.a_self i
    | .inr _ => if_pos rfl
  a_nonpos
    | .inl _, .inl _, h => D.a_nonpos fun e => h (congrArg _ e)
    | .inl _, .inr _, _ => by simp
    | .inr _, .inl _, _ => by simp; positivity
    | .inr m, .inr m', h => by
      have : m ≠ m' := fun e => h (congrArg Sum.inr e)
      simp [this]
  symmetrizable
    | .inl i, .inl j => D.symmetrizable i j
    | .inl _, .inr _ => by simp
    | .inr _, .inl _ => by simp
    | .inr m, .inr m' => by simp [eq_comm]

open scoped Classical in
/-- The parameters of the extended datum. -/
def redParameters (P : KLRParameters D k) (L : ℕ → I → ℕ) :
    KLRParameters (redDatum D L) k where
  Q
    | .inl i, .inl j => P.Q i j
    | .inl i, .inr m => if L m i = 0 then 1 else X 0 ^ L m i + X 1 ^ (D.d i * L m i)
    | .inr m, .inl i => if L m i = 0 then 1 else X 1 ^ L m i + X 0 ^ (D.d i * L m i)
    | .inr m, .inr m' => if m = m' then 0 else 1
  Q_self
    | .inl i => P.Q_self i
    | .inr _ => if_pos rfl
  Q_swap
    | .inl i, .inl j => P.Q_swap i j
    | .inl i, .inr m => by by_cases h : L m i = 0 <;> simp [h]
    | .inr m, .inl i => by by_cases h : L m i = 0 <;> simp [h]
    | .inr m, .inr m' => by by_cases h : m = m' <;> simp [h, eq_comm]
  isWeightedHomogeneous
    | .inl i, .inl j, h => P.isWeightedHomogeneous fun e => h (congrArg _ e)
    | .inl i, .inr m, _ => by
      by_cases h : L m i = 0
      · simpa [h, CartanDatum.dot, redDatum] using isWeightedHomogeneous_one k _
      simp only [h, if_false]
      refine .add ?_ ?_
      · convert (isWeightedHomogeneous_X k ![(redDatum D L).dot (.inl i) (.inl i),
          (redDatum D L).dot (.inr m) (.inr m)] 0).pow (L m i) using 1
        simp [CartanDatum.dot, redDatum, D.a_self]
        ring
      · convert (isWeightedHomogeneous_X k ![(redDatum D L).dot (.inl i) (.inl i),
          (redDatum D L).dot (.inr m) (.inr m)] 1).pow (D.d i * L m i) using 1
        simp [CartanDatum.dot, redDatum]
        ring
    | .inr m, .inl i, _ => by
      by_cases h : L m i = 0
      · simpa [h, CartanDatum.dot, redDatum] using isWeightedHomogeneous_one k _
      simp only [h, if_false]
      refine .add ?_ ?_
      · convert (isWeightedHomogeneous_X k ![(redDatum D L).dot (.inr m) (.inr m),
          (redDatum D L).dot (.inl i) (.inl i)] 1).pow (L m i) using 1
        simp [CartanDatum.dot, redDatum, D.a_self]
        ring
      · convert (isWeightedHomogeneous_X k ![(redDatum D L).dot (.inr m) (.inr m),
          (redDatum D L).dot (.inl i) (.inl i)] 0).pow (D.d i * L m i) using 1
        simp [CartanDatum.dot, redDatum]
        ring
    | .inr m, .inr m', h => by
      have : m ≠ m' := fun e => h (congrArg _ e)
      simpa [this, CartanDatum.dot, redDatum] using isWeightedHomogeneous_one k _
  isUnit_coeff
    | .inl i, .inl j, h => P.isUnit_coeff fun e => h (congrArg _ e)
    | .inl i, .inr m, _ => by
      by_cases h : L m i = 0
      · simp [h, redDatum]
      · simp [h, redDatum, coeff_X_pow, Finsupp.single_eq_single_iff]
    | .inr m, .inl i, _ => by
      by_cases h : L m i = 0
      · simp [h, redDatum]
      · have := D.d_pos i
        have ha : (-(redDatum D L).a (.inr m) (.inl i)).toNat = D.d i * L m i := by
          show (- -((D.d i * L m i : ℕ) : ℤ)).toNat = _
          rw [neg_neg, Int.toNat_natCast]
        rw [ha]
        simp [h, coeff_X_pow, Finsupp.single_eq_single_iff,
          show D.d i * L m i ≠ 0 by positivity]
    | .inr m, .inr m', h => by
      have : m ≠ m' := fun e => h (congrArg _ e)
      simp [this, redDatum]

/-- The colours of a line of strands, the red ones numbered from `m` on. -/
def colours : ℕ → List (Option I) → List (I ⊕ ℕ)
  | _, [] => []
  | m, none :: l => .inr m :: colours (m + 1) l
  | m, some i :: l => .inl i :: colours m l

/-- The colour of a strand, `m` being its label if it is red. -/
def colourOf : ℕ → Option I → I ⊕ ℕ
  | _, some i => .inl i
  | m, none => .inr m

@[simp] lemma length_colours : ∀ (m : ℕ) (l : List (Option I)), (colours m l).length = l.length
  | _, [] => rfl
  | m, none :: l => by simp [colours, length_colours (m + 1) l]
  | m, some i :: l => by simp [colours, length_colours m l]

lemma colours_append : ∀ (m : ℕ) (l l' : List (Option I)),
    colours m (l ++ l') = colours m l ++ colours (m + redCount l) l'
  | _, [], _ => rfl
  | m, none :: l, l' => by
    simp [colours, redCount, colours_append (m + 1) l l', Nat.add_assoc, Nat.add_comm 1]
  | m, some i :: l, l' => by simp [colours, redCount, colours_append m l l']

lemma colours_injective : ∀ m : ℕ, Function.Injective (colours (I := I) m)
  | _, [], [], _ => rfl
  | m, [], p :: l, h => by cases p <;> simp [colours] at h
  | m, p :: l, [], h => by cases p <;> simp [colours] at h
  | m, none :: l, none :: l', h => by
    simp only [colours, List.cons.injEq, true_and] at h
    rw [colours_injective (m + 1) h]
  | m, some i :: l, some j :: l', h => by
    simp only [colours, List.cons.injEq, Sum.inl.injEq] at h
    rw [h.1, colours_injective m h.2]
  | m, none :: l, some j :: l', h => by simp [colours] at h
  | m, some i :: l, none :: l', h => by simp [colours] at h

/-- The black colours and the numbers `m, …, m + (the number of red strands) - 1`. -/
lemma coe_colours : ∀ (m : ℕ) (l : List (Option I)), ((colours m l : List _) : Multiset (I ⊕ ℕ)) =
    (Multiset.filterMap id (l : Multiset (Option I))).map Sum.inl +
      (Multiset.range (redCount l)).map fun c => Sum.inr (m + c)
  | _, [] => by simp [colours, redCount]
  | m, none :: l => by
    have h : Multiset.range (redCount l + 1) =
        0 ::ₘ (Multiset.range (redCount l)).map (· + 1) := by
      rw [show Multiset.range (redCount l + 1) = ((List.range (redCount l + 1) : List ℕ) :
        Multiset ℕ) from rfl, List.range_succ_eq_map]
      rfl
    rw [colours, ← Multiset.cons_coe, coe_colours (m + 1) l, redCount, h, ← Multiset.cons_coe,
      Multiset.filterMap_cons_none none _ rfl, Multiset.map_cons, Multiset.map_map,
      Multiset.add_cons, add_zero]
    congr 2
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [Function.comp_apply]
    congr 1
    omega
  | m, some i :: l => by
    rw [colours, ← Multiset.cons_coe, coe_colours m l, redCount, ← Multiset.cons_coe,
      Multiset.filterMap_cons_some id (some i) _ (b := i) rfl, Multiset.map_cons, Multiset.cons_add]

/-- The colour content of the colour sequences of triples. -/
def redContent (ν : I →₀ ℕ) (ℓ : ℕ) : I ⊕ ℕ →₀ ℕ :=
  ν.mapDomain Sum.inl + ∑ m ∈ Finset.range ℓ, Finsupp.single (Sum.inr m) 1

lemma toMultiset_redContent (ν : I →₀ ℕ) (ℓ : ℕ) : Finsupp.toMultiset (redContent ν ℓ) =
    (Finsupp.toMultiset ν).map Sum.inl + (Multiset.range ℓ).map Sum.inr := by
  rw [redContent, map_add, map_sum, ← Finsupp.toMultiset_map]
  congr 1
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih, Multiset.range_succ, Multiset.map_cons,
        Finsupp.toMultiset_single,
      one_smul, add_comm, Multiset.singleton_add]

lemma size_redContent (ν : I →₀ ℕ) (ℓ : ℕ) : KLR.size (redContent ν ℓ) = KLR.size ν + ℓ := by
  simp [KLR.size, toMultiset_redContent]

/-- The colour sequence of a triple. -/
def Triple.toSeq {ν : I →₀ ℕ} {ℓ : ℕ} (w : Triple ν ℓ) : KLR.Seq (redContent ν ℓ) where
  val := colours 0 w.1
  coe_val := by
    have hℓ : redCount w.1 = ℓ := w.redCount_eq
    rw [coe_colours, toMultiset_redContent, hℓ, w.2]
    simp [Multiset.filterMap_add, Multiset.map_filterMap, Multiset.filterMap_map]
    exact Multiset.eq_zero_of_forall_notMem fun b hb => by
      simp [Multiset.mem_filterMap, Multiset.mem_replicate] at hb

lemma Triple.toSeq_injective {ν : I →₀ ℕ} {ℓ : ℕ} :
    Function.Injective (Triple.toSeq (ν := ν) (ℓ := ℓ)) := fun _ _ h =>
  Triple.ext (colours_injective 0 (congrArg KLR.Seq.val h))

end Canon.Stendhal

end
