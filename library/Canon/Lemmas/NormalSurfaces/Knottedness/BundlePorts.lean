/-
The components of the parallelity bundle at listed gaps, with their numbers, from one census.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleWeightProgram

/-!
# The components of the bundle at given ports

Given a list of gaps, the ports, one census with a packed weight lists for the components of the
parallelity bundle which ports they hold, as the bits of a number, how many marked gaps of lakes
they have and the Euler characteristic of their bases. So a component with a port is told apart by
its bits, and the components without ports are the entries without bits.

## Main definitions

* `portBits`, `portBase`: the bits of a gap and the bound on the bits.
* `CompressedPattern.portCensus`, `portMask`, `portMarks`, `portEuler`: the census and the three
  numbers of an entry.

## Main results

* `IsCompressedBy.expandSums_portCensus`: the census lists the three numbers of the components.
* `testBit_sum_portBits`: a bit says whether the port is in the component.
* `CompressedPattern.polyTime_portCensus`.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode Finset

attribute [local instance] intCode

/-- Bit `j` is set when the port of number `j` is the gap. -/
def portBits : List (ℕ × ℕ) → ℕ × ℕ → ℕ
  | [], _ => 0
  | p :: ps, g => (bif decide (p = g) then 1 else 0) + 2 * portBits ps g

/-- All bits lie below this. -/
def portBase (ports : List (ℕ × ℕ)) : ℕ :=
  ports.foldl (fun b _ => 2 * b) 1

/-- The base is a power of two. -/
theorem portBase_eq (ports : List (ℕ × ℕ)) : portBase ports = 2 ^ ports.length := by
  have key : ∀ (l : List (ℕ × ℕ)) (b : ℕ),
      l.foldl (fun b _ => 2 * b) b = b * 2 ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro b; rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring
  rw [portBase, key, one_mul]

/-- The bits are read from the end of the list. -/
theorem portBits_eq_foldl (ports : List (ℕ × ℕ)) (g : ℕ × ℕ) : portBits ports g =
    ports.reverse.foldl (fun b p => (bif decide (p = g) then 1 else 0) + 2 * b) 0 := by
  induction ports with
  | nil => rfl
  | cons p ps ih => simp [portBits, ih, List.foldl_append]

section Sum

variable {ι : Type*} {e : ι → ℕ × ℕ} (he : Function.Injective e) (s : Finset ι)
include he

/-- The bits of one port over a set are at most one. -/
theorem sum_bif_eq (p : ℕ × ℕ) : ∑ x ∈ s, (bif decide (p = e x) then 1 else 0 : ℕ) =
    (open scoped Classical in if ∃ x ∈ s, e x = p then 1 else 0) := by
  classical
  by_cases h : ∃ x ∈ s, e x = p
  · obtain ⟨x, hx, rfl⟩ := h
    rw [if_pos ⟨x, hx, rfl⟩, sum_eq_single x (fun y _ hy => by
      rw [decide_eq_false fun h' => hy (he h').symm, cond_false]) (fun hn => absurd hx hn)]
    simp
  · rw [if_neg h, sum_eq_zero fun x hx => ?_]
    simp [show p ≠ e x from fun h' => h ⟨x, hx, h'.symm⟩]

/-- The bits over a set stay below the base. -/
theorem sum_portBits_lt (ports : List (ℕ × ℕ)) :
    ∑ x ∈ s, portBits ports (e x) < 2 ^ ports.length := by
  classical
  induction ports with
  | nil => simp [portBits]
  | cons p ps ih =>
    simp only [portBits, sum_add_distrib, ← mul_sum, sum_bif_eq he s, List.length_cons, pow_succ]
    split_ifs <;> omega

/-- **A bit of the sum over a set says whether its port is in the set.** -/
theorem testBit_sum_portBits (ports : List (ℕ × ℕ)) (j : ℕ) :
    (∑ x ∈ s, portBits ports (e x)).testBit j = true ↔ ∃ x ∈ s, ports[j]? = some (e x) := by
  classical
  induction ports generalizing j with
  | nil => simp [portBits]
  | cons p ps ih =>
    simp only [portBits, sum_add_distrib, ← mul_sum, sum_bif_eq he s]
    rcases j with _ | j
    · rw [Nat.testBit_zero]
      split_ifs with h
      · obtain ⟨x, hx, rfl⟩ := h
        simpa using ⟨x, hx, rfl⟩
      · simpa [eq_comm] using h
    · rw [Nat.testBit_succ, show ∀ b, ((if ∃ x ∈ s, e x = p then 1 else 0) + 2 * b) / 2 = b from
        fun b => by split_ifs <;> omega, ih]
      simp

end Sum

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The bits, the marks and the Euler weight of a gap in one number. -/
def portWeight (excl ports : List (ℕ × ℕ)) (d i : ℕ) : ℤ :=
  bif decide ((d, i) ∈ excl) then 0
  else packWeight (portBase ports) (portBits ports (d, i))
    (packWeight (m.gapTotal + 1) (m.markedCode excl d i).natAbs (m.chiCode excl d i))

/-- The places at which the weight may change. -/
def portPlaces (excl ports : List (ℕ × ℕ)) (d : ℕ) : List ℕ :=
  m.changePlaces excl d ++ placesOn ports d ++ (placesOn ports d).map (· + 1)

/-- **The census of the bundle with its ports.** -/
def portCensus (excl ports : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  m.bundleCensus excl (m.portPlaces excl ports) (m.portWeight excl ports)

/-- The ports of the components of an entry, as bits. -/
def portMask (ports : List (ℕ × ℕ)) (v : ℤ) : ℕ :=
  unpackLow (portBase ports) v

/-- The marks of the components of an entry. -/
def portMarks (ports : List (ℕ × ℕ)) (v : ℤ) : ℕ :=
  unpackLow (m.gapTotal + 1) (unpackHigh (portBase ports) v)

/-- The Euler characteristic of the bases of the components of an entry. -/
def portEuler (ports : List (ℕ × ℕ)) (v : ℤ) : ℤ :=
  unpackHigh (m.gapTotal + 1) (unpackHigh (portBase ports) v)

end CompressedPattern

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} {excl : List (ℕ × ℕ)}

/-- Different gaps have different pairs. -/
theorem gapPair_injective : Function.Injective (gapPair : Place P.count → ℕ × ℕ) :=
  fun _ _ e => Place.ext_val (Fin.ext (congrArg Prod.fst e)) (congrArg Prod.snd e)

/-- The value that the census gives to one component. -/
noncomputable def portValue (P : C.Pattern) (m : CompressedPattern) (ports : List (ℕ × ℕ))
    (c : Finset (Place P.count)) : ℤ :=
  packWeight (portBase ports) (∑ x ∈ c, portBits ports (gapPair x))
    (packWeight (m.gapTotal + 1) {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card
      (P.baseEuler c))

namespace IsCompressedBy

variable (h : P.IsCompressedBy m)
include h

/-- There are fewer marks than the base of their packing. -/
theorem card_marks_le (c : Finset (Place P.count)) :
    {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card ≤ m.gapTotal := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  simp [h.gapTotal_eq, Place]

/-- **The numbers of a component are read off its value.** -/
theorem port_read (ports : List (ℕ × ℕ)) (c : Finset (Place P.count)) :
    (CompressedPattern.portMask ports (P.portValue m ports c) =
        ∑ x ∈ c, portBits ports (gapPair x)) ∧
      m.portMarks ports (P.portValue m ports c) =
          {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card ∧
        m.portEuler ports (P.portValue m ports c) = P.baseEuler c := by
  have h₁ : ∑ x ∈ c, portBits ports (gapPair x) < portBase ports :=
    (portBase_eq ports).symm ▸ sum_portBits_lt gapPair_injective c ports
  have h₂ := h.card_marks_le c
  simp only [CompressedPattern.portMask, CompressedPattern.portMarks, CompressedPattern.portEuler,
    portValue, (unpack_packWeight h₁ _).1, (unpack_packWeight h₁ _).2,
    (unpack_packWeight (Nat.lt_succ_of_le h₂) _).1, (unpack_packWeight (Nat.lt_succ_of_le h₂) _).2,
    and_self]

variable (he : P.IsExclusion excl)
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include he hedge

open scoped Classical in
/-- **The port census lists the components of the bundle**, and a zero for each gap that is not
parallel. -/
theorem expandSums_portCensus (ports : List (ℕ × ℕ)) :
    expandSums (m.portCensus excl ports) =
      P.bundleClasses.val.map (P.portValue m ports) +
        Multiset.replicate (univ.filter fun x => ¬ P.IsParallelGap x).card 0 := by
  rw [CompressedPattern.portCensus, h.expandSums_bundleCensus he]
  · congr 1
    refine Multiset.map_congr rfl fun c hc => ?_
    have hcl := isBundleClosed_of_mem_bundleClasses hc
    have hsum : ∑ x ∈ c, ((m.markedCode excl x.1 x.2).natAbs : ℕ) =
        {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card := by
      rw [card_filter]
      refine sum_congr rfl fun x hx => ?_
      rw [h.markedCode_eq he]
      simp [hcl.parallel x hx, apply_ite Int.natAbs]
    rw [portValue, ← hsum, ← sum_chiWeight hedge hc, ← packWeight_sum, ← packWeight_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [CompressedPattern.portWeight, decide_eq_false fun e => (he x).1 e (hcl.parallel x hx),
      cond_false, h.chiCode_eq he hedge]
    rfl
  · intro d i h0 hi hni
    simp only [CompressedPattern.portPlaces, List.mem_append, List.mem_map,
      CompressedPattern.mem_placesOn, not_or, not_exists, not_and] at hni
    obtain ⟨⟨hchange, hport⟩, hsucc⟩ := hni
    have hx : ∀ k, k = i ∨ k = i - 1 → ((d : ℕ), k) ∉ excl ∧ ((d : ℕ), k) ∉ ports := by
      simp only [CompressedPattern.changePlaces, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false, not_exists, not_and, not_or] at hchange
      rintro k (rfl | rfl)
      · exact ⟨fun e => (hchange _ e).1 rfl, hport⟩
      · exact ⟨fun e => (hchange _ e).2.1 (by dsimp only; omega),
          fun e => hsucc _ e (by omega)⟩
    have hbits : ∀ (l : List (ℕ × ℕ)) (g : ℕ × ℕ), g ∉ l → portBits l g = 0 := by
      intro l g
      induction l with
      | nil => simp [portBits]
      | cons p l ih =>
        intro hg
        simp only [List.mem_cons, not_or] at hg
        simp [portBits, ih hg.2, Ne.symm hg.1]
    simp only [CompressedPattern.portWeight, decide_eq_false (hx i (.inl rfl)).1,
      decide_eq_false (hx (i - 1) (.inr rfl)).1, cond_false,
      hbits _ _ (hx i (.inl rfl)).2, hbits _ _ (hx (i - 1) (.inr rfl)).2,
      markedCode_eq_pred (m := m) (excl := excl) (d : ℕ) h0 hchange,
      h.chiCode_eq_pred he hedge d h0 hi hchange]
  · intro x hx
    rw [CompressedPattern.portWeight, decide_eq_true ((he x).2 hx), cond_true]

end IsCompressedBy

end PatternedComplex.Pattern

namespace CompressedPattern

variable {α : Type} [PCode α] {m : α → CompressedPattern} {ports excl : α → List (ℕ × ℕ)}

/-- The base of the bits is computed in polynomial time. -/
theorem polyTime_portBase (hp : PolyTime ports) : PolyTime fun x => portBase (ports x) := by
  obtain ⟨q, hq⟩ := hp.size_le
  refine polyTime_foldl_of_invariant (f := fun (_ : α) b (_ : ℕ × ℕ) => 2 * b)
    (by fun_prop) (polyTime_const 1) hp (fun _ i b => b ≤ 2 ^ i) (q + 1)
    (fun _ => by simp) (fun x i b _ hb => by rw [pow_succ]; omega) fun x i b hi hb => ?_
  rw [size_nat]
  refine (Nat.size_le.2 (hb.trans_lt (Nat.pow_lt_pow_succ one_lt_two))).trans ?_
  have := (length_le_size (ports x)).trans (hq x)
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  omega

/-- The bits of a gap are computed in polynomial time. -/
theorem polyTime_portBits {g : α → ℕ × ℕ} (hp : PolyTime ports) (hg : PolyTime g) :
    PolyTime fun x => portBits (ports x) (g x) := by
  obtain ⟨q, hq⟩ := hp.size_le
  refine (polyTime_foldl_of_invariant
    (f := fun x b p => (bif decide (p = g x) then 1 else 0) + 2 * b)
    (((PolyTime.bif (((PolyTime.snd'.snd.fst.natEq (hg.fst.comp PolyTime.fst')).band
      (PolyTime.snd'.snd.snd.natEq (hg.snd.comp PolyTime.fst'))).congr fun p => by
        simp [Prod.ext_iff]) (polyTime_const 1) (polyTime_const 0)).add
        ((polyTime_const 2).mul PolyTime.snd'.fst)))
    (polyTime_const 0) hp.reverse (fun _ i b => b < 2 ^ i) q (fun _ => by simp)
    (fun x i b _ hb => ?_) fun x i b hi hb => ?_).congr fun x =>
      (portBits_eq_foldl (ports x) (g x)).symm
  · rw [pow_succ]
    cases decide ((ports x).reverse[i] = g x) <;> simp <;> omega
  · rw [size_nat]
    refine (Nat.size_le.2 hb).trans ?_
    rw [List.length_reverse] at hi
    exact hi.trans ((length_le_size (ports x)).trans (hq x))

/-- The weight is computed in polynomial time. -/
theorem polyTime_portWeight {d i : α → ℕ} (hm : PolyTime m) (he : PolyTime excl)
    (hp : PolyTime ports) (hd : PolyTime d) (hi : PolyTime i) :
    PolyTime fun x => (m x).portWeight (excl x) (ports x) (d x) (i x) :=
  PolyTime.bif (polyTime_decide_mem he (hd.prodMk hi)) (polyTime_const 0)
    (polyTime_packWeight (polyTime_portBase hp) (polyTime_portBits hp (hd.prodMk hi))
      (polyTime_packWeight ((polyTime_gapTotal hm).add (polyTime_const 1))
        (polyTime_intNatAbs (polyTime_markedCode hm he hd hi)) (polyTime_chiCode hm he hd hi)))

/-- The places are computed in polynomial time. -/
theorem polyTime_portPlaces {d : α → ℕ} (hm : PolyTime m) (he : PolyTime excl)
    (hp : PolyTime ports) (hd : PolyTime d) :
    PolyTime fun x => (m x).portPlaces (excl x) (ports x) (d x) :=
  ((polyTime_changePlaces hm he hd).append (polyTime_placesOn hp hd)).append
    (PolyTime.map (g := fun (_ : α) k => k + 1) (PolyTime.snd'.add (polyTime_const 1))
      (polyTime_placesOn hp hd))

/-- **The port census is computed in polynomial time.** -/
theorem polyTime_portCensus (hm : PolyTime m) (he : PolyTime excl) (hp : PolyTime ports) :
    PolyTime fun x => (m x).portCensus (excl x) (ports x) :=
  polyTime_bundleCensus hm he
    (polyTime_portPlaces (hm.comp PolyTime.fst') (he.comp PolyTime.fst') (hp.comp PolyTime.fst')
      PolyTime.snd')
    (polyTime_portWeight (hm.comp PolyTime.fst'.fst) (he.comp PolyTime.fst'.fst)
      (hp.comp PolyTime.fst'.fst) PolyTime.fst'.snd PolyTime.snd')

end CompressedPattern

end NormalSurfaces.Knottedness
