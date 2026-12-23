/-
The census of the parallelity bundle as a program.
-/
import Canon.Lemmas.NormalSurfaces.Counting.IterationCost
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleCensus
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedProgram

/-!
# The census of the parallelity bundle as a program

Orbit counting is run within its fuel on the pairings of the bundle and on one integral weight of
the gaps. The result is a list of multiplicities and sums of the weight, computed in polynomial
time, and it lists the components of the parallelity bundle. Several bounded weights are packed
into one, a natural number below a base next to an integer.

## Main definitions

* `CompressedPattern.bundleCensus`: the census.
* `packWeight`: two weights in one.

## Main results

* `IsCompressedBy.expandSums_bundleCensus`: what the census lists.
* `CompressedPattern.polyTime_bundleCensus`: it is computed in polynomial time.
* `packWeight_sum`: sums of packed weights are packed sums.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode Finset

attribute [local instance] intCode

/-- The multiset that a list of values with their multiplicities describes. -/
def expandSums (L : List (ℕ × ℤ)) : Multiset ℤ :=
  (L.map fun x => Multiset.replicate x.1 x.2).sum

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The values of a weight summed over the components of the parallelity bundle, with their
multiplicities: orbit counting run within its fuel. -/
def bundleCensus (excl : List (ℕ × ℕ)) (cand : ℕ → List ℕ) (f : ℕ → ℕ → ℤ) : List (ℕ × ℤ) :=
  let ps := (m.bundlePairings excl).filter fun p =>
    decide (p.low + p.width ≤ m.gapTotal) && decide (p.high + p.width ≤ m.gapTotal)
  let s := State.start m.gapTotal ps (m.bundleJumps cand f) []
  (State.step^[fuel s.pairings.length s.bound] s).found.map fun e => (e.1, e.2.1)

/-- The jumps lie among the gaps. -/
theorem bundleJumps_le (cand : ℕ → List ℕ) (f : ℕ → ℕ → ℤ) :
    ∀ j ∈ m.bundleJumps cand f, j.1 ≤ m.gapTotal := by
  intro j hj
  simp only [bundleJumps, List.mem_flatMap, List.mem_range, changeJumps, List.mem_cons,
    List.mem_map, List.mem_dedup, List.mem_filter, decide_eq_true_eq] at hj
  obtain ⟨d, hd, hj⟩ := hj
  have hmono : m.gapStart d + (m.countAt d + 1) ≤ m.gapTotal := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hd)
    rw [gapTotal, hk, gapStart, gapStart, List.range_add, List.map_append, List.sum_append,
      Nat.succ_eq_add_one, List.range_succ, List.map_append, List.sum_append]
    simp
  rcases hj with rfl | ⟨i, hi, rfl⟩
  · exact hmono
  · rcases hi with rfl | ⟨-, hi⟩ <;> dsimp only <;> omega

end CompressedPattern

namespace PatternedComplex.Pattern.IsCompressedBy

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} {excl : List (ℕ × ℕ)}
  {cand : ℕ → List ℕ} {f : ℕ → ℕ → ℤ}

open scoped Classical in
/-- **The census lists the sums over the components of the bundle**, and a zero for each gap that
is not parallel. -/
theorem expandSums_bundleCensus (h : P.IsCompressedBy m) (he : P.IsExclusion excl)
    (hf : ∀ (d : Fin C.size) i, 0 < i → i ≤ P.count d → i ∉ cand d → f d i = f d (i - 1))
    (hw : ∀ x : Place P.count, ¬ P.IsParallelGap x → f x.1 x.2 = 0) :
    expandSums (m.bundleCensus excl cand f) =
      P.bundleClasses.val.map (fun c => ∑ x ∈ c, f x.1 x.2) +
        Multiset.replicate (univ.filter fun x => ¬ P.IsParallelGap x).card 0 := by
  have hps : (m.bundlePairings excl).filter (fun p => decide (p.low + p.width ≤ m.gapTotal) &&
      decide (p.high + p.width ≤ m.gapTotal)) = m.bundlePairings excl :=
    List.filter_eq_self.2 fun p hp => by simpa using h.bundlePairings_le he p hp
  have hbound := ((State.isValid_start (h.bundlePairings_le he) (m.bundleJumps cand f) (mark := [])
    fun i _ => by simp [valueAt]).iterate_fuel).2
  have key := congrArg (Multiset.map Prod.fst)
    (h.expand_found_bundlePairings he (h.valueAt_bundleJumps cand f hf) hw hbound)
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate] at key
  refine Eq.trans ?_ key
  simp only [CompressedPattern.bundleCensus, hps, expandSums, expand, List.map_map,
    ← Multiset.coe_mapAddMonoidHom, map_list_sum]
  congr 2
  funext e
  simp

end PatternedComplex.Pattern.IsCompressedBy

/-! ### Several weights in one -/

/-- A natural weight below a base and an integral weight in one. -/
def packWeight (B a : ℕ) (b : ℤ) : ℤ :=
  (a : ℤ) + B • b

/-- The natural part of a packed weight. -/
def unpackLow (B : ℕ) (v : ℤ) : ℕ :=
  if 0 ≤ v then v.natAbs % B else B - 1 - (v.natAbs - 1) % B

/-- The integral part of a packed weight. -/
def unpackHigh (B : ℕ) (v : ℤ) : ℤ :=
  if 0 ≤ v then ((v.natAbs / B : ℕ) : ℤ) else -(((v.natAbs - 1) / B + 1 : ℕ) : ℤ)

/-- Packing is undone below the base. -/
theorem unpack_packWeight {B a : ℕ} (h : a < B) (b : ℤ) :
    unpackLow B (packWeight B a b) = a ∧ unpackHigh B (packWeight B a b) = b := by
  rcases Int.eq_nat_or_neg b with ⟨k, rfl | rfl⟩
  · have e : packWeight B a k = ((a + B * k : ℕ) : ℤ) := by simp [packWeight]
    rw [e, unpackLow, unpackHigh, if_pos (Int.natCast_nonneg _), if_pos (Int.natCast_nonneg _),
      Int.natAbs_natCast, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
    exact ⟨rfl, rfl⟩
  · rcases k with _ | k
    · simp [packWeight, unpackLow, unpackHigh, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    · have hBk : B * (k + 1) = B * k + B := Nat.mul_succ B k
      have e : packWeight B a (-((k + 1 : ℕ) : ℤ)) = -((B * (k + 1) - a : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]
        simp [packWeight]
        ring
      rw [e, unpackLow, unpackHigh, if_neg (by omega), if_neg (by omega), Int.natAbs_neg,
        Int.natAbs_natCast, show B * (k + 1) - a - 1 = B - 1 - a + B * k by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact ⟨by omega, rfl⟩

/-- **Sums of packed weights are packed sums.** -/
theorem packWeight_sum {ι : Type*} (s : Finset ι) (B : ℕ) (a : ι → ℕ) (b : ι → ℤ) :
    ∑ i ∈ s, packWeight B (a i) (b i) = packWeight B (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  simp [packWeight, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Polynomial time -/

variable {α : Type} [PCode α]

/-- Packed weights are computed in polynomial time. -/
theorem polyTime_packWeight {B a : α → ℕ} {b : α → ℤ} (hB : PolyTime B) (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun x => packWeight (B x) (a x) (b x) :=
  (polyTime_intAdd (polyTime_intNatDiff ha (polyTime_const 0)) (polyTime_intSMul hB hb)).congr
    fun x => by simp [packWeight]

/-- The natural part is computed in polynomial time. -/
theorem polyTime_unpackLow {B : α → ℕ} {v : α → ℤ} (hB : PolyTime B) (hv : PolyTime v) :
    PolyTime fun x => unpackLow (B x) (v x) := by
  have h := polyTime_intNatAbs hv
  refine (PolyTime.bif (polyTime_intIsNeg hv)
    ((hB.natSub (polyTime_const 1)).natSub ((h.natSub (polyTime_const 1)).natMod hB))
    (h.natMod hB)).congr fun x => ?_
  by_cases hx : v x < 0
  · simp [unpackLow, hx, not_le.2 hx]
  · simp [unpackLow, hx, not_lt.1 hx]

/-- The integral part is computed in polynomial time. -/
theorem polyTime_unpackHigh {B : α → ℕ} {v : α → ℤ} (hB : PolyTime B) (hv : PolyTime v) :
    PolyTime fun x => unpackHigh (B x) (v x) := by
  have h := polyTime_intNatAbs hv
  refine (PolyTime.bif (polyTime_intIsNeg hv)
    (polyTime_intNeg (polyTime_intNatDiff
      (((h.natSub (polyTime_const 1)).natDiv hB).add (polyTime_const 1)) (polyTime_const 0)))
    (polyTime_intNatDiff (h.natDiv hB) (polyTime_const 0))).congr fun x => ?_
  by_cases hx : v x < 0
  · simp [unpackHigh, hx, not_le.2 hx]
  · simp [unpackHigh, hx, not_lt.1 hx]

/-- Pairings that avoid given places are computed in polynomial time. -/
theorem polyTime_reversedPairings {off off' K lo hi : α → ℕ} {pts : α → List ℕ}
    (ho : PolyTime off) (ho' : PolyTime off') (hK : PolyTime K) (hlo : PolyTime lo)
    (hhi : PolyTime hi) (hpts : PolyTime pts) :
    PolyTime fun x => reversedPairings (off x) (off' x) (K x) (lo x) (hi x) (pts x) := by
  unfold reversedPairings freeRuns
  fun_prop

/-- The jumps of a weight on one slot are computed in polynomial time. -/
theorem polyTime_changeJumps {off c : α → ℕ} {cand : α → List ℕ} {f : α → ℕ → ℤ}
    (ho : PolyTime off) (hc : PolyTime c) (hcand : PolyTime cand)
    (hf : PolyTime fun q : α × ℕ => f q.1 q.2) :
    PolyTime fun x => changeJumps (off x) (c x) (cand x) (f x) := by
  have hlist : PolyTime fun x => (0 :: (cand x).filter fun i => decide (i ≤ c x)).dedup :=
    polyTime_dedup ((polyTime_const 0).cons
      (PolyTime.filter (p := fun x i => decide (i ≤ c x))
        (PolyTime.snd'.natLE (hc.comp PolyTime.fst')) hcand))
  have hdiff : PolyTime fun q : α × ℕ =>
      f q.1 q.2 - if q.2 = 0 then 0 else f q.1 (q.2 - 1) := by
    refine (polyTime_intAdd hf (polyTime_intNeg (PolyTime.bif
      (polyTime_natBeq PolyTime.snd' (polyTime_const 0)) (polyTime_const 0)
      (hf.comp (PolyTime.fst'.prodMk (PolyTime.snd'.natSub (polyTime_const 1))))))).congr
          fun q => ?_
    by_cases h : q.2 = 0 <;> simp [h, sub_eq_add_neg, beq_eq_decide]
  exact ((ho.add (hc.add (polyTime_const 1))).prodMk
      (polyTime_intNeg (hf.comp (polyTime_id.prodMk hc)))).cons
    (PolyTime.map (g := fun x i => (off x + i, f x i - if i = 0 then 0 else f x (i - 1)))
      (((ho.comp PolyTime.fst').add PolyTime.snd').prodMk hdiff) hlist)

namespace CompressedPattern

variable {m : α → CompressedPattern}

/-- A sum over a range of a finitely supported list stops at its length. -/
theorem gapStart_eq (m : CompressedPattern) (d : ℕ) : m.gapStart d =
    ((List.range m.2.1.length).map fun e => bif decide (e < d) then m.countAt e else 0).sum +
      d := by
  have key : ∀ k d, ((List.range k).map fun e => m.countAt e).sum + 0 =
      ∑ e ∈ Finset.range k, m.countAt e ∧
      ((List.range k).map fun e => bif decide (e < d) then m.countAt e else 0).sum =
        ∑ e ∈ Finset.range k, bif decide (e < d) then m.countAt e else 0 := by
    intro k d
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ← ih.1, ih.2]
  have h₁ : m.gapStart d = (∑ e ∈ Finset.range d, m.countAt e) + d := by
    induction d with
    | zero => simp [gapStart]
    | succ d ih =>
      rw [gapStart, List.range_succ, List.map_append, List.sum_append, ← gapStart, ih,
        Finset.sum_range_succ]
      simp
      omega
  rw [h₁, (key _ d).2, Nat.add_right_cancel_iff]
  have hzero : ∀ e, m.2.1.length ≤ e → m.countAt e = 0 := fun e he =>
    List.getD_eq_default _ _ he
  rcases le_total d m.2.1.length with h | h
  · rw [← Finset.sum_subset (Finset.range_subset_range.2 h) fun e _ he => by
      simp at he; simp [not_lt.2 he]]
    exact Finset.sum_congr rfl fun e he => by simp [Finset.mem_range.1 he]
  · rw [← Finset.sum_subset (Finset.range_subset_range.2 h) fun e _ he =>
      hzero e (by simpa using he)]
    exact Finset.sum_congr rfl fun e he => by simp [(Finset.mem_range.1 he).trans_le h]

/-- The first number of a gap on a dart is computed in polynomial time. -/
theorem polyTime_gapStart {d : α → ℕ} (hm : PolyTime m) (hd : PolyTime d) :
    PolyTime fun x => (m x).gapStart (d x) :=
  ((polyTime_listSum (PolyTime.map
      (g := fun x e => bif decide (e < d x) then (m x).countAt e else 0)
      (PolyTime.bif (PolyTime.snd'.natLT (hd.comp PolyTime.fst'))
        (polyTime_countAt (hm.comp PolyTime.fst') PolyTime.snd') (polyTime_const 0))
      (PolyTime.listRange hm.snd.fst.length))).add hd).congr fun x => ((m x).gapStart_eq (d x)).symm

/-- The number of all gaps is computed in polynomial time. -/
theorem polyTime_gapTotal (hm : PolyTime m) : PolyTime fun x => (m x).gapTotal :=
  polyTime_gapStart hm hm.fst.natLength

/-- The listed places on a dart are found in polynomial time. -/
theorem polyTime_placesOn {l : α → List (ℕ × ℕ)} {d : α → ℕ} (hl : PolyTime l) (hd : PolyTime d) :
    PolyTime fun x => placesOn (l x) (d x) :=
  PolyTime.map (g := fun (_ : α) (g : ℕ × ℕ) => g.2) PolyTime.snd'.snd
    (PolyTime.filter (p := fun x g => decide (g.1 = d x))
      (PolyTime.snd'.fst.natEq (hd.comp PolyTime.fst')) hl)

/-- **The census is computed in polynomial time.** -/
theorem polyTime_bundleCensus {excl : α → List (ℕ × ℕ)} {cand : α → ℕ → List ℕ}
    {f : α → ℕ → ℕ → ℤ} (hm : PolyTime m) (he : PolyTime excl)
    (hcand : PolyTime fun q : α × ℕ => cand q.1 q.2)
    (hf : PolyTime fun q : (α × ℕ) × ℕ => f q.1.1 q.1.2 q.2) :
    PolyTime fun x => (m x).bundleCensus (excl x) (cand x) (f x) := by
  have hN := polyTime_gapTotal hm
  have hrange : PolyTime fun x => List.range (m x).table.length :=
    PolyTime.listRange hm.fst.length
  -- the variables are `x, d`
  have hm' : PolyTime fun q : α × ℕ => m q.1 := hm.comp PolyTime.fst'
  have he' : PolyTime fun q : α × ℕ => excl q.1 := he.comp PolyTime.fst'
  have hd : PolyTime fun q : α × ℕ => q.2 := PolyTime.snd'
  have hc := polyTime_countAt hm' hd
  have hc₁ := hc.add (polyTime_const 1)
  have hpts := polyTime_placesOn he' hd
  have hflip : PolyTime fun q : α × ℕ => (m q.1).flipPairings (excl q.1) q.2 :=
    polyTime_reversedPairings (polyTime_gapStart hm' hd)
      (polyTime_gapStart hm' (DartTable.polyTime_flipAt hm'.fst hd)) hc (polyTime_const 0) hc₁ hpts
  have hglueAt := DartTable.polyTime_glueAt hm'.fst hd
  have hglue : PolyTime fun q : α × ℕ => (m q.1).gluePairings (excl q.1) q.2 := by
    refine (PolyTime.bif (DartTable.polyTime_decide_kindAt 0 hm'.fst hd)
      (polyTime_reversedPairings (polyTime_gapStart hm' hd) (polyTime_gapStart hm' hglueAt) hc
        (polyTime_const 0) hc₁ (hpts.append (PolyTime.map
          (g := fun q i => (m q.1).countAt q.2 - i)
          ((hc.comp PolyTime.fst').natSub PolyTime.snd')
          (PolyTime.filter (p := fun q i => decide (i ≤ (m q.1).countAt q.2))
            (PolyTime.snd'.natLE (hc.comp PolyTime.fst')) (polyTime_placesOn he' hglueAt)))))
      (polyTime_const [])).congr fun q => ?_
    change (bif decide ((m q.1).table.kindAt q.2 = 0) then _ else _) = _
    by_cases h : (m q.1).table.kindAt q.2 = 0
    · rw [gluePairings, if_pos h, decide_eq_true h, cond_true]
      rfl
    · rw [gluePairings, if_neg h, decide_eq_false h, cond_false]
  have hstrip : PolyTime fun r : (α × ℕ) × ArcBundle =>
      (m r.1.1).stripPairings (excl r.1.1) r.1.2 r.2 :=
    polyTime_reversedPairings (polyTime_gapStart (hm'.comp PolyTime.fst') (hd.comp PolyTime.fst'))
      (polyTime_gapStart (hm'.comp PolyTime.fst') PolyTime.snd'.snd.snd.fst)
      ((PolyTime.snd'.snd.fst.add PolyTime.snd'.snd.snd.snd.fst).add PolyTime.snd'.snd.snd.snd.snd)
      PolyTime.snd'.snd.fst
      ((PolyTime.bif (PolyTime.natLE (PolyTime.snd'.snd.fst.add PolyTime.snd'.snd.snd.snd.snd)
          (hc.comp PolyTime.fst'))
        (PolyTime.snd'.snd.fst.add PolyTime.snd'.snd.snd.snd.snd) (hc.comp PolyTime.fst')).congr
        fun r => by
          by_cases h : r.2.2.1 + r.2.2.2.2.2 ≤ (m r.1.1).countAt r.1.2
          · rw [decide_eq_true h, cond_true]
            exact (min_eq_left h).symm
          · rw [decide_eq_false h, cond_false]
            exact (min_eq_right (not_le.1 h).le).symm)
      (hpts.comp PolyTime.fst')
  have hpairs : PolyTime fun x => (m x).bundlePairings (excl x) :=
    PolyTime.flatMap (g := fun x d => (m x).flipPairings (excl x) d ++
        (m x).gluePairings (excl x) d ++
          ((m x).2.2.filter fun b => decide (b.dart = d)).flatMap
            ((m x).stripPairings (excl x) d))
      ((hflip.append hglue).append (PolyTime.flatMap
        (g := fun (q : α × ℕ) b => (m q.1).stripPairings (excl q.1) q.2 b) hstrip
        (PolyTime.filter (p := fun (q : α × ℕ) (b : ArcBundle) => decide (b.dart = q.2))
          (PolyTime.snd'.fst.natEq (hd.comp PolyTime.fst')) hm'.snd.snd))) hrange
  have hps : PolyTime fun x => ((m x).bundlePairings (excl x)).filter fun p =>
      decide (p.low + p.width ≤ (m x).gapTotal) && decide (p.high + p.width ≤ (m x).gapTotal) :=
    PolyTime.filter (PolyTime.band
      (PolyTime.natLE (by fun_prop) (hN.comp PolyTime.fst'))
      (PolyTime.natLE (by fun_prop) (hN.comp PolyTime.fst'))) hpairs
  have hw : PolyTime fun x => (m x).bundleJumps (cand x) (f x) :=
    PolyTime.flatMap (g := fun x d =>
        changeJumps ((m x).gapStart d) ((m x).countAt d) (cand x d) (f x d))
      (polyTime_changeJumps (f := fun (q : α × ℕ) i => f q.1 q.2 i) (polyTime_gapStart hm' hd) hc
        hcand hf) hrange
  have hstart := polyTime_start hN hps hw (polyTime_const [])
  have hrun := polyTime_iterate_step hN hps hw
    (polyTime_fuel (polyTime_pairings hstart).length (polyTime_bound hstart))
    (fun x p hp => by simpa using (List.mem_filter.1 hp).2)
    fun x => (m x).bundleJumps_le (cand x) (f x)
  exact PolyTime.map (g := fun (_ : α) (e : ℕ × ℤ × Bool) => (e.1, e.2.1))
    (PolyTime.snd'.fst.prodMk PolyTime.snd'.snd.fst) (polyTime_found hrun)

end CompressedPattern

end NormalSurfaces.Knottedness
