/-
The compressed cut evaluated in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CloseList
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedCut
import Canon.Lemmas.NormalSurfaces.Knottedness.TableProgram

/-!
# The maps of a compressed cut, in polynomial time

The maps on the codes of the darts of a cut are computed in polynomial time from the compressed
surface, and along them no number grows beyond the numbers of the data and the seeds.

## Main definitions

* `Knottedness.CompressedPattern.cutSuccs`: the three maps of the cut complex on codes.

## Main results

* `Knottedness.polyTime_closeList`: closing a list with a bound given in unary.
* `CompressedPattern.isReached_cutSuccs_le`: the bound along the maps.
-/

namespace NormalSurfaces.Knottedness

open Complexity Complexity.PCode

variable {γ α : Type} [PCode γ] [PCode α] [DecidableEq α]

/-- Membership in a list is decided in polynomial time, when equality is. -/
theorem polyTime_decideMem (heq : PolyTime fun p : α × α => decide (p.1 = p.2)) {l : γ → List α}
    {a : γ → α} (hl : PolyTime l) (ha : PolyTime a) :
    PolyTime fun c => decide (a c ∈ l c) := by
  refine (PolyTime.all (p := fun c x => !decide (x = a c))
    (heq.comp (PolyTime.snd'.prodMk (ha.comp PolyTime.fst'))).bnot hl).bnot.congr fun c => ?_
  induction l c with
  | nil => simp
  | cons x m ih =>
    rw [List.all_cons, Bool.not_and, ih, Bool.not_not]
    by_cases h : x = a c <;> simp [h, Ne.symm]

/-- A list without repetitions of the same members, when equality is decided in polynomial
time. -/
theorem polyTime_dedup_of_eq (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    {l : γ → List α} (hl : PolyTime l) : PolyTime fun c => (l c).dedup := by
  let f : List α → α → List α := fun acc x => if x ∈ acc then acc else x :: acc
  have hfold : ∀ m : List α, m.reverse.foldl f [] = m.dedup := fun m => by
    induction m with
    | nil => rfl
    | cons x m ih =>
      rw [List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      by_cases h : x ∈ m
      · simp [f, List.dedup_cons_of_mem h, h]
      · simp [f, List.dedup_cons_of_notMem h, h]
  have hf : PolyTime fun p : γ × List α × α => f p.2.1 p.2.2 :=
    PolyTime.ite (polyTime_decideMem heq PolyTime.snd'.fst PolyTime.snd'.snd) PolyTime.snd'.fst
      (PolyTime.snd'.snd.cons PolyTime.snd'.fst)
  have hsize : ∀ m : List α, size m.dedup ≤ size m := fun m => by
    induction m with
    | nil => simp
    | cons x m ih =>
      by_cases h : x ∈ m
      · rw [List.dedup_cons_of_mem h, size_cons]
        omega
      · rw [List.dedup_cons_of_notMem h, size_cons, size_cons]
        omega
  obtain ⟨q, hq⟩ := hl.size_le
  refine (PolyTime.foldl (f := fun (_ : γ) => f) (init := fun _ => ([] : List α))
    (l := fun c => (l c).reverse) hf (polyTime_const _) (PolyTime.reverse hl) q
    fun c i _ => ?_).congr fun c => hfold (l c)
  rw [List.take_reverse, hfold]
  exact (hsize _).trans ((size_drop_le _ _).trans (hq c))

/-- Closing a list under successors takes polynomial time when the bound is given in unary and
the members reached are small. -/
theorem polyTime_closeList (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    {succs : γ → α → List α} {bound : γ → ℕ} {S : γ → List α}
    (hsuccs : PolyTime fun p : γ × α => succs p.1 p.2)
    (hbound : PolyTime fun c => List.replicate (bound c) ()) (hS : PolyTime S) (q : Polynomial ℕ)
    (hq : ∀ c b, IsReached (succs c) (S c) b → size b ≤ q.eval (size c)) :
    PolyTime fun c => closeList (succs c) (bound c) (S c) := by
  have hgrow : PolyTime fun p : γ × List α => growList (succs p.1) (bound p.1) p.2 :=
    PolyTime.ite (PolyTime.natLE PolyTime.snd'.natLength
        (PolyTime.of_unary (hbound.comp PolyTime.fst')))
      (polyTime_dedup_of_eq heq (PolyTime.snd'.append (PolyTime.flatMap
        (g := fun (p : γ × List α) x => succs p.1 x)
        (hsuccs.comp ((PolyTime.fst'.comp PolyTime.fst').prodMk PolyTime.snd')) PolyTime.snd')))
      PolyTime.snd'
  obtain ⟨r, hr⟩ := hsuccs.size_le
  obtain ⟨qs, hqs⟩ := hS.size_le
  obtain ⟨qb, hqb⟩ := hbound.size_le
  simp only [size_replicate_unit] at hqb
  let T : γ → ℕ := fun c =>
    (S c).length + bound c + bound c * r.eval (size c + q.eval (size c))
  refine polyTime_iterate_of_invariant (f := fun c => growList (succs c) (bound c))
    (n := fun c => bound c + 1) hgrow (polyTime_dedup_of_eq heq hS)
    ((hbound.append (polyTime_const [()])).congr fun c => by simp [← List.replicate_succ'])
    (fun c _ L => L.length ≤ T c ∧ ∀ b ∈ L, IsReached (succs c) (S c) b)
    ((qs + qb + qb * r.comp (Polynomial.X + q)) * (q + 1))
    (fun c => ⟨(List.dedup_sublist _).length_le.trans
        (Nat.le_add_right_of_le (Nat.le_add_right _ _)),
      fun b hb => ⟨b, List.mem_dedup.1 hb, .refl⟩⟩) (fun c i L _ hL => ?_) fun c i L _ hL => ?_
  · unfold growList
    split_ifs with hlen
    · refine ⟨(List.dedup_sublist _).length_le.trans ?_, fun b hb => ?_⟩
      · have hflat : ∀ M : List α, (∀ b ∈ M, IsReached (succs c) (S c) b) →
            (M.flatMap (succs c)).length ≤ M.length * r.eval (size c + q.eval (size c)) := by
          intro M hM
          induction M with
          | nil => simp
          | cons x M ih =>
            have h₁ := ih fun b hb => hM b (List.mem_cons_of_mem _ hb)
            have h₂ : (succs c x).length ≤ r.eval (size c + q.eval (size c)) :=
              (length_le_size _).trans ((hr (c, x)).trans (Polynomial.eval_mono_nat r
                ((size_prod _).le.trans
                  (Nat.add_le_add_left (hq c x (hM x List.mem_cons_self)) _))))
            rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            omega
        have h₃ := Nat.mul_le_mul_right (r.eval (size c + q.eval (size c))) hlen
        have h₄ := hflat L hL.2
        simp only [List.length_append, T]
        omega
      · rcases List.mem_append.1 (List.mem_dedup.1 hb) with hb | hb
        · exact hL.2 b hb
        · obtain ⟨a, ha, hab⟩ := List.mem_flatMap.1 hb
          obtain ⟨s, hs, hsa⟩ := hL.2 a ha
          exact ⟨s, hs, hsa.tail hab⟩
    · exact hL
  · have hlist : ∀ M : List α, (∀ b ∈ M, size b ≤ q.eval (size c)) →
        size M ≤ M.length * (q.eval (size c) + 1) := by
      intro M hM
      induction M with
      | nil => simp [size_nil]
      | cons x M ih =>
        rw [size_cons, List.length_cons, Nat.succ_mul]
        have := hM x List.mem_cons_self
        have := ih fun b hb => hM b (List.mem_cons_of_mem _ hb)
        omega
    refine (hlist L fun b hb => hq c b (hL.2 b hb)).trans ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
      Polynomial.eval_one]
    refine Nat.mul_le_mul_right _ (hL.1.trans ?_)
    exact Nat.add_le_add (Nat.add_le_add ((length_le_size _).trans (hqs c)) (hqb c))
      (Nat.mul_le_mul_right _ (hqb c))

/-- Two pairs of numbers are compared in polynomial time. -/
theorem polyTime_placeEq : PolyTime fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (p.1 = p.2) :=
  ((PolyTime.natEq PolyTime.fst'.fst PolyTime.snd'.fst).band
    (PolyTime.natEq PolyTime.fst'.snd PolyTime.snd'.snd)).congr fun p => by
      obtain ⟨⟨a, b⟩, c, d⟩ := p
      simp [Bool.decide_and]

/-- Equality of codes is decided in polynomial time. -/
theorem polyTime_cutCodeEq : PolyTime fun p : CutCode × CutCode => decide (p.1 = p.2) := by
  refine (((PolyTime.of_finite fun x : Fin 3 × Fin 3 => decide (x.1 = x.2)).comp
    (PolyTime.fst'.fst.prodMk PolyTime.snd'.fst)).band
    ((PolyTime.natEq PolyTime.fst'.snd.fst PolyTime.snd'.snd.fst).band
      (PolyTime.natEq PolyTime.fst'.snd.snd PolyTime.snd'.snd.snd))).congr fun p => ?_
  obtain ⟨⟨k, d, i⟩, k', d', i'⟩ := p
  simp [Bool.decide_and]

namespace CompressedPattern

variable (m : CompressedPattern)

/-- The successors of a code: the three maps of the cut complex. -/
def cutSuccs (a : CutCode) : List CutCode :=
  [m.rotCode a, m.flipCode a, m.glueCode a]

/-- A number above all darts and numbers of points that the maps write. -/
def writtenBound : ℕ :=
  (m.table.map fun r => r.1 + r.2.1 + r.2.2.2.1).sum + m.2.1.sum +
    (m.2.2.map fun b => b.dart' + b.first' + b.width).sum

/-- The maps write no large numbers. -/
theorem cutSuccs_le {a b : CutCode} {B : ℕ} (hB : m.writtenBound ≤ B) (hd : a.2.1 ≤ B)
    (hi : a.2.2 ≤ B + 1) (h₀ : a.1 ≠ 0 → a.2.2 ≤ B) (h : b ∈ m.cutSuccs a) :
    b.2.1 ≤ B ∧ b.2.2 ≤ B + 1 ∧ (b.1 ≠ 0 → b.2.2 ≤ B) := by
  have hsum : ∀ (l : List ℕ) (d : ℕ), l.getD d 0 ≤ l.sum := fun l d => by
    rcases lt_or_ge d l.length with hd | hd
    · rw [List.getD_eq_getElem _ _ hd]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hd)
    · rw [List.getD_eq_default _ _ hd]
      exact Nat.zero_le _
  unfold writtenBound at hB
  have hget : ∀ d, m.table.rotAt d ≤ B ∧ m.table.flipAt d ≤ B ∧ m.table.glueAt d ≤ B := fun d => by
    rcases lt_or_ge d m.table.length with hd | hd
    · have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
        (f := fun r : ℕ × ℕ × Fin 3 × ℕ × Bool => r.1 + r.2.1 + r.2.2.2.1) (List.getElem_mem hd))
      simp only [DartTable.rotAt, DartTable.flipAt, DartTable.glueAt, DartTable.row,
        List.getD_eq_getElem _ _ hd]
      omega
    · simp [DartTable.rotAt, DartTable.flipAt, DartTable.glueAt, DartTable.row, hd]
  have hcount : ∀ d, m.countAt d ≤ B := fun d => (hsum m.2.1 d).trans (by omega)
  have harc : ∀ d i, d ≤ B → i ≤ B → (m.arcAt d i).1 ≤ B ∧ (m.arcAt d i).2 ≤ B := by
    intro d i hd hi
    rcases hf : m.2.2.find? (fun b => b.covers d i) with _ | e
    · simp [arcAt, hf, hd, hi]
    · have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
        (f := fun b : ArcBundle => b.dart' + b.first' + b.width) (List.mem_of_find?_eq_some hf))
      simp only [arcAt, hf, Option.map_some, Option.getD_some]
      omega
  have hnext : ∀ a : CutCode, a.2.1 ≤ B → (a.1 ≠ 0 → a.2.2 ≤ B) →
      (m.nextCode a).2.1 ≤ B ∧ (m.nextCode a).2.2 ≤ B + 1 ∧
        ((m.nextCode a).1 ≠ 0 → (m.nextCode a).2.2 ≤ B) := by
    intro a hd h₀
    unfold nextCode
    split_ifs with h0 hlt ha
    · exact ⟨hd, (hlt.le.trans (hcount _)).trans (Nat.le_succ B),
        fun _ => hlt.le.trans (hcount _)⟩
    · exact ⟨(hget _).1, Nat.zero_le _, fun h => absurd rfl h⟩
    · obtain ⟨e₁, e₂⟩ := harc _ _ hd (h₀ h0)
      exact ⟨e₁, Nat.succ_le_succ e₂, fun h => absurd rfl h⟩
    · obtain ⟨e₁, e₂⟩ := harc (m.table.flipAt a.2.1) (m.countAt a.2.1 - 1 - a.2.2) (hget _).2.1
        (((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans (hcount _))
      exact ⟨e₁, e₂.trans (Nat.le_succ B), fun _ => e₂⟩
  have hflip : (m.flipCode a).2.1 ≤ B ∧ (m.flipCode a).2.2 ≤ B + 1 ∧
      ((m.flipCode a).1 ≠ 0 → (m.flipCode a).2.2 ≤ B) := by
    unfold flipCode
    split_ifs with h0 ha
    · exact ⟨(hget _).2.1, ((Nat.sub_le _ _).trans (hcount _)).trans (Nat.le_succ B),
        fun h => absurd rfl h⟩
    · exact ⟨hd, hi, fun _ => h₀ h0⟩
    · exact ⟨hd, hi, fun _ => h₀ h0⟩
  have hglue : (m.glueCode a).2.1 ≤ B ∧ (m.glueCode a).2.2 ≤ B + 1 ∧
      ((m.glueCode a).1 ≠ 0 → (m.glueCode a).2.2 ≤ B) := by
    have hc := ((Nat.sub_le (m.countAt (m.arcAt a.2.1 a.2.2).1 - 1) (m.arcAt a.2.1 a.2.2).2).trans
      (Nat.sub_le _ _)).trans (hcount _)
    unfold glueCode
    split_ifs with h0 hk ha hk'
    · exact ⟨(hget _).2.2, ((Nat.sub_le _ _).trans (hcount _)).trans (Nat.le_succ B),
        fun h => absurd rfl h⟩
    all_goals first
      | exact ⟨hd, hi, h₀⟩
      | exact ⟨(hget _).2.2, hc.trans (Nat.le_succ B), fun _ => hc⟩
  simp only [cutSuccs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact hnext _ hflip.1 hflip.2.2
  · exact hflip
  · exact hglue

/-- The maps reach only small numbers from small seeds. -/
theorem isReached_cutSuccs_le {S : List CutCode} {a : CutCode} {B : ℕ}
    (hB : m.writtenBound ≤ B) (hS : ∀ s ∈ S, s.2.1 + s.2.2 ≤ B)
    (h : IsReached m.cutSuccs S a) : a.2.1 ≤ B ∧ a.2.2 ≤ B + 1 := by
  obtain ⟨s, hs, hr⟩ := h
  suffices H : a.2.1 ≤ B ∧ a.2.2 ≤ B + 1 ∧ (a.1 ≠ 0 → a.2.2 ≤ B) from ⟨H.1, H.2.1⟩
  induction hr with
  | refl =>
    have := hS s hs
    exact ⟨by omega, by omega, fun _ => by omega⟩
  | tail _ h ih => exact m.cutSuccs_le hB ih.1 ih.2.1 ih.2.2 h

variable {m : γ → CompressedPattern}

/-- The table of a compressed surface. -/
theorem polyTime_table (hm : PolyTime m) : PolyTime fun c => (m c).table :=
  hm.fst

/-- The number of points on a dart is found in polynomial time. -/
theorem polyTime_countAt {d : γ → ℕ} (hm : PolyTime m) (hd : PolyTime d) :
    PolyTime fun c => (m c).countAt (d c) :=
  PolyTime.listGetD_nat hm.snd.fst hd (polyTime_const 0)

/-- The other end of an arc is found in polynomial time. -/
theorem polyTime_arcAt {d i : γ → ℕ} (hm : PolyTime m) (hd : PolyTime d) (hi : PolyTime i) :
    PolyTime fun c => (m c).arcAt (d c) (i c) := by
  have hb : PolyTime fun p : γ × ArcBundle => p.2 := PolyTime.snd'
  have hcov : PolyTime fun p : γ × ArcBundle => p.2.covers (d p.1) (i p.1) :=
    ((PolyTime.natEq hb.fst (hd.comp PolyTime.fst')).band
      (PolyTime.natLE hb.snd.fst (hi.comp PolyTime.fst'))).band
      (PolyTime.natLT (hi.comp PolyTime.fst') (hb.snd.fst.add hb.snd.snd.snd.snd))
  have hval : PolyTime fun p : γ × ArcBundle =>
      (p.2.dart', p.2.first' + p.2.width - 1 - (i p.1 - p.2.first)) :=
    hb.snd.snd.fst.prodMk (PolyTime.natSub (PolyTime.natSub
      (hb.snd.snd.snd.fst.add hb.snd.snd.snd.snd) (polyTime_const 1))
      (PolyTime.natSub (hi.comp PolyTime.fst') hb.snd.fst))
  refine (polyTime_optionElim (g := fun c (b : ArcBundle) =>
      (b.dart', b.first' + b.width - 1 - (i c - b.first))) hval
    (PolyTime.filter (p := fun c (b : ArcBundle) => b.covers (d c) (i c)) hcov hm.snd.snd).head?
    (hd.prodMk hi)).congr fun c => ?_
  rw [arcAt, List.head?_filter]
  cases List.find? _ _ <;> rfl

variable {a : γ → CutCode}

/-- Whether the sort of a code is a given one is decided in polynomial time. -/
theorem polyTime_decide_sort (i : Fin 3) (ha : PolyTime a) :
    PolyTime fun c => decide ((a c).1 = i) :=
  (PolyTime.of_fin fun k => decide (k = i)).comp ha.fst

/-- The next code along a rim is computed in polynomial time. -/
theorem polyTime_nextCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).nextCode (a c) := by
  have hc := polyTime_countAt hm ha.snd.fst
  have harc := polyTime_arcAt hm ha.snd.fst ha.snd.snd
  exact PolyTime.ite (polyTime_decide_sort 0 ha)
    (PolyTime.ite (PolyTime.natLT ha.snd.snd hc) ((polyTime_const 1).prodMk ha.snd)
      ((polyTime_const 0).prodMk ((DartTable.polyTime_nextAt (polyTime_table hm) ha.snd.fst).prodMk
        (polyTime_const 0))))
    (PolyTime.ite (polyTime_decide_sort 1 ha)
      ((polyTime_const 0).prodMk (harc.fst.prodMk (harc.snd.add (polyTime_const 1))))
      ((polyTime_const 2).prodMk (polyTime_arcAt hm
        (DartTable.polyTime_flipAt (polyTime_table hm) ha.snd.fst)
        (PolyTime.natSub (PolyTime.natSub hc (polyTime_const 1)) ha.snd.snd))))

/-- The flipped code is computed in polynomial time. -/
theorem polyTime_flipCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).flipCode (a c) :=
  PolyTime.ite (polyTime_decide_sort 0 ha)
    ((polyTime_const 0).prodMk ((DartTable.polyTime_flipAt (polyTime_table hm) ha.snd.fst).prodMk
      (PolyTime.natSub (polyTime_countAt hm ha.snd.fst) ha.snd.snd)))
    (PolyTime.ite (polyTime_decide_sort 1 ha) ((polyTime_const 2).prodMk ha.snd)
      ((polyTime_const 1).prodMk ha.snd))

/-- The rotated code is computed in polynomial time. -/
theorem polyTime_rotCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).rotCode (a c) :=
  polyTime_nextCode hm (polyTime_flipCode hm ha)

/-- The glued code is computed in polynomial time. -/
theorem polyTime_glueCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).glueCode (a c) := by
  have ht := polyTime_table hm
  have harc := polyTime_arcAt hm ha.snd.fst ha.snd.snd
  have hk := DartTable.polyTime_decide_kindAt 0 ht ha.snd.fst
  exact PolyTime.ite (polyTime_decide_sort 0 ha)
    (PolyTime.ite hk ((polyTime_const 0).prodMk ((DartTable.polyTime_glueAt ht ha.snd.fst).prodMk
      (PolyTime.natSub (polyTime_countAt hm ha.snd.fst) ha.snd.snd))) ha)
    (PolyTime.ite (polyTime_decide_sort 1 ha)
      (PolyTime.ite hk ((polyTime_const 1).prodMk ((DartTable.polyTime_glueAt ht harc.fst).prodMk
        (PolyTime.natSub (PolyTime.natSub (polyTime_countAt hm harc.fst) (polyTime_const 1))
          harc.snd))) ha) ha)

/-- The kind of a code is computed in polynomial time. -/
theorem polyTime_kindCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).kindCode (a c) :=
  PolyTime.ite (polyTime_decide_sort 2 ha) (polyTime_const 1)
    (DartTable.polyTime_kindAt (polyTime_table hm) ha.snd.fst)

/-- The mark of a code is computed in polynomial time. -/
theorem polyTime_markCode (hm : PolyTime m) (ha : PolyTime a) :
    PolyTime fun c => (m c).markCode (a c) :=
  PolyTime.ite (polyTime_decide_sort 0 ha)
    (DartTable.polyTime_markAt (polyTime_table hm) ha.snd.fst)
    (DartTable.polyTime_decide_kindAt 1 (polyTime_table hm) ha.snd.fst)

/-- The test of strips is computed in polynomial time. -/
theorem polyTime_isStripCode {d i : γ → ℕ} (hm : PolyTime m) (hd : PolyTime d) (hi : PolyTime i) :
    PolyTime fun c => (m c).isStripCode (d c) (i c) := by
  have h := polyTime_arcAt hm hd hi
  have h' := polyTime_arcAt hm hd (PolyTime.natSub hi (polyTime_const 1))
  exact (((PolyTime.natLT (polyTime_const 0) hi).band
    (PolyTime.natLT hi (polyTime_countAt hm hd))).band (PolyTime.natEq h.fst h'.fst)).band
    (PolyTime.natEq (h.snd.add (polyTime_const 1)) h'.snd)

end CompressedPattern

end NormalSurfaces.Knottedness
