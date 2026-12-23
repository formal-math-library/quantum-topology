/-
The growth of a set of edges, checked on lists in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.IntDet
import Canon.Lemmas.NormalSurfaces.Closing.Basic
import Canon.Lemmas.NormalSurfaces.Verifier.CocycleCertificate
import Canon.Lemmas.NormalSurfaces.Verifier.ManifoldCheck

/-!
# The check that a gluing closes

A growth is written as a list of numbers, one for each move: `4 * e + k` adds the edge with the
number `e`, as a tree edge when `k` is its first corner and otherwise as the third side of the
triangle through the corner `k`.  The check keeps the edges added so far and a label of every
vertex, equal labels meaning connected through these edges.

## Main results

* `NormalSurfaces.isClosesList`, computed in polynomial time by
  `NormalSurfaces.polyTime_isClosesList`.
* `NormalSurfaces.exists_isClosesList_iff`: some short list of moves passes exactly when the
  gluing closes.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity Complexity.PCode NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The marked end pairs with those of one more class and of its reverse. -/
def addEdgeList (c : List ℕ) (S : List Bool) (e : ℕ) : List Bool :=
  (List.range (16 * c.headI)).map fun k =>
    S.getD k false || (isSameClass c e k || isSameClass c (reverseCode e) k)

/-- Every end pair labelled by the first number in its class. -/
def classLabels (c : List ℕ) : List ℕ :=
  (List.range (16 * c.headI)).map fun k =>
    ((List.range (16 * c.headI)).filter fun j => isSameClass c k j).headI

/-- Whether the move `m` may be applied to the marks and labels `s`. -/
def isGrowthMove (c : List ℕ) (s : List Bool × List ℕ) (m : ℕ) : Bool :=
  decide (m / 4 < 16 * c.headI) && (!(m / 16 % 4 == m / 4 % 4) &&
    bif m % 4 == m / 16 % 4 then
      !(s.2.getD (pairCode (m / 64) (m / 16 % 4) (m / 16 % 4)) 0 ==
        s.2.getD (pairCode (m / 64) (m / 4 % 4) (m / 4 % 4)) 0)
    else
      !(m % 4 == m / 4 % 4) && (s.1.getD (pairCode (m / 64) (m / 16 % 4) (m % 4)) false &&
        (s.1.getD (pairCode (m / 64) (m % 4) (m / 4 % 4)) false && !s.1.getD (m / 4) false)))

/-- The marks and labels after the move `m`. -/
def growStep (c : List ℕ) (s : List Bool × List ℕ) (m : ℕ) : List Bool × List ℕ :=
  (addEdgeList c s.1 (m / 4), s.2.map fun w =>
    bif w == s.2.getD (pairCode (m / 64) (m / 4 % 4) (m / 4 % 4)) 0 then
      s.2.getD (pairCode (m / 64) (m / 16 % 4) (m / 16 % 4)) 0
    else w)

/-- A list of moves applied from no edge on, as long as all of them may be applied. -/
def growthRun (c moves : List ℕ) : Bool × List Bool × List ℕ :=
  moves.foldl (fun s m => bif s.1 && isGrowthMove c s.2 m then (true, growStep c s.2 m)
    else (false, s.2)) (true, [], classLabels c)

/-- The moves may all be applied and reach every edge. -/
def isClosesList (c moves : List ℕ) : Bool :=
  (growthRun c moves).1 && allBelow (16 * c.headI) fun e =>
    (e / 4 % 4 == e % 4) || (growthRun c moves).2.1.getD e false

section PolyTime

variable {α : Type} [PCode α] {c moves : α → List ℕ} {e : α → ℕ} {S : α → List Bool}

/-- Adding an edge to the marks is computed in polynomial time. -/
theorem polyTime_addEdgeList (hc : PolyTime c) (hS : PolyTime S) (he : PolyTime e)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => addEdgeList (c x) (S x) (e x) := by
  have he₁ : PolyTime fun q : α × ℕ => e q.1 := he.comp PolyTime.fst'
  have hrev := polyTime_reverseCode he₁
  exact PolyTime.map
    ((polyTime_getD_nat (hS.comp PolyTime.fst') PolyTime.snd').bor
      ((polyTime_isSameClass (hc.comp PolyTime.fst') he₁ PolyTime.snd' fun q => hle q.1).bor
        (polyTime_isSameClass (hc.comp PolyTime.fst') hrev PolyTime.snd' fun q => hle q.1)))
    (PolyTime.listRange (polyTime_unary_numCodes hc hle))

/-- The labels of the classes are computed in polynomial time. -/
theorem polyTime_classLabels (hc : PolyTime c) (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => classLabels (c x) := by
  have hN := polyTime_unary_numCodes hc hle
  exact PolyTime.map (polyTime_headI (PolyTime.filter
      (polyTime_isSameClass (hc.comp (PolyTime.fst'.comp PolyTime.fst'))
        (PolyTime.snd'.comp PolyTime.fst') PolyTime.snd' fun q => hle q.1.1)
      (PolyTime.listRange (hN.comp PolyTime.fst'))))
    (PolyTime.listRange hN)

/-- **The check that a gluing closes is computed in polynomial time.** -/
theorem polyTime_isClosesList (hc : PolyTime c) (hm : PolyTime moves)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isClosesList (c x) (moves x) := by
  have hN := polyTime_unary_numCodes hc hle
  -- the variables of a round are `x, s, m`, those of the relabelling `(x, s, m), w`
  have hx : PolyTime fun p : α × (Bool × List Bool × List ℕ) × ℕ => p.1 := PolyTime.fst'
  have hs : PolyTime fun p : α × (Bool × List Bool × List ℕ) × ℕ => p.2.1 :=
    PolyTime.fst'.comp PolyTime.snd'
  have hm' : PolyTime fun p : α × (Bool × List Bool × List ℕ) × ℕ => p.2.2 :=
    PolyTime.snd'.comp PolyTime.snd'
  have he := PolyTime.natDiv hm' (polyTime_const 4)
  have ht := PolyTime.natDiv hm' (polyTime_const 64)
  have hi := PolyTime.natMod (PolyTime.natDiv hm' (polyTime_const 16)) (polyTime_const 4)
  have hj := PolyTime.natMod he (polyTime_const 4)
  have hk := PolyTime.natMod hm' (polyTime_const 4)
  have hlab := fun {i : α × (Bool × List Bool × List ℕ) × ℕ → ℕ} (hi : PolyTime i) =>
    polyTime_getD_nat (d := 0) hs.snd.snd (polyTime_pairCode ht hi hi)
  have hmark := fun {i j : α × (Bool × List Bool × List ℕ) × ℕ → ℕ} (hi : PolyTime i)
      (hj : PolyTime j) => polyTime_getD_nat (d := false) hs.snd.fst (polyTime_pairCode ht hi hj)
  have hmove : PolyTime fun p : α × (Bool × List Bool × List ℕ) × ℕ =>
      isGrowthMove (c p.1) p.2.1.2 p.2.2 :=
    (he.natLT ((polyTime_const 16).mul (polyTime_headI (hc.comp hx)))).band
      ((polyTime_natBeq hi hj).bnot.band (PolyTime.bif (polyTime_natBeq hk hi)
        (polyTime_natBeq (hlab hi) (hlab hj)).bnot
        ((polyTime_natBeq hk hj).bnot.band ((hmark hi hk).band ((hmark hk hj).band
          (polyTime_getD_nat hs.snd.fst he).bnot)))))
  have hgrow : PolyTime fun p : α × (Bool × List Bool × List ℕ) × ℕ =>
      growStep (c p.1) p.2.1.2 p.2.2 :=
    (polyTime_addEdgeList (hc.comp hx) hs.snd.fst he fun p => hle p.1).prodMk
      (PolyTime.map (PolyTime.bif (polyTime_natBeq PolyTime.snd' ((hlab hj).comp PolyTime.fst'))
        ((hlab hi).comp PolyTime.fst') PolyTime.snd') hs.snd.snd)
  have hround : PolyTime fun p : α × (Bool × List Bool × List ℕ) × ℕ =>
      bif p.2.1.1 && isGrowthMove (c p.1) p.2.1.2 p.2.2 then
        ((true, growStep (c p.1) p.2.1.2 p.2.2) : Bool × List Bool × List ℕ)
      else (false, p.2.1.2) :=
    PolyTime.bif (hs.fst.band hmove) ((polyTime_const true).prodMk hgrow)
      ((polyTime_const false).prodMk hs.snd)
  obtain ⟨q, hq⟩ := (polyTime_classLabels hc hle).size_le
  obtain ⟨r, hr⟩ := hN.size_le
  have hrun : PolyTime fun x => growthRun (c x) (moves x) := by
    refine polyTime_foldl_of_invariant
      (f := fun x s m => bif s.1 && isGrowthMove (c x) s.2 m then (true, growStep (c x) s.2 m)
        else (false, s.2)) hround
      ((polyTime_const true).prodMk ((polyTime_const []).prodMk (polyTime_classLabels hc hle))) hm
      (fun x _ s => s.2.1.length ≤ 16 * (c x).headI ∧
        s.2.2.length ≤ (classLabels (c x)).length ∧
        ∀ v ∈ s.2.2, size v ≤ size (classLabels (c x)))
      (2 + 2 * r + q * (q + 1)) (fun x => ⟨Nat.zero_le _, le_rfl, fun v hv => size_le_of_mem hv⟩)
      ?_ ?_
    · intro x i s _ hs
      cases s.1 && isGrowthMove (c x) s.2 (moves x)[i]
      · exact hs
      · refine ⟨by simp [growStep, addEdgeList], by simpa [growStep] using hs.2.1, fun v hv => ?_⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
        rw [Bool.cond_eq_ite]
        split_ifs
        · generalize pairCode ((moves x)[i] / 64) _ _ = k
          rcases lt_or_ge k s.2.2.length with h | h
          · rw [List.getD_eq_getElem _ _ h]
            exact hs.2.2 _ (List.getElem_mem h)
          · rw [List.getD_eq_default _ _ h, size_nat, Nat.size_zero]
            exact Nat.zero_le _
        · exact hs.2.2 w hw
    · intro x i s _ hs
      obtain ⟨b, S, R⟩ := s
      have hR := IntDet.size_list_le R _ hs.2.2
      have h₁ := (length_le_size (List.replicate (16 * (c x).headI) ())).trans (hr x)
      have h₂ := hq x
      have h₃ := hs.2.1.trans (length_le_size _)
      have h₄ : R.length * (size (classLabels (c x)) + 1) ≤
          q.eval (size x) * (q.eval (size x) + 1) :=
        Nat.mul_le_mul (h₃.trans h₂) (by omega)
      have h₅ := hs.1
      have h₆ := (size_list_bool S).le
      have : size b = 1 := rfl
      simp only [size_prod, this, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one, List.length_replicate] at *
      omega
  exact hrun.fst.band (polyTime_allBelow hN ((polyTime_natBeq
    (PolyTime.natMod (PolyTime.natDiv PolyTime.snd' (polyTime_const 4)) (polyTime_const 4))
    (PolyTime.natMod PolyTime.snd' (polyTime_const 4))).bor
    (polyTime_getD_nat (hrun.comp PolyTime.fst').snd.fst PolyTime.snd')))

end PolyTime

/-! ### What the check says -/

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The number of an end pair. -/
private abbrev code (x : Fin n × Fin 4 × Fin 4) : ℕ := pairCode x.1 x.2.1 x.2.2

/-- The marks are those of the set and equal labels of vertices mean connected through it. -/
def IsGrowthState (K : Set g.EndPair) (s : List Bool × List ℕ) : Prop :=
  (∀ x, s.1.getD (code x) false = true ↔ g.endPair x ∈ K) ∧
    s.2.length = 16 * n ∧
    ∀ (t u : Fin n) (i j : Fin 4),
      s.2.getD (code (t, i, i)) 0 = s.2.getD (code (u, j, j)) 0 ↔
        EdgesConnect g K (g.endPair (t, i, i)) (g.endPair (u, j, j))

/-- The class test at the numbers of two end pairs. -/
theorem isSameClass_code (x y : Fin n × Fin 4 × Fin 4) :
    isSameClass g.numberList (code x) (code y) = true ↔ g.endPair x = g.endPair y :=
  (g.isSameClass_iff (pairIndex x) (pairIndex y)).trans
    (by rw [codePair_pairIndex, codePair_pairIndex])

/-- Without edges the labels of the classes give a growth state of the empty set. -/
theorem isGrowthState_start : IsGrowthState g ∅ ([], classLabels g.numberList) := by
  refine ⟨fun x => by simp, by simp [classLabels, g.headI_numberList], fun t u i j => ?_⟩
  have hget : ∀ x : Fin n × Fin 4 × Fin 4, (classLabels g.numberList).getD (code x) 0 =
      ((List.range (16 * n)).filter fun k =>
        isSameClass g.numberList (code x) k).headI := fun x => by
    rw [classLabels, g.headI_numberList,
      List.getD_eq_getElem _ _ (by simpa using pairCode_lt x), List.getElem_map,
      List.getElem_range]
  have hfirst : ∀ x : Fin n × Fin 4 × Fin 4, ∃ y : Fin n × Fin 4 × Fin 4,
      ((List.range (16 * n)).filter fun k => isSameClass g.numberList (code x) k).headI = code y ∧
        g.endPair x = g.endPair y := fun x => by
    cases h : (List.range (16 * n)).filter fun k => isSameClass g.numberList (code x) k with
    | nil =>
      exact absurd ((isSameClass_code g x x).2 rfl) (List.filter_eq_nil_iff.1 h _
        (List.mem_range.2 (pairCode_lt x)))
    | cons k L =>
      have hk := List.mem_filter.1 (h ▸ List.mem_cons_self : k ∈ List.filter _ _)
      have hlt := List.mem_range.1 hk.1
      refine ⟨codePair ⟨k, hlt⟩, ?_, ?_⟩
      · exact (congrArg Fin.val (pairIndex_codePair ⟨k, hlt⟩)).symm
      · rw [← isSameClass_code]
        convert hk.2
        exact congrArg Fin.val (pairIndex_codePair ⟨k, hlt⟩)
  obtain ⟨y, hy, hy'⟩ := hfirst (t, i, i)
  obtain ⟨z, hz, hz'⟩ := hfirst (u, j, j)
  simp only [hget, hy, hz]
  have hconn : ∀ a b, EdgesConnect g ∅ a b → a = b := fun a b h => by
    induction h with
    | rel _ _ h => exact absurd h (by simp)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  constructor
  · intro e
    have hyz : y = z := by
      have := congrArg codePair (Fin.ext e : pairIndex y = pairIndex z)
      rwa [codePair_pairIndex, codePair_pairIndex] at this
    rw [hy', hz', hyz]
    exact .refl _
  · intro h
    have hxy := hconn _ _ h
    rw [← hy, ← hz]
    congr 1
    refine List.filter_congr fun k hk => ?_
    have hck : k = code (codePair ⟨k, List.mem_range.1 hk⟩) :=
      (congrArg Fin.val (pairIndex_codePair ⟨k, List.mem_range.1 hk⟩)).symm
    rw [Bool.eq_iff_iff, hck, isSameClass_code, isSameClass_code, hxy]

variable {g}

/-- A move adds its edge. -/
theorem IsGrowthState.step {K : Set g.EndPair} {s : List Bool × List ℕ}
    (hs : IsGrowthState g K s) (t : Fin n) (i j k : Fin 4) :
    IsGrowthState g (addEdge g K (g.endPair (t, i, j)))
      (growStep g.numberList s (4 * code (t, i, j) + k.val)) := by
  obtain ⟨hS, hlen, hR⟩ := hs
  have hd : (4 * code (t, i, j) + k.val) / 4 = code (t, i, j) ∧
      (4 * code (t, i, j) + k.val) / 64 = t.val ∧
      (4 * code (t, i, j) + k.val) / 16 % 4 = i.val ∧
      code (t, i, j) % 4 = j.val := by
    simp only [code, pairCode]; omega
  simp only [growStep, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  refine ⟨fun x => ?_, by simpa using hlen, fun u v a b => ?_⟩
  · have hrev : reverseCode (code (t, i, j)) = code (t, j, i) := by
      simp only [reverseCode, code, pairCode]; omega
    rw [addEdgeList, g.headI_numberList, List.getD_eq_getElem _ _ (by simpa using pairCode_lt x),
      List.getElem_map, List.getElem_range, mem_addEdge, g.reverse_endPair]
    simp only [Bool.or_eq_true, hrev, isSameClass_code, hS x]
    constructor
    · rintro (h | h | h)
      exacts [Or.inr (Or.inr h), Or.inl h.symm, Or.inr (Or.inl h.symm)]
    · rintro (h | h | h)
      exacts [Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm), Or.inl h]
  · have hget : ∀ (w : Fin n) (c : Fin 4) (f : ℕ → ℕ),
        (s.2.map f).getD (code (w, c, c)) 0 = f (s.2.getD (code (w, c, c)) 0) := fun w c f => by
      have h := pairCode_lt (w, c, c)
      rw [List.getD_eq_getElem _ _ (by simpa [hlen] using h), List.getElem_map,
        List.getD_eq_getElem _ _ (by simpa [hlen] using h)]
    rw [hget, hget, edgesConnect_addEdge_iff, g.reverse_endPair, g.tail_endPair, g.tail_endPair,
      ← hR, ← hR, ← hR, ← hR, ← hR, show pairCode (t : ℕ) i i = code (t, i, i) from rfl,
      show pairCode (t : ℕ) j j = code (t, j, j) from rfl]
    simp only [Bool.cond_eq_ite, beq_iff_eq]
    split_ifs <;> omega

/-- When a move may be applied to the numbers it may be applied to the set. -/
theorem IsGrowthState.isGrowthMove_iff {K : Set g.EndPair} {s : List Bool × List ℕ}
    (hs : IsGrowthState g K s) (t : Fin n) (i j k : Fin 4) :
    isGrowthMove g.numberList s (4 * code (t, i, j) + k.val) = true ↔
      i ≠ j ∧ (k = i ∧ ¬EdgesConnect g K (g.endPair (t, i, i)) (g.endPair (t, j, j)) ∨
        k ≠ i ∧ k ≠ j ∧ g.endPair (t, i, k) ∈ K ∧ g.endPair (t, k, j) ∈ K ∧
          g.endPair (t, i, j) ∉ K) := by
  obtain ⟨hS, hlen, hR⟩ := hs
  have hd : (4 * code (t, i, j) + k.val) / 4 = code (t, i, j) ∧
      (4 * code (t, i, j) + k.val) / 64 = t.val ∧
      (4 * code (t, i, j) + k.val) / 16 % 4 = i.val ∧
      code (t, i, j) % 4 = j.val ∧
      (4 * code (t, i, j) + k.val) % 4 = k.val := by
    simp only [code, pairCode]; omega
  have hlt : code (t, i, j) < 16 * n := pairCode_lt (t, i, j)
  simp only [isGrowthMove, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2, g.headI_numberList,
    Bool.and_eq_true, decide_eq_true hlt, true_and, Bool.not_eq_true', beq_eq_false_iff_ne,
    ← Fin.ext_iff, Ne]
  refine and_congr_right fun _ => ?_
  by_cases hki : k = i
  · subst hki
    simp only [beq_self_eq_true, cond_true, Bool.not_eq_true', beq_eq_false_iff_ne, Ne,
      not_true_eq_false, false_and, or_false, true_and]
    exact (hR t t k j).not
  · rw [beq_eq_false_iff_ne.2 (fun e => hki (Fin.ext e)), cond_false]
    simp only [Bool.and_eq_true, Bool.not_eq_true', hki, false_and, not_false_eq_true, true_and,
      false_or, ← Bool.not_eq_true, beq_iff_eq, ← Fin.ext_iff]
    exact and_congr_right fun _ => and_congr (hS (t, i, k)) (and_congr (hS (t, k, j))
      (hS (t, i, j)).not)

variable (g)

/-- The checked moves grow a set. -/
theorem exists_grownEdges_of_growthRun (moves : List ℕ)
    (h : (growthRun g.numberList moves).1 = true) :
    ∃ K, GrownEdges g K ∧ IsGrowthState g K (growthRun g.numberList moves).2 := by
  induction moves using List.reverseRecOn with
  | nil => exact ⟨∅, GrownEdges.empty, isGrowthState_start g⟩
  | append_singleton moves m ih =>
    rw [growthRun, List.foldl_append, List.foldl_cons, List.foldl_nil, ← growthRun] at h ⊢
    cases hb : (growthRun g.numberList moves).1 &&
        isGrowthMove g.numberList (growthRun g.numberList moves).2 m with
    | false => simp [hb] at h
    | true =>
      simp only [cond_true]
      rw [Bool.and_eq_true] at hb
      obtain ⟨K, hK, hs⟩ := ih hb.1
      have hlt : m / 4 < 16 * n := by
        have := hb.2
        simp only [isGrowthMove, Bool.and_eq_true, g.headI_numberList] at this
        exact of_decide_eq_true this.1
      obtain ⟨⟨t, i, j⟩, hx⟩ : ∃ x : Fin n × Fin 4 × Fin 4, code x = m / 4 :=
        ⟨codePair ⟨m / 4, hlt⟩, congrArg Fin.val (pairIndex_codePair ⟨m / 4, hlt⟩)⟩
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, m = 4 * code (t, i, j) + k.val :=
        ⟨⟨m % 4, Nat.mod_lt _ (by norm_num)⟩, by simp only; omega⟩
      obtain ⟨hij, ⟨rfl, hcon⟩ | ⟨hki, hkj, h1, h2, h3⟩⟩ := (hs.isGrowthMove_iff t i j k).1 hb.2
      · exact ⟨_, hK.tree t k j hij hcon, hs.step t k j k⟩
      · exact ⟨_, hK.face t i k j hki.symm hkj hij h1 h2 h3, hs.step t i j k⟩

variable {g} in
/-- Moves that pass show that the gluing closes. -/
theorem closes_of_isClosesList {moves : List ℕ}
    (h : isClosesList g.numberList moves = true) : Closes g := by
  simp only [isClosesList, g.headI_numberList, Bool.and_eq_true, allBelow_iff_forall_fin,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨K, hK, hs⟩ := exists_grownEdges_of_growthRun g moves h.1
  refine ⟨K, hK, fun t i j hij => (hs.1 (t, i, j)).1 ?_⟩
  refine (h.2 (pairIndex (t, i, j))).resolve_left fun e => hij (Fin.ext ?_)
  obtain ⟨-, hi, hj⟩ := pairCode_digits t i j
  simp only [pairIndex, hi, hj] at e
  exact e

/-- A grown set is grown by checked moves, no more of them than it has classes. -/
theorem exists_growthRun_of_grownEdges {K : Set g.EndPair} (hK : GrownEdges g K) :
    ∃ moves : List ℕ, moves.length ≤ K.ncard ∧ (∀ m ∈ moves, m ≤ 64 * n) ∧
      (growthRun g.numberList moves).1 = true ∧
        IsGrowthState g K (growthRun g.numberList moves).2 := by
  have key : ∀ {K : Set g.EndPair} {moves : List ℕ} (t : Fin n) (i j k : Fin 4),
      g.endPair (t, i, j) ∉ K → moves.length ≤ K.ncard → (∀ m ∈ moves, m ≤ 64 * n) →
      (growthRun g.numberList moves).1 = true →
      IsGrowthState g K (growthRun g.numberList moves).2 →
      (∀ {s}, IsGrowthState g K s →
        isGrowthMove g.numberList s (4 * code (t, i, j) + k.val) = true) →
      ∃ moves' : List ℕ, moves'.length ≤ (addEdge g K (g.endPair (t, i, j))).ncard ∧
        (∀ m ∈ moves', m ≤ 64 * n) ∧ (growthRun g.numberList moves').1 = true ∧
          IsGrowthState g (addEdge g K (g.endPair (t, i, j)))
            (growthRun g.numberList moves').2 := by
    intro K moves t i j k hnot hlen hle hok hs hmove
    have hrun : growthRun g.numberList (moves ++ [4 * code (t, i, j) + k.val]) =
        (true, growStep g.numberList (growthRun g.numberList moves).2
          (4 * code (t, i, j) + k.val)) := by
      rw [growthRun, List.foldl_append, List.foldl_cons, List.foldl_nil, ← growthRun, hok,
        Bool.true_and, hmove hs, cond_true]
    refine ⟨moves ++ [4 * code (t, i, j) + k.val], ?_, fun m hm => ?_, by rw [hrun],
      by rw [hrun]; exact hs.step t i j k⟩
    · have : K.ncard < (addEdge g K (g.endPair (t, i, j))).ncard :=
        Set.ncard_lt_ncard (Set.ssubset_iff_of_subset
          ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) |>.2
            ⟨_, mem_addEdge.2 (Or.inl rfl), hnot⟩) (Set.toFinite _)
      simp only [List.length_append, List.length_singleton]
      omega
    · rcases List.mem_append.1 hm with hm | hm
      · exact hle m hm
      · rw [List.mem_singleton.1 hm]
        have := pairCode_lt (t, i, j)
        simp only [code] at *
        omega
  induction hK with
  | empty => exact ⟨[], by simp, by simp, rfl, isGrowthState_start g⟩
  | @tree K t i j _ hij hcon ih =>
    obtain ⟨moves, hlen, hle, hok, hs⟩ := ih
    refine key t i j i (fun hmem => hcon (.rel _ _ ⟨_, hmem, rfl, rfl⟩)) hlen hle hok hs
      fun hs' => (hs'.isGrowthMove_iff t i j i).2 ⟨hij, Or.inl ⟨rfl, hcon⟩⟩
  | @face K t i j k _ hij hjk hik h1 h2 h3 ih =>
    obtain ⟨moves, hlen, hle, hok, hs⟩ := ih
    exact key t i k j h3 hlen hle hok hs fun hs' =>
      (hs'.isGrowthMove_iff t i k j).2 ⟨hik, Or.inr ⟨hij.symm, hjk, h1, h2, h3⟩⟩

/-- **Some short list of moves passes exactly when the gluing closes.** -/
theorem exists_isClosesList_iff :
    (∃ moves : List ℕ, moves.length ≤ 16 * n ∧ (∀ m ∈ moves, m ≤ 64 * n) ∧
      isClosesList g.numberList moves = true) ↔ Closes g := by
  constructor
  · rintro ⟨moves, -, -, h⟩
    exact closes_of_isClosesList h
  · rintro ⟨K, hK, hall⟩
    obtain ⟨moves, hlen, hle, hok, hs⟩ := exists_growthRun_of_grownEdges g hK
    refine ⟨moves, hlen.trans ?_, hle, ?_⟩
    · refine (Set.ncard_le_card K).trans ?_
      refine (Nat.card_le_card_of_surjective g.endPair g.exists_endPair).trans_eq ?_
      simp [Nat.card_eq_fintype_card]
      ring
    · simp only [isClosesList, g.headI_numberList, Bool.and_eq_true, hok, true_and,
        allBelow_iff_forall_fin, Bool.or_eq_true, beq_iff_eq]
      intro e
      by_cases he : e.val / 4 % 4 = e.val % 4
      · exact Or.inl he
      · refine Or.inr ?_
        have h := (hs.1 (codePair e)).2 (hall _ _ _ fun h => he (congrArg Fin.val h))
        rwa [show code (codePair e) = e.val from congrArg Fin.val (pairIndex_codePair e)] at h

end NormalSurfaces
