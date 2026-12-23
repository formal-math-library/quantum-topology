/-
The check of one crushing step, in polynomial time.
-/
import Canon.Lemmas.Complexity.PolyTime.NatGcd
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.ExtremeRay.Coordinates
import Canon.Lemmas.NormalSurfaces.Verifier.ListTests

/-!
# The check of a crushing step

A step of a certificate is a list of coordinates with a place `j`, a modulus `p` and a matrix.
The check asks for a solution of the matching equations with one type of square in a tetrahedron
at most, no octagon, some square, Euler characteristic two and no common divisor, and for the
matrix to witness modulo `p` that the solution is extreme; so it is connected and a crushing
sphere.  An extreme crushing sphere has such a step with small numbers.

## Main definitions and results

* `NormalSurfaces.isStepList`, computed in polynomial time by `NormalSurfaces.polyTime_isStepList`.
* `NormalSurfaces.isCrushingSphere_of_isStepList`: soundness.
* `NormalSurfaces.exists_isStepList`: the step of an extreme crushing sphere.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity Complexity.PCode NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The coefficient of the matching equation `r` at the coordinate `k`, read from the list of the
gluing; `p - 1` stands for minus one. -/
def matchingCoef (p : ℕ) (c : List ℕ) (r k : ℕ) : ℕ :=
  (if (k / 10 == r / 16) = true then arcNat (k % 10) (r / 4 % 4) (r % 4) else 0) +
    (p - 1) * (if (k / 10 == partnerAt c (r / 16) (r / 4 % 4)) = true then
      arcNat (k % 10) (partnerFaceAt c (r / 16) (r / 4 % 4))
        (imageAt c (r / 16) (r / 4 % 4) (r % 4))
    else 0)

/-- The place, the modulus and the matrix witness that the list of coordinates is extreme. -/
def isRankList (c l : List ℕ) (w : ℕ × ℕ × List (List ℕ)) : Bool :=
  decide (2 ≤ w.2.1) && (decide (w.1 < 10 * c.headI) && (!(l.getD w.1 0 == 0) &&
    allBelow (10 * c.headI) fun i => allBelow (10 * c.headI) fun k =>
      ((l.getD i 0 == 0) || ((i == w.1) || ((l.getD k 0 == 0) || ((k == w.1) ||
        (sumBelow (16 * c.headI) (fun r =>
            (w.2.2.getD i []).getD r 0 * matchingCoef w.2.1 c r k) % w.2.1 ==
          bif i == k then 1 else 0)))))))

/-- No octagon, one type of square at most in each tetrahedron, and some square. -/
def isQuadList (c l : List ℕ) : Bool :=
  (allBelow c.headI fun t => allBelow 3 fun i =>
      (coordAt l t (7 + i) == 0) && allBelow 3 fun j =>
        (i == j) || ((coordAt l t (4 + i) == 0) || (coordAt l t (4 + j) == 0))) &&
    anyBelow c.headI fun t => anyBelow 3 fun i => !(coordAt l t (4 + i) == 0)

/-- The check of a step. -/
def isStepList (c l : List ℕ) (w : ℕ × ℕ × List (List ℕ)) : Bool :=
  (l.length == 10 * c.headI) && (isMatchingList c l && (isQuadList c l &&
    (isEulerTwoList c l && ((l.foldl Nat.gcd 0 == 1) && isRankList c l w))))

section PolyTime

variable {α : Type} [PCode α] {c l : α → List ℕ}

/-- Twice the weight of a list of coordinates is computed in polynomial time. -/
theorem polyTime_doubleWeightList (hc : PolyTime c) (hl : PolyTime l)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => doubleWeightList (c x) (l x) := by
  have hN := polyTime_unary_numCodes hc hle
  have hx : PolyTime fun q : α × ℕ => q.1 := PolyTime.fst'
  have he : PolyTime fun q : α × ℕ => q.2 := PolyTime.snd'
  have ha := PolyTime.natMod (PolyTime.natDiv he (polyTime_const 4)) (polyTime_const 4)
  have hb := PolyTime.natMod he (polyTime_const 4)
  have hleast : PolyTime fun q : α × ℕ =>
      allBelow (min q.2 (16 * (c q.1).headI)) fun j => !isSameClass (c q.1) q.2 j :=
    polyTime_allBelow_not_isSameClass (hc.comp hx) he fun q => hle q.1
  have hthird : PolyTime fun q : α × ℕ => thirdNat (q.2 / 4 % 4) (q.2 % 4) := by
    unfold thirdNat
    exact PolyTime.ite ((ha.natEq (polyTime_const 0)).bnot.band (hb.natEq (polyTime_const 0)).bnot
      |>.congr fun q => by simp) (polyTime_const 0) (PolyTime.ite
      ((ha.natEq (polyTime_const 1)).bnot.band (hb.natEq (polyTime_const 1)).bnot
        |>.congr fun q => by simp) (polyTime_const 1) (polyTime_const 2))
  have ht := PolyTime.natDiv he (polyTime_const 16)
  have h : PolyTime fun x => sumBelow (16 * (c x).headI) fun e =>
      bif !(e / 4 % 4 == e % 4) &&
          allBelow (min e (16 * (c x).headI)) (fun j => !isSameClass (c x) e j) then
        arcListSum (l x) (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e / 4 % 4) +
          arcListSum (l x) (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e % 4)
      else 0 :=
    polyTime_sumBelow hN (PolyTime.bif ((polyTime_natBeq ha hb).bnot.band hleast)
      ((polyTime_arcListSum (hl.comp hx) ht hthird ha).add
        (polyTime_arcListSum (hl.comp hx) ht hthird hb)) (polyTime_const 0))
  refine h.congr fun x => ?_
  rw [doubleWeightList, sumBelow_eq, sumBelow_eq]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [min_eq_left (Finset.mem_range.1 he).le]
  by_cases hab : e / 4 % 4 = e % 4
  · simp [hab]
  · by_cases hm : allBelow e (fun j => !isSameClass (c x) e j) = true <;>
      simp [hab, beq_eq_false_iff_ne.2 hab, hm]

/-- The test for Euler characteristic two is computed in polynomial time. -/
theorem polyTime_isEulerTwoList (hc : PolyTime c) (hl : PolyTime l)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isEulerTwoList (c x) (l x) := by
  have hn := polyTime_unary_headI hc hle
  have hten : PolyTime fun x => List.replicate (10 * (c x).headI) () := polyTime_unary_mul 10 hn
  -- the variables are `((x, t), a), b`
  have hx : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.fst')
  have hb := polyTime_arcListSum (hl.comp hx)
    (PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.fst') :
      PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2)
    (PolyTime.snd'.comp PolyTime.fst' : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2)
    (PolyTime.snd' : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.2)
  have htot : PolyTime fun x => arcTotalList (c x) (l x) :=
    polyTime_sumBelow hn (polyTime_sumBelow (polyTime_const (List.replicate 4 ()))
      (polyTime_sumBelow (polyTime_const (List.replicate 4 ())) hb))
  have hsum := polyTime_sumBelow (f := fun x i => (l x).getD i 0) hten
    (polyTime_getD_nat (d := 0) (hl.comp (PolyTime.fst' (β := ℕ))) PolyTime.snd')
  exact polyTime_natBeq
    (((polyTime_const 2).mul
      (PolyTime.natDiv (polyTime_doubleWeightList hc hl hle) (polyTime_const 2))).add
      ((polyTime_const 2).mul hsum))
    (htot.add (polyTime_const 4))

/-- The greatest common divisor of a list of numbers is computed in polynomial time. -/
theorem polyTime_gcdList (hl : PolyTime l) : PolyTime fun x => (l x).foldl Nat.gcd 0 := by
  obtain ⟨q, hq⟩ := hl.size_le
  refine polyTime_foldl_of_invariant (f := fun (_ : α) g v => Nat.gcd g v)
    (by fun_prop) (polyTime_const 0) hl (fun x _ g => size g ≤ q.eval (size x)) q
    (fun x => by simp [size_nat]) ?_ fun _ _ _ _ h => h
  intro x i g hi hg
  rcases Nat.eq_zero_or_pos g with rfl | hpos
  · rw [Nat.gcd_zero_left]
    exact (size_le_of_mem (List.getElem_mem hi)).trans (hq x)
  · refine le_trans ?_ hg
    rw [size_nat, size_nat]
    exact Nat.size_le_size (Nat.gcd_le_left _ hpos)

/-- The squares are tested in polynomial time. -/
theorem polyTime_isQuadList (hc : PolyTime c) (hl : PolyTime l)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isQuadList (c x) (l x) := by
  have hn := polyTime_unary_headI hc hle
  have three : ∀ {β : Type} [PCode β], PolyTime fun _ : β => List.replicate 3 () :=
    fun {β} _ => polyTime_const _
  -- the variables are `((x, t), i), j`
  have h₂x : PolyTime fun q : (α × ℕ) × ℕ => q.1.1 := PolyTime.fst'.comp PolyTime.fst'
  have h₂t : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have h₂i : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have h₃j : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.2 := PolyTime.snd'
  have h₃i : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := h₂i.comp PolyTime.fst'
  have h₃t : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 := h₂t.comp PolyTime.fst'
  have h₃l : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => l q.1.1.1 :=
    (hl.comp h₂x).comp PolyTime.fst'
  have hzero : ∀ {β : Type} [PCode β] {L : β → List ℕ} {t i : β → ℕ} (d : ℕ), PolyTime L →
      PolyTime t → PolyTime i → PolyTime fun q => coordAt (L q) (t q) (d + i q) == 0 :=
    fun d hL ht hi => polyTime_natBeq (polyTime_coordAt hL ht ((polyTime_const d).add hi))
      (polyTime_const 0)
  exact (polyTime_allBelow hn (polyTime_allBelow three ((hzero 7 (hl.comp h₂x) h₂t h₂i).band
      (polyTime_allBelow three ((polyTime_natBeq h₃i h₃j).bor
        ((hzero 4 h₃l h₃t h₃i).bor (hzero 4 h₃l h₃t h₃j))))))).band
    (polyTime_anyBelow hn (polyTime_anyBelow three (hzero 4 (hl.comp h₂x) h₂t h₂i).bnot))

/-- A coefficient of the matching equations is computed in polynomial time. -/
theorem polyTime_matchingCoef {p r k : α → ℕ} (hp : PolyTime p) (hc : PolyTime c)
    (hr : PolyTime r) (hk : PolyTime k) :
    PolyTime fun x => matchingCoef (p x) (c x) (r x) (k x) := by
  have ht := PolyTime.natDiv hr (polyTime_const 16)
  have ha := PolyTime.natMod (PolyTime.natDiv hr (polyTime_const 4)) (polyTime_const 4)
  have hb := PolyTime.natMod hr (polyTime_const 4)
  have hs := PolyTime.natDiv hk (polyTime_const 10)
  have hq := PolyTime.natMod hk (polyTime_const 10)
  exact (PolyTime.ite ((polyTime_natBeq hs ht).congr fun _ => Bool.decide_eq_true.symm)
      (polyTime_arcNat hq ha hb) (polyTime_const 0)).add
    ((hp.natSub (polyTime_const 1)).mul
      (PolyTime.ite ((polyTime_natBeq hs (polyTime_partnerAt hc ht ha)).congr
          fun _ => Bool.decide_eq_true.symm)
        (polyTime_arcNat hq (polyTime_partnerFaceAt hc ht ha) (polyTime_imageAt hc ht ha hb))
        (polyTime_const 0)))

/-- **The check of a step is computed in polynomial time.** -/
theorem polyTime_isStepList {w : α → ℕ × ℕ × List (List ℕ)} (hc : PolyTime c) (hl : PolyTime l)
    (hw : PolyTime w) (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isStepList (c x) (l x) (w x) := by
  have hn := polyTime_unary_headI hc hle
  have hten : PolyTime fun x => List.replicate (10 * (c x).headI) () := polyTime_unary_mul 10 hn
  -- the variables are `((x, i), k), r`
  have h₂x : PolyTime fun q : (α × ℕ) × ℕ => q.1.1 := PolyTime.fst'.comp PolyTime.fst'
  have h₂i : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have h₂k : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have h₃x : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 := h₂x.comp PolyTime.fst'
  have hterm : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ =>
      ((w q.1.1.1).2.2.getD q.1.1.2 []).getD q.2 0 *
        matchingCoef (w q.1.1.1).2.1 (c q.1.1.1) q.2 q.1.2 :=
    (polyTime_getD_nat (polyTime_getD_nat (hw.comp h₃x).snd.snd (h₂i.comp PolyTime.fst'))
      PolyTime.snd').mul (polyTime_matchingCoef (hw.comp h₃x).snd.fst (hc.comp h₃x)
      PolyTime.snd' (h₂k.comp PolyTime.fst'))
  have hsum := polyTime_sumBelow (f := fun (q : (α × ℕ) × ℕ) r =>
      ((w q.1.1).2.2.getD q.1.2 []).getD r 0 * matchingCoef (w q.1.1).2.1 (c q.1.1) r q.2)
    ((polyTime_unary_numCodes hc hle).comp h₂x) hterm
  have hj := (hw.comp h₂x).fst
  have hzero := fun {u : (α × ℕ) × ℕ → ℕ} (hu : PolyTime u) =>
    polyTime_natBeq (polyTime_getD_nat (d := 0) (hl.comp h₂x) hu) (polyTime_const 0)
  have hinner := (hzero h₂i).bor ((polyTime_natBeq h₂i hj).bor ((hzero h₂k).bor
    ((polyTime_natBeq h₂k hj).bor (polyTime_natBeq
      (hsum.natMod (hw.comp h₂x).snd.fst)
      (PolyTime.bif (polyTime_natBeq h₂i h₂k) (polyTime_const 1) (polyTime_const 0))))))
  have hrank : PolyTime fun x => isRankList (c x) (l x) (w x) :=
    ((polyTime_const 2).natLE hw.snd.fst).band
      ((hw.fst.natLT ((polyTime_const 10).mul (polyTime_headI hc))).band
        ((polyTime_natBeq (polyTime_getD_nat (d := 0) hl hw.fst) (polyTime_const 0)).bnot.band
          (polyTime_allBelow hten (polyTime_allBelow (hten.comp PolyTime.fst') hinner))))
  exact (polyTime_natBeq hl.natLength ((polyTime_const 10).mul (polyTime_headI hc))).band
    ((polyTime_isMatchingList hc hl hle).band ((polyTime_isQuadList hc hl hle).band
      ((polyTime_isEulerTwoList hc hl hle).band
        ((polyTime_natBeq (polyTime_gcdList hl) (polyTime_const 1)).band hrank))))

end PolyTime

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The test of the squares is correct. -/
theorem isQuadList_iff (x : Fin n × Fin 10 → ℕ) :
    isQuadList g.numberList (coordinateList x) = true ↔
      IsCompatible x ∧ octagonCount x = 0 ∧ ∃ t, squareTypes x t ≠ none := by
  have hk : ∀ (t : Fin n) (d : ℕ) (i : Fin 3) (h : d + i.val < 10),
      coordAt (coordinateList x) t (d + i.val) = x (t, ⟨d + i.val, h⟩) := fun t d i h =>
    coordAt_coordinateList x t ⟨d + i.val, h⟩
  simp only [isQuadList, g.headI_numberList, Bool.and_eq_true, allBelow_iff_forall_fin,
    Bool.or_eq_true, beq_iff_eq, anyBelow_iff, Bool.not_eq_true', beq_eq_false_iff_ne]
  simp only [fun (t : Fin n) (i : Fin 3) => hk t 7 i (by omega),
    fun (t : Fin n) (i : Fin 3) => hk t 4 i (by omega)]
  constructor
  · rintro ⟨h, t, ht, i, hi, hne⟩
    refine ⟨fun t k m hk' hm' hkm => ?_, ?_, ⟨t, ht⟩, fun e => hne ?_⟩
    · have hoct : ∀ q : Fin 10, 7 ≤ q.val → x (t, q) = 0 := fun q hq => by
        have := (h t ⟨q.val - 7, by omega⟩).1
        simpa only [show 7 + (q.val - 7) = q.val by omega] using this
      simp only [IsMiddleType] at hk' hm'
      rcases le_or_gt 7 k.val with h7 | h7
      · exact Or.inl (hoct k h7)
      rcases le_or_gt 7 m.val with h7' | h7'
      · exact Or.inr (hoct m h7')
      have := ((h t ⟨k.val - 4, by omega⟩).2 ⟨m.val - 4, by omega⟩).resolve_left
        fun (e : k.val - 4 = m.val - 4) => hkm (Fin.ext (by omega))
      simpa only [show 4 + (k.val - 4) = k.val by omega, show 4 + (m.val - 4) = m.val by omega]
        using this
    · refine Finset.sum_eq_zero fun t _ => ?_
      have h0 := (h t 0).1
      have h1 := (h t 1).1
      have h2 := (h t 2).1
      simp only [Nat.add_eq_zero_iff]
      exact ⟨⟨h0, h1⟩, h2⟩
    · have := squareTypes_eq_none_iff.1 e ⟨i, hi⟩
      rw [coordAt_coordinateList x ⟨t, ht⟩ ⟨4 + i, by omega⟩]
      rw [← this]
      congr 2
      exact Fin.ext (add_comm _ _)
  · rintro ⟨hc, ho, t, ht⟩
    refine ⟨fun t i => ⟨?_, fun j => ?_⟩, ?_⟩
    · have := (Finset.sum_eq_zero_iff.1 ho) t (Finset.mem_univ t)
      simp only [Nat.add_eq_zero_iff] at this
      fin_cases i
      exacts [this.1.1, this.1.2, this.2]
    · rcases eq_or_ne (i : ℕ) j with e | e
      · exact Or.inl e
      · exact Or.inr (hc t ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩
          (show 4 ≤ 4 + i.val by omega) (show 4 ≤ 4 + j.val by omega)
          fun h' => e (by simpa [Fin.ext_iff] using h'))
    · rw [Ne, squareTypes_eq_none_iff] at ht
      push Not at ht
      obtain ⟨i, hi⟩ := ht
      refine ⟨t, t.isLt, i, i.isLt, ?_⟩
      rw [coordAt_coordinateList x t ⟨4 + i.val, by omega⟩]
      intro h
      exact hi (h ▸ congrArg (fun q => x (t, q)) (Fin.ext (add_comm _ _)))

/-- The greatest common divisor of the list is that of the coordinates. -/
theorem gcdList_coordinateList (x : Fin n × Fin 10 → ℕ) :
    (coordinateList x).foldl Nat.gcd 0 = Finset.univ.gcd x := by
  have key : ∀ (L : List ℕ) (d v : ℕ), v ∣ L.foldl Nat.gcd d ↔ v ∣ d ∧ ∀ u ∈ L, v ∣ u := by
    intro L
    induction L with
    | nil => simp
    | cons u L ih =>
      intro d v
      rw [List.foldl_cons, ih]
      simp [Nat.dvd_gcd_iff, and_assoc]
  refine Nat.dvd_antisymm (Finset.dvd_gcd fun i _ => ?_)
    ((key _ _ _).2 ⟨dvd_zero _, fun u hu => ?_⟩)
  · exact ((key _ _ _).1 dvd_rfl).2 _
      (List.mem_flatMap.2 ⟨i.1, List.mem_finRange _, List.mem_ofFn.2 ⟨i.2, rfl⟩⟩)
  · obtain ⟨t, -, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hu
    exact Finset.gcd_dvd (Finset.mem_univ (t, k))

/-- Blocks of rows of equal number put one after the other, read by block and place. -/
theorem getD_flatMap_rows {α β : Type*} [Zero β] (f : α → List β) (d : ℕ)
    (hd : ∀ u, (f u).length = d) :
    ∀ (L : List α) (u : ℕ) (hu : u < L.length) (v : ℕ), v < d →
      (L.flatMap f).getD (d * u + v) 0 = (f L[u]).getD v 0
  | [], u, hu, _, _ => absurd hu (Nat.not_lt_zero u)
  | _ :: _, 0, _, v, hv => by
    rw [List.flatMap_cons, mul_zero, zero_add, List.getD_append _ _ _ _ (by rwa [hd])]
    rfl
  | _ :: L, u + 1, hu, v, hv => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hd, mul_add]; omega), hd,
      show d * (u + 1) + v - d = d * u + v by rw [mul_add]; omega,
      getD_flatMap_rows f d hd L u (by simpa using hu) v hv]
    rfl

/-- The coefficient read from the list is that of the equation. -/
theorem cast_matchingCoef {p : ℕ} [NeZero p] (r : Fin g.matchingEquations.length)
    (i : Fin n × Fin 10) :
    ((matchingCoef p g.numberList r (10 * i.1.val + i.2.val) : ℕ) : ZMod p) =
      ((g.matchingEquations[r] i : ℤ) : ZMod p) := by
  have hr : r.val < 16 * n := g.length_matchingEquations ▸ r.isLt
  let t : Fin n := ⟨r / 16, by omega⟩
  let a : Fin 4 := ⟨r / 4 % 4, by omega⟩
  let b : Fin 4 := ⟨r % 4, by omega⟩
  have hrow : g.matchingEquations[r] = g.matchingRow (t, a) b := by
    rw [Fin.getElem_fin]
    refine (List.getD_eq_getElem _ (0 : Fin n × Fin 10 → ℤ) r.isLt).symm.trans ?_
    simp only [matchingEquations]
    conv_lhs => rw [show (r : ℕ) = 16 * t.val + (4 * a.val + b.val) by simp only [t, a, b]; omega]
    rw [getD_flatMap_rows _ 16 (fun u => by simp [List.length_flatMap]) _ t.val (by simp) _
        (by omega),
      getD_flatMap_rows _ 4 (fun u => by simp) _ a.val (by simp) _ b.isLt,
      List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hrow, matchingCoef, matchingRow]
  have e₁ : (10 * i.1.val + i.2.val) / 10 = i.1.val := by omega
  have e₂ : (10 * i.1.val + i.2.val) % 10 = i.2.val := by omega
  simp only [e₁, e₂, show (r : ℕ) / 16 = t.val from rfl,
    show (r : ℕ) / 4 % 4 = a.val from rfl, show (r : ℕ) % 4 = b.val from rfl]
  simp only [g.partnerAt_numberList t a, g.partnerFaceAt_numberList t a,
    g.imageAt_numberList t a b, beq_iff_eq, ← Fin.ext_iff, arcNat_eq]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (NeZero.pos p), ZMod.natCast_self]
  split_ifs <;> simp [sub_eq_add_neg]

/-- What the rank test says. -/
theorem isRankList_iff (x : Fin n × Fin 10 → ℕ) (j : Fin n × Fin 10) (p : ℕ)
    (M : List (List ℕ)) :
    isRankList g.numberList (coordinateList x) (10 * j.1.val + j.2.val, p, M) = true ↔
      IsRankCertificate g.matchingEquations x j p
        fun i r => (((M.getD (10 * i.1.val + i.2.val) []).getD r.val 0 : ℕ) : ℤ) := by
  let num : Fin n × Fin 10 → Fin (10 * n) := fun i => ⟨10 * i.1.val + i.2.val, by omega⟩
  have hnum : ∀ m : Fin (10 * n), ∃ i, num i = m := fun m =>
    ⟨(⟨m / 10, by omega⟩, ⟨m % 10, by omega⟩), Fin.ext (Nat.div_add_mod m.val 10)⟩
  have hget : ∀ i : Fin n × Fin 10, (coordinateList x).getD (num i).val 0 = x i := fun i =>
    coordAt_coordinateList x i.1 i.2
  have hinj : ∀ i k : Fin n × Fin 10, (num i).val = (num k).val ↔ i = k := fun i k => by
    simp only [num, Prod.ext_iff, Fin.ext_iff]
    omega
  simp only [isRankList, IsRankCertificate, g.headI_numberList, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, allBelow_iff_forall_fin,
    Bool.or_eq_true, beq_iff_eq]
  rw [show (coordinateList x).getD (10 * j.1.val + j.2.val) 0 = x j from hget j]
  refine and_congr_right fun hp => ?_
  have : NeZero p := ⟨by omega⟩
  refine (and_iff_right (decide_eq_true (show 10 * j.1.val + j.2.val < 10 * n by omega))).trans ?_
  refine and_congr_right fun _ => ?_
  have hkey : ∀ i k : Fin n × Fin 10,
      (sumBelow (16 * n) (fun r => (M.getD (num i).val []).getD r 0 *
          matchingCoef p g.numberList r (num k).val) % p =
          bif (num i).val == (num k).val then 1 else 0) ↔
      (p : ℤ) ∣ (∑ r : Fin g.matchingEquations.length,
        (((M.getD (10 * i.1.val + i.2.val) []).getD r.val 0 : ℕ) : ℤ) *
          g.matchingEquations[r] k) - if i = k then 1 else 0 := fun i k => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, sub_eq_zero,
      show (bif (num i).val == (num k).val then 1 else 0) =
        (bif (num i).val == (num k).val then 1 else 0) % p by
          cases (num i).val == (num k).val <;>
            simp [Nat.mod_eq_of_lt (show 1 < p by omega)],
      ← ZMod.natCast_eq_natCast_iff', sumBelow_eq, Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range (fun r => (((M.getD (num i).val []).getD r 0 *
          matchingCoef p g.numberList r (num k).val : ℕ) : ZMod p))]
    refine Eq.congr ?_ ?_
    · refine Fintype.sum_equiv (finCongr g.length_matchingEquations.symm) _ _ fun r => ?_
      rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← cast_matchingCoef g]
      rfl
    · by_cases hik : i = k
      · simp [hik]
      · simp [hik, beq_eq_false_iff_ne.2 (mt (hinj i k).1 hik)]
  constructor
  · intro h i k hi hij hk hkj
    refine (hkey i k).1 ?_
    have := h (num i) (num k)
    rw [hget i, hget k, show ((num i).val = 10 * j.1.val + j.2.val) = ((num i).val = (num j).val)
      from rfl, show ((num k).val = 10 * j.1.val + j.2.val) = ((num k).val = (num j).val) from rfl,
      hinj, hinj] at this
    exact (((this.resolve_left hi).resolve_left hij).resolve_left hk).resolve_left hkj
  · intro h m m'
    obtain ⟨i, rfl⟩ := hnum m
    obtain ⟨k, rfl⟩ := hnum m'
    rw [hget i, hget k, show ((num i).val = 10 * j.1.val + j.2.val) = ((num i).val = (num j).val)
      from rfl, show ((num k).val = 10 * j.1.val + j.2.val) = ((num k).val = (num j).val) from rfl,
      hinj, hinj]
    by_cases hi : x i = 0
    · exact Or.inl hi
    by_cases hij : i = j
    · exact Or.inr (Or.inl hij)
    by_cases hk : x k = 0
    · exact Or.inr (Or.inr (Or.inl hk))
    by_cases hkj : k = j
    · exact Or.inr (Or.inr (Or.inr (Or.inl hkj)))
    exact Or.inr (Or.inr (Or.inr (Or.inr ((hkey i k).2 (h i k hi hij hk hkj)))))

/-- **A checked step is a crushing sphere.** -/
theorem isCrushingSphere_of_isStepList {l : List ℕ} {w : ℕ × ℕ × List (List ℕ)}
    (h : isStepList g.numberList l w = true) :
    ∃ x, coordinateList x = l ∧ IsCrushingSphere g x := by
  obtain ⟨j, p, M⟩ := w
  simp only [isStepList, Bool.and_eq_true, g.headI_numberList, beq_iff_eq] at h
  obtain ⟨hlen, hmatch, hsq, heul, hgcd, hrank⟩ := h
  obtain ⟨x, rfl⟩ := exists_coordinateList_eq hlen
  rw [g.isMatchingList_iff] at hmatch
  rw [isQuadList_iff g] at hsq
  rw [g.isEulerTwoList_iff hmatch] at heul
  rw [gcdList_coordinateList x] at hgcd
  have hj : j < 10 * n := by
    simp only [isRankList, g.headI_numberList, Bool.and_eq_true, decide_eq_true_eq] at hrank
    exact of_decide_eq_true hrank.2.1
  have hrank' := (isRankList_iff g x (⟨j / 10, by omega⟩, ⟨j % 10, by omega⟩) p M).1
    (by simpa only [Nat.div_add_mod] using hrank)
  exact ⟨x, rfl, hmatch, hsq.1, hsq.2.1,
    (isExtremeSolution_of_certificate hmatch hgcd hrank').isConnectedCoordinates hsq.1, heul,
    hsq.2.2⟩

/-- **An extreme crushing sphere has a small step.** -/
theorem exists_isStepList {x : Fin n × Fin 10 → ℕ}
    (hx : IsExtremeSolution g.matchingEquations x) (hc : IsCompatible x) (ho : octagonCount x = 0)
    (he : g.HasEulerCharacteristic x 2) (hq : ∃ t, squareTypes x t ≠ none) :
    ∃ w : ℕ × ℕ × List (List ℕ), isStepList g.numberList (coordinateList x) w = true ∧
      (∀ v ∈ coordinateList x, v ≤ (10 * n).factorial) ∧ w.1 ≤ 10 * n ∧
        w.2.1 ≤ (10 * n).factorial + 1 ∧ w.2.2.length = 10 * n ∧
          ∀ L ∈ w.2.2, L.length = 16 * n ∧ ∀ v ∈ L, v ≤ (10 * n).factorial + 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.1
  obtain ⟨p, N, hN, hp, hNp⟩ := hx.exists_certificate (c := 1)
    (fun _ hr => abs_le_one_of_mem_matchingEquations hr) le_rfl hj
  have hcard : Fintype.card (Fin n × Fin 10) = 10 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [one_pow, mul_one, hcard] at hp
  let M : List (List ℕ) := List.ofFn fun m : Fin (10 * n) => List.ofFn fun r : Fin (16 * n) =>
    N (⟨m / 10, by omega⟩, ⟨m % 10, by omega⟩) (finCongr g.length_matchingEquations.symm r)
  have hM : ∀ i r, (M.getD (10 * i.1.val + i.2.val) []).getD r.val 0 = N i r := fun i r => by
    have hm : 10 * i.1.val + i.2.val < 10 * n := by omega
    have hr : r.val < 16 * n := g.length_matchingEquations ▸ r.isLt
    rw [List.getD_eq_getElem _ ([] : List ℕ) (by simpa [M] using hm)]
    simp only [M, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_ofFn]
    congr 1
    exact Prod.ext (Fin.ext (show (10 * i.1.val + i.2.val) / 10 = i.1.val by omega))
      (Fin.ext (show (10 * i.1.val + i.2.val) % 10 = i.2.val by omega))
  refine ⟨(10 * j.1.val + j.2.val, p, M), ?_, fun v hv => ?_, by dsimp only; omega, hp,
    by simp [M], fun L hL => ?_⟩
  · simp only [isStepList, Bool.and_eq_true, g.headI_numberList, beq_iff_eq]
    refine ⟨length_coordinateList x, (g.isMatchingList_iff x).2 hx.2.1,
      (isQuadList_iff g x).2 ⟨hc, ho, hq⟩, (g.isEulerTwoList_iff hx.2.1).2 he,
      (gcdList_coordinateList x).trans hx.gcd_eq_one, (isRankList_iff g x j p M).2 ?_⟩
    simp only [hM]
    exact hN
  · obtain ⟨t, -, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
    exact hx.apply_le_factorial (t, k)
  · obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hL
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hv
    exact (hNp _ _).le.trans hp

end NormalSurfaces
