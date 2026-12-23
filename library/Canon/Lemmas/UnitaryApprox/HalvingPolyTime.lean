import Canon.Lemmas.UnitaryApprox.GreedyPolyTime
import Canon.Lemmas.UnitaryApprox.Halving
import Canon.Lemmas.UnitaryApprox.Levels
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Raw

/-!
# The greedy scheme with halved levels is computed in polynomial time

The words `UnitaryApprox.famH` of the halved levels and the words `UnitaryApprox.approx` built on
them are found by a machine in polynomial time, when the numeric functions that the scheme
compares are given by cost values computed in polynomial time.

The level `j + 1` is built from the levels `j - j / 2` and `j / 2`, so the machine keeps the
table of all the levels found so far: the state of the computation is made of the number of the
last level in unary, the table and the approximating word (`tableBody`, `iterate_tableBody`). The
lengths of the words of the level `j` are bounded by a polynomial in `j`
(`UnitaryApprox.length_famH_le`), so the sizes stay polynomial when the number of levels is
computed in polynomial time in unary.

The main result is `polyTime_approxH`.
-/

namespace UnitaryApprox

open Complexity Complexity.PCode

section Levels

variable {α : Type*} {β : Type*} [LinearOrder β] {I : Type*} [DecidableEq I]

/-- The list of the words of a new level, found from the lists `F` and `G` of the words of two
earlier levels: for each index `c` of `idx`, the word reached by `K` greedy steps from the empty
word with the numeric function `nd c`, the moves being the commutator words of the members of
`F` at the places of the indices `l c'` with the members of `G` at the places of the indices
`r c'`. -/
def nextLevelH (iw : List α → List α) (idx : List I) (l r : I → I) (K : ℕ)
    (nd : I → List α → β) (F G : List (List α)) : List (List α) :=
  idx.map fun c => (greedyStep (nd c) (idx.map fun c' =>
    commWord iw (F.getD (idx.idxOf (l c')) []) (G.getD (idx.idxOf (r c')) [])))^[K] []

/-- The words of the level `j + 1`, listed along `idx`, are found by `nextLevelH` from the lists
of the words of the levels `j - j / 2` and `j / 2`. -/
theorem map_famH_succ (iw : List α → List α) {idx : List I} (hidx : ∀ c, c ∈ idx) (l r : I → I)
    (base : I → List α) (ndR : ℕ → I → List α → β) (K j : ℕ) :
    idx.map (famH iw idx l r base ndR K (j + 1)) =
      nextLevelH iw idx l r K (ndR (j + 1)) (idx.map (famH iw idx l r base ndR K (j - j / 2)))
        (idx.map (famH iw idx l r base ndR K (j / 2))) := by
  unfold nextLevelH
  refine List.map_congr_left fun c _ => ?_
  have h : (idx.map fun c' => commWord iw (famH iw idx l r base ndR K (j - j / 2) (l c'))
        (famH iw idx l r base ndR K (j / 2) (r c'))) =
      idx.map fun c' => commWord iw
        ((idx.map (famH iw idx l r base ndR K (j - j / 2))).getD (idx.idxOf (l c')) [])
        ((idx.map (famH iw idx l r base ndR K (j / 2))).getD (idx.idxOf (r c')) []) :=
    List.map_congr_left fun c' _ => by
      rw [getD_map_idxOf idx _ (hidx (l c')), getD_map_idxOf idx _ (hidx (r c'))]
  rw [← h, famH]

/-- The member at the place `k` of the list of the values of a function along the numbers below
`n`, for `k < n`. -/
theorem getD_map_range {τ : Type*} (f : ℕ → τ) (d : τ) {k n : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

/-- One round of the computation of the halved levels, on the state made of the number `j` of the
last level in unary, the table of the lists of the words of the levels up to `j` and the
approximating word: the level `j + 1` is found by `nextLevelH` from the levels `j - j / 2` and
`j / 2` of the table and put at its end, and the approximating word is improved by `K'` greedy
steps whose moves are the words of the level `j`. -/
def tableBody (iw : List α → List α) (idx : List I) (l r : I → I) (K K' : ℕ)
    (ndR : ℕ → I → List α → β) (ndU : ℕ → List α → β)
    (s : List Unit × List (List (List α)) × List α) :
    List Unit × List (List (List α)) × List α :=
  (() :: s.1,
    s.2.1 ++ [nextLevelH iw idx l r K (ndR (s.1.length + 1))
      (s.2.1.getD (s.1.length - s.1.length / 2) []) (s.2.1.getD (s.1.length / 2) [])],
    (greedyStep (ndU (s.1.length + 1))
      (idx.map fun c => (s.2.1.getD s.1.length []).getD (idx.idxOf c) []))^[K'] s.2.2)

/-- After `j` rounds the state holds `j` in unary, the table of the words of the levels up to `j`
and the `j`-th approximating word. -/
theorem iterate_tableBody (iw : List α → List α) {idx : List I} (hidx : ∀ c, c ∈ idx)
    (l r : I → I) (base : I → List α) (net : List (List α)) (K K' : ℕ)
    (ndR : ℕ → I → List α → β) (ndU : ℕ → List α → β) (j : ℕ) :
    (tableBody iw idx l r K K' ndR ndU)^[j]
        ([], [idx.map base], (net.argmin (ndU 0)).getD []) =
      (List.replicate j (),
        (List.range (j + 1)).map fun k => idx.map (famH iw idx l r base ndR K k),
        approx idx (famH iw idx l r base ndR K) net ndU K' j) := by
  induction j with
  | zero =>
    have h0 : famH iw idx l r base ndR K 0 = base := by rw [famH]
    simp only [Function.iterate_zero, id_eq, List.replicate_zero, Nat.zero_add, List.range_one,
      List.map_cons, List.map_nil, h0]
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold tableBody
    have h1 : (idx.map fun c => (idx.map (famH iw idx l r base ndR K j)).getD (idx.idxOf c) []) =
        idx.map (famH iw idx l r base ndR K j) :=
      List.map_congr_left fun c _ => getD_map_idxOf idx _ (hidx c)
    simp only [List.length_replicate]
    rw [getD_map_range _ _ (by omega : j - j / 2 < j + 1),
      getD_map_range _ _ (by omega : j / 2 < j + 1), getD_map_range _ _ (Nat.lt_succ_self j), h1,
      ← map_famH_succ iw hidx, List.range_succ (n := j + 1), List.map_append]
    rfl

end Levels

section Main

variable {α γ C : Type} [PCode α] [PCode γ] [PCode C] {β : Type*} [LinearOrder β]
  {I : Type*} [DecidableEq I]

/-- One round of the computation of the halved levels is computed in polynomial time, as a
function of the input and the state. -/
theorem polyTime_tableBody {iw : List α → List α} (hiw : PolyTime iw) (idx : List I)
    (l r : I → I) (K K' : ℕ) {le : C → C → Bool}
    (hle : PolyTime fun p : C × C => le p.1 p.2)
    {ndR : γ → ℕ → I → List α → β} {costR : γ → ℕ → I → List α → C}
    (hcostR : ∀ c, PolyTime fun p : γ × List Unit × List α => costR p.1 p.2.1.length c p.2.2)
    (hndR : ∀ x j c w w', ndR x j c w ≤ ndR x j c w' ↔
      le (costR x j c w) (costR x j c w') = true)
    {ndU : γ → ℕ → List α → β} {costU : γ → ℕ → List α → C}
    (hcostU : PolyTime fun p : γ × List Unit × List α => costU p.1 p.2.1.length p.2.2)
    (hndU : ∀ x j w w', ndU x j w ≤ ndU x j w' ↔ le (costU x j w) (costU x j w') = true) :
    PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      tableBody iw idx l r K K' (ndR p.1) (ndU p.1) p.2 := by
  -- the components of the state
  have hu : PolyTime fun p : γ × List Unit × List (List (List α)) × List α => p.2.1 :=
    PolyTime.fst'.comp PolyTime.snd'
  have hT : PolyTime fun p : γ × List Unit × List (List (List α)) × List α => p.2.2.1 :=
    PolyTime.fst'.comp (PolyTime.snd'.comp PolyTime.snd')
  have hA : PolyTime fun p : γ × List Unit × List (List (List α)) × List α => p.2.2.2 :=
    PolyTime.snd'.comp (PolyTime.snd'.comp PolyTime.snd')
  have hu1 : PolyTime fun q : (γ × List Unit × List (List (List α)) × List α) × List α =>
      (q.1.1, () :: q.1.2.1, q.2) :=
    (PolyTime.fst'.comp PolyTime.fst').prodMk
      (((polyTime_const ()).cons (hu.comp PolyTime.fst')).prodMk PolyTime.snd')
  -- the numbers of the three levels that are read, in unary
  have hj : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      List.replicate p.2.1.length () :=
    hu.congr fun p => eq_replicate_length_unit p.2.1
  have hj2 : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      List.replicate (p.2.1.length / 2) () := polyTime_unary_half.comp hu
  have hj1 : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      List.replicate (p.2.1.length - p.2.1.length / 2) () :=
    (PolyTime.drop hj2 hu).congr fun p => by
      rw [eq_replicate_length_unit (p.2.1.drop _), List.length_drop]
  -- the three levels
  have hL : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      p.2.2.1.getD p.2.1.length [] := PolyTime.listGetD hT hj (polyTime_const [])
  have hL1 : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      p.2.2.1.getD (p.2.1.length - p.2.1.length / 2) [] :=
    PolyTime.listGetD hT hj1 (polyTime_const [])
  have hL2 : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      p.2.2.1.getD (p.2.1.length / 2) [] := PolyTime.listGetD hT hj2 (polyTime_const [])
  -- the next level
  have hnext : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      nextLevelH iw idx l r K (ndR p.1 (p.2.1.length + 1))
        (p.2.2.1.getD (p.2.1.length - p.2.1.length / 2) [])
        (p.2.2.1.getD (p.2.1.length / 2) []) := by
    unfold nextLevelH
    refine polyTime_constList_map (σ := γ × List Unit × List (List (List α)) × List α) idx
      (f := fun c p => (greedyStep (ndR p.1 (p.2.1.length + 1) c)
      (idx.map fun c' => commWord iw
        ((p.2.2.1.getD (p.2.1.length - p.2.1.length / 2) []).getD (idx.idxOf (l c')) [])
        ((p.2.2.1.getD (p.2.1.length / 2) []).getD (idx.idxOf (r c')) [])))^[K] [])
      fun c _ => ?_
    refine polyTime_iterate_greedyStep (σ := γ × List Unit × List (List (List α)) × List α) idx
      (cost := fun p w => costR p.1 (p.2.1.length + 1) c w)
      (nd := fun p w => ndR p.1 (p.2.1.length + 1) c w)
      (mv := fun c' p => commWord iw
        ((p.2.2.1.getD (p.2.1.length - p.2.1.length / 2) []).getD (idx.idxOf (l c')) [])
        ((p.2.2.1.getD (p.2.1.length / 2) []).getD (idx.idxOf (r c')) []))
      ((hcostR c).comp hu1) hle (fun p w w' => hndR p.1 _ c w w') (fun c' _ => ?_) K
      (polyTime_const [])
    have hv := (polyTime_getD_const (idx.idxOf (l c')) []).comp hL1
    have hw := (polyTime_getD_const (idx.idxOf (r c')) []).comp hL2
    exact ((hv.append hw).append (hiw.comp hv)).append (hiw.comp hw)
  -- the approximating word
  have happ : PolyTime fun p : γ × List Unit × List (List (List α)) × List α =>
      (greedyStep (ndU p.1 (p.2.1.length + 1))
        (idx.map fun c => (p.2.2.1.getD p.2.1.length []).getD (idx.idxOf c) []))^[K'] p.2.2.2 :=
    polyTime_iterate_greedyStep (σ := γ × List Unit × List (List (List α)) × List α) idx
      (cost := fun p w => costU p.1 (p.2.1.length + 1) w)
      (nd := fun p w => ndU p.1 (p.2.1.length + 1) w)
      (mv := fun c p => (p.2.2.1.getD p.2.1.length []).getD (idx.idxOf c) [])
      (hcostU.comp hu1) hle (fun p w w' => hndU p.1 _ w w')
      (fun c _ => (polyTime_getD_const (idx.idxOf c) []).comp hL) K' hA
  exact ((polyTime_const ()).cons hu).prodMk
    ((hT.append (hnext.cons (polyTime_const []))).prodMk happ)

/-- The state of the computation of the halved levels after `J x` rounds is computed in
polynomial time from the input `x`: the number `J x` in unary, the table of the words of the
levels up to `J x` and the approximating word. Here the letters have bounded size, the inversion
of words is computed in polynomial time, every index lies in the list `idx`, the numeric
functions are compared through cost values computed in polynomial time from the input, the number
of the level in unary and the word, the number of levels `J x` is computed in polynomial time in
unary, and the lengths of the words of the levels up to `J x` are bounded by a polynomial in the
size of `x`. -/
theorem polyTime_tableState {s : ℕ} (hs : ∀ a : α, size a ≤ s) {iw : List α → List α}
    (hiw : PolyTime iw) {idx : List I} (hidx : ∀ c, c ∈ idx) (l r : I → I) (base : I → List α)
    (net : List (List α)) (K K' : ℕ) {le : C → C → Bool}
    (hle : PolyTime fun p : C × C => le p.1 p.2)
    {ndR : γ → ℕ → I → List α → β} {costR : γ → ℕ → I → List α → C}
    (hcostR : ∀ c, PolyTime fun p : γ × List Unit × List α => costR p.1 p.2.1.length c p.2.2)
    (hndR : ∀ x j c w w', ndR x j c w ≤ ndR x j c w' ↔
      le (costR x j c w) (costR x j c w') = true)
    {ndU : γ → ℕ → List α → β} {costU : γ → ℕ → List α → C}
    (hcostU : PolyTime fun p : γ × List Unit × List α => costU p.1 p.2.1.length p.2.2)
    (hndU : ∀ x j w w', ndU x j w ≤ ndU x j w' ↔ le (costU x j w) (costU x j w') = true)
    {J : γ → ℕ} (hJ : PolyTime fun x => List.replicate (J x) ()) (q : Polynomial ℕ)
    (hq : ∀ x j c, j ≤ J x →
      (famH iw idx l r base (ndR x) K j c).length ≤ q.eval (size x)) :
    PolyTime fun x => (List.replicate (J x) (),
      (List.range (J x + 1)).map fun k => idx.map (famH iw idx l r base (ndR x) K k),
      approx idx (famH iw idx l r base (ndR x) K) net (ndU x) K' (J x)) := by
  obtain ⟨qJ, hqJ⟩ := hJ.size_le
  have hJle : ∀ x, J x ≤ qJ.eval (size x) := fun x => by
    have h := hqJ x
    rwa [size_replicate_unit] at h
  obtain ⟨ℓn, hn⟩ : ∃ ℓn : ℕ, ∀ w ∈ net, w.length ≤ ℓn :=
    ⟨(net.map List.length).sum, fun w hw =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨w, hw, rfl⟩)⟩
  have hinit : PolyTime fun x : γ =>
      (([] : List Unit), [idx.map base], (net.argmin (ndU x 0)).getD []) :=
    (polyTime_const []).prodMk ((polyTime_const [idx.map base]).prodMk
      (polyTime_argmin_getD net [] (cost := fun x w => costU x 0 w)
        (hcostU.comp (PolyTime.fst'.prodMk ((polyTime_const []).prodMk PolyTime.snd'))) hle
        (fun x w w' => hndU x 0 w w')))
  have hbody := polyTime_tableBody hiw idx l r K K' hle hcostR hndR hcostU hndU
  have hmain := PolyTime.iterate
    (f := fun x st => tableBody iw idx l r K K' (ndR x) (ndU x) st)
    (init := fun x => ([], [idx.map base], (net.argmin (ndU x 0)).getD [])) (n := J) hbody
    hinit hJ
    (qJ + (qJ + 1) * (Polynomial.C idx.length * (q * Polynomial.C (s + 1) + 1) + 1) +
      (Polynomial.C ℓn + Polynomial.C K' * (qJ * (Polynomial.C idx.length * q))) *
        Polynomial.C (s + 1))
    ?_
  · exact hmain.congr fun x => iterate_tableBody iw hidx l r base net K K' (ndR x) (ndU x) (J x)
  · intro x i hi
    rw [iterate_tableBody iw hidx l r base net K K' (ndR x) (ndU x) i, size_prod, size_prod,
      size_replicate_unit]
    have hword : ∀ w : List α, size w ≤ w.length * (s + 1) := fun w =>
      size_le_length_mul w fun a _ => hs a
    have hfam : ∀ k, k ≤ i → ∀ c, size (famH iw idx l r base (ndR x) K k c) ≤
        q.eval (size x) * (s + 1) := fun k hk c =>
      (hword _).trans (Nat.mul_le_mul_right _ (hq x k c (hk.trans hi)))
    have hlev : ∀ k, k ≤ i → size (idx.map (famH iw idx l r base (ndR x) K k)) ≤
        idx.length * (q.eval (size x) * (s + 1) + 1) := by
      intro k hk
      have h := size_le_length_mul (idx.map (famH iw idx l r base (ndR x) K k))
        (B := q.eval (size x) * (s + 1)) (fun w hw => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
          exact hfam k hk c)
      rwa [List.length_map] at h
    have hT : size ((List.range (i + 1)).map fun k =>
        idx.map (famH iw idx l r base (ndR x) K k)) ≤
        (qJ.eval (size x) + 1) * (idx.length * (q.eval (size x) * (s + 1) + 1) + 1) := by
      have h := size_le_length_mul ((List.range (i + 1)).map fun k =>
        idx.map (famH iw idx l r base (ndR x) K k))
        (B := idx.length * (q.eval (size x) * (s + 1) + 1)) (fun w hw => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
          exact hlev k (Nat.lt_succ_iff.1 (List.mem_range.1 hk)))
      rw [List.length_map, List.length_range] at h
      exact h.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hi.trans (hJle x))))
    have hA : size (approx idx (famH iw idx l r base (ndR x) K) net (ndU x) K' i) ≤
        (ℓn + K' * (qJ.eval (size x) * (idx.length * q.eval (size x)))) * (s + 1) := by
      refine (hword _).trans (Nat.mul_le_mul_right _ ?_)
      refine (length_approx_le idx (L := fun j =>
        (idx.map fun c => (famH iw idx l r base (ndR x) K j c).length).sum)
        (fun j c => List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.2 ⟨c, hidx c, rfl⟩)) hn (ndU x) K' i).trans ?_
      refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
      calc ∑ t ∈ Finset.range i,
            (idx.map fun c => (famH iw idx l r base (ndR x) K t c).length).sum
          ≤ ∑ _t ∈ Finset.range i, idx.length * q.eval (size x) :=
            Finset.sum_le_sum fun t ht => by
              have h := List.sum_le_card_nsmul
                (idx.map fun c => (famH iw idx l r base (ndR x) K t c).length)
                (q.eval (size x)) (fun n hn => by
                  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
                  exact hq x t c ((Finset.mem_range.1 ht).le.trans hi))
              rwa [List.length_map, smul_eq_mul] at h
        _ = i * (idx.length * q.eval (size x)) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ qJ.eval (size x) * (idx.length * q.eval (size x)) :=
            Nat.mul_le_mul_right _ (hi.trans (hJle x))
    have hi' := hi.trans (hJle x)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.add_le_add hi' hT) hA |>.trans_eq' (by ring)

/-- The approximating word after `J x` halved levels is computed in polynomial time from the
input `x`. Here the letters have bounded size, the inversion of words is computed in polynomial
time and keeps lengths, every index lies in the list `idx`, the numeric functions are compared
through cost values computed in polynomial time from the input, the number of the level in unary
and the word, and the number of levels `J x` is computed in polynomial time in unary: the words
of the levels up to `J x` then have lengths bounded by a polynomial in `J x`. -/
theorem polyTime_approxH {s : ℕ} (hs : ∀ a : α, size a ≤ s) {iw : List α → List α}
    (hiw : PolyTime iw) (hiwlen : ∀ w, (iw w).length = w.length) {idx : List I}
    (hidx : ∀ c, c ∈ idx) (l r : I → I) (base : I → List α) (net : List (List α)) (K K' : ℕ)
    {le : C → C → Bool} (hle : PolyTime fun p : C × C => le p.1 p.2)
    {ndR : γ → ℕ → I → List α → β} {costR : γ → ℕ → I → List α → C}
    (hcostR : ∀ c, PolyTime fun p : γ × List Unit × List α => costR p.1 p.2.1.length c p.2.2)
    (hndR : ∀ x j c w w', ndR x j c w ≤ ndR x j c w' ↔
      le (costR x j c w) (costR x j c w') = true)
    {ndU : γ → ℕ → List α → β} {costU : γ → ℕ → List α → C}
    (hcostU : PolyTime fun p : γ × List Unit × List α => costU p.1 p.2.1.length p.2.2)
    (hndU : ∀ x j w w', ndU x j w ≤ ndU x j w' ↔ le (costU x j w) (costU x j w') = true)
    {J : γ → ℕ} (hJ : PolyTime fun x => List.replicate (J x) ()) :
    PolyTime fun x => approx idx (famH iw idx l r base (ndR x) K) net (ndU x) K' (J x) := by
  obtain ⟨qJ, hqJ⟩ := hJ.size_le
  have hJle : ∀ x, J x ≤ qJ.eval (size x) := fun x => by
    have h := hqJ x
    rwa [size_replicate_unit] at h
  obtain ⟨ℓ₀, hb⟩ : ∃ ℓ₀ : ℕ, ∀ c, (base c).length ≤ ℓ₀ :=
    ⟨(idx.map fun c => (base c).length).sum, fun c =>
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨c, hidx c, rfl⟩)⟩
  refine PolyTime.snd'.comp (PolyTime.snd'.comp
    (polyTime_tableState hs hiw hidx l r base net K K' hle hcostR hndR hcostU hndU hJ
      (Polynomial.C ℓ₀ * (2 * qJ + 1) ^ (4 * K + 1)) fun x j c hj => ?_))
  refine (length_famH_le hiwlen idx l r hb (ndR x) K j c).trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  refine Nat.mul_le_mul_left _ ?_
  calc (4 * K) ^ Nat.size j ≤ (4 * K + 1) ^ Nat.size j := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (4 * K + 1) ^ Nat.size (J x) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.size_le_size hj)
    _ ≤ (2 * J x + 1) ^ (4 * K + 1) := pow_size_le _ _
    _ ≤ (2 * qJ.eval (size x) + 1) ^ (4 * K + 1) :=
        Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left _ (hJle x))) _

end Main

end UnitaryApprox
