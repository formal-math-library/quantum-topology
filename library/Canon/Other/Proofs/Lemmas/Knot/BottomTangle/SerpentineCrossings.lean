import Canon.Other.Proofs.Lemmas.Braid.Closure.CrossingSumMoves
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleCrossings
import Canon.Other.Proofs.Lemmas.Knot.BottomTangle.SerpentinePresentation

/-!
# The crossings of the pure braid of a serpentine

The crossings of a drawn braid, counted for their labels with their signs, are sums over the
crossings of the word in which two strands running in opposite directions count negatively. In a
serpentine the strands run down and up alternately, so for zero linking matrix the alternating
sums of the crossing counts of the pure braid between any two blocks vanish.

## Main results

* `Canon.SlicedTangle.crossingLabelSum_eq_linearCombination`
* `Canon.BottomTangleDiagram.HasZeroLinkingMatrix.sum_crossingCount_serpentine`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

variable {κ : Type} {n : ℕ}

/-- A symmetric weight of the labels, negated for strands running in opposite directions. -/
def directedWeight (H : κ → κ → ℤ) (a b : TangleEnd κ) : ℤ :=
  (if a.2 = b.2 then 1 else -1) * H a.1 b.1

/-- The sum over the crossings of a word is a functional of the crossing numbers of the labels of
its drawing. -/
theorem crossingLabelSum_eq_linearCombination {H : κ → κ → ℤ} (hH : ∀ a b, H a b = H b a)
    (s : List (TangleEnd κ)) : ∀ (w : BraidWord n) (f : Fin n → TangleEnd κ),
    List.ofFn f = braidEnds s w →
      BraidWord.crossingLabelSum (directedWeight H) w f =
        Finsupp.linearCombination ℤ (fun p : κ × κ => H p.1 p.2)
          (labelCrossings (braidSlices s w))
  | [], _, _ => by simp [BraidWord.crossingLabelSum, braidSlices]
  | l :: w, f, hf => by
    have hlen : (braidEnds s w).length = n := by
      simpa [braidEnds] using (congrArg List.length hf).symm
    obtain ⟨L, a, b, R, hL, h₁⟩ := exists_eq_append_pair (braidEnds s w) l.1
      (by rw [hlen]; omega)
    have hx := swapAt_append_left L (a :: b :: R) 0
    simp only [Nat.add_zero, hL, swapAt] at hx
    have h₂ : List.ofFn f = L ++ b :: a :: R := by rw [hf, braidEnds, h₁, hx]
    have hget : ∀ (i : Fin n), some (f i) = (L ++ b :: a :: R)[(i : ℕ)]? := fun i => by
      rw [← h₂]; simp
    have hl : f (BraidGroup.left l.1) = b := Option.some_injective _ <| by
      rw [hget]; simp [BraidGroup.left, ← hL]
    have hr : f (BraidGroup.right l.1) = a := Option.some_injective _ <| by
      rw [hget]; simp [BraidGroup.right, ← hL]
    have hbelow : List.ofFn (BraidWord.labelBelow l f) = braidEnds s w := by
      refine List.ext_getElem? fun i => ?_
      rw [h₁, List.getElem?_ofFn]
      split_ifs with hi
      · rcases eq_or_ne i l.1 with rfl | h'
        · rw [show (⟨(l.1 : ℕ), hi⟩ : Fin n) = BraidGroup.left l.1 from rfl]
          simp [BraidWord.labelBelow, hr, ← hL]
        rcases eq_or_ne i (l.1 + 1) with rfl | h''
        · rw [show (⟨(l.1 : ℕ) + 1, hi⟩ : Fin n) = BraidGroup.right l.1 from rfl]
          simp [BraidWord.labelBelow, hl, ← hL]
        rw [BraidWord.labelBelow, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (by simp [BraidGroup.left, Fin.ext_iff, h']) (by simp [BraidGroup.right, Fin.ext_iff, h'']),
          hget]
        rcases lt_or_ge i L.length with hlt | hge
        · simp [List.getElem?_append_left hlt]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
          match j with
          | 0 => omega
          | 1 => omega
          | j + 2 => simp [List.getElem?_append_right]
      · rw [eq_comm, List.getElem?_eq_none_iff]
        have : (L ++ a :: b :: R).length = n := h₁ ▸ hlen
        omega
    have hc : crossingAt (Coupon := NoCoupon κ) (braidEnds s w) l.1 l.2 =
        [⟨L, .crossing a b l.2, R⟩] := by
      have := crossingAt_append_left (Coupon := NoCoupon κ) L (a :: b :: R) 0 l.2
      rw [Nat.add_zero, hL] at this
      rw [h₁, this]
      simp [crossingAt, Slice.whisker]
    rw [BraidWord.crossingLabelSum, hl, hr,
      crossingLabelSum_eq_linearCombination hH s w _ hbelow, braidSlices, hc,
      labelCrossings_append, labelCrossings_cons, labelCrossings_nil, add_zero, map_add,
      add_comm]
    refine congrArg _ ?_
    cases l.2 <;> rcases a with ⟨x, _ | _⟩ <;> rcases b with ⟨y, _ | _⟩ <;>
      simp [Slice.labelCrossing, crossingUnit, crossingIsPositive, directedWeight, hH y x]

end SlicedTangle

namespace BottomTangleDiagram

open SlicedTangle hiding pairEnds

variable {κ : Type}

/-- The ends of pairs side by side run down and up alternately. -/
theorem getElem?_pairEnds : ∀ {m : ℕ} (c : Fin m → κ) (j : ℕ) (h : j < 2 * m),
    (pairEnds c)[j]? = some (c ⟨j / 2, by omega⟩, decide (j % 2 = 1))
  | 0, _, j, h => by omega
  | m + 1, c, 0, _ => rfl
  | m + 1, c, 1, _ => rfl
  | m + 1, c, j + 2, h => by
    rw [pairEnds]
    simp only [List.getElem?_cons_succ]
    rw [getElem?_pairEnds (fun i => c i.succ) j (by omega)]
    simp [Fin.succ, Nat.add_div_right]

theorem labelCrossings_serpentineCups_caps : ∀ {n : ℕ} (c : Fin n → κ) (k : Fin n → ℕ),
    labelCrossings (serpentineCups c k) = 0 ∧ labelCrossings (serpentineCaps c k) = 0
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, c, k => by
    have hcups : ∀ (a : κ) (m : ℕ), labelCrossings (blockCups a m) = 0 := fun a m => by
      induction m with
      | zero => rfl
      | succ m ih => simp [blockCups, ih, Slice.labelCrossing]
    have hcaps : ∀ (a : κ) (m : ℕ), labelCrossings (blockCaps a m) = 0 := fun a m => by
      induction m with
      | zero => rfl
      | succ m ih => simp [blockCaps, labelCrossings_whisker, ih, Slice.labelCrossing]
    obtain ⟨h₁, h₂⟩ := labelCrossings_serpentineCups_caps (fun i => c i.succ) fun i => k i.succ
    simp [serpentineCups, serpentineCaps, labelCrossings_whisker, hcups, hcaps, h₁, h₂]

/-- The blocks follow each other. -/
theorem monotone_blockIndex {n : ℕ} (k : Fin n → ℕ) : Monotone (blockIndex k) := by
  intro p q hpq
  obtain ⟨⟨a, x⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => k i + 1)).surjective p
  obtain ⟨⟨b, y⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => k i + 1)).surjective q
  simp only [blockIndex, Equiv.symm_apply_apply]
  by_contra h
  rw [Fin.le_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply] at hpq
  dsimp only at hpq
  have hle : ∑ i : Fin ((b : ℕ) + 1), (k (Fin.castLE b.isLt i) + 1) ≤
      ∑ i : Fin (a : ℕ), (k (Fin.castLE a.isLt.le i) + 1) := by
    have hba : (b : ℕ) + 1 ≤ a := Fin.lt_def.1 (not_le.1 h)
    let g : ℕ → ℕ := fun i => if h : i < n then k ⟨i, h⟩ + 1 else 0
    have e : ∀ (m : ℕ) (hm : m ≤ n), ∑ i : Fin m, (k (Fin.castLE hm i) + 1) =
        ∑ i ∈ Finset.range m, g i := fun m hm => by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, dif_pos (i.isLt.trans_le hm)]
      rfl
    rw [e, e]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hba)
  rw [Fin.sum_univ_castSucc] at hle
  have hy := y.isLt
  simp only [Fin.castLE] at hle hpq
  simp at hle hpq hy
  omega

variable {n : ℕ} {k : Fin n → ℕ} {P : BraidWord (2 * ∑ i, (k i + 1))}
  {hP : BraidGroup.ofWord P ∈ BraidGroup.pureBraidGroup _}

/-- For zero linking matrix the crossing numbers of the components of a serpentine vanish. -/
theorem HasZeroLinkingMatrix.labelCrossings_serpentineWord
    (hT : (serpentine k P hP).HasZeroLinkingMatrix) :
    labelCrossings (serpentineWord k P (_root_.id : Fin n → Fin n)) = 0 := by
  obtain ⟨L₀, h₀, hrep⟩ := hT
  obtain ⟨r, hF⟩ := SlicedTangle.exists_representsFramed_reverseComponents hrep
  let d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id (0 : Fin n → ℤ)).append (isPath_serpentineWord _ hP)⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      (serpentine k P hP).framedClosure 0 := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id (0 : Fin n → ℤ) ++ serpentineWord k P _root_.id).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, map_serpentineWord]
    exact congrArg (· ++ _) (colouredArcs_unit 0)
  rw [← hd] at hF
  obtain ⟨σ, hσ⟩ := (isComponentLabelled_serpentine hP 0 d.isPath).exists_isNumberedDiagram
    (hF.of_isIso (linkDiagram_colourStrands_isIso _ d).symm)
  refine Finsupp.mapDomain_injective (σ.injective.prodMap σ.injective) ?_
  rw [Finsupp.mapDomain_zero, ← zero_add (labelCrossings (serpentineWord k P _root_.id)),
    ← labelCrossings_colouredArcs (_root_.id : Fin n → Fin n), ← labelCrossings_append,
    ← labelCrossings_map_colourStrands]
  ext ⟨i, j⟩
  refine (hσ.labelCrossings_eq i j).trans ?_
  refine (L₀.linkingMatrix_reverseComponents r j i).trans ?_
  exact (congrArg _ (congrFun₂ h₀ j i)).trans (mul_zero _)

/-- The alternating sum of the crossing counts between two blocks of positions is the sum over the
crossings with the strands running down and up alternately. -/
theorem sum_crossingCount_eq_crossingLabelSum {ι : Type} [LinearOrder ι] {N : ℕ} {f : Fin N → ι}
    (hmono : Monotone f) {i j : ι} (hij : i ≤ j) (P : BraidWord N) :
    (∑ x : Fin N × Fin N, if x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j then
      (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * BraidGroup.crossingCount (BraidGroup.ofWord P) id
        s(x.1, x.2) else 0) =
      BraidWord.crossingLabelSum (directedWeight (BraidGroup.pairIndicator s(i, j))) P
        fun x => (f x, decide ((x : ℕ) % 2 = 1)) := by
  classical
  set top : Fin N → TangleEnd ι := fun x => (f x, decide ((x : ℕ) % 2 = 1))
  set u : Fin P.length → Fin N := fun c => BraidWord.topOf P c (BraidGroup.left (P.get c).1)
  set v : Fin P.length → Fin N := fun c => BraidWord.topOf P c (BraidGroup.right (P.get c).1)
  have huv : ∀ c, u c ≠ v c := fun c e =>
    absurd ((BraidGroup.toPerm _).injective e) (by simp [BraidGroup.left, BraidGroup.right,
      Fin.ext_iff])
  simp only [BraidGroup.crossingCount_ofWord, BraidWord.crossingLabelSum_eq_sum, id_eq,
    Finset.mul_sum, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∀ a b : Fin N, a < b → ∑ x : Fin N × Fin N,
      (if x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j then (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
        BraidGroup.pairIndicator s(x.1, x.2) a b else 0) =
      directedWeight (BraidGroup.pairIndicator s(i, j)) (top a) (top b) := fun a b hab => by
    rw [Finset.sum_eq_single (a, b)]
    · have hsign : (if (top a).2 = (top b).2 then (1 : ℤ) else -1) = (-1) ^ ((a : ℕ) + b) := by
        rcases Nat.even_or_odd' (a : ℕ) with ⟨p, hp | hp⟩ <;>
          rcases Nat.even_or_odd' (b : ℕ) with ⟨q, hq | hq⟩ <;>
            simp [top, hp, hq, pow_add, pow_mul]
      have hiff : (f a = i ∧ f b = j) ↔ s(f a, f b) = s(i, j) := by
        refine ⟨fun h => by rw [h.1, h.2], fun h => (Sym2.eq_iff.1 h).elim id fun h' => ?_⟩
        have := hmono hab.le
        rw [h'.1, h'.2] at this
        obtain rfl := le_antisymm hij this
        exact h'
      simp only [hab, true_and, directedWeight, hsign, BraidGroup.pairIndicator, hiff, top]
      split_ifs <;> simp_all
    · intro x _ hx
      refine ite_eq_right_iff.2 fun h => ?_
      rw [BraidGroup.pairIndicator, if_neg, mul_zero]
      intro e
      rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact hx (Prod.ext e₁.symm e₂.symm)
      · exact absurd h.1 (by rw [← e₁, ← e₂]; exact hab.asymm)
    · simp
  have hswap : ∀ x : Fin N × Fin N,
      (if x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j then (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
        (if (P.get c).2 then (1 : ℤ) else -1) • BraidGroup.pairIndicator s(x.1, x.2) (u c) (v c)
      else 0) = (if (P.get c).2 then (1 : ℤ) else -1) *
      (if x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j then (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
        BraidGroup.pairIndicator s(x.1, x.2) (u c) (v c) else 0) := fun x => by
    by_cases h : x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j
    · simp only [h, and_self, if_true, smul_eq_mul]; ring
    · simp only [if_neg h, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hswap x, ← Finset.mul_sum, smul_eq_mul]
  refine congrArg _ ?_
  rcases lt_or_gt_of_ne (huv c) with h | h
  · exact hsum _ _ h
  · rw [Finset.sum_congr rfl fun x _ => by rw [BraidGroup.pairIndicator_comm], hsum _ _ h]
    simp only [directedWeight, eq_comm (a := (top (v c)).2), BraidGroup.pairIndicator_comm _ _ (top (u c)).1]
    rfl

/-- For zero linking matrix the alternating sums of the crossing counts of the pure braid between
two blocks vanish. -/
theorem HasZeroLinkingMatrix.sum_crossingCount_serpentine
    (hT : (serpentine k P hP).HasZeroLinkingMatrix) {f : Fin (2 * ∑ i, (k i + 1)) → Fin n}
    (hf : ∀ x, f x = blockIndex k ⟨x / 2, by omega⟩) (i j : Fin n) :
    (∑ x : Fin (2 * ∑ i, (k i + 1)) × Fin (2 * ∑ i, (k i + 1)),
      if x.1 < x.2 ∧ f x.1 = i ∧ f x.2 = j then (-1 : ℤ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) *
        BraidGroup.crossingCount (BraidGroup.ofWord P) id s(x.1, x.2) else 0) = 0 := by
  have hmono : Monotone f := fun x y hxy => by
    rw [hf, hf]
    exact monotone_blockIndex k (Nat.div_le_div_right hxy)
  rcases lt_or_ge j i with hji | hij
  · refine Finset.sum_eq_zero fun x _ => if_neg fun ⟨h, e₁, e₂⟩ => ?_
    exact absurd (hmono h.le) (by rw [e₁, e₂]; exact not_le.2 hji)
  have hz := hT.labelCrossings_serpentineWord
  rw [serpentineWord, labelCrossings_append, labelCrossings_append,
    (labelCrossings_serpentineCups_caps _ k).1, (labelCrossings_serpentineCups_caps _ k).2,
    zero_add, add_zero, (serpentineLine_eq _ k).1, Function.id_comp] at hz
  have htop : List.ofFn (fun x => (f x, decide ((x : ℕ) % 2 = 1))) =
      braidEnds (pairEnds (blockIndex k)) P := by
    rw [braidEnds_of_pure (length_pairEnds _) hP]
    refine List.ext_getElem? fun a => ?_
    rw [List.getElem?_ofFn]
    split_ifs with ha
    · rw [getElem?_pairEnds _ a ha]
      exact congrArg some (Prod.ext (hf _) rfl)
    · rw [eq_comm, List.getElem?_eq_none_iff, length_pairEnds]
      omega
  rw [sum_crossingCount_eq_crossingLabelSum hmono hij,
    crossingLabelSum_eq_linearCombination (BraidGroup.pairIndicator_comm _) _ P _ htop, hz,
    map_zero]

end BottomTangleDiagram

end Canon
