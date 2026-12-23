import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalLattice

/-!
# The coefficients of carrying the handle round a hole

Carrying the handle round a hole on the upper sheet takes the comb at a point of the lattice to a
combination of combs at finitely many shifted points. The coefficients are sums of quantum terms,
the same for all fields, parameters, algebras and petal models, wherever the point is well inside
the colours and the quantum integers below the bound do not vanish.

## Main results

* `Canon.StrandShift.exists_moveCoefficients`
-/

noncomputable section

namespace Canon

namespace StrandPoint

open ForkLabel AffineForm StrandShift

variable {ι : Type*} [Fintype ι]

/-- The path of `n` strands that raise the colour from `k`. -/
def risingStrands (k n : ℕ) : List (ForkLabel ι) :=
  (List.range n).map fun m => ⟨ofInt (k + m : ℕ), 0, ofInt 1⟩

omit [Fintype ι] in
theorem isPath_risingStrands : ∀ k n : ℕ,
    IsPath (ofInt k : AffineForm ι) (risingStrands k n) ∧
      pathEnd (ofInt k : AffineForm ι) (risingStrands k n) = ofInt (k + n : ℕ) ∧
      (risingStrands k n : List (ForkLabel ι)).map slot = strands n 0
  | k, 0 => ⟨trivial, rfl, rfl⟩
  | k, n + 1 => by
    obtain ⟨h₁, h₂, h₃⟩ := isPath_risingStrands k n
    have e : (risingStrands k (n + 1) : List (ForkLabel ι)) =
        risingStrands k n ++ [⟨ofInt (k + n : ℕ), 0, ofInt 1⟩] := by
      simp [risingStrands, List.range_succ]
    rw [e, isPath_append, pathEnd_append, h₂, List.map_append, h₃]
    refine ⟨⟨h₁, add_zero _, trivial⟩, ?_, ?_⟩
    · simp [pathEnd, ofInt, add_assoc]
    · simp [strands, List.replicate_succ', slot, ofInt]

theorem isInside_risingStrands {P : StrandPoint ι} {k n w : ℕ} (h : k + n + w ≤ P.r) :
    ∀ T ∈ risingStrands k n, P.IsInside w T := by
  intro T hT
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hT
  rw [List.mem_range] at hm
  exact ⟨isAbove_ofInt w (Int.natCast_nonneg _), isAbove_ofInt w le_rfl,
    isAbove_ofInt w zero_le_one, by simp only [map_add, map_zero, eval_ofInt]; omega⟩

theorem pathElement_risingStrands {P : StrandPoint ι} : ∀ {n : ℕ}, n < P.r →
    P.pathElement (risingStrands 0 n) = P.S.projection (P.A ^ 2) n
  | 0, _ => by simp [risingStrands, pathElement]
  | n + 1, h => by
    have e : (risingStrands 0 (n + 1) : List (ForkLabel ι)) =
        risingStrands 0 n ++ [⟨ofInt n, 0, ofInt 1⟩] := by
      simp [risingStrands, List.range_succ]
    rw [e, pathElement_append, pathElement_risingStrands (by omega)]
    simp only [pathElement, forkElement, mul_one, natValue_ofInt, Int.toNat_natCast,
      Int.toNat_one, show P.natValue (0 : AffineForm ι) = 0 by simp [natValue],
      P.S.fork_zero P.hδ P.hq (show n + 1 < P.r from h)]
    exact P.S.projection_mul_projection' P.hδ P.hq h (by omega)

/-- Behind the idempotent of the handle its strands raise the colour one by one. -/
theorem projection_mul_handle (j : ℕ) : ∀ (n k : ℕ), k + n = j → ∀ st : List (ForkLabel ι),
    IsPath (ofInt k) st → st.map slot = strands n 0 →
      (st = risingStrands k n) ∨ ∀ P : StrandPoint ι, (∀ T ∈ st, P.IsInside 2 T) → j < P.r →
        P.S.projection (P.A ^ 2) j * P.pathElement st = 0
  | 0, k, _, st, _, hl => .inl (by simpa [strands, risingStrands] using hl)
  | n + 1, k, hk, st, hst, hl => by
    obtain ⟨T, rest, rfl, hT₀, hl'⟩ := List.map_eq_cons_iff.1 hl
    obtain ⟨hT, hrest⟩ := hst
    simp only [slot, Prod.mk.injEq] at hT₀
    rcases strand_cases T hT₀.1 with ⟨ty, tz⟩ | ⟨ty, tz⟩ | none
    · obtain ⟨x, y, z⟩ := T
      simp only at ty tz hT hrest
      subst ty tz
      rw [add_zero] at hT
      subst hT
      have hk' : (ofInt (k : ℤ) : AffineForm ι) + ofInt 1 = ofInt (k + 1 : ℕ) := by
        simp [ofInt]
      rw [hk'] at hrest
      rcases projection_mul_handle j n (k + 1) (by omega) rest hrest hl' with h | h
      · refine .inl ?_
        simp [h, risingStrands, List.range_succ_eq_map, List.map_map, Function.comp_def,
          add_assoc, add_comm 1]
      · refine .inr fun P hP hj => ?_
        simp only [pathElement, forkElement, natValue_ofInt, Int.toNat_natCast, Int.toNat_one,
          show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
        rw [P.S.fork_zero P.hδ P.hq (show k + 1 < P.r by omega), ← mul_assoc,
          P.S.projection_mul_projection P.hδ P.hq hj (by omega)]
        exact h P (fun U hU => hP U (List.mem_cons_of_mem _ hU)) hj
    · refine .inr fun P hP hj => ?_
      obtain ⟨hp, -, -, -, -, -⟩ := (hP T (List.mem_cons_self ..)).values hT (b := T.y + T.z) rfl
      simp only [ty, natValue_ofInt, Int.toNat_natCast, Int.toNat_one] at hp
      simp only [pathElement, forkElement, ty, tz, natValue_ofInt, Int.toNat_one,
        show P.natValue (0 : AffineForm ι) = 0 by simp [natValue]]
      rw [P.S.fork_eq (P.A ^ 2) hp (add_zero 1) (add_zero _), projection_one, map_one, mul_one,
        show P.S.arcCup 1 = P.S.cup by simp [arcCup_succ]]
      simp only [← mul_assoc]
      rw [P.S.projection_mul_projection P.hδ P.hq hj (show k ≤ j by omega),
        P.S.projection_mul_sh_cup P.hδ P.hq hj (by omega)]
      simp
    · exact .inr fun P hP _ => absurd (hP T (List.mem_cons_self ..)) (none P 0)

variable {g j : ℕ}

/-- The width of the bundles of the first `n` petals is the offset of the next petal. -/
theorem slotWidth_bundleSlot (P : StrandPoint (Fin g ⊕ Fin (2 * g - 3))) : ∀ n ≤ g,
    P.slotWidth ((List.range (2 * n)).map (bundleSlot j)) = rowOffset (petalColours P.σ) n
  | 0, _ => by simp [slotWidth, rowOffset]
  | n + 1, hn => by
    have h := slotWidth_bundleSlot P n (by omega)
    have hr : rowOffset (petalColours P.σ) (n + 1) =
        rowOffset (petalColours P.σ) n + 2 * petalColours P.σ ⟨n, hn⟩ := by
      rw [rowOffset, rowOffset, show (Finset.univ.filter fun m : Fin g => (m : ℕ) < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter fun m : Fin g => (m : ℕ) < n) by
          ext m; simp [Fin.ext_iff]; omega, Finset.sum_insert (by simp), add_comm]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, slotWidth_append, slotWidth_append, h, hr]
    simp [slotWidth, bundleSlot, natValue, petalColours, bundleColour,
      show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, show n < g by omega]
    omega

end StrandPoint

namespace StrandShift

open StrandPoint ForkLabel AffineForm

variable {g j : ℕ}

/-- A combination indexed by a list, regrouped by the value of the index. -/
theorem sum_eval_smul_eq {K : Type*} [Field K] {ι κ σ' V : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [DecidableEq σ'] [AddCommGroup V] [Module K V] (A : Kˣ) (σ : ι → ℤ)
    (S : Finset σ') : ∀ (L : List (QuantumTerm ι × σ' × κ)), (∀ t ∈ L, t.2.1 ∈ S) →
    ∀ f : σ' × κ → V, (L.map fun t => t.1.eval A σ • f t.2).sum =
      ∑ s ∈ S, ∑ m, QuantumTerm.evalList A σ ((L.filter fun x => x.2 = (s, m)).map fun x => x.1) •
        f (s, m)
  | [], _, f => by simp [QuantumTerm.evalList]
  | t :: L, h, f => by
    rw [List.map_cons, List.sum_cons,
      sum_eval_smul_eq A σ S L (fun x hx => h x (List.mem_cons_of_mem _ hx)) f]
    have : ∀ (s : σ') (m : κ),
        QuantumTerm.evalList A σ (((t :: L).filter fun x => x.2 = (s, m)).map fun x => x.1) =
          (if t.2 = (s, m) then t.1.eval A σ else 0) +
            QuantumTerm.evalList A σ ((L.filter fun x => x.2 = (s, m)).map fun x => x.1) := by
      intro s m
      by_cases e : t.2 = (s, m) <;> simp [e, QuantumTerm.evalList]
    simp only [this, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single t.2.1 (fun s _ hs => Finset.sum_eq_zero fun m _ => by
        rw [if_neg (fun e => hs (by rw [e])), zero_smul])
      (fun hn => absurd (h t (List.mem_cons_self ..)) hn),
      Finset.sum_eq_single t.2.2 (fun m _ hm => by
        rw [if_neg (fun e => hm (by rw [e])), zero_smul])
      (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]

/-- The bundles before petal `i`. -/
def bundlesBefore (j : ℕ) (i : Fin g) :
    List (AffineForm (Fin g ⊕ Fin (2 * g - 3)) × (Fin g ⊕ Fin (2 * g - 3) → ℤ)) :=
  (List.range (2 * i)).map (bundleSlot j)

/-- The bundles after petal `i`, and the empty end. -/
def bundlesAfter (j : ℕ) (i : Fin g) :
    List (AffineForm (Fin g ⊕ Fin (2 * g - 3)) × (Fin g ⊕ Fin (2 * g - 3) → ℤ)) :=
  (List.range' (2 * i + 2) (2 * g - 2 * i - 2)).map (bundleSlot j) ++ [(0, 0)]

theorem range_eq_bundles (i : Fin g) :
    List.range (2 * g) = List.range (2 * i) ++ [2 * (i : ℕ), 2 * i + 1] ++
      List.range' (2 * i + 2) (2 * g - 2 * i - 2) := by
  have hi := i.isLt
  rw [show [2 * (i : ℕ), 2 * i + 1] = List.range' (2 * i) 2 from rfl, List.range_eq_range',
    List.range_eq_range', List.append_assoc]
  conv_rhs => arg 2; rw [List.range'_append_1]
  have h := List.range'_append_1 (s := 0) (m := 2 * (i : ℕ)) (n := 2 + (2 * g - 2 * i - 2))
  rw [zero_add] at h
  rw [h]
  congr 1
  omega

theorem bundleColour_two_mul (i : Fin g) :
    (bundleColour (2 * (i : ℕ)) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = coord (.inl i) ∧
      (bundleColour (2 * (i : ℕ) + 1) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = coord (.inl i) := by
  simp [bundleColour, show (2 * (i : ℕ) + 1) / 2 = i by omega]

theorem isPositive_bundlesBefore (i : Fin g) :
    ∀ s ∈ bundlesBefore j i, IsPositive s.1 := fun s hs => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  rw [List.mem_range] at ht
  refine .inl fun h => ?_
  have hi := i.isLt
  have := congrFun h (.inl ⟨t / 2, by omega⟩)
  simp [bundleSlot, bundleColour, coord, show t / 2 < g by omega] at this

/-- The handle carried round hole `i` takes the row of the handle and the bundles to the row with
strands at both sides of the petal. -/
theorem exists_expands_letterMove (i : Fin g) (pos : Bool) : ∃ k,
    Expands k 0
      (strands j 0 ++ bundlesBefore j i ++
        [(coord (.inl i), (pathForm j 0 (2 * i + 1)).2), (coord (.inl i),
            (pathForm j 0 (2 * i + 2)).2)] ++
        bundlesAfter j i)
      (strands j 0 ++ petalRow (bundlesBefore j i) (bundlesAfter j i)
        (pathForm j 0 (2 * i + 1)).2 (pathForm j 0 (2 * i + 2)).2 j (coord (.inl i)))
      fun P => P.S.letterMove P.A j (petalColours P.σ) (.upper i pos) := by
  set B := bundlesBefore j i with hB
  set C := bundlesAfter j i with hC
  set a : AffineForm (Fin g ⊕ Fin (2 * g - 3)) := coord (.inl i) with ha
  set u' := (pathForm j 0 (2 * (i : ℕ) + 1) : AffineForm (Fin g ⊕ Fin (2 * g - 3))).2
  set v := (pathForm j 0 (2 * (i : ℕ) + 2) : AffineForm (Fin g ⊕ Fin (2 * g - 3))).2
  set u := slotEnd 0 B with hu
  have hpos : IsPositive a := .inl fun h => by
    have := congrFun h (.inl i)
    simp [ha, coord] at this
  have hones : ∀ (n : ℕ) (x : Fin g ⊕ Fin (2 * g - 3) → ℤ), ∀ s ∈ strands n x, IsPositive s.1 :=
    fun n x s hs => by obtain rfl := List.eq_of_mem_replicate hs; exact .inr le_rfl
  have hoff : ∀ P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)),
      P.slotWidth B = rowOffset (petalColours P.σ) i := fun P =>
    slotWidth_bundleSlot P i i.isLt.le
  have hval : ∀ P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)),
      P.natValue a = petalColours P.σ i := fun P => by simp [ha, natValue, petalColours]
  obtain ⟨c, C', hC'⟩ : ∃ c C', C = c :: C' := List.exists_cons_of_length_pos (by
    simp [hC, bundlesAfter]) |>.imp fun _ ⟨l, h⟩ => ⟨l, h⟩
  cases pos
  · -- against the first direction
    obtain ⟨k₁, h₁⟩ := exists_expands_blockOver 0 (B ++ [(a, u'), (a, v)]) (fun s hs => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with hs | rfl | rfl
      exacts [isPositive_bundlesBefore i s hs, hpos, hpos]) j
    obtain ⟨k₂, h₂⟩ := exists_expands_arcCup (slotEnd 0 B) (a, u') j
    obtain ⟨k₃, h₃⟩ := exists_expands_blockBack 0 B (isPositive_bundlesBefore i) j
    have hend : slotEnd 0 (B ++ [(a, u'), (a, v)]) = v := by simp [slotEnd_append, slotEnd]
    rw [hend] at h₁
    have g₁ := h₁.lift [] C
    have g₂ := h₂.lift B ([(a, v)] ++ strands j v ++ C)
    have g₃ := h₃.lift [] (strands j u ++ [(a, u'), (a, v)] ++ strands j v ++ C)
    simp only [List.nil_append] at g₁ g₂ g₃
    simp only [petalRow, ← hu, List.append_assoc, List.cons_append, List.nil_append] at g₁ g₂ g₃ ⊢
    refine ⟨_, ((g₁.comp g₂).comp g₃).congr fun P _ => ?_⟩
    simp [letterMove, hoff, slotWidth_append, show P.slotWidth [(a, u'), (a, v)] =
      2 * petalColours P.σ i by simp [StrandPoint.slotWidth, hval]; omega, mul_assoc,
      show P.slotWidth ([] : List (AffineForm (Fin g ⊕ Fin (2 * g - 3))
          × (Fin g ⊕ Fin (2 * g - 3) → ℤ))) = 0
        from rfl]
  · -- in the first direction
    obtain ⟨k₁, h₁⟩ := exists_expands_blockOver 0 B (isPositive_bundlesBefore i) j
    have hend : slotEnd 0 (B ++ strands j u ++ [(a, u'), (a, v)]) = v := by
      simp [slotEnd_append, slotEnd]
    obtain ⟨k₂, h₂⟩ := exists_expands_arcCup
      (slotEnd 0 (B ++ strands j u ++ [(a, u'), (a, v)])) c j
    obtain ⟨k₃, h₃⟩ := exists_expands_blockBack 0 (B ++ strands j u ++ [(a, u'), (a, v)] ++
      strands j v) (fun s hs => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ((hs | hs) | rfl | rfl) | hs
      exacts [isPositive_bundlesBefore i s hs, hones _ _ s hs, hpos, hpos, hones _ _ s hs]) j
    have hend' : slotEnd 0 (B ++ strands j u ++ [(a, u'), (a, v)] ++ strands j v) = v := by
      rw [slotEnd_append, hend, slotEnd_strands]
    rw [hend'] at h₃
    have g₁ := h₁.lift [] ([(a, u'), (a, v)] ++ C)
    have g₂ := h₂.lift (B ++ strands j u ++ [(a, u'), (a, v)]) C'
    have g₃ := h₃.lift [] C
    rw [hend] at g₂
    simp only [petalRow, ← hu, hC', List.append_assoc, List.cons_append, List.nil_append]
      at g₁ g₂ g₃ ⊢
    refine ⟨_, ((g₁.comp g₂).comp g₃).congr fun P _ => ?_⟩
    simp [letterMove, hoff, hval, slotWidth_append, slotWidth_strands,
      show ∀ (s : AffineForm (Fin g ⊕ Fin (2 * g - 3)) × (Fin g ⊕ Fin (2 * g - 3) → ℤ)) l,
        P.slotWidth (s :: l) = P.natValue s.1 + P.slotWidth l from fun _ _ => by
          simp [StrandPoint.slotWidth],
      show P.slotWidth ([] : List (AffineForm (Fin g ⊕ Fin (2 * g - 3))
          × (Fin g ⊕ Fin (2 * g - 3) → ℤ))) = 0
        from rfl, mul_assoc, add_assoc, add_left_comm, two_mul]

/-- Carrying the handle round a hole on the upper sheet acts on the combs by banded coefficients:
finitely many shifts, and sums of quantum terms that serve every field, algebra and model. -/
theorem exists_moveCoefficients {j : ℕ} (hj : Even j) (hg : 2 ≤ g) (i : Fin g) (pos : Bool) :
    ∃ (shifts : Finset (Fin g ⊕ Fin (2 * g - 3) → ℤ))
      (c : (Fin g ⊕ Fin (2 * g - 3) → ℤ) → Fin (j + 1) → Fin (j + 1) →
        List (QuantumTerm (Fin g ⊕ Fin (2 * g - 3)))) (w : ℕ),
      ∀ (K : Type) [Field K] (A : Kˣ) (δ : K) (R : Type) [Ring R] [Algebra K R]
        (S : StrandShift δ R) (r : ℕ), δ = -qInt (A ^ 2) 2 →
        (∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) →
        ∀ (V : Type) [AddCommGroup V] [Module K V] (P : S.PetalModel j g V)
          (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ), IsInterior j r w σ →
          (∀ s ∈ shifts, ∀ l l', ∀ u ∈ c s l l', u.IsRegularAt r σ) ∧
          ∀ l, P.v ((HandleLetter.upper i pos).colours j (petalColours σ))
              (S.projection (A ^ 2) j * (S.letterMove A j (petalColours σ) (.upper i pos) *
                S.comb (A ^ 2) j σ l (2 * g))) =
            ∑ s ∈ shifts, ∑ l', QuantumTerm.evalList A σ (c s l l') •
              P.v (petalColours (σ + s)) (S.comb (A ^ 2) j (σ + s) l' (2 * g)) := by
  classical
  obtain ⟨kE, hE⟩ := exists_expands_letterMove (j := j) i pos
  set B := bundlesBefore j i with hB
  set C := bundlesAfter j i with hC
  set u' := (pathForm j 0 (2 * (i : ℕ) + 1) : AffineForm (Fin g ⊕ Fin (2 * g - 3))).2 with hu'
  set v := (pathForm j 0 (2 * (i : ℕ) + 2) : AffineForm (Fin g ⊕ Fin (2 * g - 3))).2 with hv'
  have hcolour : ∀ P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)),
      (∀ s ∈ B ++ C, 0 ≤ eval P.σ s.1) →
        rowOffset (petalColours P.σ) i = P.slotWidth B ∧
        rowOffset (Function.update (petalColours P.σ) i 0) g = P.slotWidth B + P.slotWidth C := by
    intro P _
    have h₁ := slotWidth_bundleSlot (j := j) P i i.isLt.le
    have h₂ := slotWidth_bundleSlot (j := j) P g le_rfl
    rw [range_eq_bundles i, List.map_append, List.map_append, slotWidth_append, slotWidth_append,
      h₁] at h₂
    have h₃ := rowOffset_update_all (petalColours P.σ) i (petalColours P.σ i)
    rw [Function.update_eq_self] at h₃
    have h₄ : P.slotWidth ([2 * (i : ℕ), 2 * i + 1].map (bundleSlot j)) =
        2 * petalColours P.σ i := by
      simp [StrandPoint.slotWidth, bundleSlot, StrandPoint.natValue, petalColours,
        bundleColour_two_mul i]
      omega
    have h₅ : P.slotWidth C = P.slotWidth
        ((List.range' (2 * i + 2) (2 * g - 2 * i - 2)).map (bundleSlot j)) := by
      simp [hC, bundlesAfter, StrandPoint.slotWidth, StrandPoint.natValue]
    exact ⟨(slotWidth_bundleSlot P i i.isLt.le).symm, by
      rw [hB, bundlesBefore, h₁, h₅]; omega⟩
  obtain ⟨kM, hM⟩ := exists_merge (j := j) (i := i) (colour := fun P => petalColours P.σ)
    (pre := B) (post := C) (u' := u') (v := v) hcolour j (coord (.inl i)) (fun h => by
      have := congrFun h (.inl i)
      simp [coord] at this)
  let pet : AffineForm (Fin g ⊕ Fin (2 * g - 3)) := coord (.inl i)
  -- the rows of the combs
  let zero : ForkLabel (Fin g ⊕ Fin (2 * g - 3)) := ⟨0, 0, 0⟩
  let st₀ : Fin (j + 1) → List (ForkLabel (Fin g ⊕ Fin (2 * g - 3))) := fun l =>
    risingStrands 0 j ++ (bundlePath j l (2 * g) ++ [zero])
  have h00 : (ofInt ((0 : ℕ) : ℤ) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = 0 := rfl
  have path₀ : ∀ l, IsPath 0 (st₀ l) ∧ pathEnd 0 (st₀ l) = 0 ∧ (st₀ l).map slot =
      strands j 0 ++ B ++ [(pet, u'), (pet, v)] ++ C := fun l => by
    obtain ⟨r₁, r₂, r₃⟩ := isPath_risingStrands (ι := Fin g ⊕ Fin (2 * g - 3)) 0 j
    obtain ⟨b₁, b₂⟩ := isPath_bundlePath (g := g) hj (l : ℕ) (2 * g)
    have hzero : (pathForm j (l : ℕ) (2 * g) : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = 0 := by
      simp [pathForm, halfPath, show 2 * g ≠ 1 by omega, show g ≠ 0 by omega,
        show ¬2 * g < 2 * g - 1 by omega]
    rw [h00, zero_add] at *
    simp only [st₀, isPath_append, pathEnd_append, r₂, b₂, hzero, List.map_append, r₃]
    refine ⟨⟨r₁, b₁, by simp [IsPath, zero]⟩, by simp [pathEnd, zero], ?_⟩
    have hb : (bundlePath j (l : ℕ) (2 * g)).map slot =
        (List.range (2 * g)).map (bundleSlot (g := g) j) := by
      simp [bundlePath, List.map_map, Function.comp_def, slot_bundleLabel]
    rw [hb, range_eq_bundles i]
    simp [hB, hC, bundlesBefore, bundlesAfter, pet, u', v, bundleSlot, bundleColour_two_mul i,
      slot, zero]
  choose LE hsE hvE using fun l => hE 0 rfl (st₀ l) (path₀ l).1 (path₀ l).2.2
  -- the rows after the handle is straight
  let Good : Fin (j + 1) → List (PathTerm (Fin g ⊕ Fin (2 * g - 3))) := fun l =>
    (LE l).filter fun x => x.2.take j = risingStrands 0 j
  have split : ∀ l, ∀ x ∈ LE l, IsPath (ofInt (0 : ℕ)) (x.2.take j) ∧
      (x.2.take j).map slot = strands j 0 ∧
      (x.2.take j = risingStrands 0 j → IsPath (ofInt j) (x.2.drop j) ∧
        pathEnd (ofInt j) (x.2.drop j) = 0 ∧
        (x.2.drop j).map slot = petalRow B C u' v j pet) := fun l x hx => by
    obtain ⟨h₁, h₂, h₃⟩ := hsE l x hx
    have htake : (x.2.take j).map slot = strands j 0 := by
      rw [List.map_take, h₂, List.take_left' (by simp [strands])]
    have hdrop : (x.2.drop j).map slot = petalRow B C u' v j pet := by
      rw [List.map_drop, h₂, List.drop_left' (by simp [strands])]
    rw [← List.take_append_drop j x.2, isPath_append] at h₁
    rw [← List.take_append_drop j x.2, pathEnd_append, (path₀ l).2.1] at h₃
    refine ⟨h₁.1, htake, fun e => ?_⟩
    have hend : pathEnd 0 (x.2.take j) = ofInt (j : ℤ) := by
      have := (isPath_risingStrands (ι := Fin g ⊕ Fin (2 * g - 3)) 0 j).2.1
      rw [e, ← h00, this, zero_add]
    rw [hend] at h₁ h₃
    exact ⟨h₁.2, h₃, hdrop⟩
  choose LM hsM hvM using fun (l : Fin (j + 1)) (x : {x // x ∈ Good l}) =>
    hM (x.1.2.drop j) ((split l x.1 (List.mem_filter.1 x.2).1).2.2
        (by simpa using (List.mem_filter.1 x.2).2)).1
      ((split l x.1 (List.mem_filter.1 x.2).1).2.2 (by simpa using (List.mem_filter.1 x.2).2)).2.1
      ((split l x.1 (List.mem_filter.1 x.2).1).2.2 (by simpa using (List.mem_filter.1 x.2).2)).2.2
  -- the shifts of the merged rows
  have final : ∀ (l : Fin (j + 1)) (x : {x // x ∈ Good l}) (y : {y // y ∈ LM l x}),
      ∃ (s : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l' : Fin (j + 1)),
        ∀ P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)), (∀ T ∈ y.1.2.1, P.IsInside 1 T) →
          P.pathElement y.1.2.1 = P.S.comb (P.A ^ 2) j (P.σ + s) l' (2 * g) ∧
            petalColours (P.σ + s) = Function.update (petalColours P.σ) i
              (P.natValue y.1.2.2) := fun l x y => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hsM l x y.1 y.2
    have hpet : (y.1.2.2 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = pet + ofInt y.1.2.2.1 :=
      Prod.ext (by simp [pet, coord, ofInt]) (by rw [h₄]; simp [pet, ofInt])
    obtain ⟨front, back, hst, hfront, hback⟩ := List.map_eq_append_iff.1
      (show y.1.2.1.map slot = (List.range (2 * g)).map (fun t =>
          ((bundleColour t + ofInt (if t / 2 = i then y.1.2.2.1 else 0) :
              AffineForm (Fin g ⊕ Fin (2 * g - 3))), (pathForm j 0 (t + 1)).2)) ++ [(0, 0)] by
        rw [h₃, range_eq_bundles i, List.map_append, List.map_append]
        have hz : (ofInt 0 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = 0 := rfl
        have e₁ : ∀ t < 2 * (i : ℕ), (t / 2 = (i : ℕ)) = False := fun t ht => by
          simp; omega
        simp only [petalRow, strands, List.replicate_zero, List.append_nil, hB, hC, bundlesBefore,
          bundlesAfter, List.map_cons, List.map_nil, List.append_assoc,
          show 2 * (i : ℕ) / 2 = i by omega, show (2 * (i : ℕ) + 1) / 2 = i by omega, if_true,
          bundleColour_two_mul i, ← hu', ← hv', show 2 * (i : ℕ) + 1 + 1 = 2 * i + 2 from rfl]
        rw [← show pet + ofInt y.1.2.2.1 = coord (Sum.inl i) + ofInt y.1.2.2.1 from rfl, ← hpet]
        congr 1
        · refine List.map_congr_left fun t ht => ?_
          simp [bundleSlot, e₁ t (List.mem_range.1 ht), hz]
        · congr 2
          refine List.map_congr_left fun t ht => ?_
          have ht' := (List.mem_range'_1.1 ht).1
          simp [bundleSlot, show t / 2 ≠ (i : ℕ) by omega, hz])
    obtain ⟨U, back', rfl, hU, hnil⟩ := List.map_eq_cons_iff.1 hback
    obtain rfl := List.map_eq_nil_iff.1 hnil
    rw [hst] at h₁ h₂ ⊢
    rw [hpet]
    exact exists_shift_pathElement hj hg i y.1.2.2.1 front U h₁ h₂ hU hfront
  choose s l' hs using final
  let terms : Fin (j + 1) → List (QuantumTerm (Fin g ⊕ Fin (2 * g - 3)) ×
      (Fin g ⊕ Fin (2 * g - 3) → ℤ) × Fin (j + 1)) := fun l =>
    (Good l).attach.flatMap fun x =>
      (LM l x).attach.map fun y => (x.1.1 * y.1.1, s l x y, l' l x y)
  refine ⟨Finset.univ.biUnion fun l => ((terms l).map fun t => t.2.1).toFinset,
    fun s l l' => ((terms l).filter fun t => t.2 = (s, l')).map fun t => t.1,
    2 * (kM + kE + 2), ?_⟩
  intro K _ A δ R _ _ S r hδ hq V _ _ M σ hσ
  let P : StrandPoint (Fin g ⊕ Fin (2 * g - 3)) :=
    { K := K, A := A, δ := δ, R := R, S := S, r := r, hδ := hδ, hq := hq, σ := σ }
  have hjr : j + (kM + kE + 2) + 1 ≤ r := by
    obtain ⟨h1, h2⟩ := hσ.1 i
    push_cast at h1 h2
    omega
  -- inside
  have in₀ : ∀ l, ∀ T ∈ st₀ l, P.IsInside ((kM + 2) + kE) T := fun l T hT => by
    simp only [st₀, List.mem_append, List.mem_singleton] at hT
    rcases hT with hT | hT | rfl
    · exact isInside_risingStrands (show 0 + j + (kM + 2 + kE) ≤ r by omega) T hT
    · exact isInside_bundlePath hj hg P l (w := kM + 2 + kE)
        (by rwa [show 2 * (kM + 2 + kE) = 2 * (kM + kE + 2) by omega]) T hT
    · exact ⟨isAbove_ofInt _ le_rfl, isAbove_ofInt _ le_rfl, isAbove_ofInt _ le_rfl, by
        simp only [zero, map_add, map_zero, P]; omega⟩
  have hr₁ := fun l => (hvE l P (kM + 2) (in₀ l)).1
  have heE := fun l => (hvE l P (kM + 2) (in₀ l)).2
  have hr₂ := fun (l : Fin (j + 1)) (x : {x // x ∈ Good l}) => hvM l x P 2 fun T hT =>
    ((hr₁ l x.1 (List.mem_filter.1 x.2).1).2 T (List.mem_of_mem_drop hT)).mono (by omega)
  have regular : ∀ l, ∀ t ∈ terms l, t.1.IsRegularAt r σ := fun l t ht => by
    obtain ⟨x, -, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht
    exact (hr₁ l x.1 (List.mem_filter.1 x.2).1).1.mul ((hr₂ l x).1 y.1 y.2).1
  refine ⟨fun s _ l l' u hu => ?_, fun l => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    exact regular l t (List.mem_filter.1 ht).1
  -- the comb is the row
  have comb₀ : S.comb (A ^ 2) j σ l (2 * g) = P.pathElement (st₀ l) := by
    have hz : P.pathElement [zero] = 1 := by
      simp only [pathElement, forkElement, zero, mul_one, show P.natValue
        (0 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = 0 by simp [StrandPoint.natValue]]
      rw [P.S.fork_zero P.hδ P.hq (show 0 + 0 < r by omega), projection_zero]
    rw [pathElement_append, pathElement_append, hz, mul_one,
      pathElement_risingStrands (show j < P.r by simp only [P]; omega),
      pathElement_bundlePath hj hg P l (w := kM + kE + 2) hσ]
  have moved : S.projection (A ^ 2) j * (S.letterMove A j (petalColours σ) (.upper i pos) *
      S.comb (A ^ 2) j σ l (2 * g)) =
        ((Good l).attach.map fun x => x.1.1.eval A σ • P.pathElement (x.1.2.drop j)).sum := by
    have h := heE l
    simp only [show P.natValue (0 : AffineForm (Fin g ⊕ Fin (2 * g - 3))) = 0 by
      simp [StrandPoint.natValue], sh_zero] at h
    rw [comb₀]
    conv_lhs => arg 2; rw [show S.letterMove A j (petalColours σ) (.upper i pos) *
      P.pathElement (st₀ l) = _ from h]
    have hsum : ∀ (L : List (PathTerm (Fin g ⊕ Fin (2 * g - 3)))), (∀ x ∈ L, x ∈ LE l) →
        S.projection (A ^ 2) j * P.combination L =
          ((L.filter fun x => x.2.take j = risingStrands 0 j).map fun x =>
            x.1.eval A σ • P.pathElement (x.2.drop j)).sum := by
      intro L hL
      induction L with
      | nil => simp [combination]
      | cons x L ih =>
        have hx := hL x (List.mem_cons_self ..)
        obtain ⟨hp, hsl, hgood⟩ := split l x hx
        rw [combination, List.map_cons, List.sum_cons, mul_add, ← combination,
          ih fun y hy => hL y (List.mem_cons_of_mem _ hy), mul_smul_comm]
        have hin := (hr₁ l x hx).2
        conv_lhs => rw [← List.take_append_drop j x.2, pathElement_append, ← mul_assoc]
        by_cases e : x.2.take j = risingStrands 0 j
        · rw [List.filter_cons_of_pos (by simpa using e), List.map_cons, List.sum_cons]
          congr 2
          obtain ⟨hd₁, -, hd₃⟩ := hgood e
          rw [e, pathElement_risingStrands (show j < P.r by simp only [P]; omega)]
          obtain ⟨T, rest, hT⟩ : ∃ T rest, x.2.drop j = T :: rest :=
            List.exists_cons_of_length_pos (by
              have := congrArg List.length hd₃
              simp [petalRow] at this
              rw [List.length_drop]; omega) |>.imp fun _ ⟨t, h⟩ => ⟨t, h⟩
          rw [hT] at hd₁
          obtain ⟨hp', -, -, -, -, hbound⟩ :=
            (hin T (List.mem_of_mem_drop (hT ▸ List.mem_cons_self ..))).values hd₁.1
              (b := T.y + T.z) rfl
          rw [StrandPoint.natValue_ofInt, Int.toNat_natCast] at hp'
          rw [hT, pathElement, forkElement, ← mul_assoc]
          congr 1
          rw [mul_assoc, P.S.projection_mul_fork P.hδ P.hq hp' (by simp only [P] at *; omega),
            P.S.projection_mul_fork P.hδ P.hq hp' (by simp only [P] at *; omega)]
        · rw [List.filter_cons_of_neg (by simpa using e)]
          rcases projection_mul_handle j j 0 (zero_add j) _ hp hsl with h' | h'
          · exact absurd h' e
          · rw [show S.projection (A ^ 2) j * P.pathElement (x.2.take j) = 0 from h' P
              (fun T hT => ((hin T (List.mem_of_mem_take hT))).mono (by omega))
              (by simp only [P]; omega), zero_mul, smul_zero, zero_add]
    rw [hsum (LE l) fun x hx => hx]
    exact congrArg List.sum (by rw [← List.attach_map_val (l := Good l)])
  have colours : (HandleLetter.upper i pos).colours j (petalColours σ) =
      Function.update (petalColours P.σ) i (P.natValue pet + j) := by
    simp [HandleLetter.colours, pet, StrandPoint.natValue, P, petalColours]
  rw [moved, colours, map_list_sum, List.map_map]
  have each : ∀ x : {x // x ∈ Good l},
      M.v (Function.update (petalColours P.σ) i (P.natValue pet + j))
        (x.1.1.eval A σ • P.pathElement (x.1.2.drop j)) =
      (((LM l x).attach.map fun y => (x.1.1 * y.1.1, s l x y, l' l x y)).map fun t =>
        t.1.eval A σ • M.v (petalColours (σ + t.2.1)) (S.comb (A ^ 2) j (σ + t.2.1)
            t.2.2 (2 * g))).sum := by
    intro x
    rw [map_smul, show M.v _ (P.pathElement (x.1.2.drop j)) = _ from (hr₂ l x).2 V M, mergedValue,
      List.smul_sum, List.map_map, List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (LM l x), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
    obtain ⟨e₁, e₂⟩ := hs l x y P fun T hT => (((hr₂ l x).1 y.1 y.2).2 T hT).mono (by omega)
    simp only [Function.comp_apply, QuantumTerm.eval_mul, mul_smul]
    congr 2
    rw [e₂, ← e₁]
  trans ((terms l).map fun t =>
    t.1.eval A σ • M.v (petalColours (σ + t.2.1)) (S.comb (A ^ 2) j (σ + t.2.1) t.2.2 (2 * g))).sum
  · simp only [terms, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simpa using each x
  exact sum_eval_smul_eq A σ _ (terms l) (fun t ht => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
    List.mem_toFinset.2 (List.mem_map_of_mem ht)⟩)
    fun x => M.v (petalColours (σ + x.1)) (S.comb (A ^ 2) j (σ + x.1) x.2 (2 * g))

end StrandShift

end Canon

end
