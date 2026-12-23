/-
Closed chains of marked struts.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Components
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Total
import Canon.Lemmas.SkeinStructure.LoopExpansion.OneLoop.Cycle
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The part with one loop: closed chains of struts

Without a graph between them the marked struts `D`, paired by `A`, have as part with one loop the
wheels weighted by half the logarithm of the determinant of `1 - A D`: only the pairings that
join all the struts into one chain count, and with `N` struts these give the trace of `(A D) ^ N`
times `2 ^ (N - 1) (N - 1)!`.

## Main results

* `SkeinStructure.LoopExpansion.strutValue_one_succ`: the value with `N + 1` struts.
* `SkeinStructure.LoopExpansion.totalValue_one`: all numbers of struts added.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {k : Type*} [Field k] {ι : Type*} {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L] {G : Diagram V L} {A : Matrix ι ι k} {D : Matrix ι ι (PowerSeries k)}
  {c : L → ι} {f : HalfEdge V L → PowerSeries k}

/-- The wheel with `d` spokes, counted zero without spokes. -/
def spokedWheel (k : Type*) [CommRing k] (d : ℕ) : OpenSpace k :=
  if d = 0 then 0 else wheel k d

/-- The empty graph has no loop part. -/
theorem closedValue_eq_zero_of_isEmpty {ℓ : ℕ} [IsEmpty V] [IsEmpty L] (m : LegPairs L) (d : ℕ) :
    closedValue k ℓ G m f d = 0 :=
  Finset.sum_eq_zero fun n _ => by
    rw [closedTerm_eq_zero n fun _ _ hc _ => ?_, smul_zero]
    obtain ⟨(v | ⟨h, -⟩) | ⟨l | ⟨h, -⟩, -⟩⟩ := hc.1
    · exact isEmptyElim v
    · exact isEmptyElim h
    · exact isEmptyElim l
    · exact isEmptyElim h

variable [IsEmpty V] [IsEmpty L] [CharZero k]

/-- The marks of struts without a graph. -/
def endMarks {U : Type} (F : U → PowerSeries k) : HalfEdge V (L ⊕ U × Bool) → PowerSeries k :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun x => cond x.2 1 (F x.1))

/-- The value with one loop of struts with given colours and marks. -/
def chainValue (A : Matrix ι ι k) (G : Diagram V L) {U : Type} [Fintype U] [DecidableEq U]
    (ξ : U → ι × ι) (F : U → PowerSeries k) (d : ℕ) : OpenSpace k :=
  pairValue 1 A (addStruts G U) (Sum.elim isEmptyElim (endColour ξ)) (endMarks F) d

/-- A chain of one strut closes up with the entry at its two colours. -/
theorem chainValue_one (hA : A.IsSymm) (ξ : Fin 1 → ι × ι) (F : Fin 1 → PowerSeries k) (d : ℕ) :
    chainValue A G ξ F d =
      (PowerSeries.coeff d (F 0) * A (ξ 0).2 (ξ 0).1) • spokedWheel k d := by
  classical
  set a : L ⊕ Fin 1 × Bool := Sum.inr (0, true)
  set b : L ⊕ Fin 1 × Bool := Sum.inr (0, false)
  have hab : a ≠ b := by simp [a, b]
  have hall : ∀ l : L ⊕ Fin 1 × Bool, l = a ∨ l = b := by
    rintro (l | ⟨u, _ | _⟩)
    · exact isEmptyElim l
    · exact Or.inr (by rw [Subsingleton.elim u 0])
    · exact Or.inl (by rw [Subsingleton.elim u 0])
  have huniv : (Finset.univ.filter fun m : LegPairs (L ⊕ Fin 1 × Bool) => ∀ l, m.1 l ≠ l) =
      {onePair a b} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hm => Subtype.ext (funext fun l => ?_), fun hm l => ?_⟩
    · rcases hall l with rfl | rfl
      · exact ((hall _).resolve_left (hm a)).trans (Equiv.swap_apply_left a b).symm
      · exact ((hall _).resolve_right (hm b)).trans (Equiv.swap_apply_right a b).symm
    · subst hm
      rcases hall l with rfl | rfl <;> simp [hab, hab.symm]
  rw [chainValue, pairValue, huniv, Finset.sum_singleton,
    closedValue_loop hab (show (addStruts G (Fin 1)).pair (Sum.inr a) = Sum.inr b from rfl) hall
      (show endMarks F (Sum.inr a) = 1 from rfl) d]
  have hw : pairWeight (symEntry A (Sum.elim isEmptyElim (endColour ξ))) (onePair a b).1 =
      A (ξ 0).2 (ξ 0).1 := by
    rw [pairWeight, show movedPairs (onePair a b).1 = {s(a, b)} from ?_, Finset.prod_singleton,
      symEntry_mk hA]
    · rfl
    · ext z
      induction z using Sym2.ind with
      | _ x y =>
        rw [mk_mem_movedPairs_iff, Finset.mem_singleton, Sym2.eq_iff]
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;> simp [hab, hab.symm]
  rw [hw, spokedWheel]
  split_ifs
  · simp
  · rw [smul_smul, mul_comm]
    rfl

/-- A strut that closes up beside further struts gives no part with one loop. -/
theorem closedValue_addStruts_eq_zero {N : ℕ}
    (m₁ : LegPairs {l : L ⊕ Fin (N + 2) × Bool //
      Equiv.swap (Sum.inr (0, true)) (Sum.inr (0, false)) l = l})
    (F : HalfEdge V (L ⊕ Fin (N + 2) × Bool) → PowerSeries k) (d : ℕ) :
    closedValue k 1 (addStruts G (Fin (N + 2)))
      (joinPairs (onePair (Sum.inr (0, true)) (Sum.inr (0, false))) m₁) F d = 0 := by
  classical
  refine closedValue_eq_zero_of_split (side := Sum.elim isEmptyElim
    (Sum.elim isEmptyElim fun x : Fin (N + 2) × Bool => decide (x.1 = 0))) ?_ (fun l => ?_) ?_ F d
  · rintro (⟨v, -⟩ | l | ⟨u, e⟩)
    · exact isEmptyElim v
    · exact isEmptyElim l
    · rfl
  · rcases l with l | ⟨u, e⟩
    · exact isEmptyElim l
    by_cases hu : u = 0
    · subst hu
      have hmove : (onePair (Sum.inr (0, true)) (Sum.inr (0, false)) :
          LegPairs (L ⊕ Fin (N + 2) × Bool)).1 (Sum.inr (0, e)) ≠ Sum.inr (0, e) := by
        cases e <;> simp
      rw [joinPairs_of_ne _ _ hmove]
      cases e <;> simp
    · rw [joinPairs_of_fixed (onePair (Sum.inr (0, true)) (Sum.inr (0, false))) m₁
        ⟨Sum.inr (u, e), Equiv.swap_apply_of_ne_of_ne (by simp [hu]) (by simp [hu])⟩]
      obtain ⟨⟨l | ⟨u', e'⟩, hy⟩, hval⟩ : ∃ y, y = m₁.1
          ⟨Sum.inr (u, e), Equiv.swap_apply_of_ne_of_ne (by simp [hu]) (by simp [hu])⟩ := ⟨_, rfl⟩
      · exact isEmptyElim l
      · rw [← hval]
        have hu' : u' ≠ 0 := by
          rintro rfl
          cases e' <;> simp at hy
        simp [hu, hu']
  · intro β
    exact ⟨Sum.inr (Sum.inr (if β then (0, true) else (1, true))), by cases β <;> simp⟩

omit [CharZero k] in
/-- The first strut followed at its second end: the strut of the partner is glued to it. -/
theorem pairValue_glue_first {N : ℕ} (ξ : Fin (N + 2) → ι × ι) (F : Fin (N + 2) → PowerSeries k)
    (w : Fin (N + 1)) (e : Bool) (d : ℕ) :
    pairValue 1 A (gluePairGraph (addStruts G (Fin (N + 2))) (Sum.inr (0, true))
          (Sum.inr (w.succ, e)))
        (fun x => Sum.elim isEmptyElim (endColour ξ) x.1)
        (gluedMarks (addStruts G (Fin (N + 2))) (endMarks F) (Sum.inr (0, true))
          (Sum.inr (w.succ, e))) d =
      chainValue A G (Fin.cons ((ξ 0).1, endColour ξ (w.succ, !e))
          fun i => ξ (w.succAbove i).succ)
        (Fin.cons (F 0 * bif e then PowerSeries.rescale (-1) (F w.succ) else F w.succ)
          fun i => F (w.succAbove i).succ) d := by
  classical
  let toEnd : Fin (N + 1) × Bool → Fin (N + 2) × Bool := fun x =>
    Fin.cases (bif x.2 then (w.succ, !e) else (0, false))
      (fun i => ((w.succAbove i).succ, x.2)) x.1
  have hstay : ∀ x : L ⊕ Fin (N + 1) × Bool,
      Equiv.swap (Sum.inr (0, true)) (Sum.inr (w.succ, e)) (Sum.map id toEnd x) =
        (Sum.map id toEnd x : L ⊕ Fin (N + 2) × Bool) := by
    rintro (l | ⟨u, β⟩)
    · exact isEmptyElim l
    · refine Fin.cases ?_ (fun i => ?_) u
      · cases β <;> refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
          simp [toEnd, (Fin.succ_ne_zero w).symm, Fin.succ_ne_zero w]
      · refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
          simp [toEnd, Fin.succ_ne_zero, Fin.succAbove_ne]
  let g : L ⊕ Fin (N + 1) × Bool ≃
      {x : L ⊕ Fin (N + 2) × Bool // Equiv.swap (Sum.inr (0, true)) (Sum.inr (w.succ, e)) x = x} :=
    Equiv.ofBijective (fun x => ⟨Sum.map id toEnd x, hstay x⟩) <| by
      refine ⟨fun x y h => ?_, fun ⟨x, hx⟩ => ?_⟩
      · refine Sum.map_injective.2 ⟨Function.injective_id, ?_⟩ (congrArg Subtype.val h)
        rintro ⟨u, β⟩ ⟨u', β'⟩ huv
        induction u using Fin.cases <;> induction u' using Fin.cases <;> cases β <;> cases β' <;>
          simp [toEnd, Fin.succ_ne_zero, Fin.succAbove_ne, (Fin.succ_ne_zero _).symm,
            (Fin.succAbove_ne _ _).symm, Fin.succAbove_right_injective.eq_iff] at huv ⊢ <;>
          exact huv
      · rcases x with l | ⟨u, β⟩
        · exact (IsEmpty.false l).elim
        · induction u using Fin.cases with
          | zero =>
            have hβ : β = false := by
              cases β
              · rfl
              · simp at hx
            exact ⟨Sum.inr (0, false), Subtype.ext (by simp [toEnd, hβ])⟩
          | succ v =>
            by_cases hv : v = w
            · subst hv
              have hβ : β = !e := by
                refine Bool.eq_not.2 fun hβ => ?_
                subst hβ
                simp [(Fin.succ_ne_zero v).symm] at hx
              exact ⟨Sum.inr (0, true), Subtype.ext (by simp [toEnd, hβ])⟩
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hv
              exact ⟨Sum.inr (i.succ, β), Subtype.ext (by simp [toEnd])⟩
  let R := isoEquiv (Equiv.refl V) g
  have hval : ∀ x, glueIncl _ (R (Sum.inr (Sum.inr x))) =
      (Sum.inr (Sum.inr (toEnd x)) : HalfEdge V (L ⊕ Fin (N + 2) × Bool)) := fun x => rfl
  have hab : (Sum.inr (0, true) : L ⊕ Fin (N + 2) × Bool) ≠ Sum.inr (w.succ, e) := by
    simp [(Fin.succ_ne_zero w).symm]
  have hadj : (addStruts G (Fin (N + 2))).pair (Sum.inr (Sum.inr (0, true))) ≠
      Sum.inr (Sum.inr (w.succ, e)) := by
    rw [addStruts_end]
    simp [(Fin.succ_ne_zero w).symm]
  have hgraph : gluePairGraph (addStruts G (Fin (N + 2))) (Sum.inr (0, true))
      (Sum.inr (w.succ, e)) = (addStruts G (Fin (N + 1))).map R := by
    refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := R.surjective y
    refine glueIncl_injective _ ?_
    rw [map_pair_apply, glueIncl_glue_pair, Beads.glueEnd_swap _ _ _ hab hadj]
    rcases x with ⟨v, -⟩ | l | ⟨u, β⟩
    · exact isEmptyElim v
    · exact isEmptyElim l
    · simp only [hval, addStruts_end]
      induction u using Fin.cases with
      | zero =>
        cases β <;> simp [toEnd, addStruts_end, Fin.succ_ne_zero w]
      | succ i =>
        simp [toEnd, addStruts_end, Fin.succ_ne_zero, Fin.succAbove_ne]
  rw [hgraph, pairValue_rename (Equiv.refl V) g _
    (c := Sum.elim isEmptyElim (endColour (Fin.cons ((ξ 0).1, endColour ξ (w.succ, !e))
      fun i => ξ (w.succAbove i).succ)))]
  swap
  · rintro (l | ⟨u, β⟩)
    · exact isEmptyElim l
    · change endColour ξ (toEnd (u, β)) = _
      induction u using Fin.cases <;> cases β <;> simp [toEnd, endColour]
  refine congrArg (fun F' => pairValue 1 A _ _ F' d) (funext fun x => ?_)
  unfold gluedMarks
  change (if glueIncl _ (R x) = _ then _ else if glueIncl _ (R x) = _ then _ else _) = _
  rcases x with ⟨v, -⟩ | l | ⟨u, β⟩
  · exact isEmptyElim v
  · exact isEmptyElim l
  · simp only [hval, addStruts_end]
    induction u using Fin.cases with
    | zero =>
      cases β <;> cases e <;>
        simp [toEnd, endMarks, Fin.succ_ne_zero w]
    | succ i =>
      simp [g, toEnd, glueIncl, endMarks, isoEquiv, Fin.succ_ne_zero, Fin.succAbove_ne]
      rfl

/-- The first strut of the chain followed: it closes up, or it is joined to one of the ends of the
others. -/
theorem chainValue_step (hA : A.IsSymm) {N : ℕ} (ξ : Fin (N + 2) → ι × ι)
    (F : Fin (N + 2) → PowerSeries k) (d : ℕ) :
    chainValue A G ξ F d = ∑ w : Fin (N + 1), ∑ e : Bool, A (ξ 0).2 (endColour ξ (w.succ, e)) •
      chainValue A G (Fin.cons ((ξ 0).1, endColour ξ (w.succ, !e))
          fun i => ξ (w.succAbove i).succ)
        (Fin.cons (F 0 * bif e then PowerSeries.rescale (-1) (F w.succ) else F w.succ)
          fun i => F (w.succAbove i).succ) d := by
  classical
  set a : L ⊕ Fin (N + 2) × Bool := Sum.inr (0, true)
  have he : Finset.univ.erase a = insert (Sum.inr (0, false))
      ((Finset.univ : Finset (Fin (N + 1) × Bool)).image fun x => Sum.inr (x.1.succ, x.2)) := by
    ext (l | ⟨u, e⟩)
    · exact isEmptyElim l
    · induction u using Fin.cases with
      | zero => cases e <;> simp [a, Fin.succ_ne_zero]
      | succ v => cases e <;> simp [a, Fin.succ_ne_zero]
  rw [chainValue, pairValue, sum_perfect_pairs (symEntry A _) a, he,
    Finset.sum_insert (by simp [Fin.succ_ne_zero]),
    Finset.sum_image (fun x _ y _ h => by simpa [Prod.ext_iff] using h),
    ← Fintype.sum_prod_type']
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
  · rw [Finset.sum_eq_zero fun m₁ _ => ?_, smul_zero]
    rw [closedValue_addStruts_eq_zero, smul_zero]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← pairValue_glue_first, symEntry_mk hA, pairValue]
    refine congrArg _ (Finset.sum_congr rfl fun m₁ _ => ?_)
    rw [closedValue_glue_marks (by simp [a, (Fin.succ_ne_zero x.1).symm])
      (by simp [a, addStruts_end, (Fin.succ_ne_zero x.1).symm]) m₁ rfl]
    refine congrArg₂ (fun w y => w • y) ?_ rfl
    exact congrArg (fun w => pairWeight w m₁.1) (funext fun z => Sym2.ind (fun _ _ => rfl) z)

variable [Fintype ι] [DecidableEq ι]

/-- **An open chain closed up with `N` further struts.** -/
theorem sum_chainValue (hA : A.IsSymm) (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (N : ℕ) : ∀ (i j : ι) (P : PowerSeries k) (d : ℕ),
    ∑ ξ : Fin N → ι × ι, chainValue A G (Fin.cons (i, j) ξ)
        (Fin.cons P fun u => D (ξ u).1 (ξ u).2) d =
      (((2 ^ N * N.factorial : ℕ) : k) * PowerSeries.coeff d
        (P * ((A.map PowerSeries.C * D) ^ N * A.map PowerSeries.C) j i)) • spokedWheel k d := by
  induction N with
  | zero =>
    intro i j P d
    rw [Fintype.sum_unique, chainValue_one hA]
    simp [PowerSeries.coeff_mul_C]
  | succ N ih =>
    intro i j P d
    simp only [chainValue_step hA, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_comm]
    have hend : ∀ (w : Fin (N + 1)) (e : Bool),
        ∑ ξ : Fin (N + 1) → ι × ι, A j (endColour (Fin.cons (i, j) ξ) (w.succ, e)) •
          chainValue A G (Fin.cons (i, endColour (Fin.cons (i, j) ξ) (w.succ, !e))
              fun u => ξ (w.succAbove u))
            (Fin.cons (P * bif e then PowerSeries.rescale (-1) (D (ξ w).1 (ξ w).2)
                else D (ξ w).1 (ξ w).2) fun u => D (ξ (w.succAbove u)).1 (ξ (w.succAbove u)).2) d =
        ∑ x, ∑ y, A j x • ((((2 ^ N * N.factorial : ℕ) : k) * PowerSeries.coeff d
          (P * D x y * ((A.map PowerSeries.C * D) ^ N * A.map PowerSeries.C) y i)) •
            spokedWheel k d) := fun w e => by
      rw [← Fintype.sum_prod_type', ← (Fin.insertNthEquiv (fun _ => ι × ι) w).sum_comp]
      rw [← ((bif e then Equiv.prodComm ι ι else Equiv.refl _)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, endColour, Fin.cons_succ,
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← Finset.smul_sum]
      cases e <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
        Equiv.refl_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hD, ih]
    rw [Finset.sum_congr rfl fun w _ => (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun e _ => hend w e))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, ← Finset.sum_smul]
    refine congrArg (· • _) ?_
    simp only [pow_succ', Matrix.mul_assoc (A.map PowerSeries.C * D)]
    have hRHS : PowerSeries.coeff d (P * ∑ y, (A.map PowerSeries.C * D) j y *
        ((A.map PowerSeries.C * D) ^ N * A.map PowerSeries.C) y i) =
        ∑ x, ∑ y, A j x * PowerSeries.coeff d
          (P * D x y * ((A.map PowerSeries.C * D) ^ N * A.map PowerSeries.C) y i) := by
      rw [Finset.sum_comm (γ := ι), Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.map_apply, ← PowerSeries.coeff_C_mul]
      exact congrArg _ (by ring)
    rw [Matrix.mul_apply, hRHS]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- **The struts alone, paired into one chain.** -/
theorem strutValue_one_succ (hA : A.IsSymm)
    (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i) (N d : ℕ) :
    strutValue 1 A D (N + 1) G c f d = (((2 ^ N * N.factorial : ℕ) : k) *
      PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (N + 1)).trace) • spokedWheel k d := by
  have hval : ∀ ξ : Fin (N + 1) → ι × ι,
      pairValue 1 A (addStruts G (Fin (N + 1))) (Sum.elim c (endColour ξ)) (strutMarks D ξ f) d =
        chainValue A G ξ (fun u => D (ξ u).1 (ξ u).2) d := fun ξ => by
    rw [chainValue]
    refine congrArg₂ (fun c' F' => pairValue 1 A _ c' F' d) ?_ ?_
    · exact funext (Sum.rec isEmptyElim fun _ => rfl)
    · funext x
      rcases x with ⟨v, -⟩ | l | x
      · exact isEmptyElim v
      · exact isEmptyElim l
      · rfl
  rw [strutValue, Finset.sum_congr rfl fun ξ _ => hval ξ,
    ← (Fin.consEquiv fun _ : Fin (N + 1) => ι × ι).sum_comp, Fintype.sum_prod_type]
  have hF : ∀ (p : ι × ι) (ξ : Fin N → ι × ι),
      (fun u => D ((Fin.cons p ξ : Fin (N + 1) → ι × ι) u).1
          ((Fin.cons p ξ : Fin (N + 1) → ι × ι) u).2) =
        Fin.cons (D p.1 p.2) fun u => D (ξ u).1 (ξ u).2 := fun p ξ =>
    funext fun u => by induction u using Fin.cases <;> rfl
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, hF, sum_chainValue hA hD, ← Finset.sum_smul,
    ← Finset.mul_sum]
  refine congrArg (fun x => (_ * x) • _) ?_
  rw [← map_sum, pow_succ, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := D), Fintype.sum_prod_type]

/-- **All numbers of struts added**: half the traces of the powers of `A D`, divided by the
exponents. -/
theorem totalValue_one (hA : A.IsSymm) (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (d : ℕ) :
    totalValue 1 A D G c f d = ((1 / 2 : k) * ∑ j ∈ Finset.range d, (((j + 1 : ℕ) : k))⁻¹ *
      PowerSeries.coeff d ((A.map PowerSeries.C * D) ^ (j + 1)).trace) • spokedWheel k d := by
  have h0 : strutValue 1 A D 0 G c f d = 0 := by
    simp only [strutValue, pairValue]
    refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun m _ => ?_
    rw [closedValue_eq_zero_of_isEmpty, smul_zero]
  rw [totalValue, Finset.sum_range_succ', h0, smul_zero, add_zero, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [strutValue_one_succ hA hD, smul_smul, ← mul_assoc, ← mul_assoc]
  refine congrArg (fun x => (x * _) • _) ?_
  rw [strutWeight, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  exact div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))

end SkeinStructure.LoopExpansion

end
