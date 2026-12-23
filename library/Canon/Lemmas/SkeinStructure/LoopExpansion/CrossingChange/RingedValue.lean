/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedEdges

/-!
# The pairing of a diagram with rings

Let a diagram have rings without framing, each with one maximum, whose factors on the edges pair
with struts to series on edges of the knot.  Then its value at framing zero paired at all rings is
the value on the edges of the knot alone, with the paired series in place of the factors.

## Main results

* `SkeinStructure.LoopExpansion.exists_factorsProd_range`: a product over levels, some with rings.
* `SkeinStructure.LoopExpansion.circlesPairing_zeroFramedValue`: the pairing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi StrandChord GradedCompletion Kontsevich

variable {k : Type*} [Field k] [CharZero k]

section list

variable {ι : Type} [DecidableEq ι]

omit [CharZero k] in
/-- **A product over levels, some with rings**: the entries of the rings are the factors of the
listed levels, once each, and every other entry is `1` or the rest of a level. -/
theorem exists_factorsProd_range (n : ℕ) (ring : ℕ → Bool) (w : ℕ → CompletedChordAlgebra k ι) :
    ∃ L : List (CompletedChordAlgebra k ι ⊕ Fin ((List.range n).filter ring).length),
      (∀ i, ∃ L₁ L₂, L = L₁ ++ Sum.inr i :: L₂ ∧ Sum.inr i ∉ L₁ ∧ Sum.inr i ∉ L₂) ∧
      (∀ x, Sum.inl x ∈ L → x = 1 ∨ ∃ j < n, x = w j) ∧
      ∀ Z : ℕ → CompletedChordAlgebra k ι,
        factorsProd L (fun i => Z (((List.range n).filter ring)[(i : ℕ)])) =
          ((List.range n).map fun j => (if ring j then Z j else 1) * w j).prod := by
  have hmem : ∀ j, j < n → ring j = true → j ∈ (List.range n).filter ring := fun j hj hr =>
    List.mem_filter.2 ⟨List.mem_range.2 hj, hr⟩
  let g : ℕ → List (CompletedChordAlgebra k ι ⊕ Fin ((List.range n).filter ring).length) :=
    fun j => (if h : j < n ∧ ring j = true then
      [Sum.inr ⟨_, List.idxOf_lt_length_of_mem (hmem j h.1 h.2)⟩] else [Sum.inl 1]) ++
        [Sum.inl (w j)]
  have hinr : ∀ j i, Sum.inr i ∈ g j → j = ((List.range n).filter ring)[(i : ℕ)] := by
    intro j i hi
    simp only [g, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hi
    split_ifs at hi with h
    · simp only [List.mem_singleton, Sum.inr.injEq] at hi
      simp [hi]
    · simp at hi
  refine ⟨((List.range n).map g).flatten, fun i => ?_, fun x hx => ?_, fun Z => ?_⟩
  · obtain ⟨hj, hr⟩ : ((List.range n).filter ring)[(i : ℕ)] < n ∧
        ring ((List.range n).filter ring)[(i : ℕ)] = true := by
      have h := List.getElem_mem (l := (List.range n).filter ring) i.2
      rw [List.mem_filter, List.mem_range] at h
      exact h
    obtain ⟨j₀, hj₀⟩ : ∃ j, j = ((List.range n).filter ring)[(i : ℕ)] := ⟨_, rfl⟩
    rw [← hj₀] at hj hr
    obtain ⟨P, Q, hPQ⟩ := List.append_of_mem (List.mem_range.2 hj)
    have hnd := List.nodup_range (n := n)
    rw [hPQ] at hnd
    have hg : g j₀ = Sum.inr i :: [Sum.inl (w j₀)] := by
      simp only [g, dif_pos (show j₀ < n ∧ ring j₀ = true from ⟨hj, hr⟩), List.singleton_append,
        List.cons.injEq, Sum.inr.injEq, and_true]
      refine Fin.ext ?_
      simp only [hj₀]
      exact (List.nodup_range.filter _).idxOf_getElem i.1 i.2
    refine ⟨(P.map g).flatten, Sum.inl (w j₀) :: (Q.map g).flatten, ?_, ?_, ?_⟩
    · simp [hPQ, hg]
    · intro h
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h
      obtain ⟨j, hjP, rfl⟩ := List.mem_map.1 hl
      obtain rfl : j = j₀ := (hinr j i hil).trans hj₀.symm
      exact (List.nodup_append.1 hnd).2.2 j hjP j List.mem_cons_self rfl
    · intro h
      rcases List.mem_cons.1 h with h | h
      · cases h
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 h
      obtain ⟨j, hjQ, rfl⟩ := List.mem_map.1 hl
      obtain rfl : j = j₀ := (hinr j i hil).trans hj₀.symm
      exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 hjQ
  · obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    simp only [g, List.mem_append, List.mem_singleton] at hxl
    rcases hxl with hxl | hxl
    · split_ifs at hxl with h
      · simp at hxl
      · exact Or.inl (Sum.inl_injective (List.mem_singleton.1 hxl))
    · exact Or.inr ⟨j, List.mem_range.1 hj, Sum.inl_injective hxl⟩
  · rw [factorsProd, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    rw [List.mem_range] at hj
    simp only [Function.comp_apply, g]
    by_cases hr : ring j = true <;> simp [hj, hr]

end list

omit [CharZero k] in
/-- Without framing the framing series is the diagram without chords. -/
theorem framingSeries_zero [Algebra ℚ k] : framingSeries k 0 = 1 := by
  funext d
  refine Subtype.ext ?_
  rw [framingSeries_apply, zero_smul, ChordDiagram.Space.Completed.one_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [if_neg hd.ne', zero_pow hd.ne', smul_zero]

variable {ι₀ : Type} [DecidableEq ι₀] [Fintype ι₀] {m : ℕ}

/-- **The pairing of a diagram with rings.** In the diagram every ring has one maximum and
self-writhe zero and a downward edge `r i` on which its bead makes its factor pair to `T i`.  If
with the paired series in place of the factors the product comes from the edges `ι₀` of the knot
along `f`, the pairing is the value of this product and the bead of the knot on the edges `ι₀`. -/
theorem circlesPairing_zeroFramedValue (D : ParenthesizedDiagram (m + 1))
    {Φ : CompletedChordAlgebra k (Fin 3)} (h : IsAssociator k Φ) (p : Fin (m + 1) → D.Strand)
    (hp : ∀ c, D.componentOf (p c) = c)
    {f : Fin (2 * D.maxima) → Option ι₀} {s₀ : ι₀} {e₀ : Fin (2 * D.maxima)}
    (hf : ∀ x, f x = some s₀ ↔ x = e₀) (he₀ : (D.isBase_pairBelow p hp).comp e₀ = 0)
    (hu₀ : StrandChord.Plat.isUp e₀ = false) (r : Fin m → Fin (2 * D.maxima))
    (hr : ∀ i, (D.isBase_pairBelow p hp).comp (r i) = i.succ)
    (hur : ∀ i, StrandChord.Plat.isUp (r i) = false)
    (hw : ∀ i : Fin m, D.selfWrithe i.succ = 0) (hn : ∀ i : Fin m, D.numMaxima i.succ = 1)
    {L : List (CompletedChordAlgebra k (Fin (2 * D.maxima)) ⊕ Fin m)}
    (hL : ∀ i, ∃ L₁ L₂, L = L₁ ++ Sum.inr i :: L₂ ∧ Sum.inr i ∉ L₁ ∧ Sum.inr i ∉ L₂)
    {Y : Fin m → CompletedChordAlgebra k (Fin (2 * D.maxima))}
    {T : Fin m → ℕ → CompletedChordAlgebra k (Fin (2 * D.maxima))}
    (hA : ∀ x, Sum.inl x ∈ L → ∀ i : Fin m, CompletedChordAlgebra.SupportedOn k
      {e | (D.isBase_pairBelow p hp).comp e ≠ i.succ} x)
    (hY : ∀ i j : Fin m, i ≠ j → CompletedChordAlgebra.SupportedOn k
      {e | (D.isBase_pairBelow p hp).comp e ≠ i.succ} (Y j))
    (hT : ∀ i j : Fin m, i ≠ j → ∀ n, CompletedChordAlgebra.SupportedOn k
      {e | (D.isBase_pairBelow p hp).comp e ≠ i.succ} (T j n))
    (hX : (Level.Shape.steps h (2 * D.maxima) D.levels D.dirs 0).left.val = factorsProd L Y)
    (hring : ∀ i β, circleClosure k β = Ring.inverse (ParenthesizedDiagram.humpValue Φ) →
      IsRingFactor StrandChord.Plat.isUp (D.isBase_pairBelow p hp).comp
        (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c)) i
        (Y i * CompletedChordAlgebra.pull k (beadOn (r i)) β) (T i))
    (a : Fin m → k) {E : Fin m → CompletedChordAlgebra k (Fin (2 * D.maxima))}
    (hTdeg : ∀ i n e, e ≠ n →
      component (ChordAlgebra.degreePart k (Fin (2 * D.maxima))) e (T i n) = 0)
    (hE : ∀ i e, component (ChordAlgebra.degreePart k (Fin (2 * D.maxima))) e (E i) =
      (a i ^ e / e.factorial) •
        component (ChordAlgebra.degreePart k (Fin (2 * D.maxima))) e (T i e))
    {X : CompletedChordAlgebra k ι₀} (hsmall : factorsProd L E = CompletedChordAlgebra.pull k f X)
    {u₀ : ι₀ → Bool} {comp₀ : ι₀ → Fin 1} {o₀ : Fin 1 → List ι₀}
    (hskip : ∀ Z d, TangleSpace.restrictSites k (allCircles (Fin 1)) (allCircles (Fin (m + 1)))
        (e := fun _ : Fin 1 => (0 : Fin (m + 1))) (fun a b _ => Subsingleton.elim a b)
        (fun _ => rfl) (edgesValue StrandChord.Plat.isUp (D.isBase_pairBelow p hp).comp
          (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c)) d
          (CompletedChordAlgebra.pull k f Z)) =
      edgesValue u₀ comp₀ o₀ d Z)
    {V : ℕ → TangleSpace k (allCircles (Fin 1))}
    (hV : ∀ β d, circleClosure k β =
        framingSeries k (algebraMap ℚ k (-(D.selfWrithe 0 : ℚ) / 2)) *
          Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0 →
      edgesValue u₀ comp₀ o₀ d (X * CompletedChordAlgebra.pull k (beadOn s₀) β) = V d)
    {N d : ℕ} (hN : d ≤ N) :
    circlesPairing a N d (fun e => circleClass k (m + 1)
      (zeroFramedValue D Φ e : ChordDiagram.Space k (m + 1))) = V d := by
  choose b hb using fun c => exists_circleClosure_eq
    (framingSeries k (algebraMap ℚ k (-(D.selfWrithe c : ℚ) / 2)) *
      Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima c)
  have hbr : ∀ i : Fin m, circleClosure k (b i.succ) =
      Ring.inverse (ParenthesizedDiagram.humpValue Φ) := fun i => by
    rw [hb, hw, hn, Int.cast_zero, neg_zero, zero_div, map_zero, framingSeries_zero, one_mul,
      pow_one]
  have hbead : CompletedChordAlgebra.pull k f (CompletedChordAlgebra.pull k (beadOn s₀) (b 0)) =
      CompletedChordAlgebra.pull k (beadOn e₀) (b 0) := by
    rw [CompletedChordAlgebra.pull_pull]
    congr 2
    funext x
    rcases hx : f x with _ | a
    · have hne : x ≠ e₀ := fun e => by simp [(hf x).2 e] at hx
      simp [beadOn, hne]
    · by_cases hae : a = s₀
      · subst hae
        simp [beadOn, (hf x).1 hx]
      · have : x ≠ e₀ := fun e => hae (by simpa [hx] using (hf x).2 e)
        simp [beadOn, hae, this]
  have hval : ∀ e, (zeroFramedValue D Φ e : ChordDiagram.Space k (m + 1)) =
      ((List.finRange (m + 1)).foldr
        (fun c y => ChordDiagram.Space.Completed.connectedSum c (circleClosure k (b c)) y)
        (D.combinatorialIntegral Φ) e : ChordDiagram.Space k (m + 1)) := fun e => by
    simp only [hb]
    rw [ChordDiagram.Space.Completed.foldr_connectedSum_mul]
    rfl
  simp only [hval]
  set hb₀ := D.isBase_pairBelow p hp
  have hs : ∀ c : Fin (m + 1), hb₀.comp (Fin.cases e₀ r c) = c := fun c => by
    induction c using Fin.cases with
    | zero => exact he₀
    | succ i => exact hr i
  have hu : ∀ c : Fin (m + 1), StrandChord.Plat.isUp (Fin.cases e₀ r c) = false := fun c => by
    induction c using Fin.cases with
    | zero => exact hu₀
    | succ i => exact hur i
  have hG : ∀ e, (D.combinatorialIntegral Φ e : ChordDiagram.Space k (m + 1)) = _ :=
    combinatorialIntegral_eq_closures_steps D h p hp
  have key := circlesPairing_foldr_connectedSum hL hb₀.mem_order_iff hb₀.nodup_order hs hu hA hY
    hT b (fun i => hring i (b i.succ) (hbr i)) hX (D.combinatorialIntegral Φ) hG a hTdeg hE hN
  rw [key, Fin.cases_zero, hsmall, ← hbead, ← map_mul, hskip]
  exact hV _ d (hb 0)

end SkeinStructure.LoopExpansion

end
