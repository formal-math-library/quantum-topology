import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.Transfer
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.KnotCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Limit

/-!
# Kashaev's invariant is the coloured Jones polynomial at a root of unity

The theorem of H. Murakami and J. Murakami for knots: for every braid word whose closure is a knot,
Kashaev's invariant is the reduced coloured Jones polynomial at `exp (2π i / N)` of any diagram of
that knot. On the way, the cut state sum gives the coloured Jones polynomial of every such closed
word, ascending or not.

## Main results

* `Canon.MelvinMorton.coloredJones_closureDiagram_of_isKnotDiagram`
* `Canon.Kashaev.kashaevInvariant_eq_reducedColoredJonesValue`
-/

noncomputable section

open Finset Matrix LaurentPolynomial

namespace Canon

namespace Kashaev

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {n : ℕ}

open QHolonomicity.WeightModule (localMatrix)

/-- Two-site matrices at distant places commute. -/
theorem localMatrix_comm (B C : Matrix (ι × ι) (ι × ι) K) {i j : Fin n}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    localMatrix B i * localMatrix C j = localMatrix C j * localMatrix B i := by
  have one : ∀ (B C : Matrix (ι × ι) (ι × ι) K) {i j : Fin n},
      ((i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) → ∀ g f : Fin (n + 1) → ι,
      (localMatrix B i * localMatrix C j) g f =
        if ∀ p, p ≠ i.castSucc → p ≠ i.succ → p ≠ j.castSucc → p ≠ j.succ → g p = f p then
          B (g i.castSucc, g i.succ) (f i.castSucc, f i.succ) *
            C (g j.castSucc, g j.succ) (f j.castSucc, f j.succ) else 0 := by
    intro B C i j h g f
    have h1 : j.castSucc ≠ i.castSucc ∧ j.castSucc ≠ i.succ ∧ j.succ ≠ i.castSucc ∧
        j.succ ≠ i.succ := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
    rw [Matrix.mul_apply, sum_localMatrix_mul, Finset.sum_eq_single (f i.castSucc, f i.succ)]
    · simp only [localMatrix, Matrix.of_apply, Function.update_of_ne h1.2.1,
        Function.update_of_ne h1.1, Function.update_of_ne h1.2.2.2, Function.update_of_ne h1.2.2.1]
      split_ifs with ha hb hb
      · rfl
      · refine absurd (fun p hp₁ hp₂ hp₃ hp₄ => ?_) hb
        rw [← ha p hp₃ hp₄, Function.update_of_ne hp₂, Function.update_of_ne hp₁]
      · refine absurd (fun p hp₃ hp₄ => ?_) ha
        rcases eq_or_ne p i.succ with rfl | hp₂
        · rw [Function.update_self]
        rw [Function.update_of_ne hp₂]
        rcases eq_or_ne p i.castSucc with rfl | hp₁
        · rw [Function.update_self]
        rw [Function.update_of_ne hp₁]
        exact hb p hp₁ hp₂ hp₃ hp₄
      · rw [mul_zero]
    · intro x _ hx
      simp only [localMatrix, Matrix.of_apply]
      split_ifs with ha
      · refine absurd (Prod.ext ?_ ?_) hx
        · have := ha i.castSucc h1.1.symm h1.2.2.1.symm
          rwa [Function.update_of_ne (Fin.castSucc_lt_succ (i := i)).ne,
              Function.update_self] at this
        · have := ha i.succ h1.2.1.symm h1.2.2.2.symm
          rwa [Function.update_self] at this
      · rw [mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext g f
  rw [one B C h, one C B h.symm]
  have : (∀ p, p ≠ i.castSucc → p ≠ i.succ → p ≠ j.castSucc → p ≠ j.succ → g p = f p) ↔
      ∀ p, p ≠ j.castSucc → p ≠ j.succ → p ≠ i.castSucc → p ≠ i.succ → g p = f p :=
    ⟨fun e p a b c d => e p c d a b, fun e p a b c d => e p c d a b⟩
  simp only [this, mul_comm (B _ _)]

/-- The quantum integer of a positive colour is not the zero rational function. -/
theorem intLaurentToRatFunc_bracketQInt_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    intLaurentToRatFunc (bracketQInt (N : ℤ)) ≠ 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  intro h
  have h1 := LinkDiagram.reducedColoredJones_circle M
  rw [LinkDiagram.reducedColoredJones, LinkDiagram.coloredJones_circle, h, div_zero] at h1
  exact zero_ne_one h1

end Kashaev

namespace MelvinMorton

open BraidWord QHolonomicity

variable {K : Type*} [Field K] {A : Kˣ} {m : ℕ}

/-- The weighted trace of a word is unchanged by rotations and exchanges of distant letters. -/
theorem trace_wordMatrix_rotationEquiv (N : ℕ)
    {w w' : BraidWord (m + 1)} (h : RotationEquiv w w') :
    ∑ s, (∏ q, closingWeight A N (s q)) * wordMatrix w (irreducibleWeight A N) s s =
      ∑ s, (∏ q, closingWeight A N (s q)) * wordMatrix w' (irreducibleWeight A N) s s := by
  induction h with
  | refl => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | comm_cons hxy w =>
    rename_i x y
    obtain ⟨(i : Fin m), p⟩ := x
    obtain ⟨(j : Fin m), r⟩ := y
    have hc : letterMatrix (n := m + 1) (irreducibleWeight A N) (i, p) *
        letterMatrix (n := m + 1) (irreducibleWeight A N) (j, r) =
        letterMatrix (n := m + 1) (irreducibleWeight A N) (j, r) *
          letterMatrix (n := m + 1) (irreducibleWeight A N) (i, p) := by
      refine Matrix.transpose_injective ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_letterMatrix,
        transpose_letterMatrix]
      exact Kashaev.localMatrix_comm _ _ hxy.symm
    have : wordMatrix ((i, p) :: (j, r) :: w : BraidWord (m + 1)) (irreducibleWeight A N) =
        wordMatrix ((j, r) :: (i, p) :: w : BraidWord (m + 1)) (irreducibleWeight A N) := by
      simp only [wordMatrix, List.map_cons, List.prod_cons, ← mul_assoc, hc]
    simp only [this]
  | append_comm a b =>
    have happ : ∀ a b : BraidWord (m + 1), wordMatrix (a ++ b) (irreducibleWeight A N) =
        wordMatrix a (irreducibleWeight A N) * wordMatrix b (irreducibleWeight A N) := fun a b => by
      simp only [wordMatrix, List.map_append, List.prod_append]
    simp only [happ, Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
    by_cases hz : wordMatrix a (irreducibleWeight A N) s t = 0
    · simp [hz]
    have hwt := preservesWeight_transpose_wordMatrix A (WeightModule.irreducible A N) a hz
    have hprod : ∀ u : Fin (m + 1) → Fin N, ∏ q, closingWeight A N (u q) =
        (((-A ^ 2) ^ (-((WeightModule.irreducible A N).power A (m + 1)).wt u) : Kˣ) : K) :=
      fun u => by
      rw [WeightModule.wt_power, ← sum_neg_distrib, ← prod_val_zpow]
      rfl
    rw [hprod, hprod, hwt]
    ring

/-- A ring map carries a sum of state weights in the Laurent variable to that in its image. -/
theorem map_sum_colourStateWeight {S : Type*} [CommRing S] (φ : ℤ[T;T⁻¹] →+* S)
    (D : LinkDiagram) (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool) (N : ℕ)
    (box : Finset (Fin D.numCrossings × Bool → ℕ)) {u : Sˣ}
    (hu : Units.map φ.toMonoidHom laurentVariable = u) :
    φ (∑ l ∈ box, colourStateWeight D laurentVariable (laurentVariable ^ (N : ℤ)) s v₀ l) =
      ∑ l ∈ box, colourStateWeight D u (u ^ (N : ℤ)) s v₀ l := by
  subst hu
  simp only [map_sum, map_colourStateWeight, map_zpow]

/-- The coloured Jones polynomial of a closed word that is a knot is the quantum integer times its
state sum cut at any label. -/
theorem coloredJones_closureDiagram_of_isKnotDiagram {n : ℕ} {w : BraidWord n} (hn : 2 ≤ n)
    (hK : w.closureDiagram.IsKnotDiagram) {N : ℕ} (a : Fin N) :
    w.closureDiagram.coloredJones N = bracketQInt N *
      ∑ l ∈ labelBox w.closureDiagram
          (edgeAt (isTouched_of_isKnotDiagram hn hK) 0 ⟨0, by omega⟩) a N,
        colourStateWeight w.closureDiagram laurentVariable (laurentVariable ^ (N : ℤ))
          (axisTurning w) (edgeAt (isTouched_of_isKnotDiagram hn hK) 0 ⟨0, by omega⟩) l := by
  obtain ⟨v, hasc, hrot⟩ := exists_isAscending_rotationEquiv w hK
  have hiso := hrot.closureIso
  have hKv : v.closureDiagram.IsKnotDiagram :=
    (LinkDiagram.IsIso.toUnoriented hiso).numComponents_eq.symm.trans hK
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv := isTouched_of_isKnotDiagram hn hKv
  have hw := isTouched_of_isKnotDiagram hn hK
  have hA := bracketUnit_zpow_inj
  have hA' := forall_pow_ne_one bracketUnit_zpow_inj
  rw [LinkDiagram.IsIso.coloredJones_eq hiso, coloredJones_closureDiagram hn hKv
    (fun j => kauffmanBracket_cable_closureDiagram hv (Nat.succ_pos m) hasc j) a]
  congr 1
  apply intLaurentToRatFunc_injective
  have hcut : ∀ (u : BraidWord (m + 1)) (hu : ∀ p, IsTouched u p),
      (WeightModule.irreducible QHolonomicity.bracketUnit N).circleTrace QHolonomicity.bracketUnit *
          u.closureDiagram.cutWeightSum (irreducibleWeight QHolonomicity.bracketUnit N)
            (axisWeight u (closingWeight QHolonomicity.bracketUnit N)) (edgeAt hu 0 0) a.rev =
        ∑ s, (∏ q, closingWeight QHolonomicity.bracketUnit N (s q)) *
          wordMatrix u (irreducibleWeight QHolonomicity.bracketUnit N) s s := fun u hu => by
    rw [← stateWeightSum_eq_circleTrace_mul _ u hA' hu N a.rev, stateWeightSum_closureDiagram u hu]
  have hne : (WeightModule.irreducible QHolonomicity.bracketUnit N).circleTrace
      QHolonomicity.bracketUnit ≠ 0 := by
    rw [circleTrace_irreducible, qInt_neg_unit, ← intLaurentToRatFunc_bracketQInt]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Kashaev.intLaurentToRatFunc_bracketQInt_ne_zero a.pos)
  have heq := mul_left_cancel₀ hne
    ((hcut v hv).trans ((trace_wordMatrix_rotationEquiv N hrot).symm.trans (hcut w hw).symm))
  rw [axisWeight_closingWeight, axisWeight_closingWeight] at heq
  have key := ((cutWeightSum_rev hA v.closureDiagram (axisTurning v) (edgeAt hv 0 0) N a).symm.trans
    heq).trans (cutWeightSum_rev hA w.closureDiagram (axisTurning w) (edgeAt hw 0 0) N a)
  have hσ : ∑ x ∈ univ.erase (edgeAt hw 0 0), axisTurning w x =
      ∑ x ∈ univ.erase (edgeAt hv 0 0), axisTurning v x :=
    (sum_erase_axisTurning w hw).trans (sum_erase_axisTurning v hv).symm
  have hwr := LinkDiagram.IsIso.writhe_eq hiso
  refine (map_sum_colourStateWeight _ v.closureDiagram _ _ _ _ map_laurentVariable).trans
    (Eq.trans ?_ (map_sum_colourStateWeight _ w.closureDiagram _ _ _ _ map_laurentVariable).symm)
  refine mul_left_cancel₀ ?_ (key.trans (congrArg (· * _)
    (congrArg₂ (fun (x y : ℤ) =>
      ((QHolonomicity.bracketUnit ^ (x * ((N : ℤ) ^ 2 - 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        (((-1 : (RatFunc ℚ)ˣ) ^ (((N : ℤ) - 1) * y) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) hwr hσ)))
  exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)

end MelvinMorton

namespace Kashaev

open MelvinMorton BraidWord

/-- The cut state sum of a closed word in a variable colour, evaluated at the root of unity, is
the weighted trace of the word matrix in the root weights with the first label fixed. -/
theorem eval_sum_labelBox_closureDiagram {n : ℕ} {w : BraidWord (n + 1)}
    (ht : ∀ p, IsTouched w p) {N : ℕ} [NeZero N] (a : Fin N) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (quarterRoot N)
        (∑ l ∈ labelBox w.closureDiagram (edgeAt ht 0 0) a N,
          colourStateWeight w.closureDiagram laurentVariable (laurentVariable ^ (N : ℤ))
            (axisTurning w) (edgeAt ht 0 0) l) =
      ∑ h : Fin n → Fin N, MelvinMorton.wordMatrix w (rootWeight N) (Fin.cons a h) (Fin.cons a h) *
        ∏ p, rootEdge N (h p) := by
  set A := quarterRoot N
  refine (map_sum_colourStateWeight _ w.closureDiagram _ _ _ _
    (Units.ext (by simp [laurentVariable]) : _ = A)).trans ?_
  refine (sum_labelBox_eq_cutWeightSum (D := w.closureDiagram) (A := A) (Z := A ^ (N : ℤ))
    (s := axisTurning w) a).trans ?_
  have haxis : (fun v (y : Fin N) => edgeWeight A (A ^ (N : ℤ)) (axisTurning w v) (y : ℕ)) =
      axisWeight w (rootEdge N) := by
    funext v y
    by_cases hf : IsFirst w v.1 (visitPos w v) <;>
      simp [axisWeight, axisTurning, rootEdge, edgeWeight, hf, A]
  refine (congrArg (fun μ => w.closureDiagram.cutWeightSum (rootWeight N) μ _ a) haxis).trans ?_
  refine (cutWeightSum_closureDiagram w ht (rootWeight N) (rootEdge N) 0 a).trans ?_
  refine sum_bij' (fun s _ => Fin.tail s) (fun h _ => Fin.cons a h) (fun _ _ => mem_univ _)
    (fun h _ => mem_filter.2 ⟨mem_univ _, Fin.cons_zero _ _⟩)
    (fun s hs => ?_) (fun h _ => Fin.tail_cons _ _) fun s hs => ?_
  · rw [← (mem_filter.1 hs).2]
    exact Fin.cons_self_tail s
  · have h0 : s 0 = a := (mem_filter.1 hs).2
    rw [show univ.erase (0 : Fin (n + 1)) = univ.map (Fin.succEmb n) by
      ext q; simp [Fin.exists_succ_eq], prod_map, mul_comm, ← h0, Fin.cons_self_tail]
    rfl

/-- A braid word whose closure is a knot, closed up except for its first strand, is the scalar
given by the reduced coloured Jones polynomial at `exp (2π i / N)` times `(-s) ^ e`. -/
theorem openTrace_eq_closureDiagram {n : ℕ} {w : BraidWord (n + 1)}
    (hK : w.closureDiagram.IsKnotDiagram) {N : ℕ} (hN : 1 ≤ N) :
    openTrace N w = ((-root N) ^ (BraidGroup.exponentSum (BraidGroup.ofWord w)).toAdd *
        w.closureDiagram.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)) •
      (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have : NeZero N := ⟨by omega⟩
  set D := w.closureDiagram with hD
  have hDK : D.numComponents = 1 := hK
  have hval : ∀ p : ℤ[T;T⁻¹], D.coloredJones N = bracketQInt N * p →
      D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) =
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (quarterRoot N) p := fun p hp => by
    have h0 := intLaurentToRatFunc_bracketQInt_ne_zero hN
    rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones, hp, map_mul,
      mul_div_cancel_left₀ _ h0, hDK,
      show Complex.exp (2 * Real.pi * Complex.I / N / 4) = (quarterRoot N : ℂ) by
        rw [quarterRoot, Units.val_mk0]; congr 1; ring,
      eval_intLaurentToRatFunc]
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    subst hnil
    rw [hval 1 ?_, map_one]
    · refine openTrace_eq_of_colourTrace _ 1 fun a => ?_
      simp [MelvinMorton.wordMatrix]
    · rw [mul_one]
      have hiso : (BraidWord.closureDiagram ([] : BraidWord 1)).IsIso (LinkDiagram.circles 1) :=
        ⟨by decide, Equiv.refl _, fun c => c.elim0, fun x => x.1.elim0⟩
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [LinkDiagram.IsIso.coloredJones_eq hiso]
      exact LinkDiagram.coloredJones_circle M
  set ht := isTouched_of_isKnotDiagram (Nat.succ_le_succ hn) hK
  have hmap : ∀ a : Fin N, D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) =
      ∑ h : Fin n → Fin N, MelvinMorton.wordMatrix w (rootWeight N) (Fin.cons a h) (Fin.cons a h) *
        ∏ p, rootEdge N (h p) := fun a => by
    rw [hval _ (coloredJones_closureDiagram_of_isKnotDiagram (Nat.succ_le_succ hn) hK a)]
    exact eval_sum_labelBox_closureDiagram ht a
  refine (openTrace_eq_of_colourTrace w _ fun a => ?_)
  exact (hmap a).symm

/-- Kashaev's invariant of a braid word whose closure is a knot is the reduced coloured Jones
polynomial of the closed-up diagram at `exp (2π i / N)`. -/
theorem kashaevInvariant_eq_closureDiagram {n : ℕ} {w : BraidWord (n + 1)}
    (hK : w.closureDiagram.IsKnotDiagram) {N : ℕ} (hN : 1 ≤ N) :
    w.kashaevInvariant N =
      w.closureDiagram.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) := by
  rw [BraidWord.kashaevInvariant, dif_pos (show 0 < N from hN),
    openTrace_eq_closureDiagram hK hN, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, ← mul_assoc, ← zpow_add₀ (neg_ne_zero.2 (Complex.exp_ne_zero _) : -root N ≠ 0),
    neg_add_cancel, zpow_zero, one_mul]

/-- Kashaev's invariant of a braid word whose closure is a knot is the reduced coloured Jones
polynomial of every diagram of that knot at `exp (2π i / N)`. -/
theorem kashaevInvariant_eq_reducedColoredJonesValue {n : ℕ} {w : BraidWord (n + 1)} {L : Link}
    {D : LinkDiagram} (hw : w.closureDiagram.Represents L) (hD : D.Represents L)
    (hK : w.closureDiagram.IsKnotDiagram) {N : ℕ} (hN : 1 ≤ N) :
    w.kashaevInvariant N = D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) := by
  have hDK : D.numComponents = w.closureDiagram.numComponents :=
    (hw.reidemeisterEquiv hD (Link.isIsotopic_refl L)).numComponents_eq.symm
  rw [kashaevInvariant_eq_closureDiagram hK hN, LinkDiagram.reducedColoredJonesValue,
    LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones,
    LinkDiagram.reducedColoredJones, hDK,
    LinkDiagram.coloredJones_eq_of_isIsotopic hw hD (Link.isIsotopic_refl L) hK (N : ℤ)]

end Kashaev

end Canon

end
