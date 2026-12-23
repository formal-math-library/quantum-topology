/-
A term of a contraction with one field on the seam taken out of one side.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamForms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.FullKernels

/-!
# One pair of the seam taken out of a term

If one of the `k + 1` fields on the seam of the first dependence meets a form `χ` alone, the pair
it forms with its partner can be integrated out: what is left is the term on `k` points in which
the second dependence has the field with restriction `χ` in front of its outer variables.  Only
the signed sums over the degrees are integrable, so both dependences are given by whole forms.

## Main definitions

* `QuantisationTheory.BVBFV.MovesToFront`: a functional moves entries by the Koszul sign.
* `QuantisationTheory.BVBFV.shiftExponentA`, `QuantisationTheory.BVBFV.shiftExponentB`: the sign of a
  whole form with one field put in front.

## Main results

* `QuantisationTheory.BVBFV.contractionSign_insertNth`
* `QuantisationTheory.BVBFV.exists_slotTerm_left`, `QuantisationTheory.BVBFV.exists_slotTerm_right`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- The coefficients of the functional follow an entry to the front with the Koszul sign. -/
def MovesToFront {W : GradedSpace} (f : List W.Point → StateRing) : Prop :=
  ∀ (pre post : List W.Point) (x : W.Point) (K : ℕ) (e : ℤ),
    (PowerSeries.coeff K (f (pre ++ x :: post))).coeff e =
      signParity (W.listDegree pre * W.degree x.1) *
        (PowerSeries.coeff K (f (x :: (pre ++ post)))).coeff e

/-- A sum with marked variables moves its free variables. -/
theorem movesToFront_markedSum {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {G : GaugeData n M N}
    {V : Interaction n M ι} {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
    {oN : Manifold.Orientation (𝓡 n) N} (hdeg : ∀ r, G.deg r ≤ n + 1)
    (ys : List (G.variables ι).Point) : MovesToFront (markedSum oM oN V ys) := by
  intro pre post x K e
  have h := seamMarked_move_front (V := V) (oM := oM) (oN := oN) hdeg (ys.map (·, PairMark.single))
    (pre.map (·, PairMark.free)) (post.map (·, PairMark.free)) (x, PairMark.free)
  simp only [markedSum, List.map_append, List.map_cons, ← List.append_assoc]
  rw [h, List.map_map, show Prod.fst ∘ (fun y : (G.variables ι).Point => (y, PairMark.free)) = id
    from rfl, List.map_id, coeff_koszulSign_mul_stateRing]

section Sums

variable {k : ℕ} {M : Type*} [AddCommMonoid M]

/-- A sum over the later ones of a family with one entry left out. -/
theorem sum_ite_succ_eq_sum_succAbove (r : Fin (k + 1)) (g : Fin (k + 1) → M) :
    ∑ j : Fin k, (if r ≤ j.castSucc then g j.succ else 0) =
      ∑ j : Fin k, if r ≤ j.castSucc then g (r.succAbove j) else 0 :=
  Finset.sum_congr rfl fun j _ => by
    split_ifs with h
    · rw [Fin.succAbove_of_le_castSucc r j h]
    · rfl

/-- A sum over the earlier ones of a family. -/
theorem sum_ite_lt_eq_sum_succAbove (r : Fin (k + 1)) (g : Fin (k + 1) → M) :
    (∑ j, if j < r then g j else 0) =
      ∑ j : Fin k, if r ≤ j.castSucc then 0 else g (r.succAbove j) := by
  rw [Fin.sum_univ_succAbove _ r, if_neg (lt_irrefl r), zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : r ≤ j.castSucc
  · rw [if_neg (lt_asymm ((Fin.lt_succAbove_iff_le_castSucc r j).2 h)), if_pos h]
  · rw [if_pos ((Fin.succAbove_lt_iff_castSucc_lt r j).2 (not_le.1 h)), if_neg h]

/-- The pairs of a family with one entry put in. -/
theorem sum_pairs_succAbove (r : Fin (k + 1)) (f : Fin (k + 1) → Fin (k + 1) → M) :
    (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j) =
      (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (r.succAbove i) (r.succAbove j)) +
        ((∑ j : Fin k, if r ≤ j.castSucc then 0 else f (r.succAbove j) r) +
          ∑ j : Fin k, if r ≤ j.castSucc then f r (r.succAbove j) else 0) := by
  simp only [Finset.sum_filter]
  rw [Fin.sum_univ_succAbove _ r, Fin.sum_univ_succAbove _ r, if_neg (lt_irrefl r), zero_add]
  simp only [Fin.sum_univ_succAbove (fun j => if r.succAbove _ < j then f _ j else 0) r,
    Finset.sum_add_distrib, Fin.succAbove_lt_succAbove_iff, Fin.lt_succAbove_iff_le_castSucc]
  have h : ∀ i : Fin k, (if r.succAbove i < r then f (r.succAbove i) r else 0) =
      if r ≤ i.castSucc then 0 else f (r.succAbove i) r := fun i => by
    by_cases h : r ≤ i.castSucc
    · rw [if_pos h, if_neg (lt_asymm ((Fin.lt_succAbove_iff_le_castSucc r i).2 h))]
    · rw [if_neg h, if_pos ((Fin.succAbove_lt_iff_castSucc_lt r i).2 (not_le.1 h))]
  simp only [h]
  abel

/-- The number of the later ones. -/
theorem sum_ite_le_castSucc (r : Fin (k + 1)) :
    (∑ j : Fin k, if r ≤ j.castSucc then 1 else 0 : ℕ) + r = k := by
  have h : (∑ j : Fin k, if r ≤ j.castSucc then 1 else 0 : ℕ) =
      ∑ j ∈ Finset.range k, if (r : ℕ) ≤ j then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if (r : ℕ) ≤ j then 1 else 0) k]
    rfl
  have key : ∀ m, (∑ j ∈ Finset.range m, if (r : ℕ) ≤ j then 1 else 0 : ℕ) = m - r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega
  rw [h, key]
  omega

end Sums

variable {n k p : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {ι : Type} {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
  {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
  {a : List (c₁.gaugeData.variables ι).Point} {b : List (c₂.gaugeData.variables ι).Point}

/-- The parity of the degree of a field on the seam of either piece, by its degree on the first. -/
def seamParity (n : ℕ) (u : ℕ) : ℤ :=
  (n : ℤ) + 1 + u

/-- The sum of the parities of the later ones. -/
def laterParity {n : ℕ} (r : Fin (k + 1)) (q : Fin (k + 1) → Fin (n + 1)) : ℤ :=
  ∑ j : Fin k, if r ≤ j.castSucc then seamParity n (q (r.succAbove j)) else 0

/-- **The signs of Wick's rule with one pair taken out.** -/
theorem contractionSign_insertNth (r : Fin (k + 1)) (q : Fin (k + 1) → Fin (n + 1)) (e : ℤ) :
    contractionSign n q e * interleavingSign n q =
      contractionSign n (fun j => q (r.succAbove j)) e *
        interleavingSign n (fun j => q (r.succAbove j)) *
        signParity (seamParity n (q r) * (1 + (q r : ℕ)) +
          seamParity n (q r) * (∑ j : Fin k, seamParity n (q (r.succAbove j))) +
          seamParity n (q r) * e +
          (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ℤ) - (q (r.succAbove j) : ℕ)) *
            (q r : ℕ) +
          ((n : ℤ) - (q r : ℕ)) *
            ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0) := by
  show signParity _ * signParity _ = signParity _ * signParity _ * signParity _
  rw [← signParity_add, ← signParity_add, ← signParity_add]
  refine signParity_congr ?_
  simp only [Fin.sum_univ_succAbove (fun i => ((n + 1 + (q i : ℕ) : ℕ) : ℤ) * (1 + (q i : ℕ))) r,
    Fin.sum_univ_succAbove (fun i => ((n + 1 + (q i : ℕ) : ℕ) : ℤ)) r]
  rw [sum_pairs_succAbove r, sum_pairs_succAbove r]
  have hsym : (∑ j : Fin k, if r ≤ j.castSucc then 0 else
        ((n + 1 + (q (r.succAbove j) : ℕ) : ℕ) : ℤ) * ((n + 1 + (q r : ℕ) : ℕ) : ℤ)) +
      (∑ j : Fin k, if r ≤ j.castSucc then
        ((n + 1 + (q r : ℕ) : ℕ) : ℤ) * ((n + 1 + (q (r.succAbove j) : ℕ) : ℕ) : ℤ) else 0) =
      seamParity n (q r) * ∑ j : Fin k, seamParity n (q (r.succAbove j)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [seamParity]
    push_cast
    split_ifs <;> ring
  have h1 : (∑ j : Fin k, if r ≤ j.castSucc then 0 else
        ((n : ℤ) - (q (r.succAbove j) : ℕ)) * ((q r : ℕ) : ℤ)) =
      (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ℤ) - (q (r.succAbove j) : ℕ)) *
        ((q r : ℕ) : ℤ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have h2 : (∑ j : Fin k, if r ≤ j.castSucc then
        ((n : ℤ) - (q r : ℕ)) * ((q (r.succAbove j) : ℕ) : ℤ) else 0) =
      ((n : ℤ) - (q r : ℕ)) *
        ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hsym, h1, h2]
  simp only [seamParity]
  push_cast
  ring

/-- The degree of a field on the seam of the second piece has its parity. -/
theorem degree_seamVariableA_parity (i : ι) {u : ℕ} (hu : u ≤ n)
    (α : formsOn P₂ (range G.seam₂) (n - u)) :
    (((c₂.gaugeData.variables ι).degree (seamVariableA G i α).1 : ℤ) : ZMod 2) =
      (seamParity n u : ℤ) := by
  show ((compositeDegree n true 1 - ((n - u : ℕ) : ℤ) : ℤ) : ZMod 2) = _
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [compositeDegree, seamParity, Nat.cast_sub hu]
  linear_combination (-(n : ZMod 2)) * h2

/-- The degree of a field on the seam of the first piece has its parity. -/
theorem degree_seamVariableB_parity (i : ι) {u : ℕ} (β : formsOn P₁ (range G.seam₁) u) :
    (((c₁.gaugeData.variables ι).degree (seamVariableB G i β).1 : ℤ) : ZMod 2) =
      (seamParity n u : ℤ) := by
  show ((compositeDegree n false 1 - (u : ℤ) : ℤ) : ZMod 2) = _
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [compositeDegree, seamParity]
  linear_combination (-1 - (u : ZMod 2)) * h2

/-- The exponent of the sign of a whole form with one field put in front, on the second piece, by
its degree `s`. -/
def shiftExponentA (n : ℕ) (r : Fin (k + 1)) (p s : ℕ) : ℤ :=
  (((k * n : ℕ) : ℤ) - s) * (1 + p) + ((k : ℤ) - (r : ℕ))

/-- The exponent of the sign of a whole form with one field put in front, on the first piece, by
its degree `s`. -/
def shiftExponentB (n : ℕ) (r : Fin (k + 1)) (p s : ℕ) : ℤ :=
  (((k * n : ℕ) : ℤ) - s) * ((n : ℤ) - 1 + p) + ((k : ℤ) - (r : ℕ)) * ((n : ℤ) - 1)

/-- The sign of a field put in front against the signs of the degrees, on the second piece. -/
theorem pairExponentA_succAbove (r : Fin (k + 1)) (q : Fin (k + 1) → Fin (n + 1))
    (hq : (q r : ℕ) + p = n) :
    signParity ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
        (n : ℤ) - (q (r.succAbove j) : ℕ) else 0) + laterParity r q * seamParity n (q r)) *
        signParity (pairExponent n true fun j => n - (q j : ℕ)) =
      signParity (shiftExponentA n r p (∑ j, (q (r.succAbove j) : ℕ))) *
        signParity (pairExponent n true fun j => n - (q (r.succAbove j) : ℕ)) := by
  rw [← signParity_add, ← signParity_add]
  refine signParity_congr ?_
  have hN := congrArg (Nat.cast : ℕ → ZMod 2) (sum_ite_le_castSucc r)
  have hp' : ((q r : ℕ) : ZMod 2) = (n : ZMod 2) - p := by
    have := congrArg (Nat.cast : ℕ → ZMod 2) hq
    push_cast at this
    linear_combination this
  simp only [pairExponent, sum_pairs_succAbove r, shiftExponentA, laterParity, seamParity,
    compositeDegree]
  push_cast [apply_ite (Nat.cast : ℕ → ℤ), apply_ite (Int.cast : ℤ → ZMod 2),
    apply_ite (Nat.cast : ℕ → ZMod 2),
    fun j => Nat.cast_sub (R := ℤ) (Nat.le_of_lt_succ (q j).2)] at hN ⊢
  simp only [hp', zero_mul, sub_zero, sub_sub_cancel]
  set u : Fin k → ZMod 2 := fun j => (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2) with hu
  have hB : (∑ j : Fin k, if r ≤ j.castSucc then
      (n : ZMod 2) + 1 + ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) =
      (∑ j : Fin k, if r ≤ j.castSucc then u j else 0) +
        ∑ j : Fin k, if r ≤ j.castSucc then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, CharTwo.sub_eq_add]
    split_ifs <;> ring
  have hL : (∑ j : Fin k, if r ≤ j.castSucc then 0 else u j * (1 - (p : ZMod 2))) =
      (∑ j : Fin k, if r ≤ j.castSucc then 0 else u j) * (1 - (p : ZMod 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hT : (∑ j : Fin k, if r ≤ j.castSucc then (p : ZMod 2) * (1 - u j) else 0) =
      (p : ZMod 2) * ((∑ j : Fin k, if r ≤ j.castSucc then 1 else 0) -
        ∑ j : Fin k, if r ≤ j.castSucc then u j else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hU : (k : ZMod 2) * n - ∑ j : Fin k, ((q (r.succAbove j) : ℕ) : ZMod 2) =
      (∑ j : Fin k, if r ≤ j.castSucc then 0 else u j) +
        ∑ j : Fin k, if r ≤ j.castSucc then u j else 0 := by
    rw [show (k : ZMod 2) * n = ∑ _j : Fin k, (n : ZMod 2) by simp, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hu]
  simp only [hu] at hB hL hT hU ⊢
  rw [hB, hL, hT, hU, ← hN]
  generalize (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j), (_ : ZMod 2)) = X
  generalize (∑ j : Fin k, if r ≤ j.castSucc then 0 else
    ((n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2))) = L
  generalize (∑ j : Fin k, if r ≤ j.castSucc then
    ((n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) else 0) = T
  generalize (∑ j : Fin k, if r ≤ j.castSucc then (1 : ZMod 2) else 0) = N
  generalize ((r : ℕ) : ZMod 2) = r'
  generalize (n : ZMod 2) = n'
  generalize (p : ZMod 2) = p'
  revert X L T N r' n' p'
  decide

/-- **Whole forms of the second dependence with one field put in front.** -/
theorem exists_shiftedKernelA (hmove : MovesToFront f₂) {i : Fin (k + 1) → ι} (r : Fin (k + 1))
    {K : ℕ} {e : ℤ}
    (M : Bool → ∀ D, (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D]→L[ℝ] ℝ)
    (hM : ∀ q, IsSeamKernelA G f₂ b i q K e (fullKernelA G M q)) (hp : p ≤ n)
    (α : formsOn P₂ (range G.seam₂) p) :
    ∃ N : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      (∀ q, IsSeamKernelA G f₂ (seamVariableA G (i r) α :: b) (fun j => i (r.succAbove j)) q K e
        (fullKernelA G N q)) ∧
      ∀ (s : ℕ) (κ : SeamKernel G k), κ.1 + s = k * n →
        (∀ A ∈ [κ.2.1, κ.2.2], ∀ m ∈ [M false (n - p + s), M true (n - p + s)],
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (slotIntegrand (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) m r
              fun y => [⟨κ.1, A y⟩])) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelProduct G (slotKernel (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) κ r)
              (fullPair G M (n - p + s))) ∧
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelProduct G κ (fullPair G N s)) ∧
          configurationIntegral P.orientation G.seamOrientation
              (kernelProduct G (slotKernel (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) κ r)
                (fullPair G M (n - p + s))) =
            signParity ((p : ℤ) * κ.1 + shiftExponentA n r p s) *
              configurationIntegral P.orientation G.seamOrientation
                (kernelProduct G κ (fullPair G N s)) := by
  classical
  set χ := Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 with hχdef
  -- the whole forms against smooth fields
  have hint : ∀ (D : ℕ) (deg : Fin (k + 1) → ℕ), (∀ j, deg j ≤ n) → ∑ j, deg j = D →
      ∀ θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ,
      (∀ j, Manifold.IsSmoothForm (𝓡 n) (θ j)) →
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
          (fullPair G M D)) := by
    intro D deg hle hD θ hθ
    choose J hJ using fun j => G.exists_formsOn_seam₂ (hθ j)
    have h := ((hM fun j => ⟨deg j, Nat.lt_succ_of_le (hle j)⟩).2 J).1
    simp only [hJ] at h
    rw [fullKernelA, kernelIntegrand_blockKernel (u := fun j => n - deg j)
      (fun j => Nat.sub_add_cancel (hle j)) _ hD θ] at h
    have h' := h.mul_left ((realSign (pairExponent n true fun j => n - deg j) : ℝ) : ℂ)
    simp only [ofReal_realSign, ← mul_assoc, signParity_mul_self, one_mul] at h'
    exact h'
  choose νr νi hνv hνp using fun s : ℕ => exists_fibreKernel (fullPair G M (n - p + s))
    (α.2.1.pullback G.seam₂_spec.1) r (D' := s)
    (show p + (n - p + s) = s + n by omega) (hint (n - p + s))
  set N : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ := fun c D y =>
    realSign (shiftExponentA n r p D) • (bif c then νi D y else νr D y)
  have hN : ∀ s, fullPair G N s = ⟨s, fun y => realSign (shiftExponentA n r p s) • νr s y,
      fun y => realSign (shiftExponentA n r p s) • νi s y⟩ := fun s => rfl
  refine ⟨N, fun q' => ?_, fun s κ hκ hcross => ?_⟩
  · obtain ⟨q, hqr, rfl⟩ : ∃ q : Fin (k + 1) → Fin (n + 1),
        (q r : ℕ) + p = n ∧ (fun j => q (r.succAbove j)) = q' := by
      refine ⟨Fin.insertNth r (⟨n - p, by omega⟩ : Fin (n + 1)) q', ?_, funext fun j => by simp⟩
      simp only [Fin.insertNth_apply_same]
      omega
    refine ⟨isBlockHomogeneous_blockKernel _ _, fun α' => ?_⟩
    have hle : ∀ j, (q j : ℕ) ≤ n := fun j => Nat.le_of_lt_succ (q j).2
    obtain rfl : p = n - (q r : ℕ) := by omega
    have hD : ∑ j, (q j : ℕ) = n - (n - (q r : ℕ)) + ∑ j, (q (r.succAbove j) : ℕ) := by
      rw [Fin.sum_univ_succAbove _ r]
      have := hle r
      omega
    obtain ⟨h1, h2⟩ := hνv _ (fun j => (q j : ℕ)) hle hD rfl
      (fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α' j).1)
      fun j => (α' j).2.1.pullback G.seam₂_spec.1
    have hKI := kernelIntegrand_blockKernel (G := G) (A := N)
      (u := fun j : Fin k => n - (q (r.succAbove j) : ℕ))
      (fun j => Nat.sub_add_cancel (hle _))
      (realSign (pairExponent n true fun j : Fin k => n - (q (r.succAbove j) : ℕ)))
      (rfl : ∑ j, (q (r.succAbove j) : ℕ) = _)
      (fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α' j).1)
    rw [fullKernelA, hKI, hN]
    simp only [kernelIntegrand_smul, ← mul_assoc]
    refine ⟨h1.mul_left _, ?_⟩
    rw [configurationIntegral_mul_left, h2]
    set αs := Fin.insertNth (α := fun j => formsOn P₂ (range G.seam₂) (n - (q j : ℕ))) r α α'
    have hins : Fin.insertNth (α := fun j => (s : G.S) →
        TangentSpace (𝓡 n) s [⋀^Fin (n - (q j : ℕ))]→L[ℝ] ℝ) r
        (Manifold.LocalCohomology.castForm rfl χ)
        (fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α' j).1) =
          fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (αs j).1 := by
      funext j
      induction j using Fin.succAboveCases r with
      | x => simp only [αs, Fin.insertNth_apply_same]; rfl
      | p j => simp only [αs, Fin.insertNth_apply_succAbove]
    rw [hins]
    set T : ℤ := ∑ j : Fin k, if r ≤ j.castSucc then (n : ℤ) - (q (r.succAbove j) : ℕ) else 0
    have hT : (PowerSeries.coeff K (f₂ (List.ofFn (fun j =>
          seamVariableA G (i (r.succAbove j)) (α' j)) ++ seamVariableA G (i r) α :: b))).coeff e =
        signParity (((n - (q r : ℕ) : ℕ) : ℤ) * T + laterParity r q * seamParity n (q r)) *
          ((-1 : ℂ) ^ ((n - (q r : ℕ)) * ∑ j : Fin k, if r ≤ j.castSucc then
            n - (q j.succ : ℕ) else 0) *
          (PowerSeries.coeff K (f₂ (List.ofFn (fun j => seamVariableA G (i j) (αs j)) ++
            b))).coeff e) := by
      set F : Fin (k + 1) → (c₂.gaugeData.variables ι).Point :=
        fun j => seamVariableA G (i j) (αs j) with hF
      have hFr : F r = seamVariableA G (i r) α := by
        simp only [hF, αs, Fin.insertNth_apply_same]
      obtain ⟨pre, post, hrest, hall, hpp, hpre⟩ : ∃ pre post : List (c₂.gaugeData.variables ι).Point,
          (List.ofFn fun j => seamVariableA G (i (r.succAbove j)) (α' j)) = pre ++ post ∧
          (List.ofFn fun j => seamVariableA G (i j) (αs j)) = pre ++ F r :: post ∧
          (c₂.gaugeData.variables ι).listDegree (pre ++ post) =
            ∑ j : Fin k, (c₂.gaugeData.variables ι).degree (F (r.succAbove j)).1 ∧
          (c₂.gaugeData.variables ι).listDegree pre =
            ∑ j, if j < r then (c₂.gaugeData.variables ι).degree (F j).1 else 0 := by
        refine ⟨(List.ofFn F).take r, (List.ofFn F).drop (r + 1), ?_, ?_, ?_,
          listDegree_take_ofFn F r⟩
        · rw [← List.eraseIdx_eq_take_drop_succ, eraseIdx_ofFn]
          refine congrArg List.ofFn (funext fun j => ?_)
          simp only [hF, αs, comp_apply, Fin.insertNth_apply_succAbove]
        · refine (List.take_append_drop r (List.ofFn F)).symm.trans ?_
          rw [List.drop_eq_getElem_cons (by simpa using Fin.is_le r), List.getElem_ofFn]
        · rw [← List.eraseIdx_eq_take_drop_succ, eraseIdx_ofFn]
          simp [GradedSpace.listDegree, List.sum_ofFn]
      rw [hrest, ← hFr, hall, List.append_assoc pre (_ :: post) b, List.cons_append,
        hmove pre _ (F r), hmove (pre ++ post) b (F r), ← List.append_assoc,
        show ∀ (u : ℕ) (S : ℕ), (-1 : ℂ) ^ (u * S) = signParity ((u : ℤ) * (S : ℤ)) from fun u S => by
          rw [← Nat.cast_mul, signParity_natCast]]
      rw [← mul_assoc, ← mul_assoc, ← signParity_add, ← signParity_add]
      refine congrArg (· * _) (signParity_congr ?_)
      rw [hpp, hpre, sum_ite_lt_eq_sum_succAbove r,
        sum_ite_succ_eq_sum_succAbove r (fun j => n - (q j : ℕ))]
      have hb : ∀ j, (((c₂.gaugeData.variables ι).degree (F j).1 : ℤ) : ZMod 2) =
          (seamParity n (q j) : ℤ) := fun j => degree_seamVariableA_parity (i j) (hle j) (αs j)
      have hsplit : (∑ j : Fin k, ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) =
          (∑ j : Fin k, if r ≤ j.castSucc then 0 else
            ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) +
          ∑ j : Fin k, if r ≤ j.castSucc then
            ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      simp only [T, laterParity]
      push_cast [apply_ite (Nat.cast : ℕ → ℤ), apply_ite (Int.cast : ℤ → ZMod 2), hb, hsplit,
        Nat.cast_sub (hle _)]
      generalize (∑ j : Fin k, if r ≤ j.castSucc then 0 else
        ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) = B₁
      generalize (∑ j : Fin k, if r ≤ j.castSucc then
        ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0) = B₂
      generalize ((seamParity n (q r) : ℤ) : ZMod 2) = π
      generalize (∑ j : Fin k, if r ≤ j.castSucc then
        ((n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) else 0) = S
      generalize (n : ZMod 2) - ((q r : ℕ) : ZMod 2) = u
      revert B₁ B₂ π S u
      decide
    refine hT.trans ?_
    rw [(((hM q).2) αs).2, fullKernelA, kernelIntegrand_blockKernel
      (u := fun j => n - (q j : ℕ)) (fun j => Nat.sub_add_cancel (hle j)) _ hD,
      configurationIntegral_mul_left, ofReal_realSign, ofReal_realSign, ofReal_realSign]
    set X := configurationIntegral P.orientation G.seamOrientation (kernelIntegrand G
      (fun y => List.ofFn fun j =>
        seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (αs j).1) j y)
      (fullPair G M (n - (n - (q r : ℕ)) + ∑ j, (q (r.succAbove j) : ℕ))))
    set s : ℂ := (-1) ^ ((n - (q r : ℕ)) * ∑ j : Fin k, if r ≤ j.castSucc then
      n - (q j.succ : ℕ) else 0)
    linear_combination (s * X) *
      pairExponentA_succAbove (p := n - (q r : ℕ)) r q (by have := hle r; omega)
  · obtain ⟨h1, h2, h3⟩ := hνp s κ hκ hcross
    rw [hN]
    simp only [kernelProduct_smul]
    refine ⟨h1, h2.mul_left _, ?_⟩
    rw [configurationIntegral_mul_left, h3, ofReal_realSign, ← signParity_natCast, signParity_add,
      Nat.cast_mul]
    linear_combination (-(signParity ((p : ℤ) * κ.1)) *
      configurationIntegral P.orientation G.seamOrientation
        (kernelProduct G κ ⟨s, νr s, νi s⟩)) * signParity_mul_self (shiftExponentA n r p s)

/-- The sign of a field put in front against the signs of the degrees, on the first piece. -/
theorem pairExponentB_succAbove (r : Fin (k + 1)) (q : Fin (k + 1) → Fin (n + 1))
    (hq : (q r : ℕ) = p) :
    signParity ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
        ((q (r.succAbove j) : ℕ) : ℤ) else 0) + laterParity r q * seamParity n (q r)) *
        signParity (pairExponent n false fun j => (q j : ℕ)) =
      signParity (shiftExponentB n r p (∑ j, (n - (q (r.succAbove j) : ℕ)))) *
        signParity (pairExponent n false fun j => (q (r.succAbove j) : ℕ)) := by
  rw [← signParity_add, ← signParity_add]
  refine signParity_congr ?_
  have hN := congrArg (Nat.cast : ℕ → ZMod 2) (sum_ite_le_castSucc r)
  simp only [pairExponent, sum_pairs_succAbove r, shiftExponentB, laterParity, seamParity,
    compositeDegree]
  push_cast [apply_ite (Nat.cast : ℕ → ℤ), apply_ite (Int.cast : ℤ → ZMod 2),
    apply_ite (Nat.cast : ℕ → ZMod 2),
    fun j => Nat.cast_sub (R := ℤ) (Nat.le_of_lt_succ (q j).2)] at hN ⊢
  simp only [hq, one_mul, zero_mul, sub_zero]
  set u : Fin k → ZMod 2 := fun j => ((q (r.succAbove j) : ℕ) : ZMod 2) with hu
  have hB : (∑ j : Fin k, if r ≤ j.castSucc then
      (n : ZMod 2) + 1 + ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) =
      (∑ j : Fin k, if r ≤ j.castSucc then u j else 0) +
        ((n : ZMod 2) + 1) * ∑ j : Fin k, if r ≤ j.castSucc then 1 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hu, add_comm]
  have hL : (∑ j : Fin k, if r ≤ j.castSucc then 0 else u j * ((n : ZMod 2) - 1 - p)) =
      (∑ j : Fin k, if r ≤ j.castSucc then 0 else u j) * ((n : ZMod 2) - 1 - p) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hT : (∑ j : Fin k, if r ≤ j.castSucc then (p : ZMod 2) * ((n : ZMod 2) - 1 - u j) else 0) =
      (p : ZMod 2) * (((n : ZMod 2) - 1) * (∑ j : Fin k, if r ≤ j.castSucc then 1 else 0) -
        ∑ j : Fin k, if r ≤ j.castSucc then u j else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hU : (k : ZMod 2) * n - ∑ j : Fin k, ((n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) =
      (∑ j : Fin k, if r ≤ j.castSucc then 0 else u j) +
        ∑ j : Fin k, if r ≤ j.castSucc then u j else 0 := by
    rw [show (k : ZMod 2) * n = ∑ _j : Fin k, (n : ZMod 2) by simp, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hu]
  simp only [hu] at hB hL hT hU ⊢
  rw [hB, hL, hT, hU, ← hN]
  generalize (∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j => i < j), (_ : ZMod 2)) = X
  generalize (∑ j : Fin k, if r ≤ j.castSucc then 0 else
    ((q (r.succAbove j) : ℕ) : ZMod 2)) = L
  generalize (∑ j : Fin k, if r ≤ j.castSucc then
    ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) = T
  generalize (∑ j : Fin k, if r ≤ j.castSucc then (1 : ZMod 2) else 0) = N
  generalize ((r : ℕ) : ZMod 2) = r'
  generalize (n : ZMod 2) = n'
  generalize (p : ZMod 2) = p'
  revert X L T N r' n' p'
  decide

/-- **Whole forms of the first dependence with one field put in front.** -/
theorem exists_shiftedKernelB (hmove : MovesToFront f₁) {i : Fin (k + 1) → ι} (r : Fin (k + 1))
    {K : ℕ} {e : ℤ}
    (A : Bool → ∀ D, (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D]→L[ℝ] ℝ)
    (hA : ∀ q, IsSeamKernelB G f₁ a i q K e (fullKernelB G A q)) (hp : p ≤ n)
    (β : formsOn P₁ (range G.seam₁) p) :
    ∃ N : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      (∀ q, IsSeamKernelB G f₁ (seamVariableB G (i r) β :: a) (fun j => i (r.succAbove j)) q K e
        (fullKernelB G N q)) ∧
      ∀ (s : ℕ) (μ : SeamKernel G k), μ.1 + s = k * n →
        (∀ M ∈ [μ.2.1, μ.2.2], ∀ m ∈ [A false (n - p + s), A true (n - p + s)],
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (slotIntegrand (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) m r
              fun y => [⟨μ.1, M y⟩])) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelProduct G (slotKernel (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) μ r)
              (fullPair G A (n - p + s))) ∧
          IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelProduct G (fullPair G N s) μ) ∧
          configurationIntegral P.orientation G.seamOrientation
              (kernelProduct G (slotKernel (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) μ r)
                (fullPair G A (n - p + s))) =
            signParity ((p : ℤ) * μ.1 + (μ.1 : ℤ) * s + shiftExponentB n r p s) *
              configurationIntegral P.orientation G.seamOrientation
                (kernelProduct G (fullPair G N s) μ) := by
  classical
  set χ := Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 with hχdef
  -- the whole forms against smooth fields
  have hint : ∀ (D : ℕ) (deg : Fin (k + 1) → ℕ), (∀ j, deg j ≤ n) → ∑ j, deg j = D →
      ∀ θ : ∀ j, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - deg j)]→L[ℝ] ℝ,
      (∀ j, Manifold.IsSmoothForm (𝓡 n) (θ j)) →
      IsConfigurationIntegrable P.orientation G.seamOrientation
        (kernelIntegrand G (fun y => List.ofFn fun j => seamFactor G (θ j) j y)
          (fullPair G A D)) := by
    intro D deg hle hD θ hθ
    choose J hJ using fun j => G.exists_formsOn_seam₁ (hθ j)
    let q : Fin (k + 1) → Fin (n + 1) := fun j => ⟨n - deg j, by omega⟩
    have h := ((hA q).2 J).1
    simp only [hJ] at h
    rw [fullKernelB, kernelIntegrand_blockKernel (u := fun j => n - deg j)
      (fun j => show n - deg j + (n - (n - deg j)) = n by have := hle j; omega) _
      (D := D) (by
        rw [← hD]
        exact Finset.sum_congr rfl fun j _ => Nat.sub_sub_self (hle j)) θ] at h
    have h' := h.mul_left ((realSign (pairExponent n false fun j => n - deg j) : ℝ) : ℂ)
    simp only [q, ofReal_realSign, ← mul_assoc, signParity_mul_self, one_mul] at h'
    exact h'
  choose νr νi hνv hνp using fun s : ℕ => exists_fibreKernel (fullPair G A (n - p + s))
    (β.2.1.pullback G.seam₁_spec.1) r (D' := s)
    (show p + (n - p + s) = s + n by omega) (hint (n - p + s))
  set N : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ := fun c D y =>
    realSign (shiftExponentB n r p D) • (bif c then νi D y else νr D y)
  have hN : ∀ s, fullPair G N s = ⟨s, fun y => realSign (shiftExponentB n r p s) • νr s y,
      fun y => realSign (shiftExponentB n r p s) • νi s y⟩ := fun s => rfl
  refine ⟨N, fun q' => ?_, fun s μ hμ hcross => ?_⟩
  · obtain ⟨q, hqr, rfl⟩ : ∃ q : Fin (k + 1) → Fin (n + 1),
        (q r : ℕ) = p ∧ (fun j => q (r.succAbove j)) = q' :=
      ⟨Fin.insertNth r (⟨p, Nat.lt_succ_of_le hp⟩ : Fin (n + 1)) q', by simp,
        funext fun j => by simp⟩
    refine ⟨isBlockHomogeneous_blockKernel _ _, fun β' => ?_⟩
    have hle : ∀ j, (q j : ℕ) ≤ n := fun j => Nat.le_of_lt_succ (q j).2
    subst hqr
    have he : ∀ j, (q j : ℕ) = n - (n - (q j : ℕ)) := fun j => (Nat.sub_sub_self (hle j)).symm
    have hD : ∑ j, (n - (q j : ℕ)) =
        n - (q r : ℕ) + ∑ j, (n - (q (r.succAbove j) : ℕ)) := Fin.sum_univ_succAbove _ r
    set θ := fun j => Manifold.LocalCohomology.castForm (he (r.succAbove j))
      (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β' j).1) with hθ
    obtain ⟨h1, h2⟩ := hνv _ (fun j => n - (q j : ℕ)) (fun j => Nat.sub_le _ _) hD (he r) θ
      fun j => isSmoothForm_castForm _ ((β' j).2.1.pullback G.seam₁_spec.1)
    simp only [hθ, seamFactor_castForm] at h1 h2
    have hKI := kernelIntegrand_blockKernel (G := G) (A := N)
      (u := fun j : Fin k => (q (r.succAbove j) : ℕ))
      (fun j => Nat.add_sub_cancel' (hle _))
      (realSign (pairExponent n false fun j : Fin k => (q (r.succAbove j) : ℕ)))
      (rfl : ∑ j, (n - (q (r.succAbove j) : ℕ)) = _)
      (fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β' j).1)
    rw [fullKernelB, hKI, hN]
    simp only [kernelIntegrand_smul, ← mul_assoc]
    refine ⟨h1.mul_left _, ?_⟩
    rw [configurationIntegral_mul_left, h2]
    set βs := Fin.insertNth (α := fun j => formsOn P₁ (range G.seam₁) (q j : ℕ)) r β β'
    have hins : (fun y : Fin (k + 1) → G.S => List.ofFn fun j => seamFactor G (Fin.insertNth
        (α := fun j => (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (n - (n - (q j : ℕ)))]→L[ℝ] ℝ) r
        (Manifold.LocalCohomology.castForm (he r) χ)
        (fun j => Manifold.LocalCohomology.castForm (he (r.succAbove j))
          (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β' j).1)) j) j y) =
        fun y => List.ofFn fun j =>
          seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (βs j).1) j y := by
      funext y
      refine congrArg List.ofFn (funext fun j => ?_)
      induction j using Fin.succAboveCases r with
      | x => simp only [βs, Fin.insertNth_apply_same, seamFactor_castForm, χ]
      | p j => simp only [βs, Fin.insertNth_apply_succAbove, seamFactor_castForm]
    rw [hins]
    set S : ℤ := ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0
    have hT : (PowerSeries.coeff K (f₁ (List.ofFn (fun j =>
          seamVariableB G (i (r.succAbove j)) (β' j)) ++ seamVariableB G (i r) β :: a))).coeff e =
        signParity (((q r : ℕ) : ℤ) * S + laterParity r q * seamParity n (q r)) *
          ((-1 : ℂ) ^ ((q r : ℕ) * ∑ j : Fin k, if r ≤ j.castSucc then
            n - (n - (q j.succ : ℕ)) else 0) *
          (PowerSeries.coeff K (f₁ (List.ofFn (fun j => seamVariableB G (i j) (βs j)) ++
            a))).coeff e) := by
      set F : Fin (k + 1) → (c₁.gaugeData.variables ι).Point :=
        fun j => seamVariableB G (i j) (βs j) with hF
      have hFr : F r = seamVariableB G (i r) β := by
        simp only [hF, βs, Fin.insertNth_apply_same]
      obtain ⟨pre, post, hrest, hall, hpp, hpre⟩ : ∃ pre post : List (c₁.gaugeData.variables ι).Point,
          (List.ofFn fun j => seamVariableB G (i (r.succAbove j)) (β' j)) = pre ++ post ∧
          (List.ofFn fun j => seamVariableB G (i j) (βs j)) = pre ++ F r :: post ∧
          (c₁.gaugeData.variables ι).listDegree (pre ++ post) =
            ∑ j : Fin k, (c₁.gaugeData.variables ι).degree (F (r.succAbove j)).1 ∧
          (c₁.gaugeData.variables ι).listDegree pre =
            ∑ j, if j < r then (c₁.gaugeData.variables ι).degree (F j).1 else 0 := by
        refine ⟨(List.ofFn F).take r, (List.ofFn F).drop (r + 1), ?_, ?_, ?_,
          listDegree_take_ofFn F r⟩
        · rw [← List.eraseIdx_eq_take_drop_succ, eraseIdx_ofFn]
          refine congrArg List.ofFn (funext fun j => ?_)
          simp only [hF, βs, comp_apply, Fin.insertNth_apply_succAbove]
        · refine (List.take_append_drop r (List.ofFn F)).symm.trans ?_
          rw [List.drop_eq_getElem_cons (by simpa using Fin.is_le r), List.getElem_ofFn]
        · rw [← List.eraseIdx_eq_take_drop_succ, eraseIdx_ofFn]
          simp [GradedSpace.listDegree, List.sum_ofFn]
      rw [hrest, ← hFr, hall, List.append_assoc pre (_ :: post) a, List.cons_append,
        hmove pre _ (F r), hmove (pre ++ post) a (F r), ← List.append_assoc,
        show ∀ (u : ℕ) (S : ℕ), (-1 : ℂ) ^ (u * S) = signParity ((u : ℤ) * (S : ℤ)) from fun u S => by
          rw [← Nat.cast_mul, signParity_natCast]]
      rw [← mul_assoc, ← mul_assoc, ← signParity_add, ← signParity_add]
      refine congrArg (· * _) (signParity_congr ?_)
      rw [hpp, hpre, sum_ite_lt_eq_sum_succAbove r,
        sum_ite_succ_eq_sum_succAbove r (fun j => n - (n - (q j : ℕ)))]
      have hb : ∀ j, (((c₁.gaugeData.variables ι).degree (F j).1 : ℤ) : ZMod 2) =
          (seamParity n (q j) : ℤ) := fun j => degree_seamVariableB_parity (i j) (βs j)
      have hsplit : (∑ j : Fin k, ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) =
          (∑ j : Fin k, if r ≤ j.castSucc then 0 else
            ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) +
          ∑ j : Fin k, if r ≤ j.castSucc then
            ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      simp only [S, laterParity, ← he]
      push_cast [apply_ite (Nat.cast : ℕ → ℤ), apply_ite (Int.cast : ℤ → ZMod 2), hb, hsplit]
      generalize (∑ j : Fin k, if r ≤ j.castSucc then 0 else
        ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2)) = B₁
      generalize (∑ j : Fin k, if r ≤ j.castSucc then
        ((seamParity n (q (r.succAbove j)) : ℤ) : ZMod 2) else 0) = B₂
      generalize ((seamParity n (q r) : ℤ) : ZMod 2) = π
      generalize (∑ j : Fin k, if r ≤ j.castSucc then
        ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) = Q
      generalize ((q r : ℕ) : ZMod 2) = u
      revert B₁ B₂ π Q u
      decide
    refine hT.trans ?_
    rw [(((hA q).2) βs).2, fullKernelB, kernelIntegrand_blockKernel
      (u := fun j => (q j : ℕ)) (fun j => Nat.add_sub_cancel' (hle j)) _ hD,
      configurationIntegral_mul_left, ofReal_realSign, ofReal_realSign, ofReal_realSign]
    set X := configurationIntegral P.orientation G.seamOrientation (kernelIntegrand G
      (fun y => List.ofFn fun j =>
        seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (βs j).1) j y)
      (fullPair G A (n - (q r : ℕ) + ∑ j, (n - (q (r.succAbove j) : ℕ)))))
    set s : ℂ := (-1) ^ ((q r : ℕ) * ∑ j : Fin k, if r ≤ j.castSucc then
      n - (n - (q j.succ : ℕ)) else 0)
    linear_combination (s * X) * pairExponentB_succAbove (p := (q r : ℕ)) r q rfl
  · obtain ⟨h1, h2, h3⟩ := hνp s μ hμ hcross
    have hsw : kernelProduct G (fullPair G N s) μ = fun x y w =>
        (signParity ((μ.1 : ℤ) * s) * signParity (shiftExponentB n r p s)) *
          kernelProduct G μ ⟨s, νr s, νi s⟩ x y w := funext fun x => funext fun y => funext fun w => by
      rw [kernelProduct_swap, hN, kernelProduct_smul, ofReal_realSign, ← signParity_natCast,
        Nat.cast_mul, mul_assoc]
    refine ⟨h1, by rw [hsw]; exact h2.mul_left _, ?_⟩
    rw [hsw, configurationIntegral_mul_left, h3, ← signParity_natCast, signParity_add,
      signParity_add, Nat.cast_mul]
    linear_combination (-(signParity ((p : ℤ) * μ.1)) *
      configurationIntegral P.orientation G.seamOrientation
        (kernelProduct G μ ⟨s, νr s, νi s⟩)) *
      (signParity_mul_self (shiftExponentB n r p s)) -
      (signParity ((p : ℤ) * μ.1) * signParity (shiftExponentB n r p s) ^ 2 *
      configurationIntegral P.orientation G.seamOrientation
        (kernelProduct G μ ⟨s, νr s, νi s⟩)) * signParity_mul_self ((μ.1 : ℤ) * s)

/-- **A pair of the seam taken out of a term**, the field on the first piece meeting `χ`. -/
theorem exists_slotTerm_left (hn : n ≠ 0) (hmove : MovesToFront f₂)
    (hp : p ≤ n) (α : formsOn P₂ (range G.seam₂) p) (r : Fin (k + 1)) (i : Fin (k + 1) → ι)
    {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}
    (A : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (hA : ∀ q, IsSeamKernelB G f₁ a (fun j => i (r.succAbove j)) q K₁ e₁ (fullKernelB G A q))
    (M : Bool → ∀ D, (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D]→L[ℝ] ℝ)
    (hM : ∀ q, IsSeamKernelA G f₂ b i q K₂ e₂ (fullKernelA G M q))
    (hcross : ∀ (u v : Bool) (D D' : ℕ), IsConfigurationIntegrable P.orientation G.seamOrientation
      (slotIntegrand (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1) (M v D') r
        fun y => [⟨D, A u D y⟩])) :
    ∃ (w : (Fin (k + 1) → Fin (n + 1)) → ℂ)
      (κc : (Fin (k + 1) → Fin (n + 1)) → SeamKernel G (k + 1)),
      (∀ q, IsBlockHomogeneous G (κc q) fun j => n - (q j : ℕ)) ∧
      (∀ q (β : ∀ j, formsOn P₁ (range G.seam₁) (q j : ℕ)),
        IsConfigurationIntegrable P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1) j y) (κc q)) ∧
        w q * configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1) j y) (κc q)) =
          signParity ((1 - (p : ℤ)) * n + n + (1 - (p : ℤ)) * laterParity r q) * Complex.I *
            ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
              (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1)
              (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1)) : ℝ) : ℂ) *
            (PowerSeries.coeff K₁ (f₁ (List.ofFn (fun j => seamVariableB G (i (r.succAbove j))
              (β (r.succAbove j))) ++ a))).coeff e₁) ∧
      IsConfigurationIntegrable P.orientation G.seamOrientation (fun x y v =>
        ∑ q, contractionSign n q (1 - (p : ℤ) + (c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (κc q) (fullKernelA G M q) x y v) ∧
      configurationIntegral P.orientation G.seamOrientation (fun x y v =>
        ∑ q, contractionSign n q (1 - (p : ℤ) + (c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (κc q) (fullKernelA G M q) x y v) =
        signParity (n + (1 - (p : ℤ)) * (c₁.gaugeData.variables ι).listDegree a) * Complex.I *
          seamTerm G f₁ f₂ a (seamVariableA G (i r) α :: b) (fun j => i (r.succAbove j))
            K₁ K₂ e₁ e₂ := by
  classical
  set χ := Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1 with hχdef
  set π : ℤ := 1 - (p : ℤ)
  set d := (c₁.gaugeData.variables ι).listDegree a
  set κ := fullKernelB G A
  set μ := fullKernelA G M
  -- the whole forms of the shorter term
  obtain ⟨N, hN, hadj⟩ := exists_shiftedKernelA hmove r M hM hp α
  -- the kernels of the longer term
  have hzero : ∀ q : Fin (k + 1) → Fin (n + 1),
      ∃ κ₀ : SeamKernel G (k + 1), IsBlockHomogeneous G κ₀ (fun j => n - (q j : ℕ)) ∧
        (∀ fs, kernelIntegrand G fs κ₀ = fun _ _ _ => 0) ∧
        ∀ μ x y v, kernelProduct G κ₀ μ x y v = 0 := by
    intro q
    obtain ⟨κ₀, h0, h1, h2⟩ := exists_kernel_sum (G := G) (deg := fun j => n - (q j : ℕ))
      (∅ : Finset Unit) (fun _ => 0) (fun _ => μ q) (by simp)
    exact ⟨κ₀, h0, fun fs => by simpa using h1 fs, fun m x y v => by simpa using (h2 m x y v).1⟩
  choose zero hzh hzfs hzP using hzero
  set S : (Fin (k + 1) → Fin (n + 1)) → ℕ := fun q =>
    (q r : ℕ) * (∑ j : Fin k, if r ≤ j.castSucc then (q j.succ : ℕ) else 0) +
      n * (κ (fun j => q (r.succAbove j))).1 + k * n + r.1 * n
  refine ⟨fun q => if (q r : ℕ) + p = n then
      signParity (π * n + n + π * laterParity r q + (S q : ℤ)) * Complex.I else 0,
    fun q => if (q r : ℕ) + p = n then slotKernel χ (κ fun j => q (r.succAbove j)) r else zero q,
    fun q => ?_, fun q β => ?_, ?_⟩
  · dsimp only
    split_ifs with hq
    · exact isBlockHomogeneous_slotKernel χ (hA _).1 (by omega)
    · exact hzh q
  · by_cases hq : (q r : ℕ) + p = n
    · simp only [if_pos hq]
      obtain ⟨h1, h2⟩ := configurationIntegral_slotKernel hn r
        (fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β j).1)
        ((β r).2.1.pullback G.seam₁_spec.1) (α.2.1.pullback G.seam₂_spec.1) hq
        (((hA fun j => q (r.succAbove j)).2 fun j => β (r.succAbove j)).1)
      refine ⟨h1, ?_⟩
      rw [h2, ((hA fun j => q (r.succAbove j)).2 fun j => β (r.succAbove j)).2,
        show ((-1 : ℂ) ^ S q) = signParity (S q) from (signParity_natCast _).symm, signParity_add]
      linear_combination (signParity (π * n + n + π * laterParity r q) * Complex.I *
        ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
          (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β r).1) χ) : ℝ) : ℂ) *
        configurationIntegral P.orientation G.seamOrientation (kernelIntegrand G
          (fun y => List.ofFn fun j => seamFactor G
            (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ (β (r.succAbove j)).1) j y)
          (κ fun j => q (r.succAbove j)))) * signParity_mul_self (S q : ℤ)
    · simp only [if_neg hq, hzfs, zero_mul]
      refine ⟨⟨fun _ _ _ _ _ => ⟨0, fun _ => by simp⟩, fun c ch => ?_⟩, ?_⟩
      · rw [show configurationIntegrand P.orientation G.seamOrientation _ c ch = 0 from
          funext fun u => by simp [configurationIntegrand]]
        exact MeasureTheory.integrableOn_zero
      · rw [Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
        simp
  · -- only the degrees with `q r + p = n` remain
    set C : ℂ := signParity (n + π * d) * Complex.I
    obtain ⟨C₀, hC₀⟩ := exists_contractionSign_mul_degreePairSign n k d
    simp only [degreePairSign_eq] at hC₀
    set E : ℕ → ℂ := fun s =>
      C * signParity ((p : ℤ) * ((k * n - s : ℕ) : ℤ) + shiftExponentA n r p s) * C₀ s with hE
    set Z : (Fin (k + 1) → Fin (n + 1)) → ℂ := fun q =>
      contractionSign n q (π + d) * interleavingSign n q *
        (signParity (π * n + n + π * laterParity r q + (S q : ℤ)) * Complex.I) with hZ
    have hsumq : ∀ q' : Fin k → Fin (n + 1),
        (∑ j, (n - (q' j : ℕ))) = k * n - ∑ j, (q' j : ℕ) := fun q' => by
      have h : (∑ j, (n - (q' j : ℕ))) + ∑ j, (q' j : ℕ) = k * n := by
        rw [← Finset.sum_add_distrib]
        simp [Nat.sub_add_cancel (Nat.le_of_lt_succ (q' _).2)]
      omega
    have hzC : ∀ q : Fin (k + 1) → Fin (n + 1), (q r : ℕ) + p = n → Z q *
        realSign (pairExponent n false fun j => (q (r.succAbove j) : ℕ)) *
        realSign (pairExponent n true fun j => n - (q j : ℕ)) =
        E (∑ j, (q (r.succAbove j) : ℕ)) := by
      intro q hq
      have hc : contractionSign n (fun j => q (r.succAbove j)) (π + d) =
          contractionSign n (fun j => q (r.succAbove j)) d *
            signParity ((∑ j : Fin k, seamParity n (q (r.succAbove j))) * π) := by
        show signParity _ = signParity _ * signParity _
        rw [← signParity_add]
        refine signParity_congr ?_
        simp only [seamParity]
        push_cast
        ring
      have key : signParity ((∑ j : Fin k, seamParity n (q (r.succAbove j))) * π) *
          signParity (seamParity n (q r) * (1 + (q r : ℕ)) +
            seamParity n (q r) * (∑ j : Fin k, seamParity n (q (r.succAbove j))) +
            seamParity n (q r) * (π + d) +
            (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ℤ) - (q (r.succAbove j) : ℕ)) *
              (q r : ℕ) +
            ((n : ℤ) - (q r : ℕ)) *
              ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0) *
          signParity (π * n + n + π * laterParity r q + (S q : ℤ)) *
          signParity ((p : ℤ) * ((κ fun j => q (r.succAbove j)).1 : ℤ) +
            ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
              (n : ℤ) - (q (r.succAbove j) : ℕ) else 0) +
            laterParity r q * seamParity n (q r))) = signParity (n + π * d) := by
          rw [← signParity_add, ← signParity_add, ← signParity_add]
          refine signParity_congr ?_
          have hqr : ((q r : ℕ) : ZMod 2) = (n : ZMod 2) - p := by
            have := congrArg (Nat.cast : ℕ → ZMod 2) hq
            push_cast at this
            linear_combination this
          have hN := congrArg (Nat.cast : ℕ → ZMod 2) (sum_ite_le_castSucc r)
          simp only [S, π, κ, fullKernelB, blockKernel, seamParity, laterParity, 
            sum_ite_succ_eq_sum_succAbove r (fun j => (q j : ℕ))]
          push_cast [apply_ite (Nat.cast : ℕ → ℤ), apply_ite (Int.cast : ℤ → ZMod 2),
            apply_ite (Nat.cast : ℕ → ZMod 2), Nat.cast_sub hp,
            Nat.cast_sub (Nat.le_of_lt_succ (q (r.succAbove _)).2)] at hN ⊢
          rw [hqr]
          have hD : (∑ j : Fin k, ((n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2))) =
              (∑ j : Fin k, if r ≤ j.castSucc then (0 : ZMod 2) else
                (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) +
              ∑ j : Fin k, if r ≤ j.castSucc then
                (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2) else 0 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          have hT : (∑ j : Fin k, if r ≤ j.castSucc then
                (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) =
              (n : ZMod 2) * (∑ j : Fin k, if r ≤ j.castSucc then 1 else 0) -
              ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ZMod 2) else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hD, hT, ← hN]
          generalize (∑ j : Fin k, if r ≤ j.castSucc then (0 : ZMod 2) else
            (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) = L₁
          generalize (∑ j : Fin k, if r ≤ j.castSucc then (1 : ZMod 2) else 0) = N₂
          generalize (∑ j : Fin k, if r ≤ j.castSucc then
            ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) = Q₂
          generalize (∑ j : Fin k, if r ≤ j.castSucc then
            (n : ZMod 2) + 1 + ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) = B₂
          generalize (∑ j : Fin k, ((n : ZMod 2) + 1 + ((q (r.succAbove j) : ℕ) : ZMod 2))) = B
          generalize ((d : ℤ) : ZMod 2) = d'
          generalize ((r : ℕ) : ZMod 2) = r'
          generalize (n : ZMod 2) = n'
          generalize (p : ZMod 2) = p'
          revert L₁ N₂ Q₂ B₂ B d' r' n' p'
          decide
      have hz := pairExponentA_succAbove r q hq
      have h0 := hC₀ fun j => q (r.succAbove j)
      rw [signParity_add ((p : ℤ) * _)] at key
      simp only [hE, hZ, C, ofReal_realSign, ← hsumq (fun j => q (r.succAbove j))]
      rw [contractionSign_insertNth r q, hc, signParity_add ((p : ℤ) * _), ← h0, ← key]
      set s₁ := signParity ((∑ j : Fin k, seamParity n (q (r.succAbove j))) * π)
      set s₂ := signParity (seamParity n (q r) * (1 + (q r : ℕ)) +
        seamParity n (q r) * (∑ j : Fin k, seamParity n (q (r.succAbove j))) +
        seamParity n (q r) * (π + d) +
        (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ℤ) - (q (r.succAbove j) : ℕ)) *
          (q r : ℕ) +
        ((n : ℤ) - (q r : ℕ)) *
          ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0)
      set s₃ := signParity (π * n + n + π * laterParity r q + (S q : ℤ))
      set z := signParity ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
        (n : ℤ) - (q (r.succAbove j) : ℕ) else 0) + laterParity r q * seamParity n (q r))
      set e := signParity ((p : ℤ) * ((∑ j : Fin k, (n - (q (r.succAbove j) : ℕ)) : ℕ) : ℤ))
      have he : e * e = 1 := signParity_mul_self _
      have hzz : z * z = 1 := signParity_mul_self _
      set X := contractionSign n (fun j => q (r.succAbove j)) d *
        interleavingSign n (fun j => q (r.succAbove j)) * Complex.I *
        signParity (pairExponent n false fun j => (q (r.succAbove j) : ℕ)) * s₁ * s₂ * s₃
      set P₁ := signParity (pairExponent n true fun j => n - (q j : ℕ))
      show _ = s₁ * s₂ * s₃ * (e * z) * Complex.I * (e * _) * _
      linear_combination (X * z) * hz - (X * P₁) * hzz -
        (X * z * signParity (shiftExponentA n r p (∑ j, (q (r.succAbove j) : ℕ))) *
          signParity (pairExponent n true fun j => n - (q (r.succAbove j) : ℕ))) * he
    have hpt : (fun (x : Fin 0 → P.M) y v => ∑ q, contractionSign n q (π + d) *
        interleavingSign n q * (if (q r : ℕ) + p = n then
          signParity (π * n + n + π * laterParity r q + (S q : ℤ)) * Complex.I else 0) *
        kernelProduct G (if (q r : ℕ) + p = n then slotKernel χ (κ fun j => q (r.succAbove j)) r
          else zero q) (μ q) x y v) = fun x y v => ∑ s ∈ Finset.range (k * n + 1), E s *
        kernelProduct G (slotKernel χ (fullPair G A (k * n - s)) r) (fullPair G M (n - p + s))
          x y v := by
      funext x y v
      rw [← sum_kernelProduct_slotKernel χ r Z _ _ E hzC]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : (q r : ℕ) + p = n
      · simp only [if_pos hq, hZ]
        rfl
      · simp [hq]
    have hs : ∀ s ∈ Finset.range (k * n + 1), k * n - s + s = k * n := fun s h => by
      rw [Finset.mem_range] at h
      omega
    have had := fun s h => hadj s (fullPair G A (k * n - s)) (hs s h) fun a' ha m hm => by
      rcases List.mem_pair.1 ha with rfl | rfl <;> rcases List.mem_pair.1 hm with rfl | rfl <;>
        exact hcross _ _ _ _
    obtain ⟨hI, hV⟩ := configurationIntegral_weightedSum (G := G) (Finset.range (k * n + 1)) E
      (fun s => kernelProduct G (slotKernel χ (fullPair G A (k * n - s)) r)
        (fullPair G M (n - p + s))) fun s h => (had s h).1
    refine ⟨hpt ▸ hI, (congrArg _ hpt).trans (hV.trans ?_)⟩
    have hshort : signedKernelSum G d (fullKernelB G A) (fullKernelA G N) = fun x y v =>
        ∑ s ∈ Finset.range (k * n + 1), C₀ s *
          kernelProduct G (fullPair G A (k * n - s)) (fullPair G N s) x y v :=
      funext fun x => funext fun y => funext fun v =>
        sum_kernelProduct_fullKernel _ C₀ (fun q => (mul_assoc _ _ _).trans (hC₀ q)) x y v
    rw [seamTerm_eq hA hN, hshort, (configurationIntegral_weightedSum (G := G)
      (Finset.range (k * n + 1)) C₀ _ fun s h => (had s h).2.1).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s h => ?_
    rw [(had s h).2.2]
    simp only [hE, show (fullPair G A (k * n - s)).1 = k * n - s from rfl]
    linear_combination (C * C₀ s * configurationIntegral P.orientation G.seamOrientation
      (kernelProduct G (fullPair G A (k * n - s)) (fullPair G N s))) *
      signParity_mul_self ((p : ℤ) * ((k * n - s : ℕ) : ℤ) + shiftExponentA n r p s)

/-- **A pair of the seam taken out of a term**, the field on the second piece meeting `χ`. -/
theorem exists_slotTerm_right (hn : n ≠ 0) (hmove : MovesToFront f₁)
    (hp : p ≤ n) (β : formsOn P₁ (range G.seam₁) p) (r : Fin (k + 1)) (i : Fin (k + 1) → ι)
    {K₁ K₂ : ℕ} {e₁ e₂ : ℤ}
    (A : Bool → ∀ D, (Fin (k + 1) → G.S) → PowerVector n (k + 1) [⋀^Fin D]→L[ℝ] ℝ)
    (hA : ∀ q, IsSeamKernelB G f₁ a i q K₁ e₁ (fullKernelB G A q))
    (M : Bool → ∀ D, (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (hM : ∀ q, IsSeamKernelA G f₂ b (fun j => i (r.succAbove j)) q K₂ e₂ (fullKernelA G M q))
    (hcross : ∀ (u v : Bool) (D D' : ℕ), IsConfigurationIntegrable P.orientation G.seamOrientation
      (slotIntegrand (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1) (A v D') r
        fun y => [⟨D, M u D y⟩])) :
    ∃ (w : (Fin (k + 1) → Fin (n + 1)) → ℂ)
      (μc : (Fin (k + 1) → Fin (n + 1)) → SeamKernel G (k + 1)),
      (∀ q, IsBlockHomogeneous G (μc q) fun j => (q j : ℕ)) ∧
      (∀ q (α : ∀ j, formsOn P₂ (range G.seam₂) (n - (q j : ℕ))),
        IsConfigurationIntegrable P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1) j y) (μc q)) ∧
        w q * configurationIntegral P.orientation G.seamOrientation
          (kernelIntegrand G (fun y => List.ofFn fun j =>
            seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1) j y) (μc q)) =
          signParity (1 + ((n : ℤ) - 1 - p) * laterParity r q) * Complex.I *
            ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
              (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α r).1)
              (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1)) : ℝ) : ℂ) *
            (PowerSeries.coeff K₂ (f₂ (List.ofFn (fun j => seamVariableA G (i (r.succAbove j))
              (α (r.succAbove j))) ++ b))).coeff e₂) ∧
      IsConfigurationIntegrable P.orientation G.seamOrientation (fun x y v =>
        ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (fullKernelB G A q) (μc q) x y v) ∧
      configurationIntegral P.orientation G.seamOrientation (fun x y v =>
        ∑ q, contractionSign n q ((c₁.gaugeData.variables ι).listDegree a) *
          interleavingSign n q * w q * kernelProduct G (fullKernelB G A q) (μc q) x y v) =
        signParity (n + ((n : ℤ) - 1 - p) * (c₁.gaugeData.variables ι).listDegree a) * Complex.I *
          seamTerm G f₁ f₂ (seamVariableB G (i r) β :: a) b (fun j => i (r.succAbove j))
            K₁ K₂ e₁ e₂ := by
  classical
  set χ := Manifold.pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 with hχdef
  set π : ℤ := (n : ℤ) - 1 - p
  set d := (c₁.gaugeData.variables ι).listDegree a
  set κ := fullKernelB G A
  set μ := fullKernelA G M
  -- the whole forms of the shorter term
  obtain ⟨N, hN, hadj⟩ := exists_shiftedKernelB hmove r A hA hp β
  -- the kernels of the longer term
  have hzero : ∀ q : Fin (k + 1) → Fin (n + 1),
      ∃ μ₀ : SeamKernel G (k + 1), IsBlockHomogeneous G μ₀ (fun j => (q j : ℕ)) ∧
        (∀ fs, kernelIntegrand G fs μ₀ = fun _ _ _ => 0) ∧
        ∀ m x y v, kernelProduct G m μ₀ x y v = 0 := by
    intro q
    obtain ⟨μ₀, h0, h1, h2⟩ := exists_kernel_sum (G := G) (deg := fun j => (q j : ℕ))
      (∅ : Finset Unit) (fun _ => 0) (fun _ => κ q) (by simp)
    exact ⟨μ₀, h0, fun fs => by simpa using h1 fs, fun m x y v => by simpa using (h2 m x y v).2⟩
  choose zero hzh hzfs hzP using hzero
  set S : (Fin (k + 1) → Fin (n + 1)) → ℕ := fun q =>
    (n - (q r : ℕ)) * (∑ j : Fin k, if r ≤ j.castSucc then n - (q j.succ : ℕ) else 0) +
      n * (μ (fun j => q (r.succAbove j))).1 + k * n + r.1 * n
  refine ⟨fun q => if (q r : ℕ) = p then
      signParity (1 + π * laterParity r q + (S q : ℤ)) * Complex.I else 0,
    fun q => if (q r : ℕ) = p then slotKernel χ (μ fun j => q (r.succAbove j)) r else zero q,
    fun q => ?_, fun q α => ?_, ?_⟩
  · dsimp only
    split_ifs with hq
    · exact isBlockHomogeneous_slotKernel χ (hM _).1 hq
    · exact hzh q
  · by_cases hq : (q r : ℕ) = p
    · simp only [if_pos hq]
      obtain ⟨h1, h2⟩ := configurationIntegral_slotKernel hn r
        (fun j => Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α j).1)
        ((α r).2.1.pullback G.seam₂_spec.1) (β.2.1.pullback G.seam₁_spec.1)
        (show n - (q r : ℕ) + p = n by omega)
        (((hM fun j => q (r.succAbove j)).2 fun j => α (r.succAbove j)).1)
      refine ⟨h1, ?_⟩
      rw [h2, ((hM fun j => q (r.succAbove j)).2 fun j => α (r.succAbove j)).2,
        show ((-1 : ℂ) ^ S q) = signParity (S q) from (signParity_natCast _).symm, signParity_add]
      linear_combination (signParity (1 + π * laterParity r q) * Complex.I *
        ((Manifold.integral (𝓡 n) G.seamOrientation (Manifold.wedgeForms
          (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α r).1) χ) : ℝ) : ℂ) *
        configurationIntegral P.orientation G.seamOrientation (kernelIntegrand G
          (fun y => List.ofFn fun j => seamFactor G
            (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ (α (r.succAbove j)).1) j y)
          (μ fun j => q (r.succAbove j)))) * signParity_mul_self (S q : ℤ)
    · simp only [if_neg hq, hzfs, zero_mul]
      refine ⟨⟨fun _ _ _ _ _ => ⟨0, fun _ => by simp⟩, fun c ch => ?_⟩, ?_⟩
      · rw [show configurationIntegrand P.orientation G.seamOrientation _ c ch = 0 from
          funext fun u => by simp [configurationIntegrand]]
        exact MeasureTheory.integrableOn_zero
      · have := Nat.le_of_lt_succ (q r).2
        rw [Manifold.integral, dif_neg (by rw [finrank_euclideanSpace_fin]; omega)]
        simp
  · set C : ℂ := signParity (n + π * d) * Complex.I
    obtain ⟨C₀, hC₀⟩ := exists_contractionSign_mul_degreePairSign n k (π + d)
    simp only [degreePairSign_eq] at hC₀
    set E : ℕ → ℂ := fun s => C * signParity ((p : ℤ) * ((k * n - s : ℕ) : ℤ) +
      ((k * n - s : ℕ) : ℤ) * s + shiftExponentB n r p s) * C₀ (k * n - s) with hE
    set Z : (Fin (k + 1) → Fin (n + 1)) → ℂ := fun q =>
      contractionSign n q d * interleavingSign n q *
        (signParity (1 + π * laterParity r q + (S q : ℤ)) * Complex.I) *
        signParity (((κ q).1 : ℤ) * ((p : ℤ) + (μ fun j => q (r.succAbove j)).1)) with hZ
    have hle : ∀ (q : Fin (k + 1) → Fin (n + 1)) j, (q j : ℕ) ≤ n :=
      fun q j => Nat.le_of_lt_succ (q j).2
    have hzC : ∀ q : Fin (k + 1) → Fin (n + 1), (q r : ℕ) = p → Z q *
        realSign (pairExponent n true fun j => n - (q (r.succAbove j) : ℕ)) *
        realSign (pairExponent n false fun j => (q j : ℕ)) =
        E (∑ j, (n - (q (r.succAbove j) : ℕ))) := by
      intro q hq
      have hc : contractionSign n (fun j => q (r.succAbove j)) (π + d) =
          contractionSign n (fun j => q (r.succAbove j)) d *
            signParity ((∑ j : Fin k, seamParity n (q (r.succAbove j))) * π) := by
        show signParity _ = signParity _ * signParity _
        rw [← signParity_add]
        refine signParity_congr ?_
        simp only [seamParity]
        push_cast
        ring
      have key : signParity (seamParity n (q r) * (1 + (q r : ℕ)) +
            seamParity n (q r) * (∑ j : Fin k, seamParity n (q (r.succAbove j))) +
            seamParity n (q r) * d +
            (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ℤ) - (q (r.succAbove j) : ℕ)) *
              (q r : ℕ) +
            ((n : ℤ) - (q r : ℕ)) *
              ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0) *
          signParity (1 + π * laterParity r q + (S q : ℤ)) *
          signParity (((κ q).1 : ℤ) * ((p : ℤ) + (μ fun j => q (r.succAbove j)).1) +
            ((p : ℤ) * (μ fun j => q (r.succAbove j)).1 +
            ((μ fun j => q (r.succAbove j)).1 : ℤ) *
              (∑ j : Fin k, ((n : ℤ) - (q (r.succAbove j) : ℕ)))) +
            ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
              ((q (r.succAbove j) : ℕ) : ℤ) else 0) +
            laterParity r q * seamParity n (q r))) =
          signParity (n + π * d) *
            signParity ((∑ j : Fin k, seamParity n (q (r.succAbove j))) * π) := by
          rw [← signParity_add, ← signParity_add, ← signParity_add]
          refine signParity_congr ?_
          have hqr : ((q r : ℕ) : ZMod 2) = (p : ZMod 2) := by rw [hq]
          have hN := congrArg (Nat.cast : ℕ → ZMod 2) (sum_ite_le_castSucc r)
          simp only [S, π, κ, μ, fullKernelA, fullKernelB, blockKernel, seamParity, laterParity,  Fin.sum_univ_succAbove _ r,
            sum_ite_succ_eq_sum_succAbove r (fun j => n - (q j : ℕ))]
          push_cast [apply_ite (Nat.cast : ℕ → ℤ), apply_ite (Int.cast : ℤ → ZMod 2),
            apply_ite (Nat.cast : ℕ → ZMod 2), Nat.cast_sub (Nat.le_of_lt_succ (q r).2),
            Nat.cast_sub (Nat.le_of_lt_succ (q (r.succAbove _)).2)] at hN ⊢
          rw [hqr]
          have hD : (∑ j : Fin k, ((n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2))) =
              (∑ j : Fin k, if r ≤ j.castSucc then (0 : ZMod 2) else
                (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) +
              ∑ j : Fin k, if r ≤ j.castSucc then
                (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2) else 0 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          have hT : (∑ j : Fin k, if r ≤ j.castSucc then
                (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) =
              (n : ZMod 2) * (∑ j : Fin k, if r ≤ j.castSucc then 1 else 0) -
              ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ZMod 2) else 0 := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
          rw [hD, hT, ← hN]
          generalize (∑ j : Fin k, ((q (r.succAbove j) : ℕ) : ZMod 2)) = D
          generalize (∑ j : Fin k, if r ≤ j.castSucc then (0 : ZMod 2) else
            (n : ZMod 2) - ((q (r.succAbove j) : ℕ) : ZMod 2)) = L₁
          generalize (∑ j : Fin k, if r ≤ j.castSucc then (1 : ZMod 2) else 0) = N₂
          generalize (∑ j : Fin k, if r ≤ j.castSucc then
            ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) = Q₂
          generalize (∑ j : Fin k, if r ≤ j.castSucc then
            (n : ZMod 2) + 1 + ((q (r.succAbove j) : ℕ) : ZMod 2) else 0) = B₂
          generalize (∑ j : Fin k, ((n : ZMod 2) + 1 + ((q (r.succAbove j) : ℕ) : ZMod 2))) = B
          generalize ((d : ℤ) : ZMod 2) = d'
          generalize ((r : ℕ) : ZMod 2) = r'
          generalize (n : ZMod 2) = n'
          generalize (p : ZMod 2) = p'
          revert D L₁ N₂ Q₂ B₂ B d' r' n' p'
          decide
      have hz := pairExponentB_succAbove r q hq
      have hD : k * n - ∑ j, (n - (q (r.succAbove j) : ℕ)) = ∑ j, (q (r.succAbove j) : ℕ) := by
        have h : (∑ j, (n - (q (r.succAbove j) : ℕ))) + ∑ j, (q (r.succAbove j) : ℕ) = k * n := by
          rw [← Finset.sum_add_distrib]
          simp [Nat.sub_add_cancel (hle q _)]
        omega
      have hs : ((∑ j, (n - (q (r.succAbove j) : ℕ)) : ℕ) : ℤ) =
          ∑ j : Fin k, ((n : ℤ) - (q (r.succAbove j) : ℕ)) := by
        push_cast [Nat.cast_sub (hle q _)]
        rfl
      rw [signParity_add (((κ q).1 : ℤ) * _ + _), signParity_add (((κ q).1 : ℤ) * _)] at key
      simp only [hE, hZ, C, ofReal_realSign, hD]
      rw [contractionSign_insertNth r q, signParity_add _ (shiftExponentB n r p _),
        ← hC₀ fun j => q (r.succAbove j), hc, hs]
      set s₁ := signParity ((∑ j : Fin k, seamParity n (q (r.succAbove j))) * π)
      set s₂ := signParity (seamParity n (q r) * (1 + (q r : ℕ)) +
        seamParity n (q r) * (∑ j : Fin k, seamParity n (q (r.succAbove j))) +
        seamParity n (q r) * d +
        (∑ j : Fin k, if r ≤ j.castSucc then 0 else (n : ℤ) - (q (r.succAbove j) : ℕ)) *
          (q r : ℕ) +
        ((n : ℤ) - (q r : ℕ)) *
          ∑ j : Fin k, if r ≤ j.castSucc then ((q (r.succAbove j) : ℕ) : ℤ) else 0)
      set s₃ := signParity (1 + π * laterParity r q + (S q : ℤ))
      set t := signParity (((κ q).1 : ℤ) * ((p : ℤ) + (μ fun j => q (r.succAbove j)).1))
      set z := signParity ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
        ((q (r.succAbove j) : ℕ) : ℤ) else 0) + laterParity r q * seamParity n (q r))
      set e := signParity ((p : ℤ) * (μ fun j => q (r.succAbove j)).1 +
        ((μ fun j => q (r.succAbove j)).1 : ℤ) *
          (∑ j : Fin k, ((n : ℤ) - (q (r.succAbove j) : ℕ))))
      have he : e * e = 1 := signParity_mul_self _
      set X := contractionSign n (fun j => q (r.succAbove j)) d *
        interleavingSign n (fun j => q (r.succAbove j)) * Complex.I *
        signParity (pairExponent n true fun j => n - (q (r.succAbove j) : ℕ))
      set Q := signParity (pairExponent n false fun j => (q (r.succAbove j) : ℕ))
      set K := signParity (shiftExponentB n r p (∑ j, (n - (q (r.succAbove j) : ℕ))))
      show _ = signParity (n + π * d) * Complex.I * (e * K) * _
      linear_combination (X * e * K * Q) * key - (X * s₂ * s₃ * t * z) * (K * Q) * he +
        (X * s₂ * s₃ * t * z) * hz -
        (X * s₂ * s₃ * t * signParity (pairExponent n false fun j => (q j : ℕ))) *
          signParity_mul_self ((p : ℤ) * (∑ j : Fin k, if r ≤ j.castSucc then
            ((q (r.succAbove j) : ℕ) : ℤ) else 0) + laterParity r q * seamParity n (q r))
    have hrev : ∀ j : Fin (n + 1), n - ((Fin.rev j : Fin (n + 1)) : ℕ) = (j : ℕ) := fun j => by
      rw [Fin.val_rev]
      omega
    have hrev' : ∀ j : Fin (n + 1), ((Fin.rev j : Fin (n + 1)) : ℕ) = n - (j : ℕ) := fun j => by
      rw [Fin.val_rev]
      omega
    have hpt : (fun (x : Fin 0 → P.M) y v => ∑ q, contractionSign n q d * interleavingSign n q *
        (if (q r : ℕ) = p then signParity (1 + π * laterParity r q + (S q : ℤ)) *
          Complex.I else 0) *
        kernelProduct G (κ q) (if (q r : ℕ) = p then slotKernel χ (μ fun j => q (r.succAbove j)) r
          else zero q) x y v) = fun x y v => ∑ s ∈ Finset.range (k * n + 1), E s *
        kernelProduct G (slotKernel χ (fullPair G M (k * n - s)) r) (fullPair G A (n - p + s))
          x y v := by
      funext x y v
      rw [← sum_kernelProduct_slotKernel χ r (fun q => Z fun j => Fin.rev (q j))
        (fun q => realSign (pairExponent n true fun j => n -
          ((Fin.rev (q (r.succAbove j)) : Fin (n + 1)) : ℕ)))
        (fun q => realSign (pairExponent n false fun j => ((Fin.rev (q j) : Fin (n + 1)) : ℕ)))
        E (fun q hq => by
          have h := hzC (fun j => Fin.rev (q j)) (by simp only [hrev']; omega)
          simpa only [hrev] using h)]
      refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin (k + 1) => Fin.revPerm) _ _
        fun q => ?_
      show _ = if ((Fin.rev (q r) : Fin (n + 1)) : ℕ) + p = n then _ else 0
      by_cases hq : (q r : ℕ) = p
      swap
      · rw [if_neg hq, if_neg hq, if_neg (by simp only [hrev']; have := hle q r; omega)]
        simp
      rw [if_pos hq, if_pos hq, if_pos (by simp only [hrev']; have := hle q r; omega)]
      simp only [Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply, Fin.rev_rev, hZ]
      simp only [hrev', fun j => Nat.sub_sub_self (hle q j), μ, κ, fullKernelA, fullKernelB]
      rw [kernelProduct_swap (slotKernel χ _ r), ← signParity_natCast]
      generalize blockKernel G M _ _ = X
      generalize blockKernel G A _ _ = Y
      rw [show (((slotKernel χ X r).1 * Y.1 : ℕ) : ℤ) = (Y.1 : ℤ) * ((p : ℤ) + X.1) by
        simp only [slotKernel]
        push_cast
        ring]
      ring
    have hs : ∀ s ∈ Finset.range (k * n + 1), k * n - s + s = k * n := fun s h => by
      rw [Finset.mem_range] at h
      omega
    have had := fun s h => hadj s (fullPair G M (k * n - s)) (hs s h) fun a' ha m hm => by
      rcases List.mem_pair.1 ha with rfl | rfl <;> rcases List.mem_pair.1 hm with rfl | rfl <;>
        exact hcross _ _ _ _
    obtain ⟨hI, hV⟩ := configurationIntegral_weightedSum (G := G) (Finset.range (k * n + 1)) E
      (fun s => kernelProduct G (slotKernel χ (fullPair G M (k * n - s)) r)
        (fullPair G A (n - p + s))) fun s h => (had s h).1
    refine ⟨hpt ▸ hI, (congrArg _ hpt).trans (hV.trans ?_)⟩
    have hdeg : (c₁.gaugeData.variables ι).listDegree (seamVariableB G (i r) β :: a) = π + d := by
      show compositeDegree n false 1 - (p : ℤ) + d = π + d
      simp [compositeDegree, π]
    have hshort : signedKernelSum G (π + d) (fullKernelB G N) (fullKernelA G M) = fun x y v =>
        ∑ t ∈ Finset.range (k * n + 1), C₀ t *
          kernelProduct G (fullPair G N (k * n - t)) (fullPair G M t) x y v :=
      funext fun x => funext fun y => funext fun v =>
        sum_kernelProduct_fullKernel _ C₀ (fun q => (mul_assoc _ _ _).trans (hC₀ q)) x y v
    have hmem : ∀ t ∈ Finset.range (k * n + 1), k * n - t ∈ Finset.range (k * n + 1) :=
      fun t _ => Finset.mem_range.2 (by omega)
    have hback : ∀ t ∈ Finset.range (k * n + 1), k * n - (k * n - t) = t := fun t h => by
      rw [Finset.mem_range] at h
      omega
    rw [seamTerm_eq hN hM, hdeg, hshort, (configurationIntegral_weightedSum (G := G)
      (Finset.range (k * n + 1)) C₀ _ fun t h => by
        have h2 := (had _ (hmem t h)).2.1
        rwa [hback t h] at h2).2, Finset.mul_sum]
    refine Finset.sum_nbij' (fun s => k * n - s) (fun t => k * n - t) hmem hmem hback hback
      fun s h => ?_
    rw [hback s h, (had s h).2.2]
    simp only [hE, show (fullPair G M (k * n - s)).1 = k * n - s from rfl]
    linear_combination (C * C₀ (k * n - s) * configurationIntegral P.orientation G.seamOrientation
      (kernelProduct G (fullPair G N s) (fullPair G M (k * n - s)))) *
      signParity_mul_self ((p : ℤ) * ((k * n - s : ℕ) : ℤ) + ((k * n - s : ℕ) : ℤ) * s +
        shiftExponentB n r p s)

end QuantisationTheory.BVBFV

end
