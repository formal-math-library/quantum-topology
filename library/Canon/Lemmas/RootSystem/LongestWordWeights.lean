/-
The longest element of the Weyl group of a Cartan datum on the weight lattice.
-/
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The longest element of the Weyl group on the weight lattice

A word in the index set of a Cartan datum acts on the weight lattice by the composite of the
simple reflections of its letters (`CartanDatum.weightWord`), compatibly with its action
`CartanDatum.wordProd` on the root lattice.  For a longest reduced word `w`:

* `CartanDatum.IsLongestWord.exists_wordProd_single_eq`: `w` sends every simple root to the
  opposite of a simple root;
* `CartanDatum.IsLongestWord.wordProd_twoRho`: `w` sends the sum of the positive roots to its
  opposite;
* `CartanDatum.IsLongestWord.scaledWeightForm_rho_weightWord`: `(2ρ, w x) = -(2ρ, x)` for every
  weight `x`;
* `CartanDatum.IsLongestWord.exists_weightWord_toWeight`: `w` sends the nonnegative combinations
  of simple roots to nonpositive ones.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The element `s_{i_1} ⋯ s_{i_r}` of the Weyl group spelled by the word `[i_1, …, i_r]`,
acting on the weight lattice: the reflection of the last letter acts first. -/
def weightWord (w : List I) (x : I → ℤ) : I → ℤ :=
  w.foldr (fun i y => C.simpleReflection i y) x

/-- The empty word acts by the identity. -/
theorem weightWord_nil (x : I → ℤ) : C.weightWord [] x = x :=
  rfl

/-- The action of a word with one more letter in front. -/
theorem weightWord_cons (i : I) (w : List I) (x : I → ℤ) :
    C.weightWord (i :: w) x = C.simpleReflection i (C.weightWord w x) :=
  rfl

/-- The action of a concatenation of two words. -/
theorem weightWord_append (u v : List I) (x : I → ℤ) :
    C.weightWord (u ++ v) x = C.weightWord u (C.weightWord v x) :=
  List.foldr_append

/-- The word read backwards acts by the inverse. -/
theorem weightWord_reverse_weightWord (w : List I) (x : I → ℤ) :
    C.weightWord w.reverse (C.weightWord w x) = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, weightWord_append, weightWord_cons, weightWord_cons, weightWord_nil,
      simpleReflection_simpleReflection_apply, ih]

/-- The word read backwards acts by the inverse, on the other side. -/
theorem weightWord_weightWord_reverse (w : List I) (x : I → ℤ) :
    C.weightWord w (C.weightWord w.reverse x) = x := by
  have h := C.weightWord_reverse_weightWord w.reverse x
  rwa [List.reverse_reverse] at h

/-- A simple reflection of the weight lattice is additive. -/
theorem simpleReflection_sub (i : I) (x y : I → ℤ) :
    C.simpleReflection i (x - y) = C.simpleReflection i x - C.simpleReflection i y := by
  funext j
  simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The action of a word on the weight lattice is additive. -/
theorem weightWord_sub (w : List I) (x y : I → ℤ) :
    C.weightWord w (x - y) = C.weightWord w x - C.weightWord w y := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [weightWord_cons, weightWord_cons, weightWord_cons, ih, simpleReflection_sub]

/-- The action of a word on the weight lattice commutes with sums. -/
theorem weightWord_add (w : List I) (x y : I → ℤ) :
    C.weightWord w (x + y) = C.weightWord w x + C.weightWord w y := by
  have h := C.weightWord_sub w (x + y) y
  rw [add_sub_cancel_right] at h
  rw [h, sub_add_cancel]

variable [Fintype I]

/-- The weight of a reflected element of the root lattice is the reflected weight. -/
theorem toWeight_rootLatticeReflection (i : I) (μ : I →₀ ℤ) :
    C.toWeight (C.rootLatticeReflection i μ) = C.simpleReflection i (C.toWeight μ) := by
  classical
  have h : ((Finsupp.single i (C.simpleCoroot i μ) : I →₀ ℤ) : I → ℤ) =
      C.simpleCoroot i μ • (Pi.single i 1 : I → ℤ) := by
    rw [Finsupp.single_eq_pi_single, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [rootLatticeReflection_apply, Finsupp.coe_sub, toWeight_sub, h, toWeight_smul,
    toWeight_single, simpleReflection, simpleCoroot_eq_sum, toWeight_apply]

/-- The actions of a word on the root lattice and on the weight lattice are compatible. -/
theorem toWeight_wordProd (w : List I) (μ : I →₀ ℤ) :
    C.toWeight (C.wordProd w μ) = C.weightWord w (C.toWeight μ) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, toWeight_rootLatticeReflection, ih,
      weightWord_cons]

/-- The form on the weight lattice is invariant under the action of a word. -/
theorem scaledWeightForm_weightWord [DecidableEq I] (w : List I) (x y : I → ℤ) :
    C.scaledWeightForm (C.weightWord w x) (C.weightWord w y) = C.scaledWeightForm x y := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [weightWord_cons, weightWord_cons, scaledWeightForm_simpleReflection, ih]

omit [Fintype I] in
/-- A longest reduced word sends every simple root to the opposite of a simple root. -/
theorem IsLongestWord.exists_wordProd_single_eq {w : List I} (hw : C.IsLongestWord w) (j : I) :
    ∃ k, C.wordProd w (Finsupp.single j 1) = -Finsupp.single k 1 := by
  classical
  have hrev := IsLongestWord.reverse C hw
  set x : I →₀ ℤ := -C.wordProd w (Finsupp.single j 1) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact neg_nonneg.mpr (IsLongestWord.wordProd_single_nonpos C hw j)
  have hxne : x ≠ 0 := fun h => C.wordProd_single_ne_zero w j (neg_eq_zero.mp h)
  obtain ⟨k, hk⟩ : ∃ k, 0 < x k := by
    by_contra h
    push Not at h
    exact hxne (Finsupp.ext fun k => le_antisymm (h k) (Finsupp.le_def.mp hx0 k))
  set y : I →₀ ℤ := x - Finsupp.single k 1 with hy
  have hy0 : 0 ≤ y := by
    refine Finsupp.le_def.mpr fun l => ?_
    have h1 := Finsupp.le_def.mp hx0 l
    rw [hy, Finsupp.sub_apply]
    by_cases hl : k = l
    · subst hl
      rw [Finsupp.single_eq_same]
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      omega
    · rw [Finsupp.single_eq_of_ne' hl]
      simpa using h1
  have h1 : C.wordProd w.reverse x = -Finsupp.single j 1 := by
    rw [hx, map_neg, C.wordProd_reverse_apply]
  have ha : C.wordProd w.reverse (Finsupp.single k 1) ≤ 0 :=
    IsLongestWord.wordProd_single_nonpos C hrev k
  have hb : C.wordProd w.reverse y ≤ 0 := IsLongestWord.wordProd_nonpos C hrev hy0
  have hsum : C.wordProd w.reverse (Finsupp.single k 1) + C.wordProd w.reverse y =
      -Finsupp.single j 1 := by
    rw [← map_add, hy, add_sub_cancel, h1]
  have hcoord : ∀ l, C.wordProd w.reverse (Finsupp.single k 1) l +
      C.wordProd w.reverse y l = -(Finsupp.single j (1 : ℤ) : I →₀ ℤ) l := fun l => by
    rw [← Finsupp.add_apply, hsum, Finsupp.neg_apply]
  have hal : ∀ l, C.wordProd w.reverse (Finsupp.single k 1) l ≤ 0 := fun l => by
    simpa using Finsupp.le_def.mp ha l
  have hbl : ∀ l, C.wordProd w.reverse y l ≤ 0 := fun l => by
    simpa using Finsupp.le_def.mp hb l
  have haj : C.wordProd w.reverse (Finsupp.single k 1) j ≠ 0 := by
    intro h0
    refine C.wordProd_single_ne_zero w.reverse k (Finsupp.ext fun l => ?_)
    by_cases hl : j = l
    · subst hl
      exact h0
    · have h2 := hcoord l
      rw [Finsupp.single_eq_of_ne' hl] at h2
      have h3 := hal l
      have h4 := hbl l
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  have hy' : C.wordProd w.reverse y = 0 := by
    refine Finsupp.ext fun l => ?_
    have h2 := hcoord l
    have h3 := hal l
    have h4 := hbl l
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hl : j = l
    · subst hl
      rw [Finsupp.single_eq_same] at h2
      omega
    · rw [Finsupp.single_eq_of_ne' hl] at h2
      omega
  have hy00 : y = 0 := C.wordProd_injective w.reverse (hy'.trans (map_zero _).symm)
  refine ⟨k, ?_⟩
  rw [← neg_eq_iff_eq_neg, ← hx]
  exact sub_eq_zero.mp hy00

/-- A longest reduced word sends the sum of the positive roots to its opposite. -/
theorem IsLongestWord.wordProd_twoRho {w : List I} (hw : C.IsLongestWord w) :
    C.wordProd w C.twoRho = -C.twoRho := by
  classical
  have hC := IsLongestWord.isFiniteType C hw
  have hrev := IsLongestWord.reverse C hw
  have key : ∀ j, C.simpleCoroot j (C.wordProd w C.twoRho) = -2 := by
    intro j
    obtain ⟨k, hk⟩ := IsLongestWord.exists_wordProd_single_eq C hrev j
    have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    have hd : (C.d j : ℤ) = C.d k := by
      have h1 := C.latticeForm_wordProd w.reverse (Finsupp.single j 1) (Finsupp.single j 1)
      rw [hk, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, latticeForm_single_single,
        latticeForm_single_single, C.cartan_diag, C.cartan_diag] at h1
      linarith
    have h2 := C.latticeForm_wordProd w.reverse (Finsupp.single j 1) (C.wordProd w C.twoRho)
    rw [C.wordProd_reverse_apply, hk, map_neg, AddMonoidHom.neg_apply, latticeForm_single_left,
      latticeForm_single_left, one_mul, one_mul] at h2
    have h3 : C.simpleCoroot k C.twoRho = 2 := by
      rw [simpleCoroot_eq_sum, ← toWeight_apply, hC.toWeight_twoRho_apply]
    rw [h3, ← hd] at h2
    have h4 : (C.d j : ℤ) * (C.simpleCoroot j (C.wordProd w C.twoRho) + 2) = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · omega
    · omega
  have h4 : C.toWeight (C.wordProd w C.twoRho) = C.toWeight (-C.twoRho : I →₀ ℤ) := by
    funext j
    rw [toWeight_apply, ← simpleCoroot_eq_sum, key j, Finsupp.coe_neg, toWeight_neg,
      Pi.neg_apply, hC.toWeight_twoRho_apply]
  exact DFunLike.coe_injective (hC.toWeight_injective h4)

/-- For a longest reduced word `w` and a weight `x`, `(2ρ, w x) = -(2ρ, x)`. -/
theorem IsLongestWord.scaledWeightForm_rho_weightWord [DecidableEq I] {w : List I}
    (hw : C.IsLongestWord w) (x : I → ℤ) :
    C.scaledWeightForm (2 • C.rho) (C.weightWord w x) = -C.scaledWeightForm (2 • C.rho) x := by
  have hC := IsLongestWord.isFiniteType C hw
  have hrev := IsLongestWord.reverse C hw
  calc C.scaledWeightForm (2 • C.rho) (C.weightWord w x)
      = C.scaledWeightForm (C.weightWord w.reverse (2 • C.rho))
          (C.weightWord w.reverse (C.weightWord w x)) :=
        (C.scaledWeightForm_weightWord w.reverse _ _).symm
    _ = C.scaledWeightForm (C.toWeight (-C.twoRho : I →₀ ℤ)) x := by
        rw [weightWord_reverse_weightWord, ← hC.toWeight_twoRho, ← toWeight_wordProd,
          IsLongestWord.wordProd_twoRho C hrev]
    _ = _ := by
        rw [Finsupp.coe_neg, toWeight_neg, scaledWeightForm_neg_left, hC.toWeight_twoRho]

/-- A longest reduced word sends the weight of a combination of simple roots with coefficients
`≥ 0` to the weight of one with coefficients `≤ 0`. -/
theorem IsLongestWord.exists_weightWord_toWeight {w : List I} (hw : C.IsLongestWord w)
    {β : I → ℤ} (hβ : 0 ≤ β) :
    ∃ γ : I → ℤ, γ ≤ 0 ∧ C.weightWord w (C.toWeight β) = C.toWeight γ := by
  refine ⟨C.wordProd w (Finsupp.equivFunOnFinite.symm β), fun i => ?_, ?_⟩
  · have h := IsLongestWord.wordProd_nonpos C hw (b := Finsupp.equivFunOnFinite.symm β)
      (Finsupp.le_def.mpr fun i => hβ i)
    exact Finsupp.le_def.mp h i
  · rw [toWeight_wordProd]
    rfl

end CartanDatum

end QuantumGroup
