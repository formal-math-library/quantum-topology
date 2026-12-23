/-
Spheres of representations with diagonal twists in rank at least three.
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.ShortLog
import Canon.Lemmas.Supplements.PrequantumIntegrality.TwistedSphere
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Integrality

/-!
# Spheres of representations in rank at least three

The spheres of diagonal twists of `FurtherNotions.PrequantumIntegrality.twistTuple` have reducible
points for some numbers `d`.  In rank at least three another choice of the first twist and of the
logarithm of the cyclic permutation leaves the two poles as the only ones.

## Main results

* `Supplements.PrequantumIntegrality.isIrreducible_twisted`: the other points are irreducible.
* `Supplements.PrequantumIntegrality.exists_mul_eq_of_three_le`: the areas of the spheres.
-/

open FurtherTheory.Faithful FlatConnection Matrix QuantumRep.SUn Set
open FurtherNotions.PrequantumIntegrality
open scoped commutatorElement ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {g n : ℕ} [NeZero n]

/-- A function that is invariant under the rotation of the indices is constant. -/
theorem eq_of_add_one {α : Type*} {f : Fin n → α} (hf : ∀ j, f (j + 1) = f j) (i j : Fin n) :
    f i = f j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h : ∀ j, f j = f 0 := Fin.induction rfl fun j hj => by
    rw [← hj, ← hf j.castSucc, Fin.coeSucc_eq_succ]
  rw [h i, h j]

/-- A matrix that is invariant under the rotation of the indices, before and after the conjugation
by a diagonal matrix `u` with the entries `u 0, u 1, 1, …, 1`, is diagonal for general `u 1`. -/
theorem eq_zero_of_rotation (hn : 3 ≤ n) {u : Fin n → ℂ} (hu : ∀ j, u j ≠ 0)
    (hu1 : ∀ j, j ≠ 0 → j ≠ 1 → u j = 1) (hw : u 1 ^ 2 ≠ 1) (hw' : u 1 ^ n ≠ 1)
    {B : Matrix (Fin n) (Fin n) ℂ} (h1 : ∀ i j, B (i + 1) (j + 1) = B i j)
    (h2 : ∀ i j, u (i + 1) * B (i + 1) (j + 1) * (u (j + 1))⁻¹ = u i * B i j * (u j)⁻¹)
    {i j : Fin n} (hij : i ≠ j) : B i j = 0 := by
  by_contra h0
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by abel⟩
  have hk : k ≠ 0 := fun hk => hij (by rw [hk, add_zero])
  have h3 : ∀ l, B l (l + k) ≠ 0 := fun l => by
    rwa [eq_of_add_one (f := fun l => B l (l + k)) (fun l => by rw [add_right_comm, h1]) l i]
  -- the quotients of the entries of `u` at this distance are equal
  obtain ⟨r, hr⟩ : ∃ r, ∀ l, u l = r * u (l + k) := by
    refine ⟨u 0 * (u (0 + k))⁻¹, fun l => ?_⟩
    rw [eq_of_add_one (f := fun l => u l * (u (l + k))⁻¹) (fun l => ?_) 0 l,
      inv_mul_cancel_right₀ (hu _)]
    have h4 := h2 l (l + k)
    rw [h1, add_right_comm, mul_right_comm, mul_right_comm (u l)] at h4
    exact mul_right_cancel₀ (h3 l) h4
  have hrn : r ^ n = 1 := by
    have h4 : ∏ l, u l = r ^ n * ∏ l, u l := by
      conv_lhs => rw [Finset.prod_congr rfl fun l _ => hr l]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact congrArg _ (Equiv.prod_comp (Equiv.addRight k) u)
    exact (mul_eq_right₀ (Finset.prod_ne_zero_iff.2 fun l _ => hu l)).1 h4.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e2 : u (1 + 1) = 1 := hu1 _
    (by simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]) (by simp)
  have e3 := hr 1
  by_cases hk1 : (1 : Fin (m + 3)) + k = 0
  · have e4 := hr (1 + 1)
    rw [add_assoc, hk1, add_zero, e2] at e4
    have e5 := congrArg (· ^ (m + 3)) e4
    exact hw' (by simpa [mul_pow, hrn] using e5.symm)
  by_cases hk2 : (1 : Fin (m + 3)) - k = 0
  · rw [← sub_eq_zero.1 hk2, e2, mul_one] at e3
    exact hw' (by rw [e3, hrn])
  · have e4 := hr (1 - k)
    rw [sub_add_cancel, hu1 _ hk2 (by simpa using hk)] at e4
    rw [hu1 _ hk1 (by simpa using hk), mul_one] at e3
    exact hw (by rw [sq, e4]; nth_rewrite 1 [e3]; rfl)

/-- The entries of the conjugate by a diagonal matrix. -/
theorem suAd_torusVec_apply (x : Fin n → ℝ) (B : suAlgebra n) (i j : Fin n) :
    (suAd n (suExp (torusVec x)) B).1 i j = Complex.exp ((2 * Real.pi * x i : ℝ) * Complex.I) *
      B.1 i j * (Complex.exp ((2 * Real.pi * x j : ℝ) * Complex.I))⁻¹ := by
  rw [coe_suAd, coe_suExp_torusVec, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, mul_right_comm, mul_right_comm _ (B.1 i j), Pi.star_apply, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The diagonal element that makes the twists general. -/
def offset (n : ℕ) [NeZero n] : suAlgebra n := torusVec (Pi.single 1 (1 / (2 * n) : ℝ))

/-- **The twisted representations between the poles are irreducible.** -/
theorem isIrreducible_twisted (hg : 2 ≤ g) (hn : 3 ≤ n) {Z : suAlgebra n}
    (hZ : ∀ q ∈ Ioc (0 : ℝ) 1, ∀ B : suAlgebra n, suAd n (suExp (q • Z)) B = B →
      ∀ i j, B.1 (i + 1) (j + 1) = B.1 i j) (A : suAlgebra n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (t : ℝ) : IsIrreducible (twisted (fun s => twistTuple g A Z (offset n) 0 (s, 1))
      (Pi.single ⟨0, by omega⟩ 1) (torusVec (Pi.single 0 (1 : ℝ))) (s, t)) := by
  refine (isIrreducible_iff (NeZero.pos n) _).2 fun B hB => ?_
  -- the diagonal matrix of the twist
  let y : Fin n → ℝ := t • Pi.single 0 (1 : ℝ) + Pi.single 1 (1 / (2 * n) : ℝ)
  have hy : suExp (t • torusVec (Pi.single 0 (1 : ℝ))) * suExp (offset n) = suExp (torusVec y) := by
    rw [← map_smul, offset, ← suExp_add (commute_torusVec _ _), ← map_add]
  have hq0 : step 0 s ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.pos_of_pos (by simpa using hs.1), Real.smoothTransition.le_one _⟩
  have hq2 : 1 - step 2 s ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by push_cast; linarith [hs.2])),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have h1 : suAd n (suExp (torusVec y) * suExp (step 0 s • Z) * (suExp (torusVec y))⁻¹) B = B := by
    have h2 := hB (⟨0, by omega⟩, 1)
    simp only [twisted, twistTuple, Pi.single_eq_same, one_mul, one_smul, if_pos, cons_val_one,
      cons_val_fin_one] at h2
    rwa [← hy, _root_.mul_inv_rev, ← mul_assoc, mul_assoc (suExp (t • _)),
      mul_assoc (suExp (t • _))]
  have h2 : suAd n (suExp ((1 - step 2 s) • Z)) B = B := by
    have h2 := hB (⟨1, hg⟩, 1)
    rw [twisted_of_eq_zero (Pi.single_eq_of_ne (by simp) _)] at h2
    exact h2
  -- the matrix before and after the conjugation by the twist
  have h3 : suAd n (suExp (step 0 s • Z)) (suAd n (suExp (torusVec (-y))) B) =
      suAd n (suExp (torusVec (-y))) B := by
    have h3 := congrArg (suAd n (suExp (torusVec y))⁻¹) h1
    rwa [← Module.End.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      map_mul, Module.End.mul_apply, ← suExp_neg, ← map_neg] at h3
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  have h10 : (1 : Fin n) ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
  have hy1 : y 1 = 1 / (2 * n) := by simp [y, h10]
  have h4 : ∀ {i j}, i ≠ j → B.1 i j = 0 := fun {i j} hij =>
    eq_zero_of_rotation hn (u := fun j => Complex.exp ((2 * Real.pi * (-y) j : ℝ) * Complex.I))
      (fun j => Complex.exp_ne_zero _) (fun j h0 h1 => by simp [y, h0, h1])
      (fun h => by
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
        obtain ⟨m, hm⟩ := h
        have h5 : (n : ℝ) * m = -1 := by
          have h6 : 2 * (2 * Real.pi * (-y) 1) = m * (2 * Real.pi) := by
            refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
            push_cast at hm ⊢
            linear_combination hm
          rw [Pi.neg_apply, hy1] at h6
          field_simp at h6
          linarith
        have h6 : (n : ℤ) ∣ 1 := ⟨-m, by
          have h7 : (n : ℤ) * m = -1 := by exact_mod_cast h5
          linarith⟩
        have h7 := Int.le_of_dvd one_pos h6
        omega)
      (fun h => by
        rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
        obtain ⟨m, hm⟩ := h
        have h6 : n * (2 * Real.pi * (-y) 1) = m * (2 * Real.pi) := by
          refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
          push_cast at hm ⊢
          linear_combination hm
        rw [Pi.neg_apply, hy1] at h6
        field_simp at h6
        have h7 : -1 = 2 * m := by exact_mod_cast h6
        omega)
      (hZ _ hq2 B h2) (fun i j => by
        rw [← suAd_torusVec_apply, ← suAd_torusVec_apply]
        exact hZ _ hq0 _ h3 i j) hij
  have h5 : ∀ i, B.1 i i = 0 := fun i => by
    have h6 := B.2.2
    rw [Matrix.trace, Finset.sum_congr rfl fun j _ => eq_of_add_one (f := fun j => B.1.diag j)
      (fun j => hZ _ hq2 B h2 j j) j i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_left (NeZero.ne _)
  exact Subtype.ext (Matrix.ext fun i j => by
    rcases eq_or_ne i j with rfl | hij
    exacts [h5 i, h4 hij])

variable {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] {K : ℝ}
  {Ω : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ]
    TangentSpace (𝓡 (moduliDim g n)) m →L[ℝ] ℝ} {P : Type*} [TopologicalSpace P] [T2Space P]
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) P]
  [IsManifold (𝓡 (moduliDim g n + 1)) ∞ P] [MulAction Circle P] {π : P → irreducibleModuli g n d}
  {θ : Π p : P, TangentSpace (𝓡 (moduliDim g n + 1)) p →L[ℝ] ℝ} {Y : Type*} [TopologicalSpace Y]
  [T2Space Y] [MulAction Circle Y] [ContinuousSMul Circle Y] {ι : P → Y}

/-- The area of one sphere in rank at least three. -/
theorem exists_mul_eq_of_three_le (hA : IsModuliAtlas g n d) (hΩ : IsAtiyahBottForm K Ω)
    (hg : 2 ≤ g) (h : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) (hπ : Function.Surjective π)
    (hc : HasCurvatureForm (𝓡 (moduliDim g n + 1)) θ fun p v w => Ω (π p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) π p w))
    (hY : ∀ (c : Circle) (p : Y), c • p = p → c = 1) (hι : Function.Injective ι)
    (hιs : ∀ (c : Circle) p, ι (c • p) = c • ι p) (hL : HasHorizontalLifts π θ ι) (hn : 3 ≤ n)
    {e : ℤ} (he : (e : ZMod n) = -d) : ∃ m : ℤ, K * e = 2 * n * m := by
  obtain ⟨Z, hZ, hZq⟩ := exists_suAd_shortLog (Equiv.addRight (1 : Fin n))
  set A : suAlgebra n := torusVec ((e : ℝ) • fraction) with hA'
  have hAL : A - suAd n (suExp Z) A = torusVec fun j => ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) := by
    have h1 : (e : ℝ) • fraction - ((e : ℝ) • fraction) ∘ Equiv.addRight (1 : Fin n) =
        (fun j => ((Pi.single (-1) e : Fin n → ℤ) j : ℝ)) - fun _ => (e / n : ℝ) := by
      funext j
      have h2 : ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) = e * (Pi.single (-1) 1 : Fin n → ℝ) j := by
        simp [Pi.single_apply]
      have h3 : (e : ℝ) * fraction j - e * fraction (j + 1) =
          ((Pi.single (-1) e : Fin n → ℤ) j : ℝ) - e / n := by
        rw [← mul_sub, fraction_sub_fraction, h2]
        ring
      exact h3
    rw [hA', hZ, ← map_sub, h1, map_sub, torusVec_const, sub_zero]
  have hAZ : Commute A.1 (suAd n (suExp Z) A).1 := by
    rw [hZ]
    exact commute_torusVec _ _
  have hXL : ∀ x, Commute (torusVec x).1 (A - suAd n (suExp Z) A).1 := fun x => by
    rw [hAL]
    exact commute_torusVec _ _
  have hs0 : ∀ i : ℕ, ∀ s ≤ 0, step i s = 0 := fun i s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hs1 : ∀ i : ℕ, i ≤ 2 → ∀ s, 1 ≤ s → step i s = 1 := fun i hi s hs => by
    have h : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hX := suExp_torusVec_intCast (Pi.single 0 1 : Fin n → ℤ)
  have hX' : (fun j => ((Pi.single 0 1 : Fin n → ℤ) j : ℝ)) = Pi.single 0 (1 : ℝ) := by
    funext j
    simp [Pi.single_apply]
  rw [hX'] at hX
  obtain ⟨m, hm⟩ := exists_int_of_twisted hA hΩ (by omega) h hπ hc hY hι hιs hL
    (p := fun s => twistTuple g A Z (offset n) 0 (s, 1)) (X := torusVec (Pi.single 0 (1 : ℝ)))
    (fun x => (contDiff_twistTuple x).comp (contDiff_id.prodMk contDiff_const))
    (fun s => (lift_twistTuple hg hAZ (hXL _) (s, 1)).trans (by
      rw [hAL, suExp_torusVec_intCast, Finset.sum_pi_single']
      simp [he])) (contDiff_step 1) (fun s hs => by rw [hs0 1 s hs, hs0 1 0 le_rfl])
    (fun s hs => by rw [hs1 1 one_le_two s hs, hs1 1 one_le_two 1 le_rfl])
    (fun s => commutator_twistTuple rfl hAZ (hXL _) (s, 1)) (hXL _) (coe_torusVec _)
    (by rw [hX]; exact Subtype.prop _)
    (fun s hs k => by
      fin_cases k <;> simp [twistTuple, hs0 _ s hs, suExp_zero])
    (fun s hs x hx => by
      have hx0 : x.1.val ≠ 0 := fun h0 => hx (Fin.ext h0)
      obtain ⟨i, k⟩ := x
      simp only [twistTuple, if_neg hx0, hs1 _ one_le_two s hs, hs1 _ le_rfl s hs]
      split_ifs <;> fin_cases k <;> simp [suExp_zero])
    fun s hs t => isIrreducible_twisted hg hn hZq A hs t
  refine ⟨-m, ?_⟩
  have h10 : (-1 : Fin n) ≠ 0 := fun h1 => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp at h1
  have hf : suForm n (A - suAd n (suExp Z) A) (torusVec (Pi.single 0 (1 : ℝ))) =
      -(4 * Real.pi ^ 2 * e / n) := by
    rw [hAL, suForm_torusVec, Finset.sum_eq_zero fun j _ => ?_, ← Int.cast_sum,
      Finset.sum_pi_single', Finset.sum_pi_single', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _)]
    · ring
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [h10.symm]
      · simp [hj]
  rw [hf, step_one one_le_two, step_zero] at hm
  have hn' : (n : ℝ) ≠ 0 := NeZero.ne _
  field_simp at hm
  push_cast
  linarith

end Supplements.PrequantumIntegrality
