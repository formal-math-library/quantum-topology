import Canon.Lemmas.Soergel.BlockBimodule.Cyclic
import Canon.Lemmas.Soergel.BlockBimodule.SplitFrom
import Canon.Lemmas.Soergel.DirectSum
import Canon.Lemmas.Soergel.Symmetrizer.BfunAdjunction
import Canon.Lemmas.Soergel.TwistedCoordinates

/-!
# The decomposition of `B' ⊗ B_s ⊗ B'` at the last variable of a block

Let `c` be a colouring with intervals as colour classes, let `u = v - 1` and `v` have one colour,
and let `B₂`, `B₁` be the bimodules `R ⊗_{R^P} R` of the colourings split from `v + 1` and from
`v` on.  With `d` the number of earlier variables of the colour of `v`, the bimodule
`B₁ ⊗ B_s ⊗ B₁`, `s` the transposition of `u` and `v`, is, for every monomial `γ` of the basis
for the colouring split from `u` on, the sum of a shift of `B₂` and of `d - 1` shifts of `B₁`
(`Soergel.htpyEquiv_blockSplitting`).

The maps out of the summands send `1 ⊗ 1` to `(1 ⊗ 1) ⊗ γ (1 ⊗ 1)` and to
`(1 ⊗ 1) ⊗ γ u^a ((1 ⊗ 1) v - u (1 ⊗ 1))`; together they are onto, and both sides are free on the
right of the same rank.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type*}

/-- The left action of a polynomial on the first coordinate of the model `Bfun`. -/
theorem lact_Bfun_inl {a b : Fin n} (hab : a ≠ b) (X' : BimoduleComplex k n)
    (f : MvPolynomial (Fin n) k) (x : X'.carrier) :
    lact (Bfun a b X') f (Bfun.inl x) =
      Bfun.inl (lact X' (f - X a * demazure a b f) x) +
        Bfun.inr (lact X' (demazure a b f) x) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h : demazure a b (C r : MvPolynomial (Fin n) k) = 0 :=
      demazure_of_invariant hab (rename_C _ r)
    rw [h, mul_zero, sub_zero, map_zero, lact_C, lact_C, LinearMap.zero_apply, map_zero, add_zero,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, map_add, mul_add,
      show p + q - (X a * demazure a b p + X a * demazure a b q) =
        (p - X a * demazure a b p) + (q - X a * demazure a b q) by ring]
    simp only [map_add, LinearMap.add_apply]
    abel
  | mul_X p j hp =>
    have hD : demazure a b (p * X j) =
        rename (Equiv.swap a b) (X j) * demazure a b p + C (eps k a b j) * p := by
      rw [mul_comm, demazure_mul hab, demazure_X hab, add_comm]
    rw [mul_comm, lact_X_mul, hp]
    rw [mul_comm] at hD
    rw [hD, rename_X]
    refine Bfun.ext ?_ ?_ <;>
    simp only [Bfun.fst_xl, Bfun.snd_xl, map_add, map_sub, map_mul, map_zero, neg_zero, sub_zero,
      add_zero, zero_add, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr,
      LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, lact_X, lact_C, map_smul]
    all_goals
      rcases eq_or_ne j a with rfl | hja
      · simp only [eps_left hab, Equiv.swap_apply_left, one_smul, smul_zero,
          zero_sub, sub_zero]
        abel
      · rcases eq_or_ne j b with rfl | hjb
        · simp only [eps_right hab, Equiv.swap_apply_right, neg_smul, one_smul,
            smul_zero, zero_sub, sub_zero, X'.xl_comm_apply j a]
          abel
        · simp only [eps_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne hja hjb, zero_smul,
            add_zero, sub_zero, X'.xl_comm_apply j a]

/-- A polynomial symmetric in the two variables acts on the first coordinate of `Bfun` as on the
complex. -/
theorem lact_Bfun_inl_of_invariant {a b : Fin n} (hab : a ≠ b) (X' : BimoduleComplex k n)
    {f : MvPolynomial (Fin n) k} (hf : rename (Equiv.swap a b) f = f) (x : X'.carrier) :
    lact (Bfun a b X') f (Bfun.inl x) = Bfun.inl (lact X' f x) := by
  rw [lact_Bfun_inl hab, demazure_of_invariant hab hf, mul_zero, sub_zero, map_zero,
    LinearMap.zero_apply, map_zero, add_zero]

/-- The unit `1 ⊗ 1` of the bimodule of a colouring. -/
def blockUnit (c : Fin n → ι) : (blockBimodule k c).carrier :=
  (1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)

/-- The unit of the bimodule of a colouring has bidegree zero. -/
theorem blockUnit_mem_piece (c : Fin n → ι) : blockUnit c ∈ (blockBimodule k c).piece 0 0 := by
  change blockUnit c ∈ (if (0 : ℤ) = 0 then subalgebraTensorPiece (blockInvariants k c) 0 else ⊥)
  rw [if_pos rfl]
  exact one_tmul_one_mem_piece

/-- The left action of a polynomial on the bimodule of a colouring. -/
theorem lact_blockBimodule (c : Fin n → ι) (f : MvPolynomial (Fin n) k) (t : BlockRing k c) :
    lact (blockBimodule k c) f t =
      ((f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) * t : BlockRing k c) := by
  have h : (lact (blockBimodule k c) :
      MvPolynomial (Fin n) k →ₐ[k] Module.End k (BlockRing k c)) =
      (Algebra.lmul k (BlockRing k c)).comp Algebra.TensorProduct.includeLeft :=
    MvPolynomial.algHom_ext fun j => (polyAct_X _ _ j).trans rfl
  exact LinearMap.congr_fun (AlgHom.congr_fun h f) t

/-- The right action of a polynomial on the bimodule of a colouring. -/
theorem ract_blockBimodule (c : Fin n → ι) (f : MvPolynomial (Fin n) k) (t : BlockRing k c) :
    ract (blockBimodule k c) f t =
      (((1 : MvPolynomial (Fin n) k) ⊗ₜ[blockInvariants k c] f) * t : BlockRing k c) := by
  have h : (ract (blockBimodule k c) :
      MvPolynomial (Fin n) k →ₐ[k] Module.End k (BlockRing k c)) =
      (Algebra.lmul k (BlockRing k c)).comp ((Algebra.TensorProduct.includeRight :
        MvPolynomial (Fin n) k →ₐ[blockInvariants k c] BlockRing k c).restrictScalars k) :=
    MvPolynomial.algHom_ext fun j => (polyAct_X _ _ j).trans rfl
  exact LinearMap.congr_fun (AlgHom.congr_fun h f) t

/-- The symmetric polynomials of a colouring act alike on both sides of its bimodule. -/
theorem lact_eq_ract_blockBimodule {c : Fin n → ι} {s : MvPolynomial (Fin n) k}
    (hs : s ∈ blockInvariants k c) :
    lact (blockBimodule k c) s = ract (blockBimodule k c) s := by
  refine LinearMap.ext fun t => ?_
  change BlockRing k c at t
  rw [lact_blockBimodule, ract_blockBimodule]
  congr 1
  have := TensorProduct.smul_tmul (R := blockInvariants k c) (⟨s, hs⟩ : blockInvariants k c)
    (1 : MvPolynomial (Fin n) k) (1 : MvPolynomial (Fin n) k)
  simpa [Subalgebra.smul_def] using this

/-- The bimodule of a colouring is generated by its unit: a pure tensor is the image of it under
the two actions. -/
theorem tmul_eq_lact_ract_blockUnit (c : Fin n → ι) (f g : MvPolynomial (Fin n) k) :
    (f ⊗ₜ[blockInvariants k c] g : BlockRing k c) =
      lact (blockBimodule k c) f (ract (blockBimodule k c) g (blockUnit c)) := by
  rw [blockUnit, ract_blockBimodule]
  refine Eq.trans ?_ (lact_blockBimodule c f _).symm
  simp [Algebra.TensorProduct.tmul_mul_tmul]

section Split

variable (c : Fin n → ι) (i : Fin (n - 1))

/-- The index of a summand of the decomposition: an exponent, and for a shift of `B₁` a power of
`u`. -/
abbrev SplitIndex (n : ℕ) : Type := (Fin n → ℕ) × Option ℕ

/-- The summands of the decomposition. -/
def splitSummand (j : SplitIndex n) : BimoduleComplex k n :=
  j.2.elim
    ((blockBimodule k (splitFrom c ((hi n i : ℕ) + 1))).shift (2 * ∑ b, (j.1 b : ℤ) - 1) 0)
    fun a => (blockBimodule k (splitFrom c (hi n i))).shift (2 * (∑ b, (j.1 b : ℤ)) + 2 * a + 1) 0

/-- The list of the indices of the summands. -/
def splitList : List (SplitIndex n) :=
  (blockExponents (splitFrom c (lo n i))).toList.flatMap fun g =>
    (g, none) :: (List.range (earlierCount c (hi n i) - 1)).map fun a => (g, some a)

variable (k) in
/-- The bimodule `B₁ ⊗ B_s ⊗ B₁`. -/
def splitBimodule : BimoduleComplex k n :=
  (blockBimodule k (splitFrom c (hi n i))).tensor
    (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i))))

/-- The upper variable of a transposition of neighbours follows the lower one. -/
theorem coe_hi_eq : (hi n i : ℕ) = (lo n i : ℕ) + 1 := rfl

variable {c i}

/-- The count of earlier variables of the colour grows by one at each step inside a block. -/
theorem earlierCount_hi (hcol : c (lo n i) = c (hi n i)) :
    earlierCount c (hi n i) = earlierCount c (lo n i) + 1 := by
  classical
  have h : (Finset.univ.filter fun b => b < hi n i ∧ c b = c (hi n i)) =
      insert (lo n i) (Finset.univ.filter fun b => b < lo n i ∧ c b = c (lo n i)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hcol]
    constructor
    · rintro ⟨hb, h⟩
      rcases eq_or_ne b (lo n i) with rfl | hne
      · exact Or.inl rfl
      · refine Or.inr ⟨?_, h⟩
        have h1 : (b : ℕ) < (lo n i : ℕ) + 1 := hb
        have h2 : (b : ℕ) ≠ (lo n i : ℕ) := fun e => hne (Fin.ext e)
        exact Fin.lt_def.2 (by omega)
    · rintro (rfl | ⟨hb, h⟩)
      · exact ⟨Fin.lt_def.2 (by rw [coe_hi_eq]; omega), hcol⟩
      · exact ⟨lt_trans hb (Fin.lt_def.2 (by rw [coe_hi_eq]; omega)), h⟩
  rw [earlierCount, h, Finset.card_insert_of_notMem (by simp), earlierCount]

variable (k) in
/-- The element `(1 ⊗ 1) v - u (1 ⊗ 1)` of `B_s ⊗ B₁`. -/
def splitRoot (c : Fin n → ι) (i : Fin (n - 1)) :
    (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).carrier :=
  (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xr (hi n i)
      (Bfun.inl (blockUnit _)) -
    (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xl (lo n i)
      (Bfun.inl (blockUnit _))

/-- The left action of the last variable of `B₁` is its right action. -/
theorem xl_hi_eq_xr (t : (blockBimodule k (splitFrom c (hi n i))).carrier) :
    (blockBimodule k (splitFrom c (hi n i))).xl (hi n i) t =
      (blockBimodule k (splitFrom c (hi n i))).xr (hi n i) t := by
  have := LinearMap.congr_fun (lact_eq_ract_blockBimodule
    (X_mem_blockInvariants_splitFrom (k := k) c (hi n i))) t
  simpa [lact, ract] using this

/-- The last variable acts alike on both sides of `splitRoot`. -/
theorem xl_hi_splitRoot (c : Fin n → ι) (i : Fin (n - 1)) :
    (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xl (hi n i)
        (splitRoot k c i) =
      (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xr (hi n i)
        (splitRoot k c i) := by
  have hne := lo_ne_hi n i
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_xl_right hne, Bfun.fst_xr]
    simp only [splitRoot, map_sub, Bfun.fst_xr, Bfun.snd_xr, Bfun.fst_inl, Bfun.snd_inl,
      Bfun.xl_left_inl hne, Bfun.fst_inr, Bfun.snd_inr, map_zero, sub_zero, zero_sub,
      ← xl_hi_eq_xr, map_neg]
    abel
  · rw [Bfun.snd_xl_right hne, Bfun.snd_xr]
    simp only [splitRoot, map_sub, Bfun.fst_xr, Bfun.snd_xr, Bfun.fst_inl, Bfun.snd_inl,
      Bfun.xl_left_inl hne, Bfun.fst_inr, Bfun.snd_inr, map_zero, sub_zero, zero_sub,
      ← xl_hi_eq_xr, map_neg]

/-- The symmetric polynomials of the larger block act alike on both sides of the generator of
`B_s ⊗ B₁`. -/
theorem lact_inl_blockUnit (hcol : c (lo n i) = c (hi n i)) {s : MvPolynomial (Fin n) k}
    (hs : s ∈ blockInvariants k (splitFrom c ((hi n i : ℕ) + 1))) :
    lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) s
        (Bfun.inl (blockUnit _)) =
      ract (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) s
        (Bfun.inl (blockUnit _)) := by
  have hsym : rename (Equiv.swap (lo n i) (hi n i)) s = s :=
    hs _ _ (splitFrom_eq_iff.2 (Or.inr ⟨by rw [coe_hi_eq]; omega, by omega, hcol⟩))
  rw [lact_Bfun_inl_of_invariant (lo_ne_hi n i) _ hsym,
    lact_eq_ract_blockBimodule (blockInvariants_splitFrom_succ_le c _ hs)]
  exact comp_ract _ _ Bfun.inl (fun p x => (Bfun.inl_isRHom.xr p x)) s _

variable [IsDomain k]

/-- The symmetric polynomials of the smaller block act alike on both sides of `splitRoot`. -/
theorem lact_splitRoot (hc : HasIntervalFibres c) (hcol : c (lo n i) = c (hi n i))
    {s : MvPolynomial (Fin n) k} (hs : s ∈ blockInvariants k (splitFrom c (hi n i))) :
    lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) s (splitRoot k c i) =
      ract (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) s
        (splitRoot k c i) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_eq_sum_pow_of_mem_splitFrom hc (hi n i) hs
  have hbase : ∀ j, lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) (σ j)
      (splitRoot k c i) = ract (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i))))
      (σ j) (splitRoot k c i) := fun j => by
    have h := lact_inl_blockUnit hcol (hσ j)
    unfold splitRoot
    rw [map_sub, map_sub, lact_xr, h,
      ← comp_ract _ _ ((Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xr
        (hi n i)) (fun p x => xr_comm_apply _ (hi n i) p x),
      ← lact_mul_X, mul_comm, lact_X_mul, h, comp_ract _ _
        ((Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xl (lo n i))
        (fun p x => xl_xr_comm_apply _ (lo n i) p x)]
  have hpow : ∀ j : ℕ, lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i))))
      (X (hi n i) ^ j) (splitRoot k c i) =
      ract (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i))))
        (X (hi n i) ^ j) (splitRoot k c i) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, lact_mul_X, xl_hi_splitRoot, lact_xr, ih, ract_mul_X,
        comp_ract _ _ ((Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xr
          (hi n i)) (fun p x => xr_comm_apply _ (hi n i) p x)]
  simp only [map_sum, LinearMap.sum_apply, map_mul, Module.End.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpow, lact_ract_comm, hbase, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul, mul_comm]

end Split

section Generators

variable (c : Fin n → ι) (i : Fin (n - 1))

/-- The images of the units of the summands. -/
def splitVector (j : SplitIndex n) : (splitBimodule k c i).carrier :=
  tmul (blockBimodule k (splitFrom c (hi n i)))
    (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) (blockUnit _)
    (j.2.elim
      (lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) (monomialOf j.1)
        (Bfun.inl (blockUnit _)))
      fun a => lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i))))
        (monomialOf j.1 * X (lo n i) ^ a) (splitRoot k c i))

variable {c i}

/-- A polynomial acting alike on both sides of an element `y` of `B_s ⊗ B₁` and on `B₁` acts alike
on both sides of `(1 ⊗ 1) ⊗ p y`. -/
theorem lact_tmul_blockUnit {s p : MvPolynomial (Fin n) k}
    (hs : s ∈ blockInvariants k (splitFrom c (hi n i)))
    {y : (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).carrier}
    (hy : lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) s y =
      ract (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) s y) :
    lact (splitBimodule k c i) s (tmul (blockBimodule k (splitFrom c (hi n i))) _ (blockUnit _)
        (lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) p y)) =
      ract (splitBimodule k c i) s (tmul (blockBimodule k (splitFrom c (hi n i))) _ (blockUnit _)
        (lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) p y)) := by
  unfold splitBimodule
  rw [lact_tensor_tmul, ract_tensor_tmul, lact_eq_ract_blockBimodule hs, ract_tmul,
    ← lact_ract_comm, ← Module.End.mul_apply, ← map_mul, mul_comm, map_mul,
    Module.End.mul_apply, hy]

variable [IsDomain k]

variable (hc : HasIntervalFibres c) (hcol : c (lo n i) = c (hi n i))

include hc hcol in
/-- The images of the units are central for the symmetric polynomials of the summands, so they
give maps out of them. -/
theorem exists_splitMap (j : SplitIndex n) :
    ∃ f : (splitSummand (k := k) c i j).carrier →ₗ[k] (splitBimodule k c i).carrier,
      IsBimodHom (splitSummand c i j) (splitBimodule k c i) 0 0 f ∧
        splitVector c i j ∈ LinearMap.range f := by
  have hY : ∀ (p : MvPolynomial (Fin n) k) (g : Fin n → ℕ) (a : ℕ)
      (y : (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).carrier) (e : ℤ),
      p = monomialOf g * X (lo n i) ^ a →
      y ∈ (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).piece e 0 →
      tmul (blockBimodule k (splitFrom c (hi n i))) _ (blockUnit _)
          (lact (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))) p y) ∈
        (splitBimodule k c i).piece (2 * (∑ b, (g b : ℤ)) + 2 * a + e) 0 := by
    intro p g a y e hp hy
    have hX : (X (lo n i) ^ a : MvPolynomial (Fin n) k) ∈ polyPiece k n (2 * a) := by
      have := monomialOf_mem_polyPiece (k := k) (Pi.single (lo n i) a : Fin n → ℕ)
      rwa [monomialOf_single, ← Nat.cast_sum, Finset.sum_pi_single',
        if_pos (Finset.mem_univ _)] at this
    have hpm := mul_mem_polyPiece k n _ _ _ _ (monomialOf_mem_polyPiece (k := k) g) hX
    rw [← hp] at hpm
    have h := tmul_mem_piece (blockBimodule k (splitFrom c (hi n i))) _
      (blockUnit_mem_piece (k := k) _) (lact_mem_piece _ hpm hy)
    rw [zero_add, zero_add] at h
    rwa [show e + (2 * ∑ b, (g b : ℤ) + 2 * (a : ℤ)) = 2 * ∑ b, (g b : ℤ) + 2 * a + e by ring,
      show (2 : ℤ) * ∑ b, (g b : ℤ) + 2 * a + e = 2 * (∑ b, (g b : ℤ)) + 2 * a + e from rfl] at h
  have hone : Bfun.inl (blockUnit _) ∈
      (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).piece (-1) 0 :=
    ⟨blockUnit_mem_piece _, zero_mem _⟩
  obtain ⟨g, _ | a⟩ := j
  · have hcen : ∀ s ∈ blockInvariants k (splitFrom c ((hi n i : ℕ) + 1)),
        lact (splitBimodule k c i) s (splitVector c i (g, none)) =
          ract (splitBimodule k c i) s (splitVector c i (g, none)) := fun s hs =>
      lact_tmul_blockUnit (blockInvariants_splitFrom_succ_le c _ hs) (lact_inl_blockUnit hcol hs)
    have hz := hY (monomialOf g) g 0 _ _ (by simp) hone
    simp only [Nat.cast_zero, mul_zero, add_zero] at hz
    refine ⟨subalgebraLift _ _ hcen ∘ₗ shiftOut _ _ _,
      ((isBimodHom_subalgebraLift (isGradedSubalgebra_blockInvariants k _) hz).comp
        ((shiftOut_isRHom _ _ _).isBimodHom fun _ _ => rfl)).congr_deg (by ring) (by ring),
      shiftIn _ _ _ (blockUnit _), ?_⟩
    exact subalgebraLift_one (hz := hcen)
  · have hcen : ∀ s ∈ blockInvariants k (splitFrom c (hi n i)),
        lact (splitBimodule k c i) s (splitVector c i (g, some a)) =
          ract (splitBimodule k c i) s (splitVector c i (g, some a)) := fun s hs =>
      lact_tmul_blockUnit hs (lact_splitRoot hc hcol hs)
    have hroot : splitRoot k c i ∈
        (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).piece 1 0 := by
      have h1 := (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xr_mem
        (hi n i) _ _ _ hone
      have h2 := (Bfun (lo n i) (hi n i) (blockBimodule k (splitFrom c (hi n i)))).xl_mem
        (lo n i) _ _ _ hone
      exact sub_mem h1 h2
    have hz := hY _ g a _ _ rfl hroot
    refine ⟨subalgebraLift _ _ hcen ∘ₗ shiftOut _ _ _,
      ((isBimodHom_subalgebraLift (isGradedSubalgebra_blockInvariants k _) hz).comp
        ((shiftOut_isRHom _ _ _).isBimodHom fun _ _ => rfl)).congr_deg (by ring) (by ring),
      shiftIn _ _ _ (blockUnit _), ?_⟩
    exact subalgebraLift_one (hz := hcen)

include hc hcol in
/-- A submodule closed under both actions that contains the images of the units of the summands
is everything. -/
theorem eq_top_of_splitVector_mem (S : Submodule k (splitBimodule k c i).carrier)
    (hxl : ∀ p, ∀ x ∈ S, (splitBimodule k c i).xl p x ∈ S)
    (hxr : ∀ p, ∀ x ∈ S, (splitBimodule k c i).xr p x ∈ S)
    (h : ∀ j ∈ splitList c i, splitVector c i j ∈ S) : S = ⊤ := by
  classical
  have hlact : ∀ (f : MvPolynomial (Fin n) k), ∀ x ∈ S, lact (splitBimodule k c i) f x ∈ S := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact fun x hx => by rw [lact_C]; exact S.smul_mem a hx
    | add p q hp hq =>
      exact fun x hx => by rw [map_add, LinearMap.add_apply]; exact S.add_mem (hp x hx) (hq x hx)
    | mul_X p j hp => exact fun x hx => by rw [lact_mul_X]; exact hp _ (hxl j x hx)
  let B₁ := blockBimodule k (splitFrom c (hi n i))
  let Y := Bfun (lo n i) (hi n i) B₁
  let e : Y.carrier := Bfun.inl (blockUnit _)
  -- the products with the powers of the lower variable
  have hg : ∀ g ∈ blockExponents (splitFrom c (lo n i)), ∀ a ≤ earlierCount c (lo n i),
      tmul B₁ Y (blockUnit _) (lact Y (monomialOf g * X (lo n i) ^ a) e) ∈ S := by
    intro g hg a
    induction a with
    | zero =>
      intro _
      rw [pow_zero, mul_one]
      exact h (g, none) (List.mem_flatMap.2 ⟨g, Finset.mem_toList.2 hg, List.mem_cons_self⟩)
    | succ a ih =>
      intro ha
      have hz := h (g, some a) (List.mem_flatMap.2 ⟨g, Finset.mem_toList.2 hg,
        List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, List.mem_range.2 (by
          rw [earlierCount_hi hcol]; omega), rfl⟩)⟩)
      have key : splitVector (k := k) c i (g, some a) =
          (B₁.tensor Y).xr (hi n i)
              (tmul B₁ Y (blockUnit _) (lact Y (monomialOf g * X (lo n i) ^ a) e)) -
            tmul B₁ Y (blockUnit _) (lact Y (monomialOf g * X (lo n i) ^ (a + 1)) e) := by
        change tmul B₁ Y (blockUnit _)
          (lact Y (monomialOf g * X (lo n i) ^ a) (splitRoot k c i)) = _
        unfold splitRoot
        rw [map_sub, lact_xr, ← lact_mul_X, mul_assoc, ← pow_succ, BimoduleComplex.tmul_sub]
        rfl
      have := S.sub_mem (hxr (hi n i) _ (ih (by omega))) (key ▸ hz)
      exact (congrArg (· ∈ S) (sub_sub_cancel _ _)).mp this
  -- all left multiples of the generator
  have hP : ∀ P : MvPolynomial (Fin n) k, tmul B₁ Y (blockUnit _) (lact Y P e) ∈ S := by
    intro P
    obtain ⟨σ, hσ, hP⟩ := exists_eq_sum_blockExponents
      (hc.splitFrom ((lo n i : ℕ) + 1)) P
    have htm : ∀ y, tmul B₁ Y (blockUnit _) y = tmulₗ B₁ Y (blockUnit _) y := fun _ => rfl
    rw [hP, sum_blockExponents_splitFrom_succ, map_sum, LinearMap.sum_apply, htm, map_sum]
    refine S.sum_mem fun g hg' => ?_
    rw [map_sum, LinearMap.sum_apply, map_sum]
    refine S.sum_mem fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hmem : Function.update g (lo n i) a ∈
        blockExponents (splitFrom c ((lo n i : ℕ) + 1)) := by
      refine mem_blockExponents_splitFrom_succ.2 ⟨by rw [Function.update_self]; omega, ?_⟩
      rw [Function.update_idem, Function.update_eq_self_iff.2
        (apply_eq_zero_of_mem_blockExponents_splitFrom hg').symm]
      exact hg'
    rw [← htm, monomialOf_update (apply_eq_zero_of_mem_blockExponents_splitFrom hg'),
      map_mul, Module.End.mul_apply, ← ract_tmul, ← lact_eq_ract_blockBimodule (c := splitFrom c (hi n i)) (hσ _ hmem),
      ← lact_tensor_tmul, mul_comm]
    exact hlact _ _ (hg g hg' a (by omega))
  have hract : ∀ (f : MvPolynomial (Fin n) k), ∀ x ∈ S, ract (splitBimodule k c i) f x ∈ S := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact fun x hx => by rw [ract_C]; exact S.smul_mem a hx
    | add p q hp hq =>
      exact fun x hx => by rw [map_add, LinearMap.add_apply]; exact S.add_mem (hp x hx) (hq x hx)
    | mul_X p j hp => exact fun x hx => by rw [ract_mul_X]; exact hp _ (hxr j x hx)
  -- the cyclic generator of `B_s ⊗ B₁`
  let M₀ : Submodule k Y.carrier := S.comap (tmulₗ B₁ Y (blockUnit _))
  have hM : ∀ (g : MvPolynomial (Fin n) k) (P : MvPolynomial (Fin n) k),
      ract Y g (lact Y P e) ∈ M₀ := fun g P => by
    change tmul B₁ Y (blockUnit _) (ract Y g (lact Y P e)) ∈ S
    rw [← ract_tensor_tmul]
    exact hract g _ (hP P)
  let T : Submodule k Y.carrier := Submodule.span k
    (Set.range fun q : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k =>
      ract Y q.1 (lact Y q.2 e))
  have hT0 : T ≤ M₀ := Submodule.span_le.2 (by rintro _ ⟨q, rfl⟩; exact hM q.1 q.2)
  have hTl : ∀ p, ∀ y ∈ T, Y.xl p y ∈ T := fun p y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, rfl⟩ := hy
      refine Submodule.subset_span ⟨(q.1, X p * q.2), ?_⟩
      change ract Y q.1 (lact Y (X p * q.2) e) = _
      rw [lact_X_mul, comp_ract Y Y (Y.xl p) fun r x => Y.xl_xr_comm_apply p r x]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  have hTr : ∀ p, ∀ y ∈ T, Y.xr p y ∈ T := fun p y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, rfl⟩ := hy
      refine Submodule.subset_span ⟨(X p * q.1, q.2), ?_⟩
      change ract Y (X p * q.1) (lact Y q.2 e) = _
      exact polyAct_X_mul Y.xr Y.xr_comm _ p _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  let N : Submodule k B₁.carrier := T.comap Bfun.inl
  have hNr : ∀ p, ∀ x ∈ N, B₁.xr p x ∈ N := fun p x hx => by
    change Bfun.inl (B₁.xr p x) ∈ T
    rw [Bfun.inl_isRHom.xr]
    exact hTr p _ hx
  have hNl : ∀ p, ∀ x ∈ N, B₁.xl p x ∈ N := fun p x hx => by
    change Bfun.inl (B₁.xl p x) ∈ T
    have hv : B₁.xl (hi n i) x ∈ N := by
      rw [xl_hi_eq_xr]
      exact hNr _ _ hx
    rcases eq_or_ne p (hi n i) with rfl | hpv
    · exact hv
    rcases eq_or_ne p (lo n i) with rfl | hpu
    · have e1 : Bfun.inl (B₁.xl (lo n i) x) =
          Y.xl (lo n i) (Bfun.inl x) + Y.xl (hi n i) (Bfun.inl x) -
            (Bfun.inl (B₁.xl (hi n i) x) : Y.carrier) := by
        refine Bfun.ext ?_ ?_ <;>
        simp [Y, Bfun.fst_xl_right (lo_ne_hi n i), Bfun.snd_xl_right (lo_ne_hi n i),
          Bfun.xl_left_inl (lo_ne_hi n i)]
      rw [e1]
      exact sub_mem (add_mem (hTl _ _ hx) (hTl _ _ hx)) hv
    · have e1 : Bfun.inl (B₁.xl p x) = Y.xl p (Bfun.inl x) := by
        refine Bfun.ext ?_ ?_ <;>
        simp [Y, Bfun.fst_xl_of_ne hpu hpv, Bfun.snd_xl_of_ne hpu hpv]
      rw [e1]
      exact hTl p _ hx
  have he : blockUnit _ ∈ N :=
    Submodule.subset_span ⟨(1, 1), by simp [e]⟩
  have hNtop : ∀ x, x ∈ N := by
    intro x
    change BlockRing k (splitFrom c (hi n i)) at x
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul f g =>
      rw [tmul_eq_lact_ract_blockUnit]
      have hr : ∀ g : MvPolynomial (Fin n) k, ∀ y ∈ N, ract B₁ g y ∈ N := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a => exact fun y hy => by rw [ract_C]; exact N.smul_mem a hy
        | add p q hp hq =>
          exact fun y hy => by rw [map_add, LinearMap.add_apply]; exact N.add_mem (hp y hy) (hq y hy)
        | mul_X p j hp => exact fun y hy => by rw [ract_mul_X]; exact hp _ (hNr j y hy)
      have hl : ∀ f : MvPolynomial (Fin n) k, ∀ y ∈ N, lact B₁ f y ∈ N := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a => exact fun y hy => by rw [lact_C]; exact N.smul_mem a hy
        | add p q hp hq =>
          exact fun y hy => by rw [map_add, LinearMap.add_apply]; exact N.add_mem (hp y hy) (hq y hy)
        | mul_X p j hp => exact fun y hy => by rw [lact_mul_X]; exact hp _ (hNl j y hy)
      exact hl f _ (hr g _ he)
    | add x y hx hy => exact add_mem hx hy
  have hTtop : ∀ y : Y.carrier, y ∈ T := fun y => by
    have e1 : y = Bfun.inl (Bfun.fst y) + Y.xl (lo n i) (Bfun.inl (Bfun.snd y)) := by
      rw [Bfun.xl_left_inl (lo_ne_hi n i), Bfun.inl_fst_add_inr_snd]
    rw [e1]
    exact add_mem (hNtop _) (hTl _ _ (hNtop _))
  refine eq_top_iff.2 fun t ht => ?_
  clear ht
  induction t using tensor_induction with
  | tmul m y =>
    change BlockRing k (splitFrom c (hi n i)) at m
    induction m using TensorProduct.induction_on with
    | zero => exact (zero_tmul B₁ Y y).symm ▸ S.zero_mem
    | tmul f g =>
      rw [tmul_eq_lact_ract_blockUnit, ← lact_tensor_tmul, ract_tmul]
      exact hlact f _ (hT0 (hTtop _))
    | add x z hx hz => exact (add_tmul B₁ Y x z y).symm ▸ S.add_mem hx hz
  | add x y hx hy => exact S.add_mem hx hy

include hc hcol in
/-- **The decomposition of `B₁ ⊗ B_s ⊗ B₁`** into shifts of `B₂` and of `B₁`. -/
theorem htpyEquiv_blockSplitting :
    HtpyEquiv (splitBimodule k c i) (sumOf (splitList c i) (splitSummand c i)) := by
  classical
  choose f hf hmem using exists_splitMap (k := k) hc hcol
  have hΦ := isBimodHom_sumDesc hf (splitList c i)
  have hsurj : Function.Surjective (sumDesc f (splitList c i)) := by
    rw [← LinearMap.range_eq_top]
    refine eq_top_of_splitVector_mem hc hcol _ ?_ ?_ fun j hj =>
      range_le_range_sumDesc f hj (hmem j)
    · rintro p _ ⟨x, rfl⟩
      exact ⟨_, hΦ.xl p x⟩
    · rintro p _ ⟨x, rfl⟩
      exact ⟨_, hΦ.xr p x⟩
  let r : SplitIndex n → ℕ := fun j =>
    j.2.elim (blockExponents (splitFrom c ((hi n i : ℕ) + 1))).card
      fun _ => (blockExponents (splitFrom c (hi n i))).card
  have hB : ∀ N : ℕ, HasRightBasis (blockBimodule k (splitFrom c N))
      (Fin (blockExponents (splitFrom c N)).card) := fun N =>
    (hasRightBasis_blockBimodule (hc.splitFrom N)).congr (Finset.equivFin _)
  have hM : ∀ j, HasRightBasis (splitSummand (k := k) c i j) (Fin (r j)) := fun j => by
    obtain ⟨g, _ | a⟩ := j
    · exact (hB _).shift _ _
    · exact (hB _).shift _ _
  have hD : HasRightBasis (splitBimodule k c i)
      (Fin (blockExponents (splitFrom c (hi n i))).card ×
        (Fin (blockExponents (splitFrom c (hi n i))).card ⊕
          Fin (blockExponents (splitFrom c (hi n i))).card)) :=
    (hB _).tensor ((hB _).Bfun _ _)
  have hcard : Fintype.card (Fin ((splitList c i).map r).sum) = Fintype.card
      (Fin (blockExponents (splitFrom c (hi n i))).card ×
        (Fin (blockExponents (splitFrom c (hi n i))).card ⊕
          Fin (blockExponents (splitFrom c (hi n i))).card)) := by
    have h2 := card_blockExponents_splitFrom_succ c (hi n i)
    have h1 : (blockExponents (splitFrom c (hi n i))).card =
        (earlierCount c (lo n i) + 1) * (blockExponents (splitFrom c (lo n i))).card :=
      card_blockExponents_splitFrom_succ c (lo n i)
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    simp only [splitList, List.map_cons, List.map_map, Function.comp_def, r, Option.elim_none, Option.elim_some,
      List.map_const', List.length_range, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_cons,
      List.sum_replicate, smul_eq_mul, Finset.length_toList]
    rw [h2, h1, earlierCount_hi hcol, Nat.add_sub_cancel]
    ring
  have hbij := HasRightBasis.bijective_of_surjective (hasRightBasis_sumOf r hM _) hD hcard
    hΦ.xr hsurj
  refine HtpyEquiv.symm ⟨HtpyData.ofEquiv' (LinearEquiv.ofBijective _ hbij) hΦ fun m => ?_⟩
  rw [sumOf_d_eq_zero (fun j => ?_)]
  · have hd : ∀ t, (splitBimodule k c i).d t = 0 := fun t => by
      induction t using tensor_induction with
      | tmul m y =>
        change tmul _ _ (0 : (blockBimodule k (splitFrom c (hi n i))).carrier) y +
          tmul _ _ ((blockBimodule k (splitFrom c (hi n i))).sign m) (0, 0) = 0
        rw [BimoduleComplex.zero_tmul, zero_add]
        exact BimoduleComplex.tmul_zero _ _ _
      | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
    rw [LinearMap.zero_apply, map_zero, hd]
  · refine LinearMap.ext fun t => ?_
    obtain ⟨g, _ | a⟩ := j
    · change (((0 : ℤ).negOnePow : ℤ) : k) • (0 : BlockRing k (splitFrom c ((hi n i : ℕ) + 1))) = 0
      exact smul_zero _
    · change (((0 : ℤ).negOnePow : ℤ) : k) • (0 : BlockRing k (splitFrom c (hi n i))) = 0
      exact smul_zero _

end Generators

end Soergel
