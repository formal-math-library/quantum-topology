/-
The pointwise algebra of the wedge product on a real vector space.
-/
import Canon.Lemmas.FurtherNotions.TopologicalWedge
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite

/-!
# The wedge product of alternating forms on a real vector space

The values lie in a commutative normed algebra over the reals.  The product is a normalised signed
sum over permutations; a form which is itself such a sum may be substituted into it, whence
associativity and, exchanging the two blocks of arguments, graded commutativity.

* `Manifold.WedgeAlgebra.wedgeAt_assoc`, `Manifold.WedgeAlgebra.wedgeAt_comm`: the algebra laws.
* `Manifold.WedgeAlgebra.wedgeAt_compContinuousLinearMap`: naturality.
* `Manifold.WedgeAlgebra.wedgeAt_fst_snd`: the product of forms pulled back from the two factors
  of a product space, on vectors of the first factor followed by vectors of the second.
-/

open Equiv Finset

set_option maxSynthPendingDepth 3

namespace Manifold.WedgeAlgebra

variable {α : Type*} {m n p q r : ℕ} {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The sum of the values of `G` at the permuted arguments, with the signs. -/
noncomputable def altSum (G : (Fin n → α) → A) (v : Fin n → α) : A :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : A) * G (v ∘ ⇑σ)

omit [NormedAlgebra ℝ A] in
/-- The square of a sign is one. -/
theorem sign_mul_sign (τ : Perm (Fin n)) :
    ((Perm.sign τ : ℤ) : A) * (Perm.sign τ : ℤ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

omit [NormedAlgebra ℝ A] in
/-- A signed sum over permutations changes by the sign when the arguments are permuted. -/
theorem altSum_comp_perm (G : (Fin n → α) → A) (v : Fin n → α) (τ : Perm (Fin n)) :
    altSum (fun u => G (u ∘ ⇑τ)) v = ((Perm.sign τ : ℤ) : A) * altSum G v := by
  rw [altSum, altSum, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  rw [Equiv.coe_mulRight, Perm.sign_mul, Units.val_mul, Int.cast_mul, Perm.coe_mul,
    Function.comp_assoc, ← mul_assoc, mul_left_comm ((Perm.sign τ : ℤ) : A), sign_mul_sign,
    mul_one]

omit [NormedAlgebra ℝ A] in
/-- A signed sum over the permutations of an index set, moved along a bijection of index sets. -/
theorem altSum_comp_equiv (e : Fin m ≃ Fin n) (G : (Fin m → α) → A) (v : Fin n → α) :
    altSum G (v ∘ ⇑e) = altSum (fun u => G (u ∘ ⇑e)) v := by
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  rw [Perm.sign_permCongr]
  congr 2
  funext i
  simp

omit [NormedAlgebra ℝ A] in
/-- The product of a signed sum in the first block of arguments and one in the second, summed
with signs, counts the product of the terms once for each pair of permutations. -/
theorem altSum_altSum_mul_altSum (F : (Fin p → α) → A) (G : (Fin q → α) → A)
    (v : Fin (p + q) → α) :
    altSum (fun u => altSum F (u ∘ Fin.castAdd q) * altSum G (u ∘ Fin.natAdd p)) v =
      (p.factorial * q.factorial : ℕ) *
        altSum (fun u => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v := by
  have key (π : Perm (Fin p)) (ρ : Perm (Fin q)) :
      altSum (fun u => (((Perm.sign π : ℤ) : A) * F ((u ∘ Fin.castAdd q) ∘ ⇑π)) *
        (((Perm.sign ρ : ℤ) : A) * G ((u ∘ Fin.natAdd p) ∘ ⇑ρ))) v =
      altSum (fun u => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v := by
    have h := altSum_comp_perm
      (fun u : Fin (p + q) → α => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v
      (finSumFinEquiv.permCongr (sumCongr π ρ))
    have hL (u : Fin (p + q) → α) :
        (u ∘ ⇑(finSumFinEquiv.permCongr (sumCongr π ρ))) ∘ Fin.castAdd q =
          (u ∘ Fin.castAdd q) ∘ ⇑π := by funext i; simp
    have hR (u : Fin (p + q) → α) :
        (u ∘ ⇑(finSumFinEquiv.permCongr (sumCongr π ρ))) ∘ Fin.natAdd p =
          (u ∘ Fin.natAdd p) ∘ ⇑ρ := by funext i; simp
    simp only [hL, hR, Perm.sign_permCongr, Perm.sign_sumCongr, Units.val_mul,
      Int.cast_mul] at h
    calc _ = ((Perm.sign π : ℤ) : A) * (Perm.sign ρ : ℤ) *
          altSum (fun u => F ((u ∘ Fin.castAdd q) ∘ ⇑π) * G ((u ∘ Fin.natAdd p) ∘ ⇑ρ)) v := by
            rw [altSum, altSum, mul_sum]
            exact sum_congr rfl fun σ _ => by ring
      _ = _ := by
            rw [h]
            calc _ = (((Perm.sign π : ℤ) : A) * (Perm.sign π : ℤ)) *
                  (((Perm.sign ρ : ℤ) : A) * (Perm.sign ρ : ℤ)) *
                  altSum (fun u => F (u ∘ Fin.castAdd q) * G (u ∘ Fin.natAdd p)) v := by ring
              _ = _ := by rw [sign_mul_sign, sign_mul_sign, one_mul, one_mul]
  conv_lhs => rw [altSum]; simp only [altSum, sum_mul, mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl fun ρ _ => sum_comm).trans ?_
  refine (sum_congr rfl fun ρ _ => sum_congr rfl fun π _ => key π ρ).trans ?_
  simp [Fintype.card_perm, mul_assoc, mul_left_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The signed sum of an alternating map is a multiple of it. -/
theorem altSum_map (a : E [⋀^Fin n]→L[ℝ] A) (v : Fin n → E) :
    altSum a v = (n.factorial : A) * a v := by
  have h (σ : Perm (Fin n)) : ((Perm.sign σ : ℤ) : A) * a (v ∘ ⇑σ) = a v := by
    have h1 := a.toAlternatingMap.map_perm v σ
    rw [Units.smul_def, zsmul_eq_mul] at h1
    refine (congrArg _ h1).trans ?_
    rw [← mul_assoc, sign_mul_sign, one_mul]
    rfl
  simp [altSum, h, Fintype.card_perm]

/-- The value of the wedge product: a normalised signed sum over the permutations. -/
theorem wedgeAt_apply (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) (v : Fin (p + q) → E) :
    wedgeAt a b v = ((p.factorial : ℝ) * q.factorial)⁻¹ •
      altSum (fun u => a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v := by
  simp [FurtherNotions.TopologicalWedge.wedgeAt_apply, FurtherNotions.TopologicalWedge.signedSum, altSum,
    Units.smul_def, zsmul_eq_mul]

/-- A natural multiple, written with a real scalar. -/
theorem natCast_mul_eq_smul (k : ℕ) (x : A) : (k : A) * x = (k : ℝ) • x := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- The wedge product of two alternatizations is the alternatization of the product. -/
theorem wedgeAt_eq_altSum {a : E [⋀^Fin p]→L[ℝ] A} {b : E [⋀^Fin q]→L[ℝ] A} {c d : ℝ}
    {G : (Fin p → E) → A} {K : (Fin q → E) → A} (ha : ∀ u, a u = c • altSum G u)
    (hb : ∀ u, b u = d • altSum K u) (v : Fin (p + q) → E) :
    wedgeAt a b v =
      (c * d) • altSum (fun u => G (u ∘ Fin.castAdd q) * K (u ∘ Fin.natAdd p)) v := by
  have h : altSum (fun u => a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v =
      (c * d) • altSum (fun u => altSum G (u ∘ Fin.castAdd q) * altSum K (u ∘ Fin.natAdd p)) v := by
    rw [altSum, altSum, smul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [ha, hb, smul_mul_smul_comm, mul_smul_comm]
  rw [wedgeAt_apply, h, altSum_altSum_mul_altSum, natCast_mul_eq_smul (A := A), smul_smul,
    smul_smul]
  congr 1
  push_cast
  field_simp

/-- An alternating map as a normalised alternatization of itself. -/
theorem eq_smul_altSum (a : E [⋀^Fin p]→L[ℝ] A) (u : Fin p → E) :
    a u = (p.factorial : ℝ)⁻¹ • altSum a u := by
  rw [altSum_map, natCast_mul_eq_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 p.factorial_ne_zero), one_smul]

/-- The wedge product is associative. -/
theorem wedgeAt_assoc (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (c : E [⋀^Fin r]→L[ℝ] A) (v : Fin (p + q + r) → E) :
    wedgeAt (wedgeAt a b) c v =
      wedgeAt a (wedgeAt b c) (v ∘ ⇑(finCongr (Nat.add_assoc p q r).symm)) := by
  rw [wedgeAt_eq_altSum (fun u => wedgeAt_apply a b u) (eq_smul_altSum c),
    wedgeAt_eq_altSum (eq_smul_altSum a) (fun u => wedgeAt_apply b c u), altSum_comp_equiv]
  congr 1
  · simp only [mul_inv]; ring
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  beta_reduce
  rw [mul_assoc]
  congr 3
  funext i
  simp only [Function.comp_apply]
  congr 2
  ext
  simp [Nat.add_assoc]

/-- The wedge product is graded commutative. -/
theorem wedgeAt_comm (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (v : Fin (p + q) → E) :
    wedgeAt a b v = (-1 : ℝ) ^ (p * q) •
      wedgeAt b a (v ∘ ⇑(finCongr (Nat.add_comm q p))) := by
  let e : Fin (p + q) ≃ Fin (q + p) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let τ : Perm (Fin (p + q)) := e.trans (finCongr (Nat.add_comm q p))
  have hτ : ((Perm.sign τ : ℤ) : A) = (-1) ^ (p * q) := by
    have hrot : τ = finRotate (p + q) ^ q := by
      ext k
      have hfin : ∀ (j : ℕ) (i : Fin (p + q)),
          ((finRotate (p + q) ^ j) i : ℕ) = (i + j) % (p + q) := by
        intro j
        induction j with
        | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
        | succ j ih =>
          intro i
          rw [pow_succ', Perm.mul_apply]
          have hgen : ∀ (N : ℕ) (x : Fin N), (finRotate N x : ℕ) = (x + 1) % N := by
            intro N x
            rcases N with _ | N
            · exact x.elim0
            · rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
          rw [hgen, ih, Nat.mod_add_mod, Nat.add_assoc]
      rw [hfin]
      obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := p) (n := q)).surjective k
      rcases s with i | j
      · have := i.isLt
        simp [τ, e, Nat.mod_eq_of_lt (show (i : ℕ) + q < p + q by omega)]
      · have := j.isLt
        simp [τ, e]
        rw [show p + (j : ℕ) + q = (j : ℕ) + (p + q) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hrot, map_pow, Units.val_pow_eq_pow_val, Int.cast_pow]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    obtain ⟨N, hN⟩ : ∃ N, p + q = N + 1 := ⟨p + q - 1, by omega⟩
    have hs : ((Perm.sign (finRotate (p + q)) : ℤ) : A) = (-1) ^ N := by
      rw [hN, sign_finRotate]; simp
    rw [hs, ← pow_mul]
    have hpar : N * q + q = p * q + q * q := by
      calc N * q + q = (p + q) * q := by rw [hN]; ring
        _ = p * q + q * q := by ring
    have h2 : Even (q * q + q) := by
      rw [← Nat.mul_succ]; exact Nat.even_mul_succ_self q
    exact neg_one_pow_congr (by grind)
  rw [wedgeAt_apply, wedgeAt_apply, altSum_comp_equiv, smul_comm, mul_comm (q.factorial : ℝ)]
  congr 1
  have h := altSum_comp_perm (fun u : Fin (p + q) → E =>
    a (u ∘ Fin.castAdd q) * b (u ∘ Fin.natAdd p)) v τ
  have hfun : (fun u : Fin (p + q) → E =>
      a ((u ∘ ⇑τ) ∘ Fin.castAdd q) * b ((u ∘ ⇑τ) ∘ Fin.natAdd p)) = fun u =>
      b ((u ∘ ⇑(finCongr (Nat.add_comm q p))) ∘ Fin.castAdd p) *
        a ((u ∘ ⇑(finCongr (Nat.add_comm q p))) ∘ Fin.natAdd q) := by
    funext u
    rw [mul_comm]
    congr 2 <;> funext i <;> simp [τ, e]
  rw [hfun, hτ] at h
  rw [h, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul]

/-- The wedge product is natural in the linear maps of the arguments. -/
theorem wedgeAt_compContinuousLinearMap (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (L : F →L[ℝ] E) :
    wedgeAt (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) =
      (wedgeAt a b).compContinuousLinearMap L := by
  ext v
  simp [wedgeAt_apply, altSum, Function.comp_def]

/-- The wedge product is additive in the first factor. -/
theorem wedgeAt_add_left (a a' : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt (a + a') b = wedgeAt a b + wedgeAt a' b := by
  ext v
  simp [wedgeAt_apply, altSum, add_mul, mul_add, sum_add_distrib, smul_add]

/-- The wedge product is additive in the second factor. -/
theorem wedgeAt_add_right (a : E [⋀^Fin p]→L[ℝ] A) (b b' : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt a (b + b') = wedgeAt a b + wedgeAt a b' := by
  ext v
  simp [wedgeAt_apply, altSum, mul_add, sum_add_distrib, smul_add]

/-- The wedge product commutes with real multiples of the first factor. -/
theorem wedgeAt_smul_left (c : ℝ) (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt (c • a) b = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, altSum, smul_sum, smul_comm c]

/-- The wedge product commutes with real multiples of the second factor. -/
theorem wedgeAt_smul_right (c : ℝ) (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    wedgeAt a (c • b) = c • wedgeAt a b := by
  ext v
  simp [wedgeAt_apply, altSum, smul_sum, smul_comm c]

/-- The product of a form pulled back from the first factor of `E × F` and any form, on vectors of
`E` followed by vectors of `F` in number equal to the degrees, is the product of their values on
the vectors of `E` and of `F`. -/
theorem wedgeAt_fst (a : E [⋀^Fin p]→L[ℝ] A) (b : (E × F) [⋀^Fin q]→L[ℝ] A) (v : Fin p → E)
    (w : Fin q → F) :
    wedgeAt (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F)) b
      (Fin.append (fun i => (v i, (0 : F))) fun j => ((0 : E), w j)) =
        a v * b fun j => ((0 : E), w j) := by
  set u : Fin (p + q) → E × F := Fin.append (fun i => (v i, (0 : F))) fun j => ((0 : E), w j)
  set e : Perm (Fin p) × Perm (Fin q) → Perm (Fin (p + q)) := fun x =>
    finSumFinEquiv.permCongr (sumCongr x.1 x.2)
  have hinj : Function.Injective e := fun x y hxy =>
    Perm.sumCongrHom_injective (finSumFinEquiv.permCongr.injective hxy)
  rw [wedgeAt_apply, altSum, ← sum_subset (subset_univ (univ.image e)), sum_image hinj.injOn]
  · have hterm (x : Perm (Fin p) × Perm (Fin q)) :
        ((Perm.sign (e x) : ℤ) : A) *
          (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F)
              ((u ∘ ⇑(e x)) ∘ Fin.castAdd q) *
            b ((u ∘ ⇑(e x)) ∘ Fin.natAdd p)) = a v * b fun j => ((0 : E), w j) := by
      have h1 : ⇑(ContinuousLinearMap.fst ℝ E F) ∘ ((u ∘ ⇑(e x)) ∘ Fin.castAdd q) = v ∘ ⇑x.1 := by
        funext i; simp [e, u]
      have h2 : (u ∘ ⇑(e x)) ∘ Fin.natAdd p = (fun j => ((0 : E), w j)) ∘ ⇑x.2 := by
        funext i; simp [e, u]
      have ha : a (v ∘ ⇑x.1) = ((Perm.sign x.1 : ℤ) : A) * a v :=
        (a.toAlternatingMap.map_perm v x.1).trans (by rw [Units.smul_def, zsmul_eq_mul]; rfl)
      have hb : b ((fun j => ((0 : E), w j)) ∘ ⇑x.2) =
          ((Perm.sign x.2 : ℤ) : A) * b fun j => ((0 : E), w j) :=
        (b.toAlternatingMap.map_perm _ x.2).trans (by rw [Units.smul_def, zsmul_eq_mul]; rfl)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1, h2, ha, hb, e,
        Perm.sign_permCongr, Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
      calc _ = (((Perm.sign x.1 : ℤ) : A) * (Perm.sign x.1 : ℤ)) *
            (((Perm.sign x.2 : ℤ) : A) * (Perm.sign x.2 : ℤ)) * (a v * b fun j => ((0 : E), w j)) := by ring
        _ = _ := by rw [sign_mul_sign, sign_mul_sign, one_mul, one_mul]
    rw [sum_congr rfl fun x _ => hterm x, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, inv_mul_cancel₀, one_smul]
    positivity
  · intro σ _ hσ
    by_cases hmaps : ∀ i : Fin p, ∃ j : Fin p, σ (Fin.castAdd q i) = Fin.castAdd q j
    · exfalso
      apply hσ
      obtain ⟨⟨π, ρ⟩, hπρ⟩ :=
        Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := finSumFinEquiv.symm.permCongr σ)
          (by
            rintro _ ⟨i, rfl⟩
            obtain ⟨j, hj⟩ := hmaps i
            exact ⟨j, by simp [hj]⟩)
      refine mem_image.2 ⟨(π, ρ), mem_univ _, ?_⟩
      have : sumCongr π ρ = finSumFinEquiv.symm.permCongr σ := hπρ
      ext k
      simp [e, this]
    · push Not at hmaps
      obtain ⟨i, hi⟩ := hmaps
      obtain ⟨s, hs⟩ := (finSumFinEquiv (m := p) (n := q)).surjective (σ (Fin.castAdd q i))
      rcases s with j | j
      · exact absurd (by simpa using hs.symm) (hi j)
      · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          a.map_coord_zero i ?_, zero_mul, mul_zero]
        simp [u, ← hs]

/-- The product of forms pulled back from the two factors of `E × F`, on vectors of `E` followed
by vectors of `F`, is the product of their values. -/
theorem wedgeAt_fst_snd (a : E [⋀^Fin p]→L[ℝ] A) (b : F [⋀^Fin q]→L[ℝ] A) (v : Fin p → E)
    (w : Fin q → F) :
    wedgeAt (a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F))
      (b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F))
      (Fin.append (fun i => (v i, (0 : F))) fun j => ((0 : E), w j)) = a v * b w :=
  wedgeAt_fst a _ v w

end Manifold.WedgeAlgebra
