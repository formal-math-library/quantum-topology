import Canon.Lemmas.Soergel.BlockBimodule.Decomposition
import Canon.Lemmas.Soergel.BlockBimodule.Extend
import Canon.Lemmas.Soergel.SymmetricBalanced

/-!
# Block bimodules of blocks in disjoint variables

If the blocks of more than one variable of two colourings involve disjoint sets of variables and
`c` is a common coarsening with these blocks, `R ⊗_{R^P} R` is the tensor product over `R` of the
two bimodules: the middle factor is expanded in the monomials of the first colouring, which are
symmetric for the second, and both sides are free on the right of the same rank.

## Main results

* `Soergel.htpyEquiv_blockBimodule_tensor`: the product.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι κ₁ κ₂ : Type*}
  {c : Fin n → ι} {c₁ : Fin n → κ₁} {c₂ : Fin n → κ₂}

/-- A monomial in variables that are alone in their colour is symmetric. -/
theorem monomialOf_mem_blockInvariants_of_alone {e : Fin n → ℕ}
    (he : ∀ b, e b ≠ 0 → ∀ a, c₂ a = c₂ b → a = b) :
    (monomialOf e : MvPolynomial (Fin n) k) ∈ blockInvariants k c₂ := by
  intro a b hab
  rcases eq_or_ne a b with rfl | hne
  · simp
  simp only [monomialOf, map_prod, map_pow, rename_X]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : e x = 0
  · simp [hx]
  · rw [Equiv.swap_apply_of_ne_of_ne
      (fun h => hne ((he x hx b (hab.symm.trans (congrArg c₂ h.symm))).trans h).symm)
      fun h => hne ((he x hx a (hab.trans (congrArg c₂ h.symm))).trans h)]

/-- A variable alone in its colour has no earlier variable of its colour. -/
theorem earlierCount_eq_zero_of_alone {d : Fin n → κ₁} {b : Fin n}
    (hd : ∀ a, d a = d b → a = b) : earlierCount d b = 0 := by
  classical
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  rw [Finset.mem_filter] at ha
  exact ha.2.1.ne (hd a ha.2.2)

/-- The generator of a product of two block bimodules is central for symmetric polynomials. -/
theorem lact_tmul_blockOne {s : MvPolynomial (Fin n) k} (h₁ : s ∈ blockInvariants k c₁)
    (h₂ : s ∈ blockInvariants k c₂) :
    lact ((blockBimodule k c₁).tensor (blockBimodule k c₂)) s
        (tmul _ _ (blockOne k c₁) (blockOne k c₂)) =
      ract ((blockBimodule k c₁).tensor (blockBimodule k c₂)) s
        (tmul _ _ (blockOne k c₁) (blockOne k c₂)) := by
  rw [lact_tensor_tmul, ract_tensor_tmul, lact_blockOne h₁, ract_tmul, lact_blockOne h₂]

variable [IsDomain k]

omit [IsDomain k] in
/-- The symmetric polynomials of a common coarsening act alike on the generator. -/
theorem lact_tmul_blockOne_of_refines (hr₁ : Refines c₁ c) (hr₂ : Refines c₂ c) :
    ∀ s ∈ blockInvariants k c, lact ((blockBimodule k c₁).tensor (blockBimodule k c₂)) s
        (tmul _ _ (blockOne k c₁) (blockOne k c₂)) =
      ract ((blockBimodule k c₁).tensor (blockBimodule k c₂)) s
        (tmul _ _ (blockOne k c₁) (blockOne k c₂)) :=
  fun _ hs => lact_tmul_blockOne (blockInvariants_le hr₁ hs) (blockInvariants_le hr₂ hs)

omit [IsDomain k] in
/-- The number of earlier variables of a coarsening of disjoint blocks. -/
theorem earlierCount_add_one_eq_mul {c₂ : Fin n → κ₂} (hr₁ : Refines c₁ c) (hr₂ : Refines c₂ c)
    (hsplit : ∀ a b, c a = c b → c₁ a = c₁ b ∨ c₂ a = c₂ b)
    (hdisj : ∀ b, (∀ a, c₁ a = c₁ b → a = b) ∨ ∀ a, c₂ a = c₂ b → a = b) (b : Fin n) :
    earlierCount c b + 1 = (earlierCount c₁ b + 1) * (earlierCount c₂ b + 1) := by
  classical
  rcases hdisj b with hb | hb
  · rw [earlierCount_eq_zero_of_alone hb, zero_add, one_mul]
    refine congrArg (· + 1) (congrArg Finset.card (Finset.filter_congr fun a _ => ?_))
    refine and_congr_right fun hab => ⟨fun e => ?_, fun e => hr₂ _ _ e⟩
    exact (hsplit a b e).resolve_left fun e' => hab.ne (hb a e')
  · rw [earlierCount_eq_zero_of_alone hb, zero_add, mul_one]
    refine congrArg (· + 1) (congrArg Finset.card (Finset.filter_congr fun a _ => ?_))
    refine and_congr_right fun hab => ⟨fun e => ?_, fun e => hr₁ _ _ e⟩
    exact (hsplit a b e).resolve_right fun e' => hab.ne (hb a e')

/-- A translate of the generator, with polynomials in the middle, comes from the coarsening. -/
theorem tmul_blockOne_mem_range (hc₁ : HasIntervalFibres c₁) (hr₁ : Refines c₁ c)
    (hr₂ : Refines c₂ c) (hdisj : ∀ b, (∀ a, c₁ a = c₁ b → a = b) ∨ ∀ a, c₂ a = c₂ b → a = b)
    (f g p q : MvPolynomial (Fin n) k) :
    tmul (blockBimodule k c₁) (blockBimodule k c₂)
        (lact _ f (ract _ g (blockOne k c₁))) (lact _ p (ract _ q (blockOne k c₂))) ∈
      LinearMap.range (subalgebraLift ((blockBimodule k c₁).tensor (blockBimodule k c₂)) _
        (lact_tmul_blockOne_of_refines (k := k) hr₁ hr₂)) := by
  classical
  obtain ⟨a, ha, hsum⟩ := exists_eq_sum_blockExponents hc₁ (g * p)
  have h : tmul (blockBimodule k c₁) (blockBimodule k c₂)
      (lact _ f (ract _ g (blockOne k c₁))) (lact _ p (ract _ q (blockOne k c₂))) =
      ((tmulₗ (blockBimodule k c₁) (blockBimodule k c₂)).flip (ract _ q (blockOne k c₂)))
        (lact _ f (ract _ (g * p) (blockOne k c₁))) := by
    refine Eq.trans ?_ (congrArg (tmul _ _ · _) (lact_ract_comm _ f (g * p) _).symm)
    rw [← ract_tmul, mul_comm g, map_mul (ract _) p, Module.End.mul_apply, lact_ract_comm]
  rw [h, hsum, map_sum, LinearMap.sum_apply, map_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ⟨(f * a e) ⊗ₜ[blockInvariants k c]
    (q * monomialOf e), ?_⟩
  have hm : monomialOf e ∈ blockInvariants k c₂ := by
    refine monomialOf_mem_blockInvariants_of_alone fun b hb a hab => ?_
    rcases hdisj b with h | h
    · exact absurd (Nat.le_zero.1 ((mem_blockExponents.1 he b).trans
        (earlierCount_eq_zero_of_alone h).le)) hb
    · exact h a hab
  change _ = tmul _ _ _ _
  rw [subalgebraLift_tmul, ract_tensor_tmul, lact_tensor_tmul, mul_comm (a e),
    map_mul (lact _) f, Module.End.mul_apply, lact_blockOne (ha e he), map_mul (ract _) q,
    Module.End.mul_apply, ← lact_blockOne hm, ← lact_ract_comm, ← ract_tmul,
    map_mul (ract _) (monomialOf e), Module.End.mul_apply]
  simp only [lact_ract_comm]

/-- **The product of block bimodules of disjoint blocks.** -/
theorem htpyEquiv_blockBimodule_tensor (hc : HasIntervalFibres c) (hc₁ : HasIntervalFibres c₁)
    (hc₂ : HasIntervalFibres c₂) (hr₁ : Refines c₁ c) (hr₂ : Refines c₂ c)
    (hsplit : ∀ a b, c a = c b → c₁ a = c₁ b ∨ c₂ a = c₂ b)
    (hdisj : ∀ b, (∀ a, c₁ a = c₁ b → a = b) ∨ ∀ a, c₂ a = c₂ b → a = b) :
    HtpyEquiv (blockBimodule k c) ((blockBimodule k c₁).tensor (blockBimodule k c₂)) := by
  classical
  have hz := tmul_mem_piece (blockBimodule k c₁) (blockBimodule k c₂)
    (blockOne_mem_piece (k := k) c₁) (blockOne_mem_piece (k := k) c₂)
  rw [add_zero] at hz
  refine htpyEquiv_blockBimodule_of_surjective (z := tmul _ _ (blockOne k c₁) (blockOne k c₂)) hc
    ((hasRightBasis_blockBimodule hc₁).tensor (hasRightBasis_blockBimodule hc₂))
    (by simp [card_blockExponents, earlierCount_add_one_eq_mul hr₁ hr₂ hsplit hdisj,
      Finset.prod_mul_distrib])
    (lact_tmul_blockOne_of_refines hr₁ hr₂)
    hz
    (tensor_blockBimodule_d c₁ c₂) (LinearMap.range_eq_top.1 (Submodule.eq_top_iff'.2 fun t => ?_))
  induction t using tensor_induction with
  | add x y hx hy => exact add_mem hx hy
  | tmul u v =>
    induction u using blockOne_induction with
    | h0 => exact (BimoduleComplex.zero_tmul _ _ v).symm ▸ zero_mem _
    | hadd x y hx hy =>
      exact (BimoduleComplex.add_tmul _ _ x y v).symm ▸ add_mem hx hy
    | hgen f g =>
      induction v using blockOne_induction with
      | h0 => exact (BimoduleComplex.tmul_zero (blockBimodule k c₁) (blockBimodule k c₂) _).symm ▸ zero_mem _
      | hadd x y hx hy =>
        exact (BimoduleComplex.tmul_add _ _ _ x y).symm ▸ add_mem hx hy
      | hgen p q => exact tmul_blockOne_mem_range hc₁ hr₁ hr₂ hdisj f g p q

end Soergel
