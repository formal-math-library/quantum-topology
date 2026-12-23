/-
Lusztig's root vectors and PBW monomials as mirror images of those of the operators `T_i`.
-/
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Canon.QuantumGroup.LusztigPBW
import Canon.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# Root vectors of `T'_{i,-1}` and of `T''_{i,1}`

Two families of braid operators occur in the sources: the operators `T_i = T''_{i,1}` of
`QuantumGroup.braidSubst`, with the root vectors `QuantumGroup.rootVectorE` and the ordered
monomials `QuantumGroup.pbwDividedE` taken in decreasing order, and their inverses `T'_{i,-1}`
of `QuantumGroup.braidSubstInv`, with the root vectors `QuantumGroup.rootVectorInv` and
monomials taken in increasing order.  The two are exchanged by the anti-automorphism of the
quantized enveloping algebra that fixes the `E_j` and the `F_j` and inverts the `K_j`.  Here
this is proved for every word and every algebra `B`, by computing the first family in the
opposite algebra `Bᵐᵒᵖ` with the elements for `K_j` and `K_j⁻¹` exchanged.

## Main results

* `QuantumGroup.rootVectorInv_eq_unop_rootVectorE`: the root vectors.
* `QuantumGroup.prod_dividedPower_rootVectorInv_eq_unop_pbwDividedE`: the ordered monomials in
  their divided powers.
-/

namespace QuantumGroup

open MulOpposite

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]
  (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (C : CartanDatum I)

/-- Divided powers in the opposite algebra are the opposites of the divided powers. -/
theorem dividedPower_op (x : B) (n : ℕ) :
    dividedPowerB v (op x) n = op (dividedPowerB v x n) := by
  simp [dividedPowerB]

/-- Evaluating after a substitution `T_i` is evaluating at the substituted elements. -/
theorem lift_braidSubst_eq_lift (e f g ginv : I → B) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (braidSubst k v C i x) =
      FreeAlgebra.lift k (Sum.elim
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j))))
        (Sum.elim
          (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
          (Sum.elim
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))))) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with j | j | j | j <;> simp

omit [DecidableEq I] in
/-- Evaluating after a substitution `T'_{i,-1}` is evaluating at the substituted elements. -/
theorem lift_braidSubstInv_eq_lift (e f g ginv : I → B) (i : I)
    (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv))) (braidSubstInv k v hv C i x) =
      FreeAlgebra.lift k (Sum.elim
        (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
          (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j))))
        (Sum.elim
          (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
          (Sum.elim
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i
                (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))))) x := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with j | j | j | j <;> simp

section mirror

variable (e f g ginv : I → B)

/-- The value of `T_i` at `E_j`, computed in the opposite algebra, is the opposite of the value
of `T'_{i,-1}` at `E_j`. -/
theorem lift_braidSubst_symbolE_op (i j : I) :
    FreeAlgebra.lift k (Sum.elim (fun j => op (e j)) (Sum.elim (fun j => op (f j))
        (Sum.elim (fun j => op (ginv j)) (fun j => op (g j)))))
      (braidSubst k v C i (FreeAlgebra.ι k (Sum.inl j))) =
    op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
      (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)))) := by
  by_cases h : j = i
  · subst h
    simp [braidSubst, braidSubstInv]
  · simp only [braidSubst, braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, if_neg h,
      map_sum, map_smul, map_mul, Finset.op_sum, map_dividedPower, dividedPower_op, op_smul,
      op_mul, mul_assoc]

/-- The value of `T_i` at `F_j`, computed in the opposite algebra, is the opposite of the value
of `T'_{i,-1}` at `F_j`. -/
theorem lift_braidSubst_symbolF_op (i j : I) :
    FreeAlgebra.lift k (Sum.elim (fun j => op (e j)) (Sum.elim (fun j => op (f j))
        (Sum.elim (fun j => op (ginv j)) (fun j => op (g j)))))
      (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))) =
    op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
      (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))) := by
  by_cases h : j = i
  · subst h
    simp [braidSubst, braidSubstInv]
  · simp only [braidSubst, braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
      if_neg h, map_sum, map_smul, map_mul, Finset.op_sum, map_dividedPower, dividedPower_op,
      op_smul, op_mul, mul_assoc]

variable {g ginv}

/-- The value of `T_i` at `K_j`, computed in the opposite algebra with the elements for `K` and
`K⁻¹` exchanged, is the opposite of the value of `T'_{i,-1}` at `K_j⁻¹`. -/
theorem lift_braidSubst_symbolK_op (hgk : ∀ i j, Commute (g i) (ginv j))
    (hkk : ∀ i j, Commute (ginv i) (ginv j)) (i j : I) :
    FreeAlgebra.lift k (Sum.elim (fun j => op (e j)) (Sum.elim (fun j => op (f j))
        (Sum.elim (fun j => op (ginv j)) (fun j => op (g j)))))
      (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))) =
    op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
      (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))) := by
  simp only [braidSubst, braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
    map_mul, map_pow, op_mul, op_pow]
  have h1 : Commute (op (ginv j)) (op (ginv i) ^ (-C.cartan i j).toNat) :=
    (hkk j i).op.pow_right _
  have h2 : Commute (op (ginv i) ^ (-C.cartan i j).toNat * op (ginv j))
      (op (g i) ^ (C.cartan i j).toNat) :=
    (((hgk i i).symm.op.pow_left _).pow_right _).mul_left ((hgk i j).symm.op.pow_right _)
  rw [h1.eq, h2.eq]

/-- The value of `T_i` at `K_j⁻¹`, computed in the opposite algebra with the elements for `K`
and `K⁻¹` exchanged, is the opposite of the value of `T'_{i,-1}` at `K_j`. -/
theorem lift_braidSubst_symbolKinv_op (hgg : ∀ i j, Commute (g i) (g j))
    (hgk : ∀ i j, Commute (g i) (ginv j)) (i j : I) :
    FreeAlgebra.lift k (Sum.elim (fun j => op (e j)) (Sum.elim (fun j => op (f j))
        (Sum.elim (fun j => op (ginv j)) (fun j => op (g j)))))
      (braidSubst k v C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))) =
    op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
      (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))))) := by
  simp only [braidSubst, braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
    map_mul, map_pow, op_mul, op_pow]
  have h1 : Commute (op (g j)) (op (g i) ^ (-C.cartan i j).toNat) :=
    (hgg j i).op.pow_right _
  have h2 : Commute (op (g i) ^ (-C.cartan i j).toNat * op (g j))
      (op (ginv i) ^ (C.cartan i j).toNat) :=
    (((hgk i i).op.pow_left _).pow_right _).mul_left ((hgk j i).op.pow_right _)
  rw [h1.eq, h2.eq]

/-- Elements of the submonoid generated by a set of pairwise commuting elements commute. -/
theorem commute_of_mem_closure {M : Type*} [Monoid M] {s : Set M}
    (hs : ∀ a ∈ s, ∀ b ∈ s, Commute a b) {x y : M} (hx : x ∈ Submonoid.closure s)
    (hy : y ∈ Submonoid.closure s) : Commute x y := by
  have h : ∀ a ∈ s, Commute a y := fun a ha =>
    Submonoid.closure_induction (fun b hb => hs a ha b hb) (Commute.one_right a)
      (fun _ _ _ _ h1 h2 => h1.mul_right h2) hy
  exact Submonoid.closure_induction (fun a ha => h a ha) (Commute.one_left y)
    (fun _ _ _ _ h1 h2 => h1.mul_left h2) hx

variable (g ginv)

/-- The root vectors of `T'_{i,-1}` are the opposites of the root vectors of `T_i` computed in
the opposite algebra, when the elements for the `K_j` and the `K_j⁻¹` commute pairwise. -/
theorem rootVectorInv_eq_unop_rootVectorE_of_commute_range
    (hs : ∀ a ∈ Set.range g ∪ Set.range ginv, ∀ b ∈ Set.range g ∪ Set.range ginv, Commute a b)
    (w : List I) (r : Fin w.length) :
    rootVectorInv v hv C e f g ginv w r =
      unop (rootVectorE v C (fun j => op (e j)) (fun j => op (f j)) (fun j => op (ginv j))
        (fun j => op (g j)) w r) := by
  induction w generalizing e f g ginv with
  | nil => exact r.elim0
  | cons i w ih =>
    obtain ⟨r, hr⟩ := r
    cases r with
    | zero => simp [rootVectorInv, rootVectorE]
    | succ r =>
      have hr' : r < w.length := by simpa using hr
      have hgg : ∀ a b, Commute (g a) (g b) := fun a b =>
        hs _ (Or.inl ⟨a, rfl⟩) _ (Or.inl ⟨b, rfl⟩)
      have hgk : ∀ a b, Commute (g a) (ginv b) := fun a b =>
        hs _ (Or.inl ⟨a, rfl⟩) _ (Or.inr ⟨b, rfl⟩)
      have hkk : ∀ a b, Commute (ginv a) (ginv b) := fun a b =>
        hs _ (Or.inr ⟨a, rfl⟩) _ (Or.inr ⟨b, rfl⟩)
      have h1 : rootVectorInv v hv C e f g ginv (i :: w) ⟨r + 1, hr⟩ =
          rootVectorInv v hv C
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j)))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))))))
            (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))))))
            w ⟨r, hr'⟩ := by
        simp only [rootVectorInv, List.take_succ_cons, List.foldr_cons, List.get_eq_getElem,
          List.getElem_cons_succ]
        exact lift_braidSubstInv_eq_lift v hv C e f g ginv i _
      have h2 : rootVectorE v C (fun j => op (e j)) (fun j => op (f j)) (fun j => op (ginv j))
            (fun j => op (g j)) (i :: w) ⟨r + 1, hr⟩ =
          rootVectorE v C
            (fun j => op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inl j)))))
            (fun j => op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))))
            (fun j => op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))))
            (fun j => op (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
              (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))))))
            w ⟨r, hr'⟩ := by
        simp only [rootVectorE, List.take_succ_cons, List.foldr_cons, List.get_eq_getElem,
          List.getElem_cons_succ]
        rw [lift_braidSubst_eq_lift]
        simp only [lift_braidSubst_symbolE_op v hv C e f g ginv,
          lift_braidSubst_symbolF_op v hv C e f g ginv,
          lift_braidSubst_symbolK_op v hv C e f hgk hkk,
          lift_braidSubst_symbolKinv_op v hv C e f hgg hgk]
      rw [h1, h2]
      refine ih _ _ _ _ ?_ ⟨r, hr'⟩
      have hmem : ∀ x ∈ Set.range (fun j => FreeAlgebra.lift k
            (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))))) ∪
          Set.range (fun j => FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))
            (braidSubstInv k v hv C i (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))))),
          x ∈ Submonoid.closure (Set.range g ∪ Set.range ginv) := by
        have hg : ∀ j, g j ∈ Submonoid.closure (Set.range g ∪ Set.range ginv) := fun j =>
          Submonoid.subset_closure (Or.inl ⟨j, rfl⟩)
        have hk : ∀ j, ginv j ∈ Submonoid.closure (Set.range g ∪ Set.range ginv) := fun j =>
          Submonoid.subset_closure (Or.inr ⟨j, rfl⟩)
        rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · simp only [braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
            map_mul, map_pow]
          exact mul_mem (mul_mem (hg j) (pow_mem (hg i) _)) (pow_mem (hk i) _)
        · simp only [braidSubstInv, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
            map_mul, map_pow]
          exact mul_mem (mul_mem (hk j) (pow_mem (hk i) _)) (pow_mem (hg i) _)
      exact fun a ha b hb => commute_of_mem_closure hs (hmem a ha) (hmem b hb)

/-- **Lusztig's root vectors are the mirror images of the root vectors of the operators `T_i`.**
For every word `w`, the root vector `T'_{w_0,-1} ⋯ T'_{w_(r-1),-1} (E_(w_r))` of
`rootVectorInv`, evaluated at four families `e`, `f`, `g`, `ginv` of elements of `B` of which
the last two consist of commuting elements, is the root vector `T_(w_0) ⋯ T_(w_(r-1)) (E_(w_r))`
of `rootVectorE` evaluated in the opposite algebra at `e`, `f`, `ginv`, `g`: the two
constructions are exchanged by reversing all products and exchanging `K_j` with `K_j⁻¹`. -/
theorem rootVectorInv_eq_unop_rootVectorE (hgg : ∀ i j, Commute (g i) (g j))
    (hgk : ∀ i j, Commute (g i) (ginv j)) (hkk : ∀ i j, Commute (ginv i) (ginv j))
    (w : List I) (r : Fin w.length) :
    rootVectorInv v hv C e f g ginv w r =
      unop (rootVectorE v C (fun j => op (e j)) (fun j => op (f j)) (fun j => op (ginv j))
        (fun j => op (g j)) w r) := by
  refine rootVectorInv_eq_unop_rootVectorE_of_commute_range v hv C e f g ginv ?_ w r
  rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b (⟨j, rfl⟩ | ⟨j, rfl⟩)
  exacts [hgg i j, hgk i j, (hgk j i).symm, hkk i j]

/-- **Lusztig's ordered monomials are the mirror images of those of the operators `T_i`.**  The
product, in increasing order, of the divided powers of the root vectors of `rootVectorInv` is
the monomial `pbwDividedE`, a product in decreasing order, of the root vectors of `rootVectorE`
computed in the opposite algebra with the elements for `K_j` and `K_j⁻¹` exchanged. -/
theorem prod_dividedPower_rootVectorInv_eq_unop_pbwDividedE (hgg : ∀ i j, Commute (g i) (g j))
    (hgk : ∀ i j, Commute (g i) (ginv j)) (hkk : ∀ i j, Commute (ginv i) (ginv j))
    (w : List I) (c : Fin w.length → ℕ) :
    (List.ofFn fun r : Fin w.length =>
        dividedPowerB (v ^ C.d (w.get r)) (rootVectorInv v hv C e f g ginv w r) (c r)).prod =
      unop (pbwDividedE v C (fun j => op (e j)) (fun j => op (f j)) (fun j => op (ginv j))
        (fun j => op (g j)) w c) := by
  rw [pbwDividedE, unop_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
  rw [Function.comp_apply, rootVectorInv_eq_unop_rootVectorE v hv C e f g ginv hgg hgk hkk,
    ← op_inj, ← dividedPower_op, op_unop, op_unop]

end mirror

end QuantumGroup
