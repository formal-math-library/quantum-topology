/-
The braid automorphism of a word that carries a simple root to a simple root.
-/
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid
import Canon.Lemmas.RootSystem.Opposition

/-!
# Exact values of the braid automorphisms on the generators over `ℚ(q)`

Let `C` be a Cartan datum of finite type and let `b ++ [l]` be a reduced word such that the
product of the reflections of `b` sends `α_l` to a simple root `α_m`.  The braid automorphism
`T_b` of the quantum group over `ℚ(q)` sends `E_l` to `E_m` and `F_l` to `F_m`, without a
scalar (`Uq.braidWord_E_eq_of_wordProd`, `Uq.braidWord_F_eq_of_wordProd`).

The scalar is found in `V(ϖ_l)`: the two reduced words `b ++ [l]` and `m :: b` have the same
product, so the extremal vectors `T_b T_l v` and `T_m T_b v` of `V(ϖ_l)` agree
(`IntegrableModule.RootForm.prod_map_braidOp_vector_eq`), and the first is a multiple of
`T_b(F_l) T_b v`, the second the same multiple of `F_m T_b v`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- Words with the same product have reversed words with the same product. -/
theorem wordProd_reverse_congr {l l' : List I} (h : C.wordProd l = C.wordProd l') :
    C.wordProd l.reverse = C.wordProd l'.reverse := by
  refine AddMonoidHom.ext fun μ => C.wordProd_injective l ?_
  rw [C.wordProd_apply_reverse, h, C.wordProd_apply_reverse]

/-- A word that sends a simple root to a simple root preserves its symmetrizer. -/
theorem d_eq_of_wordProd_single {b : List I} {l m : I}
    (h : C.wordProd b (Finsupp.single l 1) = Finsupp.single m 1) : C.d l = C.d m := by
  have h1 := C.latticeForm_wordProd b (Finsupp.single l 1) (Finsupp.single l 1)
  rw [h, latticeForm_single_single, latticeForm_single_single, C.cartan_diag,
    C.cartan_diag] at h1
  exact_mod_cast (show (C.d l : ℤ) = C.d m by linarith)

/-- If `b` sends `α_l` to `α_m` and `b ++ [l]` is reduced, then `m :: b` is reduced. -/
theorem IsReducedWord.cons_of_wordProd_single {b : List I} {l m : I}
    (hb : C.IsReducedWord (b ++ [l]))
    (h : C.wordProd b (Finsupp.single l 1) = Finsupp.single m 1) : C.IsReducedWord (m :: b) :=
  IsReducedWord.of_wordProd_eq hb (C.wordProd_append_singleton_eq_cons b l m h).symm (by simp)

end CartanDatum

namespace IntegrableModule.RootForm

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- The extremal vectors of two reduced words with the same product of reflections are
equal. -/
theorem extremalVector_eq_of_wordProd_eq (hC : C.IsFiniteType) {l l' : List I}
    (hl : C.IsReducedWord l) (hl' : C.IsReducedWord l') (h : C.wordProd l = C.wordProd l') :
    extremalVector C n l = extremalVector C n l' := by
  have hmem : ∀ {w : List I}, C.IsReducedWord w →
      extremalVector C n w ∈ globalBasis C n ∧
        (w.reverse.map (braidOp C n)).prod (extremalVector C n w) = vector C n := by
    intro w hw
    obtain ⟨ν, -, -, hS⟩ := prod_braidOp_extremalVector C n hC hw
    obtain ⟨x, hx, hSx⟩ := exists_mem_globalBasis_prod_map_braidOp_eq_vector C n hC
      (CartanDatum.IsReducedWord.reverse C hw)
    rw [prod_map_braidOp_injective C n hC w.reverse (hS.trans hSx.symm)]
    exact ⟨hx, hSx⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_of_prod_map_braidOp_eq_vector C n hC
    (C.wordProd_reverse_congr h) (hmem hl).2 (hmem hl').2
  have hli := ((global_basis_existence_of_globalInv (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)).2.2.2.2.2.2 n).2.2.2.2.1
  have h1 : (1 : RatFunc ℚ) •
      ((⟨_, (hmem hl').1⟩ : globalBasis C n) : IntegrableModule.RootForm C n) =
      c • ((⟨_, (hmem hl).1⟩ : globalBasis C n) : IntegrableModule.RootForm C n) := by
    rw [one_smul]
    exact hc
  have h2 := hli.eq_of_smul_apply_eq_smul_apply 1 c ⟨_, (hmem hl').1⟩ ⟨_, (hmem hl).1⟩
    one_ne_zero h1
  exact (congrArg Subtype.val h2).symm

/-- Two reduced words with the same product of reflections send the highest weight vector to
the same vector: `T_{i_k} ⋯ T_{i_1} v_λ = T_{j_k} ⋯ T_{j_1} v_λ`. -/
theorem prod_map_braidOp_vector_eq (hC : C.IsFiniteType) {l l' : List I}
    (hl : C.IsReducedWord l) (hl' : C.IsReducedWord l') (h : C.wordProd l = C.wordProd l') :
    (l.map (braidOp C n)).prod (vector C n) = (l'.map (braidOp C n)).prod (vector C n) := by
  obtain ⟨ν, hν, e⟩ := prod_braidOp_vector C n hC hl
  obtain ⟨ν', hν', e'⟩ := prod_braidOp_vector C n hC hl'
  rw [← extremalVector_eq_of_wordProd_eq C n hC hl hl' h] at hν' e'
  obtain rfl := eq_of_mem_weightSpace_of_mem_weightSpace C n
    (extremalVector_ne_zero C n hC hl) hν hν'
  rw [e, e']

/-- The braid operators of a word implement the braid automorphism of the word on the image of
every element of the free algebra of the generators. -/
theorem prod_map_braidOp_mul_uqRep (hC : C.IsFiniteType) (u : List I)
    (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) :
    (u.map (braidOp C n)).prod * Carrier.uqRep C n (FreeAlgebra.lift (RatFunc ℚ)
        (Sum.elim (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C))
          (Sum.elim (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C))
            (Sum.elim (fun j => Uq.K (RatFunc ℚ)
                (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
                (Finsupp.single j 1))
              (fun j => Uq.K (RatFunc ℚ)
                (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
                (Finsupp.single j (-1)))))) x) =
      Carrier.uqRep C n (Uq.braidWord (RatFunc ℚ) _ hC mk0_X_pow_ne_one u (FreeAlgebra.lift
        (RatFunc ℚ)
        (Sum.elim (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C))
          (Sum.elim (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C))
            (Sum.elim (fun j => Uq.K (RatFunc ℚ)
                (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
                (Finsupp.single j 1))
              (fun j => Uq.K (RatFunc ℚ)
                (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
                (Finsupp.single j (-1)))))) x)) *
        (u.map (braidOp C n)).prod := by
  have hq := mk0_X_pow_ne_one
  have h := prod_map_braidOp_mul_lift C n hC u x
  rw [← uqRep_lift, ← uqRep_lift, Uq.lift_foldr_braidSubst hq
    (fun i => (Uq.braid (RatFunc ℚ) _ hC hq i : _ →ₐ[RatFunc ℚ] _))
    (fun i j => Uq.braid_E hC hq i j) (fun i j => Uq.braid_F hC hq i j)
    (fun i μ => Uq.braid_K hC hq i μ), ← Uq.braidWord_eq_foldr] at h
  exact h

end IntegrableModule.RootForm

namespace Uq

open Finsupp IntegrableModule IntegrableModule.RootForm

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- If `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, then `T_b F_l = F_m` over `ℚ(q)`. -/
theorem braidWord_F_eq_of_wordProd (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ n ≠ 1)
    {b : List I} {l m : I} (hb : C.IsReducedWord (b ++ [l]))
    (h : C.wordProd b (single l 1) = single m 1) :
    braidWord (RatFunc ℚ) _ hC hq b (F (RatFunc ℚ) _ (RootDatum.rootLattice C) l) =
      F (RatFunc ℚ) _ (RootDatum.rootLattice C) m := by
  obtain ⟨c, -, hc⟩ := exists_braidWord_F_eq_smul (k := RatFunc ℚ)
    (q := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hC hq hb h
  suffices hc1 : c = 1 by rw [hc, hc1, one_smul]
  have hmb := CartanDatum.IsReducedWord.cons_of_wordProd_single C hb h
  have hd := C.d_eq_of_wordProd_single h
  obtain ⟨n, hn⟩ : ∃ n : I → ℕ, n l = 1 := ⟨fun _ => 1, rfl⟩
  set v := vector C n
  set η := (b.map (braidOp C n)).prod v with hη
  -- the highest weight vector at `l`
  have hKv : opK C n l v =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d l : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ ((1 : ℕ) : ℤ) • v := by
    rw [opK_vector, Units.val_pow_eq_pow_val, Units.val_mk0, zpow_natCast, hn, mul_one, pow_one]
  -- the vector `η` at `m`
  have hSF : ∀ z, (b.map (braidOp C n)).prod (opF C n l z) =
      c • opF C n m ((b.map (braidOp C n)).prod z) := by
    intro z
    have h1 := LinearMap.congr_fun (prod_map_braidOp_mul_uqRep C n hC b
      (FreeAlgebra.ι (RatFunc ℚ) (Sum.inr (Sum.inl l)))) z
    rw [Module.End.mul_apply, Module.End.mul_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
      Sum.elim_inl, uqRep_F] at h1
    rw [h1, hc, map_smul, uqRep_F, LinearMap.smul_apply]
  have hSK : opK C n m η =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d m : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ ((1 : ℕ) : ℤ) • η := by
    have h1 := LinearMap.congr_fun (prod_map_braidOp_mul_uqRep C n hC b
      (FreeAlgebra.ι (RatFunc ℚ) (Sum.inr (Sum.inr (Sum.inl l))))) v
    rw [Module.End.mul_apply, Module.End.mul_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
      Sum.elim_inr, Sum.elim_inl, uqRep_K_single, braidWord_K, h, uqRep_K_single, hKv, map_smul,
      hd] at h1
    exact h1.symm
  have hE : opE C n m η = 0 := opE_prod_map_braidOp_apply_vector C n hC hmb
  have hm' := braidOp_apply_of_opE_eq_zero C n hC m hSK hE
  have hl' := braidOp_apply_of_opE_eq_zero C n hC l hKv (opE_vector C n l)
  rw [dividedPower_one] at hm' hl'
  have key := prod_map_braidOp_vector_eq C n hC hb hmb
    (C.wordProd_append_singleton_eq_cons b l m h)
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    Module.End.mul_apply, List.map_cons, List.prod_cons, Module.End.mul_apply, ← hη, hl',
    map_smul, hSF, ← hη, hm', ← hd, smul_comm] at key
  have hne : braidOp C n m η ≠ 0 := fun h0 => vector_ne_zero C n
    (prod_map_braidOp_injective C n hC (m :: b)
      (by rw [List.map_cons, List.prod_cons, Module.End.mul_apply, map_zero]; exact h0))
  rw [hm', ← hd] at hne
  have h2 := sub_eq_zero.mpr key
  conv at h2 => lhs; arg 2; rw [← one_smul (RatFunc ℚ) (_ • opF C n m η)]
  rw [← sub_smul] at h2
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)

/-- If `b ++ [l]` is reduced and `b` sends `α_l` to `α_m`, then `T_b E_l = E_m` over `ℚ(q)`. -/
theorem braidWord_E_eq_of_wordProd (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ n ≠ 1)
    {b : List I} {l m : I} (hb : C.IsReducedWord (b ++ [l]))
    (h : C.wordProd b (single l 1) = single m 1) :
    braidWord (RatFunc ℚ) _ hC hq b (E (RatFunc ℚ) _ (RootDatum.rootLattice C) l) =
      E (RatFunc ℚ) _ (RootDatum.rootLattice C) m := by
  obtain ⟨c, -, hc⟩ := exists_braidWord_E_eq_smul (k := RatFunc ℚ)
    (q := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hC hq hb h
  suffices hc1 : c = 1 by rw [hc, hc1, one_smul]
  set q : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  have hF := braidWord_F_eq_of_wordProd hC hq hb h
  have e1 := congrArg (braidWord (RatFunc ℚ) q hC hq b)
    (E_mul_F_sub (k := RatFunc ℚ) (q := q) (R := RootDatum.rootLattice C) l)
  rw [map_sub, map_mul, map_mul, hc, hF, map_smul, map_sub, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, E_mul_F_sub, C.d_eq_of_wordProd_single h] at e1
  have hK : ∀ ε : ℤ, braidWord (RatFunc ℚ) q hC hq b
      (K (RatFunc ℚ) q (RootDatum.rootLattice C) (single l ε)) =
      K (RatFunc ℚ) q (RootDatum.rootLattice C) (single m ε) := by
    intro ε
    rw [braidWord_K, ← smul_single_one l ε, map_zsmul, h, smul_single_one]
  change _ = _ • (braidWord _ q hC hq b (K _ q _ (single l 1)) -
    braidWord _ q hC hq b (K _ q _ (-single l 1))) at e1
  rw [← single_neg, hK, hK, single_neg] at e1
  have hm : (RootDatum.rootLattice C).root m = single m 1 := rfl
  rw [← hm] at e1
  have hne : (((q ^ C.d m : (RatFunc ℚ)ˣ) : RatFunc ℚ) - ((q ^ C.d m)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
      (K (RatFunc ℚ) q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root m) -
        K (RatFunc ℚ) q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root m)) ≠ 0 := by
    refine smul_ne_zero (inv_ne_zero fun h0 => ?_) (sub_ne_zero.mpr fun h0 => ?_)
    · have h1 : q ^ C.d m = (q ^ C.d m)⁻¹ := Units.ext (sub_eq_zero.mp h0)
      rw [eq_inv_iff_mul_eq_one, ← pow_add] at h1
      exact hq _ (by have := C.d_pos m; omega) h1
    · have h1 := DFunLike.congr_fun (K_injective _ _ _ h0) m
      rw [hm, Finsupp.neg_apply, single_eq_same] at h1
      omega
  have h2 := sub_eq_zero.mpr e1
  conv at h2 => lhs; arg 2; rw [← one_smul (RatFunc ℚ) (_ • (_ - _))]
  rw [← sub_smul] at h2
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)

end Uq

end QuantumGroup
