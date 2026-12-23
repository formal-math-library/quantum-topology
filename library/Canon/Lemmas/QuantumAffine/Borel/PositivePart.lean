import Canon.Lemmas.QuantumAffine.Borel.TensorSeparation
import Canon.Lemmas.QuantumAffine.TrivialModule
import Canon.Lemmas.QuantumGroup.GabberKac
import Canon.Lemmas.QuantumGroup.PBW.Stable
import Canon.Lemmas.QuantumGroup.Reducibility.WordsReverse

/-!
# The raising part of the quantum loop algebra

The value at the raising generators of the affine diagram of a combination of words vanishes in
the quantum loop algebra exactly for the combinations in the radical of the form of the affine
datum, and the raising part is free over the monomials in the `k_i`.

## Main statements

* `QuantumGroup.QuantumAffine.toLoop_eval_affineE_eq_zero`: the radical goes to zero.
* `QuantumGroup.QuantumAffine.mem_radical_of_sum_eq_zero`: the kernel is the radical, weightwise.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {l : List I} {j : I}

omit [DecidableEq I] in
/-- The monomial of a multiple of a weight. -/
theorem kWeight_mul_kWeight (μ ν : I → ℤ) :
    (kWeight C q μ : QuantumAffine C q) * (kWeight C q ν : QuantumAffine C q) =
      (kWeight C q (μ + ν) : QuantumAffine C q) := by
  rw [kWeight_add, Units.val_mul]

/-- The constant term of a combination that acts by zero on all modules vanishes. -/
theorem apply_nil_of_mem_moduleKernel {y₀ : List (Option I) →₀ ℂ}
    (hx : y₀ ∈ moduleKernel C q l j) : y₀ [] = 0 := by
  classical
  obtain ⟨V, hV⟩ := exists_isTrivialModule (C := C) (q := q)
  have hz : ∀ (i : I) r s (v : V), x C q s i r • v = 0 := fun i r s v => (hV.2 v i).2 s r
  have hfold : ∀ (t : List I) (v : V),
      (t.foldr (wOperator C q (-1)) (QuantumAffine.x C q (-1) j 1)) • v = 0 := by
    intro t
    induction t with
    | nil => exact fun v => hz j 1 (-1) v
    | cons i t ih =>
      intro v
      simp only [List.foldr_cons, wOperator, sub_smul, mul_smul, smul_zero, sub_self, hz, ih]
  have he : ∀ o (v : V), affineE C q l j o • v = 0 := by
    rintro (_ | i) v
    · rw [affineE, eZero, mul_smul]
      exact hfold l _
    · exact hz i 0 1 v
  have hev : ∀ (y : List (Option I) →₀ ℂ) (v : V),
      Words.eval (affineE C q l j) y • v = y [] • v := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => intro v; simp [map_add, add_smul, ha, hb]
    | single w c =>
      intro v
      cases w with
      | nil => simp [Words.eval_single]
      | cons o w =>
        rw [← Words.consL_single, Words.eval_consL, Words.consL_apply_nil, zero_smul, mul_smul,
          he]
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact (smul_eq_zero.1 ((hev y₀ v).symm.trans (mem_moduleKernel.1 hx V v))).resolve_right hv

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (hpath : IsHighestRootPath C l j)
include hC hind hq hpath

/-- The left derivatives of a combination that acts by zero on all modules act by zero. -/
theorem derL_mem_moduleKernel {x : List (Option I) →₀ ℂ} (hx : x ∈ moduleKernel C q l j)
    (o : Option I) :
    Words.derL q (C.affineExtension hC hind) o x ∈ moduleKernel C q l j := by
  classical
  set D := C.affineExtension hC hind
  set R := RootDatum.rootLattice D
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  set μ : I → ℤ := C.finiteWeight (R.root o)
  have hqd : q ^ D.d o ≠ 1 ∧ (q ^ D.d o) ^ 2 ≠ 1 := by
    have h : ¬ IsOfFinOrder (q ^ D.d o) := fun h => hq (h.of_pow (D.d_pos o).ne')
    exact ⟨fun h1 => h (h1 ▸ IsOfFinOrder.one),
      fun h2 => h (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h2⟩)⟩
  have hc : Words.cst q D o ≠ 0 := by
    simp only [Words.cst]
    refine inv_ne_zero (sub_ne_zero.2 fun h => hqd.2 ?_)
    have h' := congrArg (q ^ D.d o * ·) (Units.ext h)
    simpa [sq] using h'
  have hμ : μ + μ ≠ 0 := by
    intro h
    have h0 : μ = 0 := funext fun i => by
      have := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      omega
    have hroot : R.root o = Finsupp.single o 1 := rfl
    cases o with
    | none =>
      rw [show μ = -C.highestRoot from by
        simp only [μ, hroot, CartanDatum.finiteWeight_single_none], neg_eq_zero] at h0
      exact (C.ne_zero_of_mem_roots (hC.isGreatest_highestRoot hind).1) h0
    | some i =>
      rw [show μ = Pi.single i 1 from by
        simp only [μ, hroot, CartanDatum.finiteWeight_single_some]] at h0
      simpa using congrFun h0 i
  set r := Words.derR q D o x
  refine mem_moduleKernel_of_sum hC hind hq hpath {μ + μ, 0}
    (fun ν => if ν = 0 then -Words.derL q D o x else Words.twist q D o r) (fun M m => ?_)
    (ν := (0 : I → ℤ)) (by simp) |> fun h => by simpa using h
  -- the module as a representation of the quantum group of the affine datum
  let π : QuantumAffine C q →ₐ[ℂ] End ℂ M := Algebra.lsmul ℂ ℂ M
  let ρ : Uq ℂ q R →ₐ[ℂ] End ℂ M :=
    (Loop.descend C q π (LinearMap.ext M.typeOne.1)).comp Ψ
  have hρE : (fun o => ρ (Uq.E ℂ q R o)) = fun o => π (affineE C q l j o) := by
    funext o
    cases o with
    | none => simp only [ρ, R, D, AlgHom.comp_apply, hΨ.map_E_none, Loop.descend_toLoop, affineE]
    | some i => simp only [ρ, R, D, AlgHom.comp_apply, hΨ.map_E i, Loop.descend_toLoop, affineE]
  have hρK : ∀ a, ρ (Uq.K ℂ q R a) = π (kWeight C q (C.finiteWeight a) : QuantumAffine C q) :=
    fun a => by simp only [ρ, R, D, AlgHom.comp_apply, hΨ.map_K, Loop.descend_toLoop]
  have hev : ∀ y, Words.eval (fun o => ρ (Uq.E ℂ q R o)) y =
      π (Words.eval (affineE C q l j) y) := fun y => by rw [hρE, ← Words.map_eval]
  have hrep := Words.isPreRep_map ρ (Uq.isPreRep_generators (k := ℂ) (q := q) (R := R))
  have h0 : Words.eval (fun o => ρ (Uq.E ℂ q R o)) x = 0 := by
    rw [hev]
    exact LinearMap.ext fun m => mem_moduleKernel.1 hx M m
  have hcomm := Words.eval_e_mul_f hrep o x
  rw [h0, zero_mul, mul_zero, sub_zero, eq_comm, smul_eq_zero, or_iff_right hc, sub_eq_zero]
    at hcomm
  have htw : ρ (Uq.K ℂ q R (R.root o)) * Words.eval (fun o => ρ (Uq.E ℂ q R o)) r =
      Words.eval (fun o => ρ (Uq.E ℂ q R o)) (Words.twist q D o r) *
        ρ (Uq.K ℂ q R (R.root o)) := by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]
    | single w c =>
      rw [Words.g_root_mul_eval_e hrep, Words.twist_single, map_smul, smul_mul_assoc]
  have key : ρ (Uq.K ℂ q R (R.root o)) * (Words.eval (fun o => ρ (Uq.E ℂ q R o)) r *
      ρ (Uq.K ℂ q R (R.root o))) = Words.eval (fun o => ρ (Uq.E ℂ q R o)) (Words.derL q D o x) := by
    rw [hcomm, ← mul_assoc, Words.g_mul_g_neg hrep, one_mul]
  rw [← mul_assoc, htw, mul_assoc, ← map_mul ρ, Uq.K_mul_K, hρK, map_add, hev, hev, ← map_mul π]
    at key
  have key' := LinearMap.congr_fun key m
  rw [Finset.sum_pair hμ, if_neg hμ, if_pos rfl, map_neg, kWeight_zero, Units.val_one, mul_one,
    neg_smul, add_neg_eq_zero]
  exact key'

/-- **A combination that acts by zero on all modules lies in the radical.** -/
theorem mem_radical_of_mem_moduleKernel {x : List (Option I) →₀ ℂ}
    (hx : x ∈ moduleKernel C q l j) :
    x ∈ Words.radical q (C.affineExtension hC hind) := by
  classical
  suffices h : ∀ (n : ℕ) (x : List (Option I) →₀ ℂ), (∀ w ∈ x.support, w.length ≤ n) →
      x ∈ moduleKernel C q l j → x ∈ Words.radical q (C.affineExtension hC hind) from
    h (x.support.sup List.length) x (fun w hw => Finset.le_sup hw) hx
  intro n
  induction n with
  | zero =>
    intro x hn hx
    suffices hx0 : x = 0 from hx0 ▸ zero_mem _
    ext w
    by_cases hw : w ∈ x.support
    · obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hn w hw))
      exact apply_nil_of_mem_moduleKernel hx
    · exact Finsupp.notMem_support_iff.1 hw
  | succ n ih =>
    intro x hn hx
    refine Words.mem_radical_of_derL_eq_zero q _ (apply_nil_of_mem_moduleKernel hx) fun o =>
      ih _ ?_ (derL_mem_moduleKernel hC hind hq hpath hx o)
    intro w hw
    have hlen : Words.derL q (C.affineExtension hC hind) o x ∈
        Finsupp.supported ℂ ℂ {w : List (Option I) | w.length ≤ n} := by
      conv_rhs => rw [← Finsupp.sum_single x]
      rw [Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun u hu => ?_
      have hu' := hn u hu
      by_cases ho : o ∈ (u : Multiset (Option I))
      · obtain ⟨ν, hν⟩ := Multiset.exists_cons_of_mem ho
        have hm := Words.derL_mem_wt q (C.affineExtension hC hind)
          (hν ▸ Words.single_mem_wt u (x u))
        unfold Words.wt at hm
        refine (Submodule.span_le.2 ?_) hm
        rintro _ ⟨v, hv, rfl⟩
        refine Finsupp.single_mem_supported ℂ 1 ?_
        have := congrArg Multiset.card (hv : (v : Multiset (Option I)) = ν)
        have h' := congrArg Multiset.card hν
        simp only [Multiset.coe_card, Multiset.card_cons] at this h'
        show v.length ≤ n
        omega
      · rw [Words.derL_eq_zero_of_notMem q _ (Words.single_mem_wt u (x u)) ho]
        exact zero_mem _
    exact hlen hw

/-- **The raising part is free over the monomials in the `k_i`, with kernel in the radical.** -/
theorem mem_radical_of_sum_eq_zero (S : Finset (I → ℤ))
    (xs : (I → ℤ) → List (Option I) →₀ ℂ)
    (h : ∑ ν ∈ S, toLoop C q
      (Words.eval (affineE C q l j) (xs ν) * (kWeight C q ν : QuantumAffine C q)) = 0)
    {ν : I → ℤ} (hν : ν ∈ S) : xs ν ∈ Words.radical q (C.affineExtension hC hind) := by
  refine mem_radical_of_mem_moduleKernel hC hind hq hpath
    (mem_moduleKernel_of_sum hC hind hq hpath S xs (fun M m => ?_) hν)
  have h' := map_eq_of_toLoop (π := (Algebra.lsmul ℂ ℂ M : QuantumAffine C q →ₐ[ℂ] End ℂ M))
    (LinearMap.ext M.typeOne.1) (v := (0 : QuantumAffine C q))
    (u := ∑ ν ∈ S, Words.eval (affineE C q l j) (xs ν) * (kWeight C q ν : QuantumAffine C q))
    (by rw [map_sum, map_zero]; exact h)
  rw [← Finset.sum_smul]
  exact LinearMap.congr_fun (h'.trans (map_zero _)) m

/-- **The radical of the affine datum goes to zero.** -/
theorem toLoop_eval_affineE_eq_zero {x : List (Option I) →₀ ℂ}
    (hx : x ∈ Words.radical q (C.affineExtension hC hind)) :
    toLoop C q (Words.eval (affineE C q l j) x) = 0 := by
  classical
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  let R := RootDatum.rootLattice (C.affineExtension hC hind)
  have h := (Words.eval_E_eq_zero_iff q R x).2 (Words.radical_eq_serreSub_of_fintype R
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    (LatticeDatum.exists_weight_root_ne_zero _) ▸ hx)
  have h' := congrArg Ψ h
  rw [map_zero, Words.map_eval] at h'
  rw [Words.map_eval, ← h']
  refine congrArg (fun f => Words.eval f x) (funext fun o => ?_)
  cases o with
  | none => simpa only [affineE] using hΨ.map_E_none.symm
  | some i => simpa only [affineE] using (hΨ.map_E i).symm

end QuantumGroup.QuantumAffine
