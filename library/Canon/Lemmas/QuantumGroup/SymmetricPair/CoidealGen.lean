/-
The coproduct of the generators of a quantum symmetric pair coideal subalgebra.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.Basic
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coproduct
import Canon.Lemmas.QuantumGroup.LusztigPBW.BraidSubstInv
import Canon.Lemmas.QuantumGroup.UhIntegral.Generic
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.RingTheory.Bialgebra.RightCoideal

/-!
# The coproduct of the generators `B_i`

If `w` is a word in the letters of `X`, `w ++ [i]` is reduced and `i ∉ X`, then `T_w (E_i)` lies
in `U⁺` in degree `w α_i` (`Uq.braidImageE_mem_posSub_and_gradedPart`), and `derR j` kills it for
the first letter `j` of `w` (`Uq.derRU_braidImageE_cons`).  When all `derR j`, `j ∈ X`, kill it,
`Δ B_i - B_i ⊗ K_i⁻¹` lies in `P_Θ ⊗ U` (`Uq.comulOp_coidealGen_sub_mem`), so `B_{c,s}` is a right
coideal (`Uq.wordSubalgebra_isRightCoideal`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
include hC hq

/-- In finite type the kernel of the evaluation of words in the `E_i` is the radical. -/
theorem eval_E_eq_zero_iff_mem_radical (x : List I →₀ k) :
    Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C :=
  eval_E_eq_zero_iff hq (fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx) x

/-- `T_w (E_i)` for a reduced word `w ++ [i]` that begins with `j` is killed by `derR j`. -/
theorem derRU_braidImageE_cons {j i : I} {v : List I} (hr : C.IsReducedWord (j :: (v ++ [i]))) :
    braidImageE k q C (j :: v) i ∈ kerR q (RootDatum.rootLattice C) j := by
  have hT := isBraidOp_braid (k := k) hC hq j
  rw [← hT.map_kerL]
  refine ⟨braidImageE k q C v i, ?_, ?_⟩
  · have h := pbwDividedE_mem_kerL (k := k) hC hq hr
      (Pi.single ⟨v.length, by simp⟩ 1)
    rwa [pbwDividedE_single] at h
  · rw [braidImageE, braidImageE, posRootVector, posRootVector,
      rootVectorE_eq_braidWord hC hq, rootVectorE_eq_braidWord hC hq]
    simp

/-- `T_w (E_i)` lies in `U⁺`, in degree `w α_i`. -/
theorem braidImageE_mem_posSub_and_gradedPart {w : List I} {i : I}
    (hr : C.IsReducedWord (w ++ [i])) :
    braidImageE k q C w i ∈ posSub q (RootDatum.rootLattice C) ∧
      braidImageE k q C w i ∈
        gradedPart k q (RootDatum.rootLattice C) (C.wordProd w (Finsupp.single i 1)) := by
  refine ⟨?_, ?_⟩
  · cases w with
    | nil =>
      rw [braidImageE, posRootVector, rootVectorE_eq_braidWord hC hq]
      simpa using E_mem_posSub i
    | cons j v => exact (Submodule.mem_inf.mp (derRU_braidImageE_cons hC hq hr)).1
  · have h := braidWord_mem_gradedPart (k := k) hC hq w (E_mem_gradedPart k q
      (RootDatum.rootLattice C) i)
    rw [LatticeDatum.rootLattice_root] at h
    convert h using 1
    rw [braidImageE, posRootVector, rootVectorE_eq_braidWord hC hq]
    simp

variable {X : Set I} {τ : Equiv.Perm I} {w : List I} {c s : {i // i ∉ X} → k}

omit [Fintype I] [DecidableEq I] hC hq in
theorem tmul_mem_range_of_mem_thetaPositive {a : (Uq k q (RootDatum.rootLattice C))} (ha : a ∈
    thetaPositive k q C X τ w) (v : (Uq k q (RootDatum.rootLattice C))) :
    a ⊗ₜ[k] v ∈ (AlgHom.range (Algebra.TensorProduct.map (Subalgebra.val (thetaPositive k q C X τ
        w)) (AlgHom.id k (Uq k q (RootDatum.rootLattice C))))) :=
  ⟨(⟨a, ha⟩ : thetaPositive k q C X τ w) ⊗ₜ v, by simp⟩

omit [Fintype I] [DecidableEq I] hC hq in
/-- Translating the parabolic part of degree `μ` by `K (-α)` with `Θ (μ - α) = μ - α` gives
elements of `P_Θ`. -/
theorem parabolicLeg_mul_tmul_mem_range
    (hX : ∀ j ∈ X, C.thetaWord τ w (Finsupp.single j 1) = Finsupp.single j 1)
    {μ β : I →₀ ℤ} (hμ : C.thetaWord τ w (μ + β) = μ + β) {z : (Uq k q (RootDatum.rootLattice C))
        ⊗[k] (Uq k q (RootDatum.rootLattice C))}
    (hz : z ∈ parabolicLeg q C X μ) (v : (Uq k q (RootDatum.rootLattice C))) :
    z * K k q (RootDatum.rootLattice C) β ⊗ₜ[k] v ∈ (AlgHom.range (Algebra.TensorProduct.map
        (Subalgebra.val (thetaPositive k q C X τ w)) (AlgHom.id k (Uq k q (RootDatum.rootLattice
        C))))) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine tmul_mem_range_of_mem_thetaPositive ?_ _
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨J, hJ, rfl⟩ := hy
      rw [mul_assoc, K_mul_K]
      refine mul_mem (list_prod_mem ?_) (K_mem_thetaPositive ?_)
      · rintro y hy
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
        exact E_mem_thetaPositive (hJ l hl)
      · have hsum : C.thetaWord τ w (J.map (RootDatum.rootLattice C).root).sum = (J.map
          (RootDatum.rootLattice C).root).sum := by
          clear hμ
          induction J with
          | nil => simp
          | cons l J ih =>
            rw [List.map_cons, List.sum_cons, map_add, LatticeDatum.rootLattice_root,
              hX l (hJ l (List.mem_cons_self ..)),
              ih fun x hx => hJ x (List.mem_cons_of_mem _ hx)]
        rw [sub_add_eq_add_sub, map_sub, hμ, hsum]
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx r
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx r

/-- The coproduct of `B_i`: its left legs are `B_i` and elements of `P_Θ`. -/
theorem comulOp_coidealGen_sub_mem (hτX : ∀ i, τ i ∈ X ↔ i ∈ X)
    (hX : ∀ j ∈ X, C.thetaWord τ w (Finsupp.single j 1) = Finsupp.single j 1)
    (hinv : ∀ v, C.thetaWord τ w (C.thetaWord τ w v) = v)
    (hwX : ∀ l ∈ w, l ∈ X) (hred : ∀ i ∉ X, C.IsReducedWord (w ++ [i]))
    (hder : ∀ i ∉ X, ∀ j ∈ X, derRU q (RootDatum.rootLattice C) j (braidImageE k q C w i) = 0) (i :
        I) :
    (comulOp k q (RootDatum.rootLattice C)) (coidealGen k q C X τ w c s i) -
      coidealGen k q C X τ w c s i ⊗ₜ[k] K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ∈
          (AlgHom.range (Algebra.TensorProduct.map (Subalgebra.val (thetaPositive k q C X τ w))
          (AlgHom.id k (Uq k q (RootDatum.rootLattice C))))) := by
  have h1F : (1 : (Uq k q (RootDatum.rootLattice C))) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i ∈
      (AlgHom.range (Algebra.TensorProduct.map (Subalgebra.val (thetaPositive k q C X τ w))
      (AlgHom.id k (Uq k q (RootDatum.rootLattice C))))) :=
    tmul_mem_range_of_mem_thetaPositive (one_mem _) _
  have hroot : -(RootDatum.rootLattice C).root i = Finsupp.single i (-1) := by
    rw [LatticeDatum.rootLattice_root, Finsupp.single_neg]
  by_cases hi : i ∈ X
  · rw [coidealGen_of_mem hi, comulOp_F, hroot, add_sub_cancel_left]
    exact h1F
  set u := braidImageE k q C w (τ i)
  set Ki := K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))
  have hti : τ i ∉ X := fun h => hi ((hτX i).mp h)
  obtain ⟨hu, hμ⟩ := braidImageE_mem_posSub_and_gradedPart (k := k) hC hq (hred _ hti)
  set μ := C.wordProd w (Finsupp.single (τ i) 1) with hμdef
  have hμi : μ (τ i) = 1 := by
    rw [hμdef, C.wordProd_apply_of_not_mem fun h => hti (hwX _ h), Finsupp.single_eq_same]
  have hμo : ∀ l ∉ X, l ≠ τ i → μ l = 0 := fun l hl hne => by
    rw [hμdef, C.wordProd_apply_of_not_mem fun h => hl (hwX _ h), Finsupp.single_eq_of_ne hne]
  have hz := comulOp_sub_mem_parabolicLeg hq (eval_E_eq_zero_iff_mem_radical hC hq) hti hu hμ
    hμi hμo (hder _ hti)
  have hΘμ : C.thetaWord τ w (μ + Finsupp.single i (-1)) = μ + Finsupp.single i (-1) := by
    have h0 : C.thetaWord τ w (Finsupp.single i 1) = -μ := by
      simp [CartanDatum.thetaWord, hμdef, Finsupp.mapDomain_single]
    have h1 : μ = -C.thetaWord τ w (Finsupp.single i 1) := by rw [h0, neg_neg]
    rw [h1, Finsupp.single_neg, map_add, map_neg, map_neg, hinv, add_comm]
  have key : (comulOp k q (RootDatum.rootLattice C)) (u * Ki) - (u * Ki) ⊗ₜ[k] Ki = ((comulOp k q
      (RootDatum.rootLattice C)) u - u ⊗ₜ[k] (1 : (Uq k q (RootDatum.rootLattice C)))) * Ki ⊗ₜ[k]
      Ki := by
    rw [map_mul, comulOp_K, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hsplit : (comulOp k q (RootDatum.rootLattice C)) (coidealGen k q C X τ w c s i) - coidealGen
      k q C X τ w c s i ⊗ₜ[k] Ki =
      (1 : (Uq k q (RootDatum.rootLattice C))) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i + c ⟨i, hi⟩
          • ((comulOp k q (RootDatum.rootLattice C)) (u * Ki) - (u * Ki) ⊗ₜ[k] Ki) := by
    rw [coidealGen_of_notMem hi, map_add, map_add, map_smul, map_smul, comulOp_F, hroot,
      comulOp_K, TensorProduct.add_tmul, TensorProduct.add_tmul, smul_sub,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
    abel
  rw [hsplit, key]
  exact add_mem h1F (Subalgebra.smul_mem _
    (parabolicLeg_mul_tmul_mem_range hX hΘμ hz _) _)

/-- `B_{c,s}` is a right coideal for the comultiplication `Δ E = E ⊗ 1 + K ⊗ E`. -/
theorem wordSubalgebra_isRightCoideal (hτX : ∀ i, τ i ∈ X ↔ i ∈ X)
    (hX : ∀ j ∈ X, C.thetaWord τ w (Finsupp.single j 1) = Finsupp.single j 1)
    (hinv : ∀ v, C.thetaWord τ w (C.thetaWord τ w v) = v)
    (hwX : ∀ l ∈ w, l ∈ X) (hred : ∀ i ∉ X, C.IsReducedWord (w ++ [i]))
    (hder : ∀ i ∉ X, ∀ j ∈ X, derRU q (RootDatum.rootLattice C) j (braidImageE k q C w i) = 0) :
    @Bialgebra.IsRightCoideal k _ _ _ (bialgebraCop k q (RootDatum.rootLattice C))
      (wordSubalgebra k q C X τ w c s) := by
  set B := wordSubalgebra k q C X τ w c s with hB
  have heq := wordSubalgebra_eq_adjoin (k := k) (q := q) (c := c) (s := s) hX
  set RB := AlgHom.range (Algebra.TensorProduct.map B.val (AlgHom.id k (Uq k q
      (RootDatum.rootLattice C))))
  have htmul : ∀ (a : (Uq k q (RootDatum.rootLattice C))), a ∈ B → ∀ v : (Uq k q
      (RootDatum.rootLattice C)), a ⊗ₜ[k] v ∈ RB := fun a ha v =>
    ⟨(⟨a, ha⟩ : B) ⊗ₜ v, by simp⟩
  have hP : thetaPositive k q C X τ w ≤ B := fun a ha => by
    rw [hB, heq]
    exact Algebra.subset_adjoin (Or.inl ha)
  have hRP : (AlgHom.range (Algebra.TensorProduct.map (Subalgebra.val (thetaPositive k q C X τ w))
      (AlgHom.id k (Uq k q (RootDatum.rootLattice C))))) ≤ RB := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => simpa using htmul a (hP a.2) v
    | add x y hx hy =>
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add] at *
      exact add_mem hx hy
  have key : B ≤ RB.comap (comulOp k q (RootDatum.rootLattice C)) := by
    rw [hB, heq]
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · refine fun a ha => ?_
      suffices thetaPositive k q C X τ w ≤ RB.comap (comulOp k q (RootDatum.rootLattice C)) from
          this ha
      refine Algebra.adjoin_le ?_
      rintro x (⟨j, hj, rfl⟩ | ⟨β, hβ, rfl⟩)
      · change (comulOp k q (RootDatum.rootLattice C)) (E k q (RootDatum.rootLattice C) j) ∈ RB
        rw [comulOp_E]
        exact add_mem (htmul _ (hP (E_mem_thetaPositive hj)) _) (htmul _ (hP
          (K_mem_thetaPositive (by rw [LatticeDatum.rootLattice_root]; exact hX j hj))) _)
      · change (comulOp k q (RootDatum.rootLattice C)) (K k q (RootDatum.rootLattice C) β) ∈ RB
        rw [comulOp_K]
        exact htmul _ (hP (K_mem_thetaPositive hβ)) _
    · rintro x ⟨i, rfl⟩
      change (comulOp k q (RootDatum.rootLattice C)) (coidealGen k q C X τ w c s i) ∈ RB
      have hgen : coidealGen k q C X τ w c s i ∈ B := by
        rw [hB, heq]
        exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
      have h := add_mem
        (hRP (comulOp_coidealGen_sub_mem hC hq hτX hX hinv hwX hred hder i (c := c) (s := s)))
        (htmul _ hgen (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))))
      rwa [sub_add_cancel] at h
  exact fun b hb => key hb

end Uq

end QuantumGroup
