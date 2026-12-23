/-
The universal R-matrix at Lusztig's longest operator.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Hexagon
import Canon.Lemmas.QuantumGroup.KMatrix.Braid
import Canon.Lemmas.QuantumGroup.KMatrix.LongestBraid
import Canon.Lemmas.QuantumGroup.KMatrix.Sl2Coproduct

/-!
# The universal R-matrix at the longest braid operator

`QuantumGroup.OIntRep.IsBasicRMatrix.mul_wordOp_tensor`: `R T_(w₀)` on a tensor product is
the diagonal factor times `T_(w₀) ⊗ T_(w₀)`
(Balagović–Kolb, Universal K-matrix for quantum symmetric pairs, §8).
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q s : kˣ} [Fact C.IsFiniteType]

variable [CharZero k] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {R : completionTwo C (s ^ C.index)}

omit [DecidableEq I] [CharZero k] in
/-- The Hopf comultiplication on `E_i`. -/
theorem tensorRep_E_tmul [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (M N : OIntRep C q) (i : I) (v : M.V)
    (w : N.V) :
    Hopf.tensorRep M.ρ N.ρ (Uq.E k q (RootDatum.rootLattice C) i) (v ⊗ₜ[k] w) =
      M.ρ (Uq.E k q (RootDatum.rootLattice C) i) v ⊗ₜ[k]
          N.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) w +
        v ⊗ₜ[k] N.ρ (Uq.E k q (RootDatum.rootLattice C) i) w := by
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map M.ρ N.ρ (Uq.comul k q (RootDatum.rootLattice C) _)) _ = _
  simp [Module.endTensorEndAlgHom_apply, map_add, LatticeDatum.rootLattice_root]

omit [CharZero k] in
/-- A weight vector is an eigenvector of `K_μ`. -/
theorem rho_K_of_mem_weightPiece {M : OIntRep C (s ^ C.index)} {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) (μ : I →₀ ℤ) :
    M.ρ (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) μ) v =
      ((s ^ (C.index * C.weight x μ) : kˣ) : k) • v := by
  rw [zpow_mul]
  exact mem_weightPiece.1 hv μ

omit [CharZero k] in
/-- `T_(w₀)` maps the highest weight vectors to vectors killed by every `F_i`. -/
theorem rho_F_wordOp_eq_zero (hC : C.IsFiniteType) {σ : RatFunc ℚ →+* k}
    (hσ : σ RatFunc.X = ((s ^ C.index : kˣ) : k)) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {N : OIntRep C (s ^ C.index)} {y : I → ℤ} {n : N.V} (hn : n ∈ N.weightPiece y)
    (hE : ∀ i, N.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) n = 0) (j : I) :
    N.ρ (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) j) (wordOp N w₀ n) = 0 := by
  obtain ⟨i, rfl⟩ := τ₀.surjective j
  have := N.finiteDimensional
  have h := LinearMap.congr_fun (wordOp_mul hC N w₀ (Uq.E k _ (RootDatum.rootLattice C) i)) n
  rw [Module.End.mul_apply, hE, map_zero, Uq.braidWord_longest_E hσ hC Fact.out hτ₀ hw₀, map_neg,
    Module.End.mul_apply, LinearMap.neg_apply, map_mul, Module.End.mul_apply,
    rho_K_of_mem_weightPiece (wordOp_mem_weightPiece hC w₀ hn), map_smul, eq_comm, neg_eq_zero,
    smul_eq_zero] at h
  exact h.resolve_left (Units.ne_zero _)

/-- **The universal R-matrix at the longest braid operator**: `R T_(w₀)` on a tensor product is
the diagonal factor times `T_(w₀) ⊗ T_(w₀)`. -/
theorem IsBasicRMatrix.mul_wordOp_tensor (hC : C.IsFiniteType) (hR : IsBasicRMatrix R)
    {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = ((s ^ C.index : kˣ) : k)) {τ₀ : Equiv.Perm I}
    (hτ₀ : C.IsOppositionInvolution τ₀) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (M N : OIntRep C (s ^ C.index)) :
    R.1 M N ∘ₗ wordOp (M.tensor N) w₀ =
      diagTwo M N (fun x y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) ∘ₗ
        TensorProduct.map (wordOp M w₀) (wordOp N w₀) := by
  obtain ⟨⟨θ, h0, h1, h2⟩, hint⟩ := id hR
  have := M.finiteDimensional
  have := N.finiteDimensional
  have : FiniteDimensional k (M.tensor N).V := (M.tensor N).finiteDimensional
  have hL : ∀ u, (R.1 M N ∘ₗ wordOp (M.tensor N) w₀) ∘ₗ
      tensorRho M.ρ N.ρ u = Hopf.tensorRep M.ρ N.ρ (Uq.braidWord k _ hC Fact.out w₀ u) ∘ₗ
        (R.1 M N ∘ₗ wordOp (M.tensor N) w₀) := fun u => LinearMap.ext fun t =>
    (congrArg (R.1 M N) (LinearMap.congr_fun (wordOp_mul hC (M.tensor N) w₀ u) t)).trans
      (LinearMap.congr_fun (hint M N _) _)
  have hτ : ∀ i, C.wordProd w₀ (Finsupp.single i (-1)) = Finsupp.single (τ₀ i) 1 := by
    obtain ⟨w, hw, hw'⟩ := hτ₀
    intro i
    rw [Finsupp.single_neg, map_neg, hw₀.wordProd_eq C hw, hw' i, neg_neg]
  refine ext_highest_right hC
    (fun i => Hopf.tensorRep M.ρ N.ρ
      (Uq.braidWord k _ hC Fact.out w₀ (Uq.F k _ (RootDatum.rootLattice C) i)))
    (fun μ => Hopf.tensorRep M.ρ N.ρ
      (Uq.braidWord k _ hC Fact.out w₀ (Uq.K k _ (RootDatum.rootLattice C) μ)))
    (fun i => hL _) ?_ (fun μ => hL _) ?_ ?_
  · intro i
    refine ext_tmul fun x y v hv w hw => ?_
    have hx := wordOp_mem_weightPiece hC w₀ hv
    have hy := wordOp_mem_weightPiece hC w₀ hw
    generalize C.weightWord w₀ x = x' at hx
    generalize C.weightWord w₀ y = y' at hy
    set a := C.toWeight ⇑(Finsupp.single (τ₀ i) 1 : I →₀ ℤ) with ha
    have hEg := Uq.E_mem_gradedPart k (s ^ C.index) (RootDatum.rootLattice C) (τ₀ i)
    have hEx : M.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) (τ₀ i)) (wordOp M w₀ v) ∈
        M.weightPiece (x' + a) :=
      rho_mem_weightPiece M hEg hx
    have hEy : N.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) (τ₀ i)) (wordOp N w₀ w) ∈
        N.weightPiece (y' + a) :=
      rho_mem_weightPiece N hEg hy
    have hFv := LinearMap.congr_fun
      (wordOp_mul hC M w₀ (Uq.F k _ (RootDatum.rootLattice C) i)) v
    have hFw := LinearMap.congr_fun
      (wordOp_mul hC N w₀ (Uq.F k _ (RootDatum.rootLattice C) i)) w
    have hKw := LinearMap.congr_fun
      (wordOp_mul hC N w₀ (Uq.K k _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))) w
    rw [Uq.braidWord_longest_F hσ hC Fact.out hτ₀ hw₀] at hFv hFw ⊢
    rw [Uq.braidWord_K, hτ] at hKw
    simp only [map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply] at hFv hFw hKw
    simp only [LinearMap.comp_apply, Module.End.mul_apply, map_neg, map_mul, LinearMap.neg_apply,
      tensorRho_F_tmul, map_add, TensorProduct.map_tmul, hFv, hFw, hKw,
      rho_K_of_mem_weightPiece hEx, rho_K_of_mem_weightPiece hEy, rho_K_of_mem_weightPiece hy,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', map_smul, smul_smul, diagTwo_apply _ hEx hy,
      diagTwo_apply _ hx hy, diagTwo_apply _ hx hEy, tensorRep_E_tmul, tensorRep_K_eq_tensorRho,
      tensorRho_K_tmul, rho_K_of_mem_weightPiece hx, smul_add, neg_add,
      ← Units.val_mul, ← zpow_add]
    simp only [smul_neg, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 1
    all_goals
      congr 4
      simp only [CartanDatum.weight_add, AddMonoidHom.add_apply, C.scaledWeightForm_add_left,
        C.scaledWeightForm_add_right, C.scaledWeightForm_comm a y']
      simp only [ha, scaledWeightForm_toWeight_single, Finsupp.single_neg, map_neg]
      ring
  · intro μ
    refine ext_tmul fun x y v hv w hw => ?_
    have hx := wordOp_mem_weightPiece hC w₀ hv
    have hy := wordOp_mem_weightPiece hC w₀ hw
    have hKv := LinearMap.congr_fun
      (wordOp_mul hC M w₀ (Uq.K k _ (RootDatum.rootLattice C) μ)) v
    have hKw := LinearMap.congr_fun
      (wordOp_mul hC N w₀ (Uq.K k _ (RootDatum.rootLattice C) μ)) w
    rw [Uq.braidWord_K] at hKv hKw ⊢
    simp only [Module.End.mul_apply] at hKv hKw
    simp only [LinearMap.comp_apply, tensorRho_K_tmul,
      TensorProduct.map_tmul, hKv, hKw, rho_K_of_mem_weightPiece hx, rho_K_of_mem_weightPiece hy,
      TensorProduct.smul_tmul_smul, map_smul, diagTwo_apply _ hx hy, tensorRep_K_eq_tensorRho]
    rw [smul_comm]
  · intro y w hw hE v
    suffices h : (R.1 M N ∘ₗ wordOp (M.tensor N) w₀) ∘ₗ (TensorProduct.mk k M.V N.V).flip w =
        (diagTwo M N (fun x y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) ∘ₗ
          TensorProduct.map (wordOp M w₀) (wordOp N w₀)) ∘ₗ
            (TensorProduct.mk k M.V N.V).flip w from LinearMap.congr_fun h v
    refine ext_weightPiece fun x v hv => ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      TensorProduct.map_tmul]
    rw [diagTwo_apply _ (wordOp_mem_weightPiece hC w₀ hv) (wordOp_mem_weightPiece hC w₀ hw),
      ← hR.apply_tmul_of_lowest (wordOp_mem_weightPiece hC w₀ hv)
        (wordOp_mem_weightPiece hC w₀ hw) (rho_F_wordOp_eq_zero hC hσ hτ₀ hw₀ hw hE)]
    exact congrArg _ (wordOp_tensor_tmul hC M N hw hw₀.1 (fun j _ => hE j) v)

end QuantumGroup.OIntRep
