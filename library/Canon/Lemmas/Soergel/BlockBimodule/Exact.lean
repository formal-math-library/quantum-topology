import Canon.Lemmas.Soergel.BlockBimodule.Retract
import Canon.Lemmas.Soergel.RouquierBraid
import Mathlib.Algebra.Exact.Basic

/-!
# `R ⊗_{R^P} R ⊗ F(b) ⊗ R ⊗_{R^{P'}} R` is not contractible

Braid words carry exact complexes to exact ones, so `F(b) ⊗ R ⊗_{R^P} R` is not exact
(`Soergel.not_exact_rouquierBraid_tensor_blockBimodule`).  The multiplication of a block bimodule
with the section `m ↦ (1 ⊗ 1) ⊗ m` then shows that no block bimodule in front of it makes it
contractible (`Soergel.not_contractible_blockBimodule_tensor`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-- A complex that is exact as a complex of abelian groups stays so under homotopy
equivalence. -/
theorem exact_of_htpyEquiv (e : HtpyEquiv M N) (h : Function.Exact M.d M.d) :
    Function.Exact N.d N.d := by
  obtain ⟨e⟩ := e
  refine fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h (e.g y)).1 (by rw [← e.g_d, hy, map_zero])
    have h1 := e.fg y
    rw [hy, map_zero, add_zero, ← hx, e.f_d] at h1
    exact ⟨e.f x - e.h' y, by rw [map_sub, ← h1, sub_sub_cancel]⟩
  · rintro ⟨x, rfl⟩
    exact N.d_d_apply x

/-- A twisted direct sum of two exact complexes is exact. -/
theorem exact_twist (φ : TwistMap M N) (hM : Function.Exact M.d M.d)
    (hN : Function.Exact N.d N.d) : Function.Exact (twist M N φ).d (twist M N φ).d := by
  refine fun u => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hM (twist.fst u)).1 (by rw [← twist.fst_d, hu, map_zero])
    obtain ⟨y, hy⟩ := (hN (twist.snd u - φ.toFun x)).1 (by
      have h1 : φ.toFun (twist.fst u) + N.d (twist.snd u) = 0 := by
        rw [← twist.snd_d, hu, map_zero]
      have h2 := φ.anti x
      rw [hx] at h2
      rw [map_sub]
      linear_combination (norm := module) h1 - h2)
    refine ⟨twist.inl x + twist.inr y, twist.ext ?_ ?_⟩
    · rw [twist.fst_d, map_add, twist.fst_inl, twist.fst_inr, add_zero, hx]
    · simp only [twist.snd_d, map_add, twist.fst_inl, twist.fst_inr, twist.snd_inl,
        twist.snd_inr, add_zero, zero_add, map_zero, hy, add_sub_cancel]
  · rintro ⟨x, rfl⟩
    exact (twist M N φ).d_d_apply x

/-- A shift of an exact complex is exact. -/
theorem exact_shift (a b : ℤ) (h : Function.Exact M.d M.d) :
    Function.Exact (M.shift a b).d (M.shift a b).d := by
  refine fun u => ⟨fun hu => ?_, ?_⟩
  · have h0 : ((b.negOnePow : ℤ) : k) • M.d (shiftOut a b M u) = 0 := by
      rw [← shiftOut_d, hu, map_zero]
    have h1 := congrArg (((b.negOnePow : ℤ) : k) • ·) h0
    simp only [smul_smul, negOnePow_mul_self, one_smul, smul_zero] at h1
    obtain ⟨x, hx⟩ := (h _).1 h1
    refine ⟨shiftIn a b M (((b.negOnePow : ℤ) : k) • x), ?_⟩
    rw [shift_d_apply, shiftOut_shiftIn, map_smul M.d, smul_smul, negOnePow_mul_self, one_smul,
      hx]
    rfl
  · rintro ⟨x, rfl⟩
    exact (M.shift a b).d_d_apply x

/-- The model of `B ⊗ M` is exact when `M` is. -/
theorem exact_Bfun (i j : Fin n) (h : Function.Exact M.d M.d) :
    Function.Exact (Bfun i j M).d (Bfun i j M).d := by
  refine fun u => ⟨fun hu => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h (Bfun.fst u)).1 (by rw [← Bfun.fst_d, hu, map_zero])
    obtain ⟨y, hy⟩ := (h (Bfun.snd u)).1 (by rw [← Bfun.snd_d, hu, map_zero])
    refine ⟨Bfun.inl x + Bfun.inr y, Bfun.ext ?_ ?_⟩
    · rw [Bfun.fst_d, map_add, Bfun.fst_inl, Bfun.fst_inr, add_zero, hx]
    · rw [Bfun.snd_d, map_add, Bfun.snd_inl, Bfun.snd_inr, zero_add, hy]
  · rintro ⟨x, rfl⟩
    exact (Bfun i j M).d_d_apply x

/-- A braid word carries exact complexes to exact complexes. -/
theorem exact_rouquierEH_tensor (w : List (Fin (n - 1) × Bool)) (h : Function.Exact M.d M.d) :
    Function.Exact ((rouquierEH k n w).tensor M).d ((rouquierEH k n w).tensor M).d := by
  refine exact_of_htpyEquiv (htpyEquiv_wordTensor M w) ?_
  induction w with
  | nil => exact h
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact exact_of_htpyEquiv (negativeEH_tensor k n i _).symm
        (exact_twist _ (exact_shift 1 (-1) ih) (exact_Bfun _ _ ih))
    · exact exact_of_htpyEquiv (positiveEH_tensor k n i _).symm
        (exact_twist _ (exact_Bfun _ _ ih) (exact_shift (-1) 1 ih))

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {ι : Type*} {c : Fin n → ι}

/-- The multiplication `R ⊗_{R^P} R → R`. -/
def blockMul (c : Fin n → ι) : (blockBimodule k c).carrier →ₗ[k] (regular k n).carrier :=
  subalgebraLift (regular k n) (ofPoly 1) fun s _ =>
    LinearMap.congr_fun (lact_eq_ract_regular k n s) (ofPoly 1)

/-- The multiplication is a chain map of degree zero. -/
theorem isChainMap_blockMul (c : Fin n → ι) :
    IsChainMap (blockBimodule k c) (regular k n) 0 0 (blockMul c) :=
  isChainMap_subalgebraLift _ ofPoly_one_mem_piece rfl

/-- The element `1 ⊗ 1` of a block bimodule is not zero. -/
theorem subalgebraOne_ne_zero (c : Fin n → ι) :
    blockOne k c ≠ 0 := fun h => by
  have h1 : blockMul c (blockOne k c) = ofPoly 1 :=
    subalgebraLift_one
  have h2 : blockMul c (blockOne k c) = 0 :=
    (congrArg (blockMul c) h).trans (map_zero _)
  exact one_ne_zero ((ofPoly (k := k) (n := n)).map_eq_zero_iff.1 (h1.symm.trans h2))

/-- The complex of a braid tensored with a block bimodule is not exact. -/
theorem not_exact_rouquierBraid_tensor_blockBimodule (b : Braid.BraidGroup n) :
    ¬ Function.Exact ((rouquierBraid k n b).tensor (blockBimodule k c)).d
      ((rouquierBraid k n b).tensor (blockBimodule k c)).d := fun h => by
  have h1 : Function.Exact ((rouquierBraid k n b⁻¹).tensor
      ((rouquierBraid k n b).tensor (blockBimodule k c))).d
      ((rouquierBraid k n b⁻¹).tensor
        ((rouquierBraid k n b).tensor (blockBimodule k c))).d :=
    exact_rouquierEH_tensor _ h
  have he : HtpyEquiv ((rouquierBraid k n b⁻¹).tensor
      ((rouquierBraid k n b).tensor (blockBimodule k c))) (blockBimodule k c) := by
    have h0 := htpyEquiv_rouquierBraid_mul_inv k n b⁻¹
    rw [inv_inv] at h0
    exact (HtpyEquiv.assoc _ _ _).symm.trans
      ((h0.tensor (HtpyEquiv.refl _)).trans (HtpyEquiv.leftUnit _))
  obtain ⟨x, hx⟩ := (exact_of_htpyEquiv he h1
    (blockOne k c)).1 rfl
  exact subalgebraOne_ne_zero c hx.symm

/-- A block bimodule in front of a complex that is not exact does not make it contractible. -/
theorem not_contractible_blockBimodule_tensor {X : BimoduleComplex k n}
    (hX : ¬ Function.Exact X.d X.d) : ¬ Contractible ((blockBimodule k c).tensor X) := by
  intro hM
  apply hX
  refine fun m => ⟨fun hm => ?_, ?_⟩
  · obtain ⟨h, -, hh⟩ := hM
    obtain ⟨e⟩ := (⟨HtpyData.leftUnit X⟩ : HtpyEquiv ((regular k n).tensor X) X)
    have hμ := (isChainMap_blockMul (k := k) c).tensorRight X
    obtain ⟨π, hπd, hπ1⟩ : ∃ π : ((blockBimodule k c).tensor X).carrier →ₗ[k] X.carrier,
        (∀ t, X.d (π t) = π (((blockBimodule k c).tensor X).d t)) ∧
        π (BimoduleComplex.tmul _ X (blockOne k c) m) =
          m := by
      refine ⟨(HtpyData.leftUnit X).f ∘ₗ
        tensorMap (blockMul c) LinearMap.id (isChainMap_blockMul c).xr (fun _ _ => rfl),
        fun t => ((HtpyData.leftUnit X).isChainMap_f.comp hμ).congr_deg (add_zero 0) (add_zero 0)
          |>.comm t |>.symm, ?_⟩
      change (leftUnitEquiv X).symm (tensorMap (blockMul c) LinearMap.id _ _
        (BimoduleComplex.tmul _ X _ m)) = m
      rw [tensorMap_tmul, LinearMap.id_apply]
      have h1 : blockMul (k := k) c (blockOne k c) =
          ofPoly 1 := subalgebraLift_one
      rw [h1, ← leftUnitEquiv_apply, LinearEquiv.symm_apply_apply]
    have hd : ((blockBimodule k c).tensor X).d (BimoduleComplex.tmul _ X
        (blockOne k c) m) = 0 := by
      have h0 : (blockBimodule k c).d (blockOne k c) =
          0 := rfl
      rw [tensor_d_tmul, hm, h0, BimoduleComplex.zero_tmul, BimoduleComplex.tmul_zero, add_zero]
    have h2 := hh (BimoduleComplex.tmul _ X
      (blockOne k c) m)
    rw [hd, map_zero, smul_zero, add_zero, LinearMap.id_apply] at h2
    exact ⟨_, by rw [hπd, ← h2, hπ1]⟩
  · rintro ⟨x, rfl⟩
    exact X.d_d_apply x

end Soergel
