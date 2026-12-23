import Canon.Lemmas.Soergel.Yified.Obstruction
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Identifying the variables `y` and differentiating by them

Maps linear over variables `y i` give maps linear over variables `y c` by a map `lab` from the
indices `i` to the indices `c`; this respects composition. The commutator with a partial
derivative is a derivation, and the chain rule relates the two constructions.

## Main definitions

* `Soergel.yCollapse lab`: the substitution `y i ↦ y (lab i)` in a map linear over the `y i`.
* `Soergel.derivComm i`: the commutator with `∂/∂y i`.
* `Soergel.BimoduleComplex.yPairCollapse`, `Soergel.BimoduleComplex.yDeriv`: both on pairs.

## Main results

* `Soergel.BimoduleComplex.yPairCollapse_yComp`, `Soergel.BimoduleComplex.sum_yPairCollapse_yDeriv`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {ι κ : Type}
  {V W U : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- The map `p ⊗ v ↦ p L(1 ⊗ v)` with `y (lab i)` substituted for `y i` in `L(1 ⊗ v)`. -/
def yCollapse (lab : ι → κ) :
    (MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) →ₗ[k]
      (MvPolynomial κ k ⊗[k] V →ₗ[k] MvPolynomial κ k ⊗[k] W) where
  toFun L :=
    LinearMap.rTensor W (LinearMap.mul' k (MvPolynomial κ k)) ∘ₗ
      (TensorProduct.assoc k (MvPolynomial κ k) (MvPolynomial κ k) W).symm.toLinearMap ∘ₗ
      LinearMap.lTensor (MvPolynomial κ k) (LinearMap.rTensor W
        (MvPolynomial.rename lab).toLinearMap ∘ₗ L ∘ₗ TensorProduct.mk k (MvPolynomial ι k) V 1)
  map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp, LinearMap.lTensor_add]
  map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.lTensor_smul]

theorem yCollapse_yTerm (lab : ι → κ) (α : ι →₀ ℕ) (f : V →ₗ[k] W) :
    yCollapse lab (yTerm α f) = yTerm (α.mapDomain lab) f :=
  TensorProduct.ext' fun p v => by
    simp [yCollapse, yTerm_tmul, MvPolynomial.rename_monomial, mul_comm]

/-- The commutator of a map with the partial derivative by `y i`. -/
def derivComm (i : ι) :
    (MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) →ₗ[k]
      (MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) where
  toFun L := coeffDeriv W i ∘ₗ L - L ∘ₗ coeffDeriv V i
  map_add' _ _ := by simp only [LinearMap.comp_add, LinearMap.add_comp]; abel
  map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp, smul_sub]

theorem derivComm_comp (i : ι) (L : MvPolynomial ι k ⊗[k] W →ₗ[k] MvPolynomial ι k ⊗[k] U)
    (L' : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) :
    derivComm i (L ∘ₗ L') = derivComm i L ∘ₗ L' + L ∘ₗ derivComm i L' := by
  simp only [derivComm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.comp_assoc]
  abel

theorem derivComm_yTerm (i : ι) (α : ι →₀ ℕ) (f : V →ₗ[k] W) :
    derivComm i (yTerm α f) = (α i : k) • yTerm (α - Finsupp.single i 1) f :=
  TensorProduct.ext' fun p v => by
    simp only [derivComm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, yTerm_tmul, coeffDeriv, coeffEnd_tmul,
      Derivation.coeFn_coe, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_monomial, one_mul,
      ← TensorProduct.sub_tmul, TensorProduct.smul_tmul', add_sub_cancel_right, ← smul_mul_assoc,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem degree_tsub_single_add_one {α : ι →₀ ℕ} {i : ι} (h : 0 < α i) :
    (α - Finsupp.single i 1).degree + 1 = α.degree := by
  have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr h
  conv_rhs => rw [← tsub_add_cancel_of_le hle, map_add, Finsupp.degree_single]

namespace BimoduleComplex

variable {n : ℕ} {S : Finset (Fin n)} {M N P : BimoduleComplex k n} {p q p' q' : ℤ} {r r' : ℕ}

/-- `Soergel.yCollapse` on pairs. -/
abbrev yPairCollapse (lab : ι → κ) : YPair S ι M N →ₗ[k] YPair S κ M N :=
  LinearMap.prodMap (yCollapse lab) (yCollapse lab)

/-- `Soergel.derivComm` on pairs. -/
abbrev yDeriv (i : ι) : YPair S ι M N →ₗ[k] YPair S ι M N :=
  LinearMap.prodMap (derivComm i) (derivComm i)

theorem yPairCollapse_yPair (lab : ι → κ) (α : ι →₀ ℕ) (f : biHom M N) :
    yPairCollapse lab (yPair S α f) = yPair S (α.mapDomain lab) f :=
  Prod.ext (yCollapse_yTerm lab α _) (yCollapse_yTerm lab α _)

theorem yDeriv_yPair (i : ι) (α : ι →₀ ℕ) (f : biHom M N) :
    yDeriv i (yPair S α f) = (α i : k) • yPair S (α - Finsupp.single i 1) f :=
  Prod.ext (derivComm_yTerm i α _) (derivComm_yTerm i α _)

theorem yDeriv_yComp (i : ι) (y : YPair S ι N P) (x : YPair S ι M N) :
    yDeriv i (yComp S y x) = yComp S (yDeriv i y) x + yComp S y (yDeriv i x) :=
  Prod.ext (derivComm_comp i y.1 x.1) (derivComm_comp i y.2 x.2)

theorem yPairCollapse_mem (lab : ι → κ) {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    yPairCollapse lab x ∈ yMaps S κ M N p q r := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, hr, rfl⟩ := hx
    rw [yPairCollapse_yPair]
    refine yPair_mem_yMaps ?_ ?_
    · rw [Finsupp.degree_mapDomain]
      exact hf
    · rwa [Finsupp.degree_mapDomain]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem yPairCollapse_yComp (lab : ι → κ) {y : YPair S ι N P} {x : YPair S ι M N}
    (hy : y ∈ yMaps S ι N P p' q' r') (hx : x ∈ yMaps S ι M N p q r) :
    yPairCollapse lab (yComp S y x) =
      yComp S (yPairCollapse lab y) (yPairCollapse lab x) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, g, hg, -, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, f, hf, -, rfl⟩ := hx
      rw [yPairCollapse_yPair, yPairCollapse_yPair]
      refine Prod.ext ?_ ?_ <;>
      · change yCollapse lab (yTerm _ _ ∘ₗ yTerm _ _) = yTerm _ _ ∘ₗ yTerm _ _
        rw [yTerm_comp, yTerm_comp, yCollapse_yTerm, Finsupp.mapDomain_add]
    | zero => simp [yComp, LinearMap.comp_zero]
    | add x x' _ _ h h' =>
      simp only [yComp, map_add, Prod.fst_add, Prod.snd_add, LinearMap.comp_add, Prod.ext_iff,
        LinearMap.prodMap_apply] at h h' ⊢
      exact ⟨by rw [h.1, h'.1], by rw [h.2, h'.2]⟩
    | smul c x _ h =>
      simp only [yComp, map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, Prod.ext_iff,
        LinearMap.prodMap_apply] at h ⊢
      exact ⟨by rw [h.1], by rw [h.2]⟩
  | zero => simp [yComp, LinearMap.zero_comp]
  | add y y' _ _ h h' =>
    simp only [yComp, map_add, Prod.fst_add, Prod.snd_add, LinearMap.add_comp, Prod.ext_iff,
      LinearMap.prodMap_apply] at h h' ⊢
    exact ⟨by rw [h.1, h'.1], by rw [h.2, h'.2]⟩
  | smul c y _ h =>
    simp only [yComp, map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_comp, Prod.ext_iff,
      LinearMap.prodMap_apply] at h ⊢
    exact ⟨by rw [h.1], by rw [h.2]⟩

theorem yDeriv_mem (i : ι) {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    yDeriv i x ∈ yMaps S ι M N (p + 2) (q - 2) 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, -, rfl⟩ := hx
    rw [yDeriv_yPair]
    rcases Nat.eq_zero_or_pos (α i) with h | h
    · rw [h, Nat.cast_zero, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (yPair_mem_yMaps (hf.congr_deg ?_ ?_) (Nat.zero_le _)) <;>
      · rw [← degree_tsub_single_add_one h]
        push_cast
        ring
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The chain rule for variables identified by `lab`. -/
theorem sum_yPairCollapse_yDeriv_label [Fintype ι] [DecidableEq κ] (lab : ι → κ) (c : κ)
    {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    ∑ i, (if lab i = c then yPairCollapse lab (yDeriv i x) else 0) =
      yDeriv c (yPairCollapse lab x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, -, -, rfl⟩ := hx
    have hc : (Finsupp.mapDomain lab α c : k) = ∑ i, if lab i = c then (α i : k) else 0 := by
      classical
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun i => Finsupp.single_zero _),
        Finsupp.finsetSum_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finsupp.single_apply]; split_ifs <;> simp
    rw [yPairCollapse_yPair, yDeriv_yPair, hc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [yDeriv_yPair, map_smul, yPairCollapse_yPair]
      rcases Nat.eq_zero_or_pos (α i) with h | h
      · simp [h]
      · congr 3
        have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr h
        conv_rhs => rw [← tsub_add_cancel_of_le hle,
          Finsupp.mapDomain_add, Finsupp.mapDomain_single, hi, add_tsub_cancel_right]
    · rw [zero_smul]
  | zero => simp only [map_zero, ite_self, Finset.sum_const_zero]
  | add x y _ _ hx hy =>
    simp only [map_add, ← hx, ← hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  | smul a x _ hx =>
    simp only [map_smul, ← hx, Finset.smul_sum, smul_ite, smul_zero]

/-- The chain rule when all the variables are identified. -/
theorem sum_yPairCollapse_yDeriv [Fintype ι] {lab : ι → κ} {c : κ} (hlab : ∀ i, lab i = c)
    {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    ∑ i, yPairCollapse lab (yDeriv i x) = yDeriv c (yPairCollapse lab x) := by
  classical
  rw [← sum_yPairCollapse_yDeriv_label lab c hx]
  exact Finset.sum_congr rfl fun i _ => (if_pos (hlab i)).symm

end BimoduleComplex

end Soergel
