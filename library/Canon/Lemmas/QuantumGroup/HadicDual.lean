/-
Lemmas on the operators of the dual of a weight representation of the h-adic quantum group.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Canon.Lemmas.QuantumGroup.HadicWeightRep

/-!
# The operators of the dual of a weight representation

The h-adic quantum group acts on the dual module of a weight representation through the antipode,
`S x = -x`, `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`, `S K_μ = K_μ⁻¹`. These operators satisfy the
relations of a weight representation.

* `QuantumGroup.HadicWeightRep.dualH`, `dualE`, `dualF`, `dualK`: the operators.
* `QuantumGroup.HadicWeightRep.qSerre_dualE`, `qSerre_dualF`: the quantum Serre relations.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup.HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  (M : HadicWeightRep Λ B α)

/-- The transpose of an endomorphism, as an algebra map to the opposite algebra. -/
def transposeAlgHom :
    Module.End ℂ⟦X⟧ M.M →ₐ[ℂ⟦X⟧] (Module.End ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ M.M))ᵐᵒᵖ where
  toFun a := MulOpposite.op a.dualMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := MulOpposite.unop_injective (LinearMap.ext fun φ => LinearMap.ext fun v => by simp)
  map_add' _ _ :=
    MulOpposite.unop_injective (LinearMap.ext fun φ => LinearMap.ext fun v => by simp)
  commutes' r :=
    MulOpposite.unop_injective (LinearMap.ext fun φ => LinearMap.ext fun v => by simp)

@[simp]
theorem transposeAlgHom_apply (a : Module.End ℂ⟦X⟧ M.M) (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M) :
    (transposeAlgHom M a).unop φ v = φ (a v) :=
  rfl

/-- The action of an element of `𝔥` on the dual module: the negated transpose. -/
def dualH : 𝔥 →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ M.M) where
  toFun x := -(M.H x).dualMap
  map_add' x y := by
    rw [map_add]
    exact LinearMap.ext fun φ => LinearMap.ext fun v => by simp [add_comm]
  map_smul' c x := by
    rw [map_smulₛₗ]
    exact LinearMap.ext fun φ => LinearMap.ext fun v => by simp

/-- The action of `E_i` on the dual module: the transpose of `-E_i K_i⁻¹`. -/
def dualE (i : ι) : Module.End ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ M.M) :=
  -(M.E i * M.K (-α i)).dualMap

/-- The action of `F_i` on the dual module: the transpose of `-K_i F_i`. -/
def dualF (i : ι) : Module.End ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ M.M) :=
  -(M.K (α i) * M.F i).dualMap

/-- The action of `K_μ` on the dual module: the transpose of `K_μ⁻¹`. -/
def dualK (μ : Module.Dual ℂ 𝔥) : Module.End ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ M.M) :=
  (M.K (-μ)).dualMap

theorem dualH_apply (x : 𝔥) (φ : Module.Dual ℂ⟦X⟧ M.M) (v : M.M) :
    dualH M x φ v = -φ (M.H x v) :=
  rfl

/-- A form of weight `l` vanishes on the weight spaces of the weights other than `-l`. -/
theorem eq_zero_of_mem_weightSpace_dualH {l m : Module.Dual ℂ 𝔥} {φ : Module.Dual ℂ⟦X⟧ M.M}
    (hφ : φ ∈ weightSpace (dualH M) l) {v : M.M} (hv : v ∈ weightSpace M.H m) (hne : m ≠ -l) :
    φ v = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, m x + l x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (LinearMap.ext fun x => eq_neg_of_add_eq_zero_left (hcon x))
  have h1 := LinearMap.congr_fun (mem_weightSpace.mp hφ x) v
  rw [dualH_apply, mem_weightSpace.mp hv x, map_smul, LinearMap.smul_apply] at h1
  have h2 : C (m x + l x) • φ v = 0 := by
    rw [map_add, add_smul, ← h1, add_neg_cancel]
  exact ((isUnit_iff_ne_zero.mpr hx).map C).smul_eq_zero.mp h2

theorem dualK_apply (μ l : Module.Dual ℂ 𝔥) :
    ∀ φ ∈ weightSpace (dualH M) l, dualK M μ φ = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • φ := by
  intro φ hφ
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun m v hv => ?_
  change φ (M.K (-μ) v) = (hadicPow (pairing B l μ) : ℂ⟦X⟧) • φ v
  rw [M.K_apply (-μ) m v hv, map_smul]
  by_cases hm : m = -l
  · rw [hm, pairing_neg_left, pairing_neg_right, neg_neg]
  · rw [eq_zero_of_mem_weightSpace_dualH M hφ hv hm, smul_zero, smul_zero]

/-- The weight spaces of the dual module span it. -/
theorem iSup_weightSpace_dualH : ⨆ l, weightSpace (dualH M) l = ⊤ := by
  classical
  have hint : DirectSum.IsInternal (weightSpace M.H) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_weightSpace _, M.iSup_weightSpace⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace M.H)) hint
  let p : Module.Dual ℂ 𝔥 → Module.End ℂ⟦X⟧ M.M := fun l =>
    (weightSpace M.H l).subtype ∘ₗ DirectSum.component ℂ⟦X⟧ _ _ l ∘ₗ e.symm.toLinearMap
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := ℂ⟦X⟧) (M := M.M)
  let s : Finset (Module.Dual ℂ 𝔥) := t.biUnion fun v => DFinsupp.support (e.symm v)
  have hsum : (1 : Module.End ℂ⟦X⟧ M.M) = ∑ l ∈ s, p l := by
    refine LinearMap.ext_on (s := (t : Set M.M)) ht fun v hv => ?_
    have h1 : v = ∑ l ∈ DFinsupp.support (e.symm v), (e.symm v l : M.M) := by
      conv_lhs => rw [← e.apply_symm_apply v]
      exact DirectSum.coeLinearMap_eq_dfinsuppSum _ (e.symm v)
    rw [Module.End.one_apply, LinearMap.sum_apply]
    refine h1.trans (Finset.sum_subset (fun l hl => Finset.mem_biUnion.mpr ⟨v, hv, hl⟩) ?_)
    intro l _ hl
    rw [DFinsupp.notMem_support_iff.mp hl, ZeroMemClass.coe_zero]
  rw [eq_top_iff]
  intro φ _
  have hφ : φ = ∑ l ∈ s, φ ∘ₗ p l := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, ← hsum, Module.End.one_apply]
  rw [hφ]
  refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (-l) ?_
  refine mem_weightSpace.mpr fun x => ?_
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun m v hv => ?_
  have hp : ∀ {w : M.M}, w ∈ weightSpace M.H m → p l w = if m = l then w else 0 := by
    intro w hw
    have hw' : e.symm w = DirectSum.lof ℂ⟦X⟧ _ (fun l => weightSpace M.H l) m ⟨w, hw⟩ := by
      rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
      exact (DirectSum.coeLinearMap_of (weightSpace M.H) m ⟨w, hw⟩).symm
    simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, hw']
    by_cases h : m = l
    · subst h; simp [DirectSum.component.lof_self]
    · simp [DirectSum.component.of, h]
  rw [dualH_apply, mem_weightSpace.mp hv x, map_smul, LinearMap.smul_apply,
    LinearMap.comp_apply, hp hv, LinearMap.neg_apply, map_neg, neg_smul]
  split_ifs with h
  · rw [h]
  · simp

theorem mem_of_weightSpace_dualH_ne_bot (l : Module.Dual ℂ 𝔥)
    (hl : weightSpace (dualH M) l ≠ ⊥) : l ∈ Λ := by
  rw [← neg_mem_iff]
  by_contra hcon
  have hbot : weightSpace M.H (-l) = ⊥ := by
    by_contra h
    exact hcon (M.mem_of_weightSpace_ne_bot _ h)
  refine hl (eq_bot_iff.mpr fun φ hφ => (Submodule.mem_bot _).mpr ?_)
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun m v hv => ?_
  rw [LinearMap.zero_apply]
  by_cases hm : m = -l
  · rw [hm, hbot, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  · exact eq_zero_of_mem_weightSpace_dualH M hφ hv hm

theorem dualH_mul_dualE (x : 𝔥) (i : ι) :
    dualH M x * dualE M i - dualE M i * dualH M x = C (α i x) • dualE M i := by
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  have hK := LinearMap.congr_fun (K_mul_H M (-α i) x) v
  have hH := LinearMap.congr_fun (M.lie_H_E x i) (M.K (-α i) v)
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] at hK hH
  have := congrArg φ hH
  simp only [map_sub, map_smul] at this
  simp [dualH, dualE, hK]
  rw [smul_eq_mul] at this
  linear_combination -this

theorem dualH_mul_dualF (x : 𝔥) (i : ι) :
    dualH M x * dualF M i - dualF M i * dualH M x = -(C (α i x) • dualF M i) := by
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  have hK := LinearMap.congr_fun (K_mul_H M (α i) x) (M.F i v)
  have hH := LinearMap.congr_fun (M.lie_H_F x i) v
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply] at hK hH
  have := congrArg (fun w => φ (M.K (α i) w)) hH
  simp only [map_sub, map_neg, map_smul, hK] at this
  simp [dualH, dualF]
  rw [smul_eq_mul] at this
  linear_combination -this

theorem E_mul_K_neg_mul_K_mul_F (i j : ι) :
    M.E i * M.K (-α i) * (M.K (α j) * M.F j) =
      M.E i * M.F j * (M.K (α j) * M.K (-α i)) *
        algebraMap ℂ⟦X⟧ _ (hadicPow (pairing B (α j) (α i) - pairing B (α j) (α j)) : ℂ⟦X⟧) := by
  rw [mul_assoc, ← mul_assoc (M.K (-α i)) (M.K (α j)) (M.F j), ← K_add, K_mul_F, mul_smul_comm,
    ← Algebra.commutes, ← Algebra.smul_def, pairing_add_right, pairing_neg_right,
    add_comm (-α i) (α j), K_add, mul_assoc (M.E i)]
  congr 3
  ring_nf

theorem dualE_mul_dualF (i j : ι) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
        (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (dualE M i * dualF M j - dualF M j * dualE M i) =
      if i = j then dualK M (α i) - dualK M (-α i) else 0 := by
  set c := (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
    (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)
  set u := (hadicPow (pairing B (α j) (α i) - pairing B (α j) (α j)) : ℂ⟦X⟧)
  have h1 : M.K (α j) * M.F j * (M.E i * M.K (-α i)) =
      M.F j * M.E i * (M.K (α j) * M.K (-α i)) * algebraMap ℂ⟦X⟧ _ u := by
    rw [mul_assoc, ← mul_assoc (M.F j) (M.E i), ← mul_assoc (M.K (α j)),
      ← mul_assoc (M.K (α j)) (M.F j), K_mul_F, smul_mul_assoc, mul_assoc (M.F j), K_mul_E,
      mul_smul_comm, smul_smul, smul_mul_assoc, ← Algebra.commutes, ← Algebra.smul_def,
      ← Units.val_mul, ← hadicPow_add, neg_add_eq_sub, pairing_comm B (α i) (α j)]
    simp only [mul_assoc]
    rfl
  have h2 : c • (M.E i * M.K (-α i) * (M.K (α j) * M.F j) -
      M.K (α j) * M.F j * (M.E i * M.K (-α i))) = if i = j then M.K (α i) - M.K (-α i) else 0 := by
    rw [E_mul_K_neg_mul_K_mul_F, h1, ← sub_mul, ← sub_mul, ← smul_mul_assoc, ← smul_mul_assoc,
      M.lie_E_F i j]
    split_ifs with h
    · subst h
      rw [sub_self, hadicPow_zero, Units.val_one, map_one, mul_one, ← K_add, add_neg_cancel,
        K_zero, mul_one]
    · simp
  have h3 := congrArg (fun a => -(transposeAlgHom M a).unop) h2
  refine Eq.trans ?_ (h3.trans ?_)
  · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
    simp [dualE, dualF]
    ring
  · split_ifs with h
    · refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
      simp [dualK]
    · exact LinearMap.ext fun φ => LinearMap.ext fun v => by simp

/-- Transposes of elements multiplied on the right by scalars and powers of `K` satisfy the
quantum Serre relation when the elements do. -/
theorem qSerre_dualMap_eq_zero (v : ℂ⟦X⟧ˣ) (n : ℕ) {x z : Module.End ℂ⟦X⟧ M.M}
    (μ ν : Module.Dual ℂ 𝔥) {a b : ℂ⟦X⟧} (hgx : M.K μ * x = a • (x * M.K μ))
    (hgz : M.K μ * z = b • (z * M.K μ)) (hhx : M.K ν * x = b • (x * M.K ν))
    (h0 : qSerre ℂ⟦X⟧ v n x z = 0) :
    qSerre ℂ⟦X⟧ v n (-(x * M.K μ).dualMap) (-(z * M.K ν).dualMap) = 0 := by
  have h1 : qSerre ℂ⟦X⟧ v n (x * -M.K μ) (z * -M.K ν) = 0 :=
    qSerre_mul_right_eq_zero v n (a := a) (b := b) (by simp [hgx]) (by simp [hgz]) (by simp [hhx])
      (by simp [K_mul_K]) h0
  have h2 := map_qSerre (B := (Module.End ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ M.M))ᵐᵒᵖ) (transposeAlgHom M) v n (x * -M.K μ) (z * -M.K ν)
  rw [h1, map_zero] at h2
  have h3 := qSerre_op_eq_zero v n h2.symm
  have h4 := map_qSerre (AlgEquiv.opOp ℂ⟦X⟧ _).symm.toAlgHom v n
    (MulOpposite.op (transposeAlgHom M (x * -M.K μ)))
    (MulOpposite.op (transposeAlgHom M (z * -M.K ν)))
  rw [h3, map_zero] at h4
  refine Eq.trans ?_ h4.symm
  congr 1 <;>
  · refine LinearMap.ext fun φ => LinearMap.ext fun w => ?_
    simp

theorem qSerre_dualE (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (dualE M i) (dualE M j) = 0 := by
  refine qSerre_dualMap_eq_zero M _ n (-α i) (-α j) (K_mul_E M _ i) (K_mul_E M _ j) ?_
    (M.serre_E i j hij n hn)
  rw [K_mul_E, pairing_neg_right, pairing_neg_right, pairing_comm B (α i) (α j)]

theorem qSerre_smul_smul {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] (v : ℂ⟦X⟧ˣ) (n : ℕ) (a b : ℂ⟦X⟧)
    (x z : A) : qSerre ℂ⟦X⟧ v n (a • x) (b • z) = (a ^ n * b) • qSerre ℂ⟦X⟧ v n x z := by
  simp only [qSerre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : n - l + l = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [show a ^ n = a ^ (n - l) * a ^ l by rw [← pow_add, hl']]
  ring

theorem qSerre_dualF (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (dualF M i) (dualF M j) = 0 := by
  have h1 : qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n
      (-(M.F i * M.K (α i)).dualMap) (-(M.F j * M.K (α j)).dualMap) = 0 := by
    refine qSerre_dualMap_eq_zero M _ n (α i) (α j) (K_mul_F M _ i) (K_mul_F M _ j) ?_
      (M.serre_F i j hij n hn)
    rw [K_mul_F, pairing_comm B (α i) (α j)]
  have key : ∀ k, dualF M k = (hadicPow (-pairing B (α k) (α k)) : ℂ⟦X⟧) •
      -(M.F k * M.K (α k)).dualMap := fun k => by
    rw [dualF, K_mul_F]
    exact LinearMap.ext fun φ => LinearMap.ext fun w => by simp
  rw [key i, key j, qSerre_smul_smul, h1, smul_zero]

end QuantumGroup.HadicWeightRep
