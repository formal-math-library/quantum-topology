/-
Tensor products of weighted representations.
-/
import Canon.Lemmas.RootDatum.HighestWeight.Classification
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of weighted representations

The tensor product of two finite-dimensional weighted representations, the operators acting by
the Leibniz rule. Tensoring a highest weight vector of weight `l` with a representation of
highest weight `m` and projecting to the highest weight `l + m` gives a map that shifts weights
by `l` and commutes with the raising operators.

## Main results

* `RootPairing.Base.WeightRep.tensor`: the tensor product.
* `RootPairing.Base.WeightRep.exists_shiftHom`: the map that shifts weights.
-/

noncomputable section

open Function Finsupp

open scoped TensorProduct

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : WeightRep k b V) (σ : WeightRep k b W)

/-- The span of the tensors of weight vectors of total weight `μ`. -/
def tensorWt (μ : X) : Submodule k (V ⊗[k] W) :=
  ⨆ ν : X, Submodule.map₂ (TensorProduct.mk k V W) (ρ.wt ν) (σ.wt (μ - ν))

/-- A tensor of weight vectors is a weight vector. -/
theorem tmul_mem_tensorWt {μ ν : X} {x : V} {y : W} (hx : x ∈ ρ.wt μ) (hy : y ∈ σ.wt ν) :
    x ⊗ₜ[k] y ∈ tensorWt ρ σ (μ + ν) :=
  Submodule.mem_iSup_of_mem μ (Submodule.apply_mem_map₂ _ hx (by rwa [add_sub_cancel_left]))

/-- A property closed under addition holds on a tensor weight space if it holds on tensors of
weight vectors. -/
theorem tensorWt_induction {μ : X} {p : V ⊗[k] W → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (h : ∀ ν ν', ν + ν' = μ → ∀ x ∈ ρ.wt ν, ∀ y ∈ σ.wt ν', p (x ⊗ₜ[k] y))
    {z : V ⊗[k] W} (hz : z ∈ tensorWt ρ σ μ) : p z := by
  induction hz using Submodule.iSup_induction' with
  | mem ν y hy =>
    rw [Submodule.map₂_eq_span_image2] at hy
    suffices ∀ c : k, p (c • y) by simpa using this 1
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, w, hw, rfl⟩ := hz
      intro c
      show p (c • (x ⊗ₜ[k] w))
      rw [TensorProduct.smul_tmul']
      exact h ν (μ - ν) (by abel) _ ((ρ.wt ν).smul_mem c hx) _ hw
    | zero => intro c; simpa using h0
    | add x y _ _ hx hy => intro c; rw [smul_add]; exact hadd _ _ (hx c) (hy c)
    | smul a x _ hx => intro c; rw [smul_smul]; exact hx _
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy

/-- The operator of the Leibniz rule. -/
def leibniz (φ : Module.End k V) (ψ : Module.End k W) : Module.End k (V ⊗[k] W) :=
  φ.rTensor W + ψ.lTensor V

/-- The Leibniz rule on a tensor. -/
theorem leibniz_tmul (φ : Module.End k V) (ψ : Module.End k W) (x : V) (y : W) :
    leibniz φ ψ (x ⊗ₜ[k] y) = φ x ⊗ₜ[k] y + x ⊗ₜ[k] ψ y :=
  rfl

variable [FiniteDimensional k V]

/-- The tensor weight spaces are independent. -/
theorem iSupIndep_tensorWt : iSupIndep (tensorWt ρ σ) := by
  classical
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep ρ.iSupIndep_wt
  set p : X → Module.End k (V ⊗[k] W) := fun μ =>
    ∑ ν ∈ hfin.toFinset, TensorProduct.map (ρ.component ν) (σ.component (μ - ν)) with hp
  have key : ∀ μ μ' : X, ∀ z ∈ tensorWt ρ σ μ', p μ z = if μ' = μ then z else 0 := by
    intro μ μ' z hz
    refine tensorWt_induction ρ σ (p := fun z => p μ z = if μ' = μ then z else 0) (by simp)
      (fun x y hx hy => by rw [map_add, hx, hy]; split_ifs <;> simp) ?_ hz
    · intro ν ν' hνν x hx y hy
      simp only [hp, LinearMap.coe_sum, Finset.sum_apply, TensorProduct.map_tmul,
        ρ.component_apply_of_mem _ hx, σ.component_apply_of_mem _ hy]
      by_cases h0 : ρ.wt ν = ⊥
      · simp [eq_zero_of_wt_eq_bot h0 hx]
      rw [Finset.sum_eq_single ν (fun c _ hc => by simp [Ne.symm hc])
        (fun h => absurd (hfin.mem_toFinset.2 h0) h), if_pos rfl]
      have heq : (ν' = μ - ν) ↔ μ' = μ := by rw [← hνν, eq_sub_iff_add_eq']
      simp only [heq]
      split_ifs <;> simp
  intro μ
  rw [Submodule.disjoint_def]
  intro z hz hz'
  have hle : (⨆ (μ' : X) (_ : μ' ≠ μ), tensorWt ρ σ μ') ≤ LinearMap.ker (p μ) :=
    iSup₂_le fun μ' h w hw => by rw [LinearMap.mem_ker, key μ μ' w hw, if_neg h]
  have := hle hz'
  rwa [LinearMap.mem_ker, key μ μ z hz, if_pos rfl] at this

/-- The tensor product of two representations. -/
def tensor : WeightRep k b (V ⊗[k] W) where
  wt := tensorWt ρ σ
  e i := leibniz (ρ.e i) (σ.e i)
  f i := leibniz (ρ.f i) (σ.f i)
  iSupIndep_wt := iSupIndep_tensorWt ρ σ
  iSup_wt := by
    refine eq_top_iff.2 (le_of_eq_of_le (TensorProduct.map₂_mk_top_top_eq_top (R := k)
      (M := V) (N := W)).symm ?_)
    rw [← ρ.iSup_wt, ← σ.iSup_wt, Submodule.map₂_iSup_left]
    refine iSup_le fun ν => ?_
    rw [Submodule.map₂_iSup_right]
    refine iSup_le fun ν' => le_iSup_of_le (ν + ν') (le_iSup_of_le ν ?_)
    rw [add_sub_cancel_left]
  e_mem i μ z hz := by
    refine tensorWt_induction ρ σ (p := fun z => leibniz (ρ.e i) (σ.e i) z ∈ _) (by simp)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) ?_ hz
    · intro ν ν' hν x hx y hy
      rw [leibniz_tmul, ← hν]
      refine add_mem ?_ ?_
      · rw [add_right_comm]; exact tmul_mem_tensorWt ρ σ (ρ.e_mem i ν x hx) hy
      · rw [add_assoc]; exact tmul_mem_tensorWt ρ σ hx (σ.e_mem i ν' y hy)
  f_mem i μ z hz := by
    refine tensorWt_induction ρ σ (p := fun z => leibniz (ρ.f i) (σ.f i) z ∈ _) (by simp)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) ?_ hz
    · intro ν ν' hν x hx y hy
      rw [leibniz_tmul, ← hν]
      refine add_mem ?_ ?_
      · rw [add_sub_right_comm]; exact tmul_mem_tensorWt ρ σ (ρ.f_mem i ν x hx) hy
      · rw [add_sub_assoc]; exact tmul_mem_tensorWt ρ σ hx (σ.f_mem i ν' y hy)
  comm i j μ z hz := by
    classical
    refine tensorWt_induction ρ σ (p := fun z => leibniz (ρ.e i) (σ.e i)
      (leibniz (ρ.f j) (σ.f j) z) - leibniz (ρ.f j) (σ.f j) (leibniz (ρ.e i) (σ.e i) z) =
        if i = j then ((P.coroot' i μ : ℤ) : k) • z else 0) (by simp) (fun x y hx hy => ?_) ?_ hz
    · simp only [map_add, add_sub_add_comm, hx, hy]
      split_ifs <;> simp
    · intro ν ν' hν x hx y hy
      have h1 := ρ.comm i j ν x hx
      have h2 := σ.comm i j ν' y hy
      rw [sub_eq_iff_eq_add] at h1 h2
      simp only [leibniz_tmul, map_add, h1, h2, TensorProduct.add_tmul, TensorProduct.tmul_add]
      by_cases h : i = j
      · subst h
        simp only [if_pos]
        rw [← hν, map_add, Int.cast_add, add_smul, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul]
        abel
      · simp only [if_neg h, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
        abel

/-- The raising operators on a tensor. -/
theorem tensor_e_tmul (i : b.support) (x : V) (y : W) :
    (tensor ρ σ).e i (x ⊗ₜ[k] y) = ρ.e i x ⊗ₜ[k] y + x ⊗ₜ[k] σ.e i y :=
  rfl

/-- The lowering operators on a tensor. -/
theorem tensor_f_tmul (i : b.support) (x : V) (y : W) :
    (tensor ρ σ).f i (x ⊗ₜ[k] y) = ρ.f i x ⊗ₜ[k] y + x ⊗ₜ[k] σ.f i y :=
  rfl

/-- The weights of a tensor of weight vectors. -/
theorem tmul_mem_wt {μ ν : X} {x : V} {y : W} (hx : x ∈ ρ.wt μ)
    (hy : y ∈ σ.wt ν) : x ⊗ₜ[k] y ∈ (tensor ρ σ).wt (μ + ν) :=
  tmul_mem_tensorWt ρ σ hx hy

variable {ρ σ}

/-- Tensors of singular vectors are singular. -/
theorem IsSingular.tmul {μ ν : X} {x : V} {y : W} (hx : ρ.IsSingular μ x)
    (hy : σ.IsSingular ν y) : (tensor ρ σ).IsSingular (μ + ν) (x ⊗ₜ[k] y) where
  mem := tmul_mem_tensorWt ρ σ hx.mem hy.mem
  e_eq_zero i := by simp [tensor_e_tmul, hx.e_eq_zero, hy.e_eq_zero]

variable [CharZero k] [Fintype ι] [P.IsReduced]

/-- A map between the irreducible representations of highest weights `m` and `l + m` that shifts
weights by `l` and commutes with the raising operators, from an irreducible representation of
highest weight `l`. -/
theorem exists_shiftHom {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [FiniteDimensional k W] {τ : WeightRep k b U} (hρ : ρ.IsSimple) (hσ : σ.IsSimple)
    (hτ : τ.IsSimple) {l m : X} {v : V} {w : W} {u : U} (hv : ρ.IsSingular l v) (hv0 : v ≠ 0)
    (hw : σ.IsSingular m w) (hw0 : w ≠ 0) (hu : τ.IsSingular (l + m) u) (hu0 : u ≠ 0) :
    ∃ g : W →ₗ[k] U, g ≠ 0 ∧ (∀ μ, ∀ y ∈ σ.wt μ, g y ∈ τ.wt (l + μ)) ∧
      ∀ i y, g (σ.e i y) = τ.e i (g y) := by
  classical
  -- the top coordinate of `L ⊗ W`
  obtain ⟨c₁, hc₁v, hc₁, hf₁⟩ := exists_topForm hρ hv hv0
  obtain ⟨c₂, hc₂w, hc₂, hf₂⟩ := exists_topForm hσ hw hw0
  set c := (LinearMap.mul' k k) ∘ₗ TensorProduct.map c₁ c₂ with hc
  have hc_apply : ∀ x y, c (x ⊗ₜ[k] y) = c₁ x * c₂ y := fun x y => by simp [hc]
  have hsupp : ∀ μ, μ ≠ l + m → ∀ z ∈ (tensor ρ σ).wt μ, c z = 0 := by
    intro μ hμ z hz
    refine tensorWt_induction ρ σ (p := fun z => c z = 0) (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) ?_ hz
    · intro ν ν' hν x hx y hy
      rw [hc_apply]
      by_cases h : ν = l
      · rw [hc₂ ν' (fun h' => hμ (by rw [← hν, h, h'])) y hy, mul_zero]
      · rw [hc₁ ν h x hx, zero_mul]
  have hkill : ∀ i z, c ((tensor ρ σ).f i z) = 0 := by
    intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [tensor_f_tmul, hc_apply, hf₁, hf₂]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  obtain ⟨hr, hvw⟩ := range_toCoinduced (ρ := tensor ρ σ) hsupp hkill (v := v ⊗ₜ[k] w)
    (fun i => (hv.tmul hw).e_eq_zero i) (by rw [hc_apply, hc₁v, hc₂w, mul_one])
  obtain ⟨G, hG, hGu⟩ := hτ.exists_equiv_highest hu hu0
  have hhom := (tensor ρ σ).isHom_toCoinduced hsupp hkill
  refine ⟨G.symm.toLinearMap ∘ₗ ((tensor ρ σ).toCoinduced c).codRestrict
      (b.highestSubmodule k (l + m)) (fun z => hr ▸ LinearMap.mem_range_self _ z) ∘ₗ
      TensorProduct.mk k _ W v, ?_, fun μ y hy => ?_, fun i y => ?_⟩
  · intro h
    have h0 := congrArg G (LinearMap.congr_fun h w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.zero_apply, map_zero] at h0
    have h1 : (single [] 1 : List b.support →₀ k) = 0 := hvw.symm.trans (congrArg Subtype.val h0)
    simpa using DFunLike.congr_fun h1 []
  · exact (IsHom.symm τ hG).wt_mem (l + μ) _ (hhom.wt_mem _ _ (tmul_mem_wt ρ σ hv.mem hy))
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply]
    refine Eq.trans (congrArg G.symm (Subtype.ext ?_)) ((IsHom.symm τ hG).map_e i _)
    show (tensor ρ σ).toCoinduced c (v ⊗ₜ[k] σ.e i y) =
      (b.coinduced k (l + m)).e i ((tensor ρ σ).toCoinduced c (v ⊗ₜ[k] y))
    refine Eq.trans (congrArg ((tensor ρ σ).toCoinduced c) ?_) (hhom.map_e i (v ⊗ₜ[k] y))
    rw [tensor_e_tmul, hv.e_eq_zero, TensorProduct.zero_tmul, zero_add]

end RootPairing.Base.WeightRep
