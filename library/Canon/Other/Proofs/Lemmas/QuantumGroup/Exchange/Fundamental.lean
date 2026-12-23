import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Fusion

/-!
# Fusion with the two top weights

Let `A` be simple of a highest weight `w`, with highest weight vector `a` and its coefficient `ξ`.
Fusion with `A` as the second factor fixes `u ⊗ a` and is explicit on `u ⊗ F i a` for `w i = 1`;
with `A` as the first factor it is explicit in the coordinates of the weights `w` and `w - α i`.

## Main results

* `Canon.WeightRepresentation.IsHighest.fusion_top`, `fusion_F_top`
* `Canon.WeightRepresentation.IsHighest.slice_fusion`, `slice_E_fusion`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup RootDatum.TriangularModel

variable {L A X : WeightRepresentation D.weightLattice q} {l w : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} {a : A.space} {ξ : A.space →ₗ[k] k} {i : I}

/-- A contraction after a map of the first factor. -/
theorem slice_rTensor {U : WeightRepresentation D.weightLattice q} (χ : A.space →ₗ[k] k)
    (g : L.space →ₗ[k] A.space) (x : L.space ⊗[k] U.space) :
    slice U χ (g.rTensor U.space x) = slice U (χ ∘ₗ g) x := by
  simp only [slice, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- The quantum integer of a nonzero number is not zero. -/
theorem qInt_qi_ne_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) {n : ℤ} (hn : n ≠ 0) :
    qInt (q ^ D.d i) n ≠ 0 := fun h => by
  have e := sub_inv_mul_qInt (q ^ D.d i) n
  rw [h, mul_zero, eq_comm, sub_eq_zero] at e
  exact hn (by have := zpow_qi_injective D hq i e; omega)

namespace IsHighest

/-- `E i` on `F i` of the highest weight vector. -/
theorem E_F_top (h : IsHighest L l v φ) (i : I) :
    L.E i (L.F i v) = qInt (q ^ D.d i) (l i) • v := by
  simpa [h.E_eq_zero, CartanDatum.weightLattice] using L.E_F_self i l v h.mem

/-- The other `E j` kill `F i` of the highest weight vector. -/
theorem E_F_top_of_ne (h : IsHighest L l v φ) {j : I} (hji : j ≠ i) : L.E j (L.F i v) = 0 := by
  have := LinearMap.congr_fun (L.E_F_ne j i hji) v
  simpa [h.E_eq_zero] using this

/-- The weight space below the highest one by a simple root is the line of `F i v`. -/
theorem smul_eq_smul_F_top (h : IsHighest L l v φ) (hD : D.IsFiniteType) {x : L.space}
    (hx : x ∈ L.weightSpace (l - D.weightLattice.root i)) :
    qInt (q ^ D.d i) (l i) • x = φ (L.E i x) • L.F i v := by
  refine sub_eq_zero.1 (h.separating _ fun y => ?_)
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
  rw [← hT, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun η _ => ?_
  have hη := Pos.degreeProj_mem η y
  rcases eq_or_ne η (single i 1) with rfl | hne
  · have hle : Pos.degreePart D q (single i 1) ≤ Submodule.span k {theta D q i} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      match u, hu with
      | [], hu => exact absurd hu.symm (by simp)
      | [j], hu =>
        rw [Pos.wordDegree_cons, Pos.wordDegree_nil, add_zero] at hu
        obtain rfl : j = i := (Finsupp.single_left_inj one_ne_zero).1 hu
        simp
      | j :: j' :: u, hu =>
        exfalso
        have hpos := Pos.wordDegree_nonneg u
        have hj := congrArg (fun z : I →₀ ℤ => z j) hu
        have hj' := congrArg (fun z : I →₀ ℤ => z j') hu
        have h₁ := hpos j
        have h₂ := hpos j'
        classical
        simp [Finsupp.single_apply] at hj hj' h₁ h₂
        split_ifs at hj hj' <;> first | omega | simp_all
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hη)
    rw [← hc]
    simp [raise_theta, h.E_F_top i, h.apply_self]
    exact Or.inr (by ring)
  · refine h.apply_raise_of_ne hη (fun e => hne (hD.rootHom_injective ?_))
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx)
        (Submodule.smul_mem _ _ (L.F_mem i l v h.mem)))
    rw [RootDatum.rootHom_single, one_smul]
    linear_combination (norm := module) e

variable (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (h : IsHighest L l v φ)
  (hA : IsHighest A w a ξ)

include hD hq h hA

/-- The fusion fixes `u ⊗ a`. -/
theorem fusion_top (hl : IsFusible X A l)
    {J : X.space ⊗[k] A.space →ₗ[k] X.space ⊗[k] A.space} (hJ : IsFusion L X A l φ J)
    {μ : I → ℤ} {u : X.space} (hu : u ∈ X.weightSpace μ) : J (u ⊗ₜ a) = u ⊗ₜ a := by
  by_cases hμ : X.weightSpace μ = ⊥
  · rw [hμ, Submodule.mem_bot] at hu
    simp [hu]
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 u hu
  have hs : v' ⊗ₜ a ∈ singular (L'.tensor A) (l + μ + w) :=
    mem_singular.2 ⟨L'.tmul_mem_tensorWeightSpace A h'.mem hA.mem, fun j => by
      change L'.tensorE A j (v' ⊗ₜ a) = 0
      simp [tensorE_tmul, h'.E_eq_zero, hA.E_eq_zero]⟩
  have := hJ μ w L' v' φ' hμ h' f _ hs
  simpa [h'.apply_self] using this

/-- The fusion on `u ⊗ F i a`. -/
theorem fusion_F_top (hw : w i = 1) (hl : IsFusible X A l)
    {J : X.space ⊗[k] A.space →ₗ[k] X.space ⊗[k] A.space} (hJ : IsFusion L X A l φ J)
    {μ : I → ℤ} (hm : l i + μ i ≠ 0) {u : X.space} (hu : u ∈ X.weightSpace μ) :
    J (u ⊗ₜ A.F i a) = u ⊗ₜ A.F i a -
      ((((q ^ D.d i) ^ (-(l i + 1)) : kˣ) : k) * (qInt (q ^ D.d i) (l i + μ i))⁻¹) •
        (X.F i u ⊗ₜ a) := by
  by_cases hμ : X.weightSpace μ = ⊥
  · rw [hμ, Submodule.mem_bot] at hu
    simp [hu]
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 u hu
  have hn : qInt (q ^ D.d i) ((l + μ) i) ≠ 0 := qInt_qi_ne_zero hq i hm
  set c : k := -((((q ^ D.d i) ^ (-(1 : ℤ)) : kˣ) : k) * (qInt (q ^ D.d i) ((l + μ) i))⁻¹)
  set s : L'.space ⊗[k] A.space := v' ⊗ₜ A.F i a + c • (L'.F i v' ⊗ₜ a)
  have hE : ∀ j, L'.tensorE A j s = 0 := fun j => by
    simp only [s, map_add, map_smul, tensorE_tmul, h'.E_eq_zero, TensorProduct.zero_tmul,
      zero_add, hA.E_eq_zero, TensorProduct.tmul_zero, add_zero, A.K_apply j hA.mem]
    rcases eq_or_ne j i with rfl | hji
    · rw [h'.E_F_top, hA.E_F_top, hw, TensorProduct.smul_tmul_smul,
        TensorProduct.tmul_smul, smul_smul, ← add_smul]
      have e1 : qInt (q ^ D.d j) 1 = 1 := by simp [qInt, qNat]
      have e2 : (KValue D.weightLattice q j w : kˣ) = (q ^ D.d j) ^ (1 : ℤ) := by
        simp [KValue, CartanDatum.weightLattice, hw]
      rw [e1, e2, show (1 : k) + c * (qInt (q ^ D.d j) ((l + μ) j) *
          (((q ^ D.d j) ^ (1 : ℤ) : kˣ) : k)) = 0 from ?_, zero_smul]
      simp only [c]
      field_simp
      rw [← Units.val_mul, ← zpow_add]
      simp
    · simp [h'.E_F_top_of_ne hji, hA.E_F_top_of_ne hji]
  have hs : s ∈ singular (L'.tensor A) (l + μ + (w - D.weightLattice.root i)) := by
    refine mem_singular.2 ⟨add_mem (L'.tmul_mem_tensorWeightSpace A h'.mem (A.F_mem i w a hA.mem))
      (Submodule.smul_mem _ _ ?_), hE⟩
    have := L'.tmul_mem_tensorWeightSpace A (L'.F_mem i _ v' h'.mem) hA.mem
    rwa [sub_add_eq_add_sub, add_sub_assoc] at this
  have hg : slice X φ (f.toLinearMap (L'.F i v')) =
      (((q ^ D.d i) ^ (-l i) : kˣ) : k) • X.F i (slice X φ (f.toLinearMap v')) := by
    rw [f.comm_F]; exact h.lead_tensorF hD i _
  have := hJ μ _ L' v' φ' hμ h' f _ hs
  simp [s, h'.apply_self, h'.apply_F hD, hg, ← TensorProduct.smul_tmul', smul_smul] at this
  rw [this, sub_eq_add_neg, ← neg_smul]
  congr 2
  simp only [c, Pi.add_apply]
  rw [show -(l i + 1) = -(1 : ℤ) + -l i by ring, zpow_add, Units.val_mul]
  simp only [zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
    Units.val_pow_eq_pow_val]
  ring

/-- The coordinates on the highest line of the fusion with `A` first. -/
theorem slice_fusion (hl : IsFusible A X l)
    {J : A.space ⊗[k] X.space →ₗ[k] A.space ⊗[k] X.space} (hJ : IsFusion L A X l φ J)
    (z : A.space ⊗[k] X.space) : slice X ξ (J z) = slice X ξ z := by
  refine LinearMap.congr_fun (f := slice X ξ ∘ₗ J) (g := slice X ξ)
    (A.ext_tensor X fun ρ ν b hb x hx => ?_) z
  by_cases hρ : A.weightSpace ρ = ⊥
  · rw [hρ, Submodule.mem_bot] at hb
    simp [hb]
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant ρ hρ)
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 b hb
  obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd ρ hρ) hx
  rw [LinearMap.comp_apply, hJ ρ ν L' v' φ' hρ h' f s hs, slice_rTensor, slice_tmul]
  rw [h'.eq_smul_apply hD (χ := ξ ∘ₗ slice A φ ∘ₗ f.toLinearMap) fun σ hσ y hy => ?_]
  · simp [slice, LinearMap.rTensor_smul]
  by_contra hne
  have hmem : slice A φ (f.toLinearMap y) ∈ A.weightSpace (σ - l) :=
    h.lead_mem (by rw [add_sub_cancel]; exact f.map_mem σ y hy)
  obtain ⟨η', hη', rfl⟩ := hA.weights_below hρ
  obtain ⟨η, hη, rfl⟩ := h'.weights_below ((Submodule.ne_bot_iff _).2 ⟨y, hy, fun e => by
    simp [e] at hne⟩)
  have e : l + (w - D.weightLattice.rootHom η') - D.weightLattice.rootHom η - l = w := by
    by_contra e
    exact hne (hA.apply_of_ne _ e _ hmem)
  have h0 : η' + η = 0 := hD.rootHom_injective (by
    rw [map_add, map_zero]
    linear_combination (norm := module) -e)
  have h1 : η = 0 := le_antisymm (h0 ▸ le_add_of_nonneg_left hη') hη
  exact hσ (by rw [h1, map_zero, sub_zero])

/-- The coordinates on the line below the highest one of the fusion with `A` first. -/
theorem slice_E_fusion (hw : w i = 1) (hl : IsFusible A X l) (hm : l i + 1 ≠ 0)
    {J : A.space ⊗[k] X.space →ₗ[k] A.space ⊗[k] X.space} (hJ : IsFusion L A X l φ J)
    (z : A.space ⊗[k] X.space) :
    slice X (ξ ∘ₗ A.E i) (J z) = slice X (ξ ∘ₗ A.E i) z -
      ((((q ^ D.d i) ^ (-l i) : kˣ) : k) * (qInt (q ^ D.d i) (l i + 1))⁻¹) •
        X.Kinv i (X.E i (slice X ξ z)) := by
  refine LinearMap.congr_fun (f := slice X (ξ ∘ₗ A.E i) ∘ₗ J)
    (g := slice X (ξ ∘ₗ A.E i) -
      ((((q ^ D.d i) ^ (-l i) : kˣ) : k) * (qInt (q ^ D.d i) (l i + 1))⁻¹) •
        (X.Kinv i ∘ₗ X.E i ∘ₗ slice X ξ)) (A.ext_tensor X fun ρ ν b hb x hx => ?_) z
  by_cases hρ : A.weightSpace ρ = ⊥
  · rw [hρ, Submodule.mem_bot] at hb
    simp [hb]
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant ρ hρ)
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 b hb
  obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd ρ hρ) hx
  rw [LinearMap.comp_apply, hJ ρ ν L' v' φ' hρ h' f s hs, slice_rTensor]
  set g := slice A φ ∘ₗ f.toLinearMap with hgdef
  have hzero : ∀ σ, σ ≠ l + (w - D.weightLattice.root i) → ∀ y ∈ L'.weightSpace σ,
      ξ (A.E i (g y)) = 0 := fun σ hσ y hy => by
    have hmem : g y ∈ A.weightSpace (σ - l) :=
      h.lead_mem (by rw [add_sub_cancel]; exact f.map_mem σ y hy)
    refine hA.apply_of_ne _ (fun e => hσ ?_) _ (A.E_mem i _ _ hmem)
    linear_combination (norm := module) e
  rcases eq_or_ne ρ w with rfl | hne
  · have hn : qInt (q ^ D.d i) ((l + ρ) i) ≠ 0 := qInt_qi_ne_zero hq i (by simpa [hw] using hm)
    set t : k := (((q ^ D.d i) ^ (-l i) : kˣ) : k) * (qInt (q ^ D.d i) (l i + 1))⁻¹ * ξ (g v')
    have hχ : (ξ ∘ₗ A.E i) ∘ₗ g = t • (φ' ∘ₗ L'.E i) := L'.ext_weight fun σ y hy => by
      rcases eq_or_ne σ (l + (ρ - D.weightLattice.root i)) with rfl | hσ
      · rw [← add_sub_assoc] at hy
        have hy' : y = ((qInt (q ^ D.d i) ((l + ρ) i))⁻¹ * φ' (L'.E i y)) • L'.F i v' := by
          rw [mul_smul, ← h'.smul_eq_smul_F_top hD hy, smul_smul, inv_mul_cancel₀ hn, one_smul]
        have hgF : g (L'.F i v') = (((q ^ D.d i) ^ (-l i) : kˣ) : k) • A.F i (g v') := by
          simp only [g, LinearMap.comp_apply, f.comm_F]
          exact h.lead_tensorF hD i _
        have hv : g v' = ξ (g v') • a := hA.eq_smul_top hD hb
        have hFv : ξ (A.E i (A.F i (g v'))) = ξ (g v') := by
          conv_lhs => rw [hv]
          simp [hA.E_F_top, hw, hA.apply_self, qInt, qNat]
        simp only [LinearMap.comp_apply, LinearMap.smul_apply]
        conv_lhs => rw [hy', map_smul, hgF, map_smul, map_smul, map_smul, map_smul, hFv]
        simp only [t, Pi.add_apply, hw, smul_eq_mul]
        ring
      · have h2 : φ' (L'.E i y) = 0 := h'.apply_of_ne _ (fun e => hσ (by
          linear_combination (norm := module) e)) _ (L'.E_mem i σ y hy)
        simp [hzero σ hσ y hy, h2]
    have hb0 : ξ (A.E i (g v')) = 0 := hzero _ (fun e => by
      have := congrFun e i
      simp [CartanDatum.weightLattice, D.a_self] at this; omega) v' h'.mem
    rw [hχ]
    simp only [slice_tmul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, g]
      at hb0 ⊢
    rw [hb0, zero_smul, zero_sub]
    have e := slice_raise_of_singular φ' (mem_singular.1 hs).2 (theta D q i)
    rw [raise_theta, unop_descend_theta] at e
    simp only [slice, LinearMap.rTensor_smul, LinearMap.comp_smul, LinearMap.smul_apply] at e ⊢
    rw [e]
    simp [t, g, slice, map_smul, smul_smul]
  · have hbξ : ξ (g v') = 0 := hA.apply_of_ne ρ hne _ hb
    rw [h'.eq_smul_apply hD (χ := (ξ ∘ₗ A.E i) ∘ₗ g) fun σ hσ y hy => ?_]
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, slice_tmul,
        g] at hbξ ⊢
      simp [slice, LinearMap.rTensor_smul] at hbξ ⊢
      simp [hbξ]
    by_contra hy0
    have hσ' : σ = l + (w - D.weightLattice.root i) := by_contra fun e => hy0 (hzero σ e y hy)
    obtain ⟨η', hη', rfl⟩ := hA.weights_below hρ
    obtain ⟨η, hη, rfl⟩ := h'.weights_below ((Submodule.ne_bot_iff _).2 ⟨y, hy, fun e => by
      simp [e] at hy0⟩)
    have h0 : η' + η = single i 1 := hD.rootHom_injective (by
      rw [map_add, RootDatum.rootHom_single, one_smul]
      linear_combination (norm := module) -hσ')
    refine hne ?_
    suffices η' = 0 by rw [this, map_zero, sub_zero]
    by_contra hη'0
    refine hσ ?_
    suffices η = 0 by rw [this, map_zero, sub_zero]
    refine Finsupp.ext fun j => ?_
    have hj := congrArg (fun z : I →₀ ℤ => z j) h0
    have h₁ := hη j
    have h₂ := hη' j
    rcases eq_or_ne j i with rfl | hji
    · obtain ⟨j', hj'⟩ : ∃ j', η' j' ≠ 0 := not_forall.1 fun e => hη'0 (Finsupp.ext e)
      have hj'' := congrArg (fun z : I →₀ ℤ => z j') h0
      have h₃ := hη j'
      have h₄ := hη' j'
      rcases eq_or_ne j' j with rfl | hne'
      · simp at hj hj'' h₁ h₂ h₃ h₄ ⊢
        omega
      · simp [hne'] at hj'' h₃ h₄
        omega
    · simp [hji] at hj h₁ h₂ ⊢
      omega

end IsHighest

end WeightRepresentation

end Canon
