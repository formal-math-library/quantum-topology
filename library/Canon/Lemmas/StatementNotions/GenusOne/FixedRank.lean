/-
The weights that the elements of a coset of the Weyl group fix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.FixedConjugate
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The largest space of fixed weights in a coset

In a coset of the Weyl group of the centraliser of a point of the torus, the elements that fix
regular points near this point fix the largest space of weights
(`StatementNotions.GenusOne.FixesRegular.finrank_ker_sub_le`).

For an element `w` of the coset, consider the roots of the centraliser that are orthogonal to all
weights fixed by `w`. Their reflections generate a group that fixes these weights, and `w` permutes
these roots. So the product of `w` with some element of this group preserves a chamber of these
roots. The product fixes the weights that `w` fixes and regular points near the given point.
-/

open ChainFactorization Module QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {s : Multiplicative Λ →* ℂˣ}
  {v : Λ ≃ₗ[ℤ] Λ}

/-- For each element of the coset there is one that fixes the same weights and regular points near
the given point. -/
theorem FixesRegular.exists_forall_apply_eq (hv : FixesRegular G s v) {u : Λ ≃ₗ[ℤ] Λ}
    (hu : u ∈ pointWeylGroup G s) :
    ∃ y ∈ pointWeylGroup G s, FixesRegular G s (y * v) ∧ ∀ f, u (v f) = f → y (v f) = f := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := Fintype.ofFinite G.cartan.roots
  have hW : pointWeylGroup G s ≤ Subgroup.closure (Set.range (rootDatum G).reflection) :=
    Subgroup.closure_mono (Set.image_subset_range _ _)
  obtain ⟨l, -, hl⟩ := hv.exists_fixed_forall
  -- the roots that are orthogonal to the fixed weights, and their reflections
  let Ψ : Set G.cartan.roots := {β | s (.ofAdd ((rootDatum G).root β)) = 1 ∧
    ∀ f, u (v f) = f → (rootDatum G).coroot' β f = 0}
  let W := Subgroup.closure ((rootDatum G).reflection '' Ψ)
  have hWs : W ≤ pointWeylGroup G s := Subgroup.closure_mono (Set.image_mono fun β h => h.1)
  have hWf {y} (hy : y ∈ W) {f} (hf : u (v f) = f) : y f = f := by
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨β, hβ, rfl⟩ := hy
      rw [RootPairing.reflection_apply, hβ.2 f hf, zero_smul, sub_zero]
    | one => rfl
    | mul y z _ _ hy hz => exact (congrArg y hz).trans hy
    | inv y _ hy => exact y.symm_apply_eq.2 hy.symm
  have := finite_closure_reflection (P := rootDatum G)
  have := Finite.of_injective _ (Subgroup.inclusion_injective (hWs.trans hW))
  obtain ⟨⟨y, hy⟩, hmax⟩ := Finite.exists_max fun y : W =>
    (rootDatum G).RootForm (y.1 (u (v l))) l
  have hys := mul_mem (hWs hy) hu
  set t := y * u * v with ht
  have hts (x : Λ) : s (.ofAdd (t x)) = s (.ofAdd x) :=
    (apply_point_of_mem_pointWeylGroup hys (v x)).trans (hv.apply_point x)
  have htf {f} (hf : u (v f) = f) : t f = f := (congrArg y hf).trans (hWf hy hf)
  have htW := mul_mem (hW hys) hv.mem
  have htΨ {β} (hβ : β ∈ Ψ) : ∃ γ ∈ Ψ, ∀ x, (rootDatum G).coroot' β (t x) =
      (rootDatum G).coroot' γ x := by
    obtain ⟨γ, hγ, h⟩ := exists_coroot'_apply_eq htW hts hβ.1
    exact ⟨γ, ⟨hγ, fun f hf => by rw [← h, htf hf, hβ.2 f hf]⟩, h⟩
  -- the product preserves the chamber of the weight `l`
  have h1 {β} (hβ : β ∈ Ψ) :
      0 < (rootDatum G).coroot' β (t l) * (rootDatum G).coroot' β l := by
    have h1 := hmax ⟨_, mul_mem (Subgroup.subset_closure ⟨β, hβ, rfl⟩) hy⟩
    have h2 := rootForm_self_mul_coroot' (P := rootDatum G) β l
    have h3 := (rootDatum G).rootForm_pos_of_ne_zero (Submodule.subset_span ⟨β, rfl⟩)
      ((rootDatum G).ne_zero β)
    obtain ⟨γ, hγ, h4⟩ := htΨ hβ
    rw [LinearEquiv.mul_apply, RootPairing.reflection_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, sub_le_self_iff] at h1
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right ?_ h3)
      (mul_ne_zero (h4 l ▸ hl γ hγ.1) (hl β hβ.1)).symm
    rw [mul_left_comm, h2, mul_left_comm]
    exact mul_nonneg zero_le_two h1
  have h2 (k : ℕ) {β} (hβ : β ∈ Ψ) :
      0 < (rootDatum G).coroot' β ((t ^ k) l) * (rootDatum G).coroot' β l := by
    induction k generalizing β with
    | zero => exact mul_self_pos.2 (hl β hβ.1)
    | succ k ih =>
      obtain ⟨γ, hγ, h⟩ := htΨ hβ
      have h3 := ih hγ
      have h4 := h1 hβ
      rw [← h, ← h] at h3
      rw [pow_succ', LinearEquiv.mul_apply]
      exact (mul_pos_iff_of_pos_left (mul_self_pos.2 (left_ne_zero_of_mul h4.ne'))).1
        (by linarith [mul_pos h3 h4])
  refine ⟨y * u, hys, ⟨htW, hts, fun β hβ => ?_⟩, fun f => htf⟩
  by_cases h : β ∈ Ψ
  · refine ⟨_, apply_sum_pow t l, fun h0 => ?_⟩
    have h3 := Finset.sum_pos (fun k _ => h2 k h)
      (Finset.nonempty_range_iff.2 (isOfFinOrder_of_mem_closure htW).orderOf_pos.ne')
    rw [← Finset.sum_mul, ← map_sum, h0, zero_mul] at h3
    exact h3.false
  · obtain ⟨f, hf, hβf⟩ : ∃ f, u (v f) = f ∧ (rootDatum G).coroot' β f ≠ 0 := by
      by_contra! h'
      exact h ⟨hβ, h'⟩
    exact ⟨f, htf hf, hβf⟩

/-- **The largest space of fixed weights** in a coset of the Weyl group of the centraliser belongs
to the elements that fix regular points. -/
theorem FixesRegular.finrank_ker_sub_le (hv : FixesRegular G s v) {u : Λ ≃ₗ[ℤ] Λ}
    (hu : u ∈ pointWeylGroup G s) :
    finrank ℤ (LinearMap.ker ((u * v : Λ ≃ₗ[ℤ] Λ) - .id : Λ →ₗ[ℤ] Λ)) ≤
      finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) := by
  obtain ⟨y, hy, h, hyf⟩ := hv.exists_forall_apply_eq hu
  obtain ⟨x, -, hx⟩ := hv.exists_conj h (by rwa [mul_inv_cancel_right])
  rw [← LinearEquiv.finrank_map_eq x.symm]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨f, hf, rfl⟩
  have h1 : x (v (x.symm f)) = f :=
    (DFunLike.congr_fun hx f).trans (hyf f (sub_eq_zero.1 hf))
  exact sub_eq_zero.2 (x.eq_symm_apply.2 h1)

/-- The elements of the coset that fix a space of weights of the largest dimension fix regular
points near the given point. -/
theorem FixesRegular.mul_of_finrank_le (hv : FixesRegular G s v) {u : Λ ≃ₗ[ℤ] Λ}
    (hu : u ∈ pointWeylGroup G s)
    (h : finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ≤
      finrank ℤ (LinearMap.ker ((u * v : Λ ≃ₗ[ℤ] Λ) - .id : Λ →ₗ[ℤ] Λ))) :
    FixesRegular G s (u * v) := by
  obtain ⟨y, hy, hyv, hyf⟩ := hv.exists_forall_apply_eq hu
  obtain ⟨l, hl, hlβ⟩ := hyv.exists_fixed_forall
  set K := LinearMap.ker ((u * v : Λ ≃ₗ[ℤ] Λ) - .id : Λ →ₗ[ℤ] Λ)
  let L := LinearMap.ker ((y * v : Λ ≃ₗ[ℤ] Λ) - .id : Λ →ₗ[ℤ] Λ)
  have hKL : K ≤ L := fun f hf => sub_eq_zero.2 (hyf f (sub_eq_zero.1 hf))
  -- a multiple of the regular weight is fixed
  have h0 : finrank ℤ (L ⧸ K.submoduleOf L) = 0 := by
    have h1 := (K.submoduleOf L).finrank_quotient_add_finrank
    rw [(Submodule.submoduleOfEquivOfLe hKL).finrank_eq] at h1
    have h2 : finrank ℤ L ≤ _ := hv.finrank_ker_sub_le hy
    omega
  obtain ⟨n, hn, hnl⟩ := Module.finrank_eq_zero_iff.1 h0
    (Submodule.Quotient.mk ⟨l, sub_eq_zero.2 hl⟩)
  have hnl : u (v (n • l)) = n • l :=
    sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).1 hnl)
  have huy : u * y⁻¹ = 1 := by
    refine eq_one_of_mem_pointWeylGroup (mul_mem hu (inv_mem hy)) (m := n • l) ?_ fun β hβ => ?_
    · exact (congrArg u (y.symm_apply_eq.2 (hyf _ hnl).symm)).trans hnl
    · rw [map_smul, smul_eq_mul]
      exact mul_ne_zero hn (hlβ β hβ)
  rwa [mul_inv_eq_one.1 huy]

/-- In a coset of the Weyl group of the centraliser, of two elements that differ by a reflection one
fixes fewer weights than the elements that fix regular points. -/
theorem FixesRegular.finrank_ker_sub_lt_or (hv : FixesRegular G s v) {u : Λ ≃ₗ[ℤ] Λ}
    (hu : u ∈ pointWeylGroup G s) {β : G.cartan.roots}
    (hβ : s (.ofAdd ((rootDatum G).root β)) = 1) :
    finrank ℤ (LinearMap.ker ((u * v : Λ ≃ₗ[ℤ] Λ) - .id : Λ →ₗ[ℤ] Λ)) <
        finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ∨
      finrank ℤ (LinearMap.ker ((u * v * (rootDatum G).reflection β : Λ ≃ₗ[ℤ] Λ) - .id :
        Λ →ₗ[ℤ] Λ)) < finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) := by
  by_contra! h
  have h1 := conj_mem_pointWeylGroup hv.mem hv.apply_point (Subgroup.subset_closure ⟨β, hβ, rfl⟩)
  set r := (rootDatum G).reflection β
  have h2 : u * (v * r * v⁻¹) * v = u * v * r := by group
  have h3 := hv.mul_of_finrank_le (mul_mem hu h1) (h2 ▸ h.2)
  -- the two elements are conjugate, but have different determinants
  obtain ⟨x, -, hx⟩ := (hv.mul_of_finrank_le hu h.1).exists_conj (h2 ▸ h3) (by
    convert mul_mem (mul_mem hu h1) (inv_mem hu) using 1
    group)
  have h4 := congrArg LinearEquiv.det hx
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_mul _ (u * v), left_eq_mul] at h4
  have h5 : LinearMap.det (r : Λ →ₗ[ℤ] Λ) = 1 := by rw [← LinearEquiv.coe_det, h4, Units.val_one]
  have h6 : (r : Λ →ₗ[ℤ] Λ) = LinearMap.transvection ((rootDatum G).coroot' β)
      (-(rootDatum G).root β) := LinearMap.ext fun x => by
    rw [LinearMap.transvection.apply, smul_neg, ← sub_eq_add_neg]
    exact RootPairing.reflection_apply _ β x
  rw [h6, LinearMap.transvection.det, map_neg, RootPairing.root_coroot'_eq_pairing,
    RootPairing.pairing_same] at h5
  norm_num at h5

end StatementNotions.GenusOne
