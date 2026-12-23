/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.HopfAutomorphism.HeightTop
import Canon.Lemmas.QuantumGroup.Hopf
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The group-like elements of a quantum group

The non-zero elements `g` of `U_q(𝔤)` with `Δ g = g ⊗ g` are the `K_μ`, for every field, every
parameter and every lattice datum with an additive height that is `1` on the simple roots.

## Main statements

* `QuantumGroup.Uq.exists_eq_K_of_comulOp_eq_tmul`.
* `QuantumGroup.Uq.exists_addMonoidHom_map_K`: an injective map commuting with `Δ` carries the
`K_μ` to
  `K`'s of an additive injective function.
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra (single)

namespace QuantumGroup.Uq

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {h : Λ →+ ℤ}

/-- Elements with fewer than `n + 1` letters `E` have heights at most `n`. -/
theorem heightHom_mem_heightLT (hh : ∀ i, h (R.root i) = 1) {n : ℕ} {u : Uq k q R}
    (hu : u ∈ eLengthLT k q R (n + 1)) :
    heightHom k q R h u ∈ heightLT k _ ((n : ℤ) + 1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, μ, b, hb, rfl⟩ := hx
    rw [map_mul, map_mul, heightHom_fWord hh, heightHom_K, heightHom_eWord hh,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    exact single_mem_heightLT _ (by omega)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- A component of an element without letters `E` of height `0` lies in the torus part. -/
theorem coeff_heightHom_zero_mem (hh : ∀ i, h (R.root i) = 1) {u : Uq k q R}
    (hu : u ∈ eLengthLT k q R 1) :
    (heightHom k q R h u).coeff 0 ∈ Submodule.span k (Set.range (K k q R)) := by
  classical
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, μ, b, hb, rfl⟩ := hx
    obtain rfl : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [map_mul, map_mul, heightHom_fWord hh, heightHom_K, heightHom_eWord hh,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with ha
    · obtain rfl : a = [] := by simpa using ha
      exact Submodule.subset_span ⟨μ, by simp [fWord, eWord]⟩
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa [map_add] using add_mem hx hy
  | smul c x _ hx => simpa [map_smul] using Submodule.smul_mem _ c hx

/-- The first leg height of `x ⊗ y` in height `j`. -/
theorem coeff_legHom_tmul (x y : Uq k q R) (j : ℤ) :
    (legHom k q R h (x ⊗ₜ[k] y)).coeff j = (heightHom k q R h x).coeff j ⊗ₜ[k] y := by
  simp only [legHom, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
  induction heightHom k q R h x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg,
      TensorProduct.add_tmul]
  | single a r =>
    classical
    simp [AddMonoidAlgebra.single_mul_single, Finsupp.single_apply,
      apply_ite (· ⊗ₜ[k] y)]

/-- A non-zero element with `Δ g = g ⊗ g` has no letters `E`. -/
theorem mem_eLengthLT_one_of_comulOp_eq_tmul (hh : ∀ i, h (R.root i) = 1) {g : Uq k q R}
    (hg : comulOp k q R g = g ⊗ₜ[k] g) : g ∈ eLengthLT k q R 1 := by
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv (k := k) (q := q) (R := R)
  suffices step : ∀ n, g ∈ eLengthLT k q R (n + 2) → g ∈ eLengthLT k q R (n + 1) by
    obtain ⟨N, hN⟩ := exists_mem_eLengthLT g
    have hN' : g ∈ eLengthLT k q R (N + 1) := by
      refine Submodule.span_mono ?_ hN
      rintro x ⟨a, μ, b, hb, hx⟩
      exact ⟨a, μ, b, hb.trans N.lt_succ_self, hx⟩
    clear hN
    induction N with
    | zero => exact hN'
    | succ N ih => exact ih (step N hN')
  intro n hn
  obtain ⟨T, hT, hT'⟩ := exists_top_of_mem_eLengthLT hh φ.toLinearMap hφ hn
  have htop : topMap k q R T = (heightHom k q R h g).coeff ((n + 1 : ℕ) : ℤ) ⊗ₜ[k] g := by
    have h1 := hT' ((n + 1 : ℕ) : ℤ) le_rfl
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, sub_eq_zero, hg, coeff_legHom_tmul] at h1
    exact h1.symm
  by_cases hgn : (heightHom k q R h g).coeff ((n + 1 : ℕ) : ℤ) = 0
  · rw [hgn, TensorProduct.zero_tmul] at htop
    have hT0 : T = 0 := topMap_injective (htop.trans (map_zero _).symm)
    rwa [hT0, LinearMap.map_zero, sub_zero] at hT
  · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hgn
    let L : Uq k q R ⊗[k] Uq k q R →ₗ[k] Uq k q R :=
      (TensorProduct.lid k _).toLinearMap ∘ₗ f.rTensor _
    have hlow : ∀ t, L (topMap k q R t) ∈ eLengthLT k q R 1 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
      | tmul xy z =>
        induction xy using TensorProduct.induction_on with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]; exact zero_mem _
        | add s t hs ht =>
          rw [TensorProduct.add_tmul, map_add, map_add]; exact add_mem hs ht
        | tmul x y =>
          rw [topMap_tmul]
          have key : ∀ y' ∈ Submodule.span k (Set.range (K k q R)),
              L (((1 : Uq k q R) ⊗ₜ[k] (x : Uq k q R)) * comulOp k q R y' *
                ((z : Uq k q R) ⊗ₜ[k] (1 : Uq k q R))) ∈ eLengthLT k q R 1 := by
            intro y' hy'
            induction hy' using Submodule.span_induction with
            | mem y' hy' =>
              obtain ⟨μ, rfl⟩ := hy'
              rw [comulOp_K, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
              change f (K k q R μ * z) • ((x : Uq k q R) * K k q R μ) ∈ _
              refine Submodule.smul_mem _ _ ?_
              refine Submodule.span_induction (p := fun w _ => w * K k q R μ ∈ eLengthLT k q R 1)
                ?_ ?_ ?_ ?_ (adjoin_range_le_span _ x.2)
              · rintro _ ⟨a, rfl⟩
                exact Submodule.subset_span ⟨a, μ, [], Nat.one_pos, by simp [eWord]⟩
              · simp
              · intro u v _ _ hu hv; rw [add_mul]; exact add_mem hu hv
              · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
            | zero => simp
            | add u v _ _ hu hv =>
              simpa [map_add, mul_add, add_mul] using add_mem hu hv
            | smul c u _ hu =>
              simpa [map_smul, mul_smul_comm, smul_mul_assoc] using Submodule.smul_mem _ c hu
          exact key _ (adjoin_range_K_le_span y.2)
    have hg1 : g ∈ eLengthLT k q R 1 := by
      have h2 := hlow T
      rw [htop] at h2
      change f _ • g ∈ _ at h2
      exact (Submodule.smul_mem_iff _ hf).1 h2
    exact absurd (heightHom_mem_heightLT hh hg1 _ (by simp)) hgn

/-- The Chevalley involution exchanges the factors of the comultiplication. -/
theorem comulOp_chevalleyHom (u : Uq k q R) :
    comulOp k q R (chevalleyHom k q R u) = Algebra.TensorProduct.comm k _ _
      (Algebra.TensorProduct.map (chevalleyHom k q R) (chevalleyHom k q R)
        (comulOp k q R u)) := by
  refine DFunLike.congr_fun (hom_ext (f := (comulOp k q R).comp (chevalleyHom k q R))
    (g := (Algebra.TensorProduct.comm k _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (chevalleyHom k q R) (chevalleyHom k q R)).comp
        (comulOp k q R))) (fun i => ?_) (fun i => ?_) fun μ => ?_) u <;>
    simp [add_comm]

/-- **The group-like elements are the `K_μ`.** -/
theorem exists_eq_K_of_comulOp_eq_tmul (hh : ∀ i, h (R.root i) = 1) {g : Uq k q R}
    (hg0 : g ≠ 0) (hg : comulOp k q R g = g ⊗ₜ[k] g) : ∃ μ, g = K k q R μ := by
  classical
  have hg1 := mem_eLengthLT_one_of_comulOp_eq_tmul hh hg
  have hω : comulOp k q R (chevalleyHom k q R g) =
      chevalleyHom k q R g ⊗ₜ[k] chevalleyHom k q R g := by
    rw [comulOp_chevalleyHom, hg]; rfl
  have hg2 := mem_eLengthLT_one_of_comulOp_eq_tmul hh hω
  have hsign : (heightHom k q R h).comp (chevalleyHom k q R) =
      ((AddMonoidAlgebra.mapDomainAlgHom k (Uq k q R) (-AddMonoidHom.id ℤ)).comp
        (AddMonoidAlgebra.mapAlgHom ℤ (chevalleyHom k q R))).comp (heightHom k q R h) := by
    refine hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_ <;> simp [heightHom, hh]
  have hzero : ∀ j : ℤ, j ≠ 0 → (heightHom k q R h g).coeff j = 0 := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h1 := heightHom_mem_heightLT hh hg2 (-j) (by push_cast; omega)
      rw [show heightHom k q R h (chevalleyHom k q R g) = _ from DFunLike.congr_fun hsign g] at h1
      simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.coeff_mapDomain] at h1
      rw [show (⇑(-AddMonoidHom.id ℤ) : ℤ → ℤ) = Neg.neg from funext fun _ => rfl,
        Finsupp.mapDomain_apply neg_injective, AddMonoidAlgebra.coeff_mapAlgHom] at h1
      have h2 := congrArg (chevalleyHom k q R) h1
      rw [map_zero] at h2
      exact (DFunLike.congr_fun chevalleyHom_comp_self _).symm.trans h2
    · exact heightHom_mem_heightLT hh hg1 j (by push_cast; omega)
  have hg_eq : (heightHom k q R h g).coeff 0 = g := by
    have h1 : AddMonoidAlgebra.mapDomain (0 : ℤ → ℤ) (heightHom k q R h g) = single 0 g := by
      have e : (AddMonoidAlgebra.mapDomainAlgHom k (Uq k q R) (0 : ℤ →+ ℤ)).comp
          (heightHom k q R h) = AddMonoidAlgebra.singleZeroAlgHom := by
        refine hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_ <;> simp [heightHom]
      exact DFunLike.congr_fun e g
    have h2 : heightHom k q R h g = single 0 ((heightHom k q R h g).coeff 0) :=
      AddMonoidAlgebra.ext <| Finsupp.ext fun j => by
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hzero j hj, Ne.symm hj]
    rw [h2] at h1
    simpa using congrArg (fun f : AddMonoidAlgebra (Uq k q R) ℤ => f.coeff 0) h1
  have hspan := coeff_heightHom_zero_mem hh hg1
  rw [hg_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hspan
  obtain ⟨c, rfl⟩ := hspan
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination k (K k q R)) (LinearMap.ker_eq_bot.2 (linearIndependent_K k q R))
  obtain ⟨μ, hμ⟩ : c.support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h0 => hg0 (by simp [h0])
  have hr' : ∀ ν, r (K k q R ν) = Finsupp.single ν 1 := fun ν => by
    simpa using LinearMap.congr_fun hr (Finsupp.single ν 1)
  let L : Uq k q R ⊗[k] Uq k q R →ₗ[k] Uq k q R :=
    (TensorProduct.lid k _).toLinearMap ∘ₗ ((Finsupp.lapply μ).comp r).rTensor _
  have h1 : L (comulOp k q R (Finsupp.linearCombination k (K k q R) c)) = c μ • K k q R μ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rw [
      Finset.sum_eq_single μ]
    · simp [L, comulOp_K, hr']
    · intro ν _ hν; simp [L, comulOp_K, hr', hν]
    · intro h0; exact absurd hμ h0
  have h2 := LinearMap.congr_fun hr c
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  rw [Finsupp.linearCombination_apply] at h1 h2
  rw [hg] at h1
  simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, Finsupp.lapply_apply, h2] at h1
  refine ⟨μ, ?_⟩
  exact smul_right_injective _ (Finsupp.mem_support_iff.1 hμ) h1

/-- An injective algebra map that commutes with `Δ` carries `K_μ` to `K_(f μ)` for an injective
additive `f`. -/
theorem exists_addMonoidHom_map_K (hh : ∀ i, h (R.root i) = 1) (ψ : Uq k q R →ₐ[k] Uq k q R)
    (hψ : Function.Injective ψ)
    (hΔ : (comulOp k q R).comp ψ = (Algebra.TensorProduct.map ψ ψ).comp (comulOp k q R)) :
    ∃ f : Λ →+ Λ, Function.Injective f ∧ ∀ μ, ψ (K k q R μ) = K k q R (f μ) := by
  have key : ∀ μ, ∃ ν, ψ (K k q R μ) = K k q R ν := fun μ =>
    exists_eq_K_of_comulOp_eq_tmul hh
      (fun h0 => K_ne_zero k q R μ (hψ (h0.trans (map_zero ψ).symm))) (by
        refine (DFunLike.congr_fun hΔ (K k q R μ)).trans ?_
        rw [AlgHom.comp_apply, comulOp_K, Algebra.TensorProduct.map_tmul])
  choose f hf using key
  refine ⟨AddMonoidHom.mk' f fun a b => K_injective k q R ?_, fun a b hab => ?_, hf⟩
  · rw [← hf, ← K_mul_K, map_mul, hf, hf, K_mul_K]
  · exact K_injective k q R (hψ (by rw [hf, hf]; exact congrArg (K k q R) hab))

end QuantumGroup.Uq

end
