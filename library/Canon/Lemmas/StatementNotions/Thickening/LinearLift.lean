/-
A matrix with the exchange relation of the monodromy gives a linear lift of an algebra map.
-/
import Canon.Lemmas.Hopf.FactorizableFirstLeg
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.Ladder

/-!
# A linear lift of the moment map

Let `H` be a finite-dimensional factorizable Hopf algebra with R-matrix `R` that acts on an algebra
`A`, and `M` a matrix over `A` with the exchange relation of the monodromy `R₂₁ R`. A functional on
the matrices, made of integrals in and on `H`, takes `M` to a linear map from `H` to `A`. It has the
exchange relation of a quantum moment map, and it lifts all algebra maps that take `R₂₁ R` to `M`.

## Main results

* `StatementNotions.Thickening.exists_linearLift`: the linear map exists.
-/

open Coalgebra HopfAlgebra TensorProduct

noncomputable section

namespace StatementNotions.Thickening

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Moving a factor out of a right integral: `∑ l(u g₁) S(g₂) = ∑ l(u₁ g) u₂`. -/
theorem lid_rTensor_mulLeft_comul {l : H →ₗ[k] k} (hl : Hopf.IsRightIntegralOn k l) (u g : H) :
    TensorProduct.lid k H ((l ∘ₗ LinearMap.mulLeft k u).rTensor H
      ((antipode k).lTensor H (comul g))) =
        TensorProduct.lid k H ((l ∘ₗ LinearMap.mulRight k g).rTensor H (comul u)) := by
  have h1 (t : H ⊗[k] H) : TensorProduct.lid k H ((l ∘ₗ LinearMap.mulLeft k u).rTensor H t) =
      TensorProduct.lid k H (l.rTensor H (comul u * Hopf.ladderLeft k H t)) := by
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a b =>
      have h2 (s : H ⊗[k] H) : TensorProduct.lid k H (l.rTensor H
          (comul u * (LinearMap.mulRight k b).lTensor H s)) =
            TensorProduct.lid k H (l.rTensor H (comul u * s)) * b := by
        induction s with
        | zero => simp
        | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
        | tmul c d =>
          induction comul (R := k) u with
          | zero => simp
          | add x y hx hy => simp only [map_add, add_mul, hx, hy]
          | tmul e f => simp [mul_assoc]
      rw [Hopf.ladderLeft_tmul, h2, ← Bialgebra.comul_mul, hl]
      simp
  rw [h1, Hopf.ladderLeft_lTensor_antipode_comul]
  induction comul (R := k) u with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul e f => simp

variable {R : H ⊗[k] H} (hR : Hopf.IsUniversalRMatrix k R) {ι : Type*} {s : Finset ι} {x y : ι → H}
  (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R) {E : Type*} [Semiring E] [Algebra k E] (ρ : H →ₐ[k] E)
include hR hxy

/-- The elements `∑ xᵢ yⱼ ⊗ ρ(yᵢ) e ρ(xⱼ)` define a coaction. -/
theorem sum_comul_tmul (e : E) :
    ∑ i ∈ s, ∑ j ∈ s, comul (R := k) (x i * y j) ⊗ₜ[k] (ρ (y i) * e * ρ (x j)) =
      ∑ m ∈ s, ∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, ((x i * y j) ⊗ₜ[k] (x m * y n)) ⊗ₜ[k]
        (ρ (y i) * (ρ (y m) * e * ρ (x n)) * ρ (x j)) := by
  have h1 : ∑ i ∈ s, comul (R := k) (x i) ⊗ₜ[k] ρ (y i) =
      ∑ m ∈ s, ∑ i ∈ s, (x i ⊗ₜ[k] x m) ⊗ₜ[k] (ρ (y i) * ρ (y m)) := by
    have h := congrArg (ρ.toLinearMap.lTensor (H ⊗[k] H)) hR.comul_fst
    rw [← hxy] at h
    rw [Finset.sum_comm]
    simpa [Hopf.leg13, Hopf.leg23, Finset.sum_mul_sum, map_sum] using h
  have h2 : ∑ j ∈ s, comul (R := k) (y j) ⊗ₜ[k] ρ (x j) =
      ∑ n ∈ s, ∑ j ∈ s, (y j ⊗ₜ[k] y n) ⊗ₜ[k] (ρ (x n) * ρ (x j)) := by
    have h := congrArg (fun t => TensorProduct.comm k E (H ⊗[k] H) (ρ.toLinearMap.rTensor (H ⊗[k] H)
      (TensorProduct.assoc k H H H t))) hR.comul_snd
    rw [← hxy] at h
    simpa [Hopf.leg13, Hopf.leg12, Finset.sum_mul_sum, map_sum] using h
  have h3 := congrArg₂ (fun a b => a * ((1 : H ⊗[k] H) ⊗ₜ[k] e) * b) h1 h2
  simp only [Finset.sum_mul] at h3
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    ← Bialgebra.comul_mul] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- The functionals `e ↦ ∑ l(xᵢ yⱼ g) m(ρ(yᵢ) e ρ(xⱼ))` are exchanged by the coaction. -/
theorem sum_smul_eq {l : H →ₗ[k] k} (hl : Hopf.IsRightIntegralOn k l) (m : E →ₗ[k] k)
    {f : H → E → k} (hf : ∀ g e, f g e =
      ∑ i ∈ s, ∑ j ∈ s, l (x i * y j * g) * m (ρ (y i) * e * ρ (x j)))
    (g : H) (e : E) {κ : Type*} {t : Finset κ} {g₁ g₂ : κ → H}
    (hg : ∑ p ∈ t, g₁ p ⊗ₜ[k] g₂ p = comul g) :
    ∑ i ∈ s, ∑ j ∈ s, f g (ρ (y i) * e * ρ (x j)) • (x i * y j) =
      ∑ p ∈ t, f (g₁ p) e • antipode k (g₂ p) := by
  have h1 := congrArg (fun u => TensorProduct.lid k H ((l ∘ₗ LinearMap.mulRight k g).rTensor H
    (TensorProduct.rid k _ (m.lTensor (H ⊗[k] H) u)))) (sum_comul_tmul hR hxy ρ e)
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
    ← lid_rTensor_mulLeft_comul hl, ← hg, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h1
  have h2 (F : κ → ι → ι → H) : ∑ p ∈ t, ∑ i ∈ s, ∑ j ∈ s, F p i j =
      ∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ t, F p i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp only [hf, Finset.sum_smul, h2]
  simpa [mul_comm (l _), Finset.smul_sum, smul_smul, mul_assoc (x _)] using h1.symm

omit hR hxy in
/-- **A linear lift.** A matrix with the exchange relation of the monodromy `R₂₁ R` gives a linear
lift of every algebra map that it comes from. -/
theorem exists_linearLift.{v} [Module.Finite k H] {A P : Type*} [Ring A] [Algebra k A]
    [AddCommGroup P] [Module k P] [Module.Finite k P] {R : H ⊗[k] H}
    (hR : Hopf.IsFactorizable k R) {ρ : H →ₐ[k] Module.End k P} (hρ : Function.Injective ρ)
    {α : H →ₐ[k] Module.End k A} {M : Module.End k P ⊗[k] A} {ι : Type*} {s : Finset ι}
    {x y : ι → H} (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R)
    (hM : ∀ a, M * 1 ⊗ₜ a =
      ∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ α (x i * y j) a * M * ρ (x j) ⊗ₜ 1) :
    ∃ θ : H →ₗ[k] A,
      (∀ h a, θ h * a = ∑ i ∈ (ℛ k h).index, α ((ℛ k h).left i) a * θ ((ℛ k h).right i)) ∧
      ∀ {B : Type v} [Ring B] [Algebra k B] (π : A →ₐ[k] B) (φ : H →ₐ[k] B),
        Algebra.TensorProduct.map ρ φ (TensorProduct.comm k H H R * R) =
          Algebra.TensorProduct.map (AlgHom.id k _) π M → ∀ h, π (θ h) = φ h := by
  obtain ⟨l, hl0, hl⟩ := Hopf.exists_isRightIntegralOn_ne_zero k H
  obtain ⟨t, ht, hlt⟩ := hl.exists_isRightIntegral_apply_eq_one hl0
  obtain ⟨f, hf⟩ := hR.bijective_lid_rTensor.2 t
  obtain ⟨r, hr⟩ := ρ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hρ)
  have hr' (a b : H) : r (ρ a * ρ b) = a * b := by
    rw [← map_mul]
    exact LinearMap.congr_fun hr _
  let S : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hR.antipode_bijective
  let F : H →ₗ[k] Module.End k P →ₗ[k] k := ∑ i ∈ s, ∑ j ∈ s,
    (l ∘ₗ LinearMap.mulLeft k (x i * y j)).smulRight
      (f ∘ₗ r ∘ₗ LinearMap.mulLeft k (ρ (y i)) ∘ₗ LinearMap.mulRight k (ρ (x j)))
  have hF (g : H) (e : Module.End k P) : F g e = ∑ i ∈ s, ∑ j ∈ s,
      l (x i * y j * g) * (f ∘ₗ r) (ρ (y i) * e * ρ (x j)) := by
    simp [F, LinearMap.sum_apply, mul_assoc]
  have hS (h : H) : ∑ p ∈ (ℛ k h).index, S.symm ((ℛ k h).right p) ⊗ₜ[k]
      S.symm ((ℛ k h).left p) = comul (S.symm h) := by
    have h1 : TensorProduct.congr S S (TensorProduct.comm k H H (comul (S.symm h))) = comul h := by
      have h2 := Hopf.comul_antipode (R := k) (S.symm h)
      rwa [show antipode k (S.symm h) = h from S.apply_symm_apply h, eq_comm] at h2
    refine (TensorProduct.comm k H H).injective ((TensorProduct.congr S S).injective ?_)
    rw [h1, ← (ℛ k h).eq]
    simp
  have hFS (h : H) (e : Module.End k P) : ∑ i ∈ s, ∑ j ∈ s,
      F (S.symm h) (ρ (y i) * e * ρ (x j)) • (x i * y j) =
        ∑ p ∈ (ℛ k h).index, F (S.symm ((ℛ k h).right p)) e • (ℛ k h).left p := by
    rw [sum_smul_eq hR.toIsUniversalRMatrix hxy ρ hl (f ∘ₗ r) hF _ e (hS h)]
    exact Finset.sum_congr rfl fun p _ => congrArg _ (S.apply_symm_apply _)
  let θ : H →ₗ[k] A := (TensorProduct.lid k A).toLinearMap ∘ₗ
    (LinearMap.rTensorHom A).flip M ∘ₗ F ∘ₗ S.symm.toLinearMap
  have hθ (h : H) : θ h = TensorProduct.lid k A ((F (S.symm h)).rTensor A M) := rfl
  refine ⟨θ, fun h a => ?_, fun π φ hπ h => ?_⟩
  · have h1 (N : Module.End k P ⊗[k] A) : TensorProduct.lid k A ((F (S.symm h)).rTensor A
        (∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ α (x i * y j) a * N * ρ (x j) ⊗ₜ 1)) =
          ∑ p ∈ (ℛ k h).index, α ((ℛ k h).left p) a *
            TensorProduct.lid k A ((F (S.symm ((ℛ k h).right p))).rTensor A N) := by
      induction N with
      | zero => simp
      | add u v hu hv => simp only [mul_add, add_mul, Finset.sum_add_distrib, map_add, hu, hv]
      | tmul e b =>
        have h2 := congrArg (fun u => α u a * b) (hFS h e)
        simpa [map_sum, LinearMap.sum_apply, Finset.sum_mul] using h2
    have h3 (N : Module.End k P ⊗[k] A) : TensorProduct.lid k A ((F (S.symm h)).rTensor A N) * a =
        TensorProduct.lid k A ((F (S.symm h)).rTensor A (N * 1 ⊗ₜ a)) := by
      induction N with
      | zero => simp
      | add u v hu hv => simp only [map_add, add_mul, hu, hv]
      | tmul e b => simp
    rw [hθ, h3, hM, h1]
    rfl
  · have h1 (N : Module.End k P ⊗[k] A) : π (TensorProduct.lid k A ((F (S.symm h)).rTensor A N)) =
        TensorProduct.lid k _ ((F (S.symm h)).rTensor _
          (Algebra.TensorProduct.map (AlgHom.id k _) π N)) := by
      induction N with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul e b => simp
    have h2 := congrArg φ (hFS h 1)
    have h3 (g : H) : F g 1 = counit (R := k) g := by
      have h4 := congrArg (fun u => l (u * g)) hf
      simp only [ht g, map_smul, hlt, ← hxy, map_sum, TensorProduct.comm_tmul, Finset.sum_mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul] at h4
      rw [hF]
      simpa [Finset.sum_mul, hr', mul_comm (l _)] using h4
    have h5 (g : H) : counit (R := k) (S.symm g) = counit (R := k) g := by
      rw [← HopfAlgebra.counit_antipode (S.symm g)]
      exact congrArg _ (S.apply_symm_apply g)
    have h6 : ∑ p ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).right p) • (ℛ k h).left p = h := by
      have h7 := congrArg (TensorProduct.rid k H) (lTensor_counit_comul (R := k) h)
      rw [← (ℛ k h).eq] at h7
      simpa only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] using h7
    simp only [h3, h5, h6] at h2
    rw [hθ, h1, ← hπ, ← hxy, ← h2]
    simp [map_sum, Finset.sum_mul_sum]

end StatementNotions.Thickening
