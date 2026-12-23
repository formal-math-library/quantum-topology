/-
The inverse of the universal R-matrix and the bar involution.
-/
import Canon.Lemmas.Links3.QuantumGroup.BarComultiplication
import Canon.Lemmas.QuantumGroup.KMatrix.SourceExists
import Canon.Lemmas.QuantumGroup.QuasiRFamily.BarInverse

/-!
# The inverse of the universal R-matrix

Let `Θ̄` be the image, under the bar involution, of the quasi-R-matrix at `q⁻¹`.  As `Θ Θ̄ = 1`, the
inverse of an element `R = Θ κ⁻¹` is `κ Θ̄`.

## Main results

* `QuantumGroup.finsum_mul_finsum`: a product of two finite sums over a group is the sum of the
  components of the convolution.
* `QuantumGroup.OIntRep.finite_support_tensorAct`: finitely many components of a family in
  `U⁻ ⊗ U⁺` act by a nonzero operator on a given object.
* `QuantumGroup.OIntRep.HasStandardForm.mul_kappa_mul_bar`: `R κ Θ̄ = 1`.
* `QuantumGroup.OIntRep.HasStandardForm.comul_mul_kappa`: `Δ(u) R κ = R κ Δ̄(u)` for the conjugate
  comultiplication `Δ̄`.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

/-- A product of two finite sums over a group is the sum of the components of their convolution. -/
theorem finsum_mul_finsum {A G : Type*} [Ring A] [AddCommGroup G] {f g : G → A}
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g) :
    (∑ᶠ μ, f μ) * ∑ᶠ ν, g ν = ∑ᶠ ν, ∑ᶠ μ, f μ * g (ν - μ) := by
  have hfg : Function.HasFiniteSupport fun p : G × G => f p.2 * g (p.1 - p.2) :=
    ((hg.prod hf).image fun p : G × G => (p.1 + p.2, p.2)).subset fun p hp =>
      ⟨(p.1 - p.2, p.2), ⟨right_ne_zero_of_mul hp, left_ne_zero_of_mul hp⟩, by simp⟩
  rw [← finsum_curry _ hfg, ← finsum_comp_equiv (Equiv.prodComm G G), finsum_curry,
    finsum_mul' _ _ hf]
  · refine finsum_congr fun μ => ?_
    rw [mul_finsum' _ _ hg, ← finsum_comp_equiv (Equiv.subRight μ)]
    rfl
  · exact hfg.preimage (Equiv.prodComm G G).injective.injOn

namespace OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

/-- Finitely many components of a family in `U⁻ ⊗ U⁺` act by a nonzero operator on the tensor
product of two objects. -/
theorem finite_support_tensorAct (M N : OIntRep C (s ^ C.index))
    {θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (hθ : ∀ ν, θ ν ∈ Submodule.span k {t | ∃ x ∈ Uq.monomialSpan k _ C (Uq.F k _ _) ν,
      ∃ y ∈ Uq.monomialSpan k _ C (Uq.E k _ _) ν, t = x ⊗ₜ[k] y}) :
    Function.HasFiniteSupport fun ν => tensorAct M N (θ ν) := by
  have hinj : Function.Injective fun ν : I →₀ ℤ => C.toWeight ⇑ν := fun _ _ h =>
    DFunLike.coe_injective (CartanDatum.IsFiniteType.toWeight_injective Fact.out h)
  have hN := finite_setOf_weightPiece_ne_bot N
  refine (((hN.prod hN).image fun p : (I → ℤ) × (I → ℤ) => p.2 - p.1).preimage
    hinj.injOn).subset fun ν hν => by_contra fun h => hν ?_
  have hzero : ∀ b ∈ Uq.monomialSpan k _ C (Uq.E k _ _) ν, N.ρ b = 0 := fun b hb =>
    ext_weightPiece fun y w hw => by
      by_contra hne
      refine h ⟨(y, y + C.toWeight ⇑ν), ⟨fun hy => hne ?_, fun hy => hne ?_⟩,
        add_sub_cancel_left _ _⟩
      · have : w = 0 := by rwa [hy, Submodule.mem_bot] at hw
        rw [this, map_zero, map_zero]
      · have := rho_mem_weightPiece N (monomialSpan_E_le ν hb).2 hw
        rwa [hy, Submodule.mem_bot] at this
  have h1 := hθ ν
  change tensorAct M N (θ ν) = 0
  generalize θ ν = t at h1
  induction h1 using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, -, b, hb, rfl⟩ := ht
    refine TensorProduct.ext' fun v w => ?_
    rw [tensorAct_tmul, hzero b hb, LinearMap.zero_apply, TensorProduct.tmul_zero,
      LinearMap.zero_apply]
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

variable {R : completionTwo C (s ^ C.index)}
  {Θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
    Uq k (s ^ C.index) (RootDatum.rootLattice C)}

/-- An element of the form `Θ κ⁻¹`, followed after `κ`, is the sum of the components of the
quasi-R-matrix. -/
theorem HasStandardForm.mul_kappa (hR : HasStandardForm R)
    (hΘ : Uq.IsQuasiRMatrix k (s ^ C.index) C Θ) (M N : OIntRep C (s ^ C.index)) :
    R.1 M N * diagTwo M N (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) =
      ∑ᶠ ν, tensorAct M N (Θ ν) := by
  obtain ⟨θ, hθ, hval⟩ := hR
  obtain rfl := Uq.IsQuasiRMatrix.eq Fact.out Fact.out hΘ hθ
  refine ext_tmul fun x y v hv w hw => ?_
  rw [Module.End.mul_apply, diagTwo_apply _ hv hw, map_smul, (hval M N x y v hv w hw).2, smul_smul,
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  exact (map_finsum (LinearMap.applyₗ (v ⊗ₜ[k] w) : Module.End k (M.V ⊗[k] N.V) →ₗ[k] _)
    (finite_support_tensorAct M N hΘ.mem_span)).symm

/-- **The inverse of `R = Θ κ⁻¹` is `κ Θ̄`**, with `Θ̄` the image under the bar involution of the
quasi-R-matrix at `q⁻¹`. -/
theorem HasStandardForm.mul_kappa_mul_bar (hR : HasStandardForm R) {p : kˣ} (h : s ^ C.index = p⁻¹)
    {Θ' : (I →₀ ℤ) → Uq k p (RootDatum.rootLattice C) ⊗[k] Uq k p (RootDatum.rootLattice C)}
    (hΘ' : Uq.IsQuasiRMatrix k p C Θ') (M N : OIntRep C (s ^ C.index)) :
    R.1 M N * (diagTwo M N (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) *
      ∑ᶠ ν, tensorAct M N (Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
        (Published3.QuantumGroup.barHom k _ h) (Θ' ν))) = 1 := by
  obtain ⟨Θ, hΘ, -⟩ := id hR
  have hfin : ∀ ν, Function.HasFiniteSupport fun μ => Θ μ *
      Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
        (Published3.QuantumGroup.barHom k _ h) (Θ' (ν - μ)) :=
    finite_support_conv (fun _ => hΘ.eq_zero)
      (η := fun ν => Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
        (Published3.QuantumGroup.barHom k _ h) (Θ' ν))
      fun ν hν => Uq.eq_zero_of_mem_span hν (hΘ'.bar_mem_span h ν)
  rw [← mul_assoc, hR.mul_kappa hΘ, finsum_mul_finsum (finite_support_tensorAct M N hΘ.mem_span)
    (finite_support_tensorAct M N (hΘ'.bar_mem_span h))]
  have hν : ∀ ν, ∑ᶠ μ, tensorAct M N (Θ μ) * tensorAct M N
      (Algebra.TensorProduct.map (Published3.QuantumGroup.barHom k _ h)
        (Published3.QuantumGroup.barHom k _ h) (Θ' (ν - μ))) = if ν = 0 then 1 else 0 := fun ν => by
    simp only [← map_mul]
    rw [← map_finsum _ (hfin ν), hΘ.finsum_mul_bar h Fact.out Fact.out hΘ']
    split_ifs
    exacts [map_one _, map_zero _]
  rw [finsum_congr hν, finsum_eq_single _ 0 fun ν hν => if_neg hν, if_pos rfl]

/-- **`Δ(u) Θ = Θ Δ̄(u)`** for every `u`, with `Θ = R κ` and the conjugate comultiplication `Δ̄`. -/
theorem HasStandardForm.comul_mul_kappa (hR : HasStandardForm R) (M N : OIntRep C (s ^ C.index))
    (u : Uq k (s ^ C.index) (RootDatum.rootLattice C)) :
    tensorRho M.ρ N.ρ u *
        (R.1 M N * diagTwo M N (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k))) =
      R.1 M N * diagTwo M N (fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) *
        tensorAct M N (Published3.QuantumGroup.barComul k _ _ u) := by
  obtain ⟨Θ, hΘ, -⟩ := id hR
  rw [hR.mul_kappa hΘ]
  have hfin := finite_support_tensorAct M N hΘ.mem_span
  have hsupp : ∀ t, (Function.support fun ν => tensorAct M N (Θ ν) t).Finite := fun t =>
    hfin.subset fun ν hν h0 => hν (by
      simp only at h0 ⊢
      rw [h0, LinearMap.zero_apply])
  have hsum : ∑ᶠ ν, tensorAct M N (Θ ν) = sumEnd (tensorAct M N) Θ hsupp := LinearMap.ext fun t =>
    map_finsum (LinearMap.applyₗ t : Module.End k (M.V ⊗[k] N.V) →ₗ[k] _) hfin
  rw [hsum]
  change tensorAct M N (Uq.comulOp k _ _ u) * _ = _
  induction u using Uq.induction_on with
  | algebraMap r => simp only [AlgHom.commutes, Algebra.commutes]
  | E i =>
    rw [Published3.QuantumGroup.barComul_E, Uq.comulOp_E]
    exact mul_sumEnd _ Θ hsupp _ fun ν => hΘ.comul_E_mul ν i
  | F i =>
    rw [Published3.QuantumGroup.barComul_F, Uq.comulOp_F, add_comm (_ ⊗ₜ[k] Uq.K k _ _ (-_)),
      add_comm (_ ⊗ₜ[k] Uq.K k _ _ _)]
    exact mul_sumEnd _ Θ hsupp _ fun ν => hΘ.comul_F_mul ν i
  | K μ =>
    rw [Published3.QuantumGroup.barComul_K, Uq.comulOp_K]
    have h := mul_sumEnd (tensorAct M N) Θ hsupp 0 (a := Uq.K k _ _ μ ⊗ₜ[k] Uq.K k _ _ μ) (b := 0)
      (c := Uq.K k _ _ μ ⊗ₜ[k] Uq.K k _ _ μ) (d := 0) fun ν => by
      rw [zero_mul, mul_zero, add_zero, add_zero]
      exact hΘ.K_tmul_K_mul μ ν
    rwa [add_zero] at h
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc, map_mul,
      map_mul]
  | add a b ha hb => rw [map_add, map_add, add_mul, ha, hb, map_add, map_add, mul_add]

end OIntRep

end QuantumGroup
