/-
The dimension of an affine group, of its powers and of the logarithmic derivatives.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.Rank
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.RingTheory.AffineDimension.Differentials
import Canon.Lemmas.RingTheory.SmoothOfTangent
import Canon.Lemmas.StatementNotions.SurfaceRelations.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dimensions of affine groups and of their powers

The dimension of a connected affine group in characteristic zero is that of its Lie algebra, and
its powers are smooth varieties whose dimensions are the multiples.  So at a point of `G × G` over
a larger field on which a function vanishes, the logarithmic derivatives of the two matrices span
less than the Lie algebra of `G × G`.

## Main results

* `StatementNotions.SurfaceRelations.ringKrullDim_eq_finrank_lieAlgebra`: the dimension of a group.
* `StatementNotions.SurfaceRelations.isDomain_framedRing`, `smooth_framedRing`,
  `ringKrullDim_framedRing`: the powers.
* `StatementNotions.SurfaceRelations.finrank_range_prod_lt`: the logarithmic derivatives.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety Module TensorProduct nonZeroDivisors

universe u

namespace StatementNotions.SurfaceRelations

/-- **The dimension of a connected affine group** is the dimension of its Lie algebra. -/
theorem ringKrullDim_eq_finrank_lieAlgebra (k H : Type u) [Field k] [CharZero k] [CommRing H]
    [IsDomain H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    ringKrullDim H = finrank k (lieAlgebra k H) := by
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  let _ : Algebra H k := (Bialgebra.counitAlgHom k H).toRingHom.toAlgebra
  have : IsScalarTower k H k := .of_algebraMap_eq fun c =>
    ((Bialgebra.counitAlgHom k H).commutes c).symm
  let e : lieAlgebra k H ≃ₗ[k] Derivation k H k :=
    { toFun D := .mk' D.1.ofConv fun a b => (D.2 a b).trans (congrArg _ (mul_comm _ _))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun D := ⟨.toConv D.toLinearMap, fun a b =>
        (D.leibniz a b).trans (congrArg _ (mul_comm _ _))⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h : IsLocalizedModule H⁰ (KaehlerDifferential.map k k H (FractionRing H)) := inferInstance
  rw [e.finrank_eq, Algebra.finrank_derivation_eq_rankAtStalk default,
    AlgebraicGeometry.rankAtStalk_eq_finrank_of_isDomain,
    Algebra.FiniteType.natCast_finrank_kaehlerDifferential k,
    IsLocalization.finrank_eq (R := H) _ H⁰ le_rfl,
    IsLocalizedModule.finrank_eq H⁰ (KaehlerDifferential.map k k H (FractionRing H)) le_rfl]

section TensorPower

variable {k H : Type u} [Field k] [CommRing H] [Algebra k H]

/-- A tensor power with one more factor is the tensor product with this factor. -/
theorem nonempty_tensorPower_algEquiv {ι κ : Type*} (σ : ι ⊕ Unit ≃ κ) :
    Nonempty ((⨂[k] _ : ι, H) ⊗[k] H ≃ₐ[k] ⨂[k] _ : κ, H) := by
  let e := TensorProduct.congr (.refl k (⨂[k] _ : ι, H))
      (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Unit => H) ()).symm ≪≫ₗ
    PiTensorProduct.tmulEquiv k H ≪≫ₗ PiTensorProduct.reindex k (fun _ => H) σ
  have he (a : ι → H) (x : H) : e (PiTensorProduct.tprod k a ⊗ₜ x) =
      PiTensorProduct.tprod k fun i => Sum.elim a (fun _ => x) (σ.symm i) := by
    simp [e, PiTensorProduct.subsingletonEquiv_symm_apply']
  refine ⟨Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct e (fun a b x y => ?_) ?_⟩
  · induction a using PiTensorProduct.induction_on with
    | smul_tprod r a =>
      induction b using PiTensorProduct.induction_on with
      | smul_tprod s b =>
        simp only [smul_mul_smul_comm, PiTensorProduct.tprod_mul_tprod, ← smul_tmul', map_smul, he]
        refine congrArg _ (congrArg (PiTensorProduct.tprod k) (funext fun i => ?_))
        rw [Pi.mul_apply]
        rcases σ.symm i <;> rfl
      | add b b' h h' => simp only [mul_add, add_tmul, map_add, h, h']
    | add a a' h h' => simp only [add_mul, add_tmul, map_add, h, h']
  · refine (he 1 1).trans (congrArg (PiTensorProduct.tprod k) (funext fun i => ?_))
    rcases σ.symm i <;> rfl

/-- Induction over the factors of a tensor power. -/
theorem tensorPower_induction {P : ∀ (A : Type u) [CommRing A] [Algebra k A], ℕ → Prop}
    (he : ∀ {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (_ : A ≃ₐ[k] B)
      {n : ℕ}, P A n → P B n) (h₀ : P k 0)
    (h : ∀ {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}, P A n → P (A ⊗[k] H) (n + 1))
    (ι : Type) [Fintype ι] : P (⨂[k] _ : ι, H) (Fintype.card ι) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hn
    refine he (.ofBijective (Algebra.ofId k _) ?_) h₀
    convert (PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ => H) ι).symm.bijective
    ext r
    rw [LinearEquiv.eq_symm_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul]
    exact (congrArg (r • ·) (PiTensorProduct.isEmptyEquiv_apply_tprod ι 1)).trans (mul_one r)
  | succ n ih =>
    obtain ⟨σ⟩ := Fintype.card_eq.1 (show Fintype.card (Fin n ⊕ Unit) = Fintype.card ι by simp [hn])
    exact he (nonempty_tensorPower_algEquiv σ).some (h (ih (Fin n) (Fintype.card_fin n)))

end TensorPower

/-- A linear map on the derivations of a field that only depends on their values on the image of an
affine domain, on which some function vanishes, has rank less than the dimension of the domain. -/
theorem finrank_range_lt_of_apply_eq_zero {k A K M : Type u} [Field k] [CharZero k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K] [AddCommGroup M]
    [Module K M] (φ : A →ₐ[k] K) {F : A} (hF : F ≠ 0) (hφ : φ F = 0) (f : Derivation k K K →ₗ[K] M)
    (hf : ∀ D : Derivation k K K, (∀ a, D (φ a) = 0) → f D = 0) :
    finrank K (LinearMap.range f) < ringKrullDim A := by
  let B := φ.range
  let L := FractionRing B
  have hφ' : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have : Algebra.FiniteType k B := .of_surjective φ.rangeRestrict hφ'
  let _ : Algebra L K := FractionRing.liftAlgebra B K
  have : IsScalarTower B L K := FractionRing.isScalarTower_liftAlgebra B K
  have : IsScalarTower k L K := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k B L, ← IsScalarTower.algebraMap_apply B L K,
      ← IsScalarTower.algebraMap_apply k B K]
  have : Algebra.EssFiniteType B L := .of_isLocalization L B⁰
  have : Algebra.EssFiniteType k L := .comp k B L
  let e : (Ω[L⁄k] →ₗ[L] K) ≃ₗ[K] Derivation k L K :=
    { KaehlerDifferential.linearMapEquivDerivation k L with map_smul' := fun _ _ => rfl }
  let e' := e.symm.trans (LinearMap.liftBaseChangeEquiv K)
  have : Module.Finite K (Derivation k L K) := .equiv e'.symm
  let res : Derivation k K K →ₗ[K] Derivation k L K :=
    { toFun D := D.compAlgebraMap L
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker : LinearMap.ker res ≤ LinearMap.ker f := fun D hD => hf D fun a =>
    (congrArg D (IsScalarTower.algebraMap_apply B L K (φ.rangeRestrict a))).trans
      congr($hD (algebraMap B L (φ.rangeRestrict a)))
  have h₁ : finrank K (LinearMap.range f) ≤ finrank L Ω[L⁄k] := by
    have : Module.Finite K (Derivation k K K ⧸ LinearMap.ker res) :=
      .equiv res.quotKerEquivRange.symm
    rw [← Submodule.range_liftQ _ _ hker]
    refine (LinearMap.finrank_range_le _).trans (res.quotKerEquivRange.finrank_eq.trans_le
      ((Submodule.finrank_le _).trans_eq ?_))
    rw [e'.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_baseChange]
  have h₂ := ringKrullDim_succ_le_of_surjective φ.rangeRestrict.toRingHom hφ'
    (mem_nonZeroDivisors_of_ne_zero hF) (Subtype.ext hφ)
  rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential k] at h₂
  refine lt_of_lt_of_le ?_ h₂
  exact_mod_cast Nat.lt_succ_of_le h₁

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {N : ℕ}

/-- The powers of a connected affine group are connected. -/
theorem isDomain_framedRing [IsDomain H] (g : ℕ) : IsDomain (FramedRing H g) :=
  tensorPower_induction (P := fun A _ _ _ => IsDomain A) (fun e _ _ => e.symm.toMulEquiv.isDomain _)
    inferInstance (fun _ => LanglandsSatake.isDomain_tensorProduct _ _) _

/-- The powers of an affine group are smooth. -/
theorem smooth_framedRing [Algebra.FiniteType ℂ H] (g : ℕ) :
    Algebra.Smooth ℂ (FramedRing H g) := by
  have := HopfAlgebra.smooth_of_finiteType_of_charZero ℂ H
  exact tensorPower_induction (P := fun A _ _ _ => Algebra.Smooth ℂ A) (fun e _ _ => .of_equiv e)
    inferInstance (fun {A} _ _ _ _ => .comp ℂ A (A ⊗[ℂ] H)) _

/-- **The dimension of the powers** of a connected affine group. -/
theorem ringKrullDim_framedRing [IsDomain H] [Algebra.FiniteType ℂ H] (g : ℕ) :
    ringKrullDim (FramedRing H g) = (2 * g * finrank ℂ (lieAlgebra ℂ H) : ℕ) := by
  rw [two_mul, show g + g = Fintype.card (Fin g ⊕ Fin g) by simp]
  refine (tensorPower_induction (H := H) (P := fun A _ _ n => IsDomain A ∧ Algebra.FiniteType ℂ A ∧
    ringKrullDim A = (n * finrank ℂ (lieAlgebra ℂ H) : ℕ)) (fun e _ h => ?_) ?_ (fun h => ?_) _).2.2
  · exact ⟨have := h.1; e.symm.toMulEquiv.isDomain _, h.2.1.equiv e,
      (ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv).trans h.2.2⟩
  · exact ⟨inferInstance, inferInstance, by simp⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h
    exact ⟨LanglandsSatake.isDomain_tensorProduct _ _, .trans h₂ inferInstance, by
      rw [LanglandsSatake.ringKrullDim_tensorProduct, h₃, ringKrullDim_eq_finrank_lieAlgebra ℂ H]
      norm_cast
      ring⟩

/-- **Logarithmic derivatives at a special pair.** At a pair of points on which a function on
`G × G` vanishes they span less than the Lie algebra of `G × G`. -/
theorem finrank_range_prod_lt [IsDomain H] [Algebra.FiniteType ℂ H] {c : Fin N → Fin N → H}
    {K : Type} [Field K] [Algebra ℂ K] (x y : Points ℂ H K) (X Y : GL (Fin N) K)
    (hX : X.val = (Matrix.of c).map x.hom) (hY : Y.val = (Matrix.of c).map y.hom) {F : H ⊗[ℂ] H}
    (hF : F ≠ 0) (hxy : Algebra.TensorProduct.productMap x.hom y.hom F = 0) :
    finrank K (LinearMap.range ((logDerivative (k := ℂ) X).prod (logDerivative Y))) <
      2 * finrank ℂ (lieAlgebra ℂ H) := by
  have := LanglandsSatake.isDomain_tensorProduct (k := ℂ) H H
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] H) := .trans (S := H) ‹_› inferInstance
  have h := finrank_range_lt_of_apply_eq_zero _ hF hxy
    ((logDerivative (k := ℂ) X).prod (logDerivative Y)) fun D hD => by
      have hx (a : H) : D (x.hom a) = 0 := by simpa using hD (a ⊗ₜ 1)
      have hy (a : H) : D (y.hom a) = 0 := by simpa using hD (1 ⊗ₜ a)
      refine Prod.ext ?_ ?_
      · change (X⁻¹).val * X.val.map D = 0
        rw [show X.val.map D = 0 from Matrix.ext fun i j => by simp [hX, hx], mul_zero]
      · change (Y⁻¹).val * Y.val.map D = 0
        rw [show Y.val.map D = 0 from Matrix.ext fun i j => by simp [hY, hy], mul_zero]
  rw [LanglandsSatake.ringKrullDim_tensorProduct, ringKrullDim_eq_finrank_lieAlgebra ℂ H] at h
  rw [two_mul]
  exact_mod_cast h

end StatementNotions.SurfaceRelations

end
