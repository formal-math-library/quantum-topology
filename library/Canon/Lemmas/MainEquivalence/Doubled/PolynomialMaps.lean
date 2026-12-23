import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.MainEquivalence.LinearFunctions.Multiplication
import Canon.MainEquivalence.OpenOrbit

/-!
# Linear forms with polynomial values on an orbit

Let a reductive group act linearly on an affine space, and let `P` be the stabiliser of a point.  A
linear form on a representation, invariant under `P`, gives functions on the orbit.  When these are
polynomials and the centre acts by one weight, the form is a product of coordinates.

## Main definitions

* `MainEquivalence.restrictedForm`: the linear form of a map to the unit over a subgroup.
* `MainEquivalence.formCoeff`: its coefficients, functions on the group.

## Main results

* `MainEquivalence.exists_hom_of_coeffMap`: linear forms with the same coefficients.
* `MainEquivalence.regAct_antipode_orbitMap_mem_range`: the parts of one weight of polynomials.
* `MainEquivalence.exists_map_comp_functionPower`: linear forms as products of coordinates.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory.DerivedFoundations BraidRep FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P}

section Lift

attribute [local instance] actModule regModule

/-- A linear form whose coefficients are coefficients of a linear form `m` comes from `m`. -/
theorem exists_hom_of_coeffMap {M N : FDComod.{u, u} k H} (hM : IsActSemisimple M) {m : M →ₗ[k] k}
    {e : N →ₗ[k] k} (h : ∀ n, ∃ y, coeffMap M m y = coeffMap N e n) :
    ∃ g : N ⟶ M, ∀ n, m (Hom.toLinearMap g n) = e n := by
  have := (isSemisimpleModule_iff_isActSemisimple M).2 hM
  obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property (coeffLinearMap M m).rangeRestrict
    (coeffLinearMap M m).surjective_rangeRestrict
    ((coeffLinearMap N e).codRestrict (LinearMap.range (coeffLinearMap M m)) h)
  refine ⟨homOfActLinearMap g, fun n => ?_⟩
  rw [← counit_coeffMap, ← counit_coeffMap]
  exact congrArg (Coalgebra.counit (R := k)) (congrArg Subtype.val (LinearMap.congr_fun hg n))

end Lift

/-- The linear form of a map to the unit after restriction to a subgroup. -/
def restrictedForm {N : FDComod.{u, u} k H} (e : (corestrict π.toCoalgHom).obj N ⟶ 𝟙_ _) :
    N →ₗ[k] k :=
  Hom.toLinearMap e

/-- The coefficients of the linear form of a map to the unit. -/
def formCoeff {N : FDComod.{u, u} k H} (e : (corestrict π.toCoalgHom).obj N ⟶ 𝟙_ _) :
    Submodule k H :=
  LinearMap.range (coeffMap N (restrictedForm e))

/-- Coefficients of products. -/
theorem mul_mem_formCoeff {M N : FDComod.{u, u} k H} {d : (corestrict π.toCoalgHom).obj M ⟶ 𝟙_ _}
    {e : (corestrict π.toCoalgHom).obj N ⟶ 𝟙_ _} {g h : H} (hg : g ∈ formCoeff d)
    (hh : h ∈ formCoeff e) : g * h ∈ formCoeff (functionMul _ d e) := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨y, rfl⟩ := hh
  have h : restrictedForm (functionMul _ d e) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map (restrictedForm d) (restrictedForm e) :=
    TensorProduct.ext' fun _ _ => rfl
  refine ⟨x ⊗ₜ[k] y, ?_⟩
  rw [h]
  exact coeffMap_tensor M N _ _ x y

section Polynomials

variable {I : Type} [Fintype I] {c : AffineCoaction k H (MvPolynomial I k)}
  {v : MvPolynomial I k →ₐ[k] k} {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
  {j : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _}

/-- The empty product has the coefficient `1`. -/
theorem one_mem_formCoeff : 1 ∈ formCoeff (N := 𝟙_ _) (functionPower _ j 0) := by
  refine ⟨(1 : k), (congrArg (fun x => TensorProduct.lid k H (LinearMap.rTensor H _ x))
    (unitObj_coact_apply (1 : k))).trans ((TensorProduct.lid_tmul _ _).trans
      ((congrArg (· • (1 : H)) ?_).trans (one_smul k _)))⟩
  exact congrArg (fun f : (corestrict π.toCoalgHom).obj (𝟙_ _) ⟶ 𝟙_ _ => restrictedForm f (1 : k))
    functionPower_zero

variable (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  (hj : ∀ p, restrictedForm j (b p) = v (.X p))

include hb hc hj

/-- Coordinates on the orbit are coefficients. -/
theorem antipode_orbitMap_X (p : I) :
    antipode k (orbitMap c v (.X p)) = coeffMap J (restrictedForm j) (b p) := by
  have h : orbitMap c v (.X p) = ∑ q, antipode k (w q p) * algebraMap k H (v (.X q)) := by
    change Algebra.TensorProduct.productMap _ _ (c.coact _) = _
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun q _ => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  rw [h, map_sum, coeffMap_apply, hb, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, Hopf.antipode_antipode_of_comm,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hj]

/-- Monomials on the orbit are coefficients of powers. -/
theorem exists_antipode_orbitMap_mem (s : I →₀ ℕ) (x : k) :
    ∃ i, antipode k (orbitMap c v (.monomial s x)) ∈ formCoeff (functionPower _ j i) := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun q => ∃ i, antipode k (orbitMap c v q) ∈ formCoeff (functionPower _ j i))
    (fun x => ⟨0, ?_⟩) (fun q p ⟨i, hi⟩ => ⟨i + 1, ?_⟩) s x
  · rw [MvPolynomial.C_eq_smul_one, map_smul, map_smul, map_one, antipode_one]
    exact Submodule.smul_mem _ _ one_mem_formCoeff
  · have h : formCoeff (functionPower _ j (i + 1)) =
        formCoeff (functionMul _ j (functionPower _ j i)) :=
      congrArg (formCoeff (N := J ⊗ tensorPow J i)) (functionPower_eq_functionMul i)
    rw [map_mul, antipode_mul_distrib, mul_comm, h]
    exact mul_mem_formCoeff ⟨b p, (antipode_orbitMap_X hb hc hj p).symm⟩ hi

omit hb hc hj

variable {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ} {t : ℤ} (ht : t ≠ 0) (hJ : weightSpace ζ J t = ⊤)
  (hH : ∀ M : FDComod.{u, u} k H, IsActSemisimple M)

include hJ

/-- The weight of a tensor power. -/
theorem weightSpace_tensorPow (i : ℕ) : weightSpace ζ (tensorPow J i) (i * t) = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  induction i with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact mem_weightSpace_unitObj ζ x
  | succ i ih =>
    have e : t + i * t = (i + 1 : ℕ) * t := by push_cast; ring
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | tmul x y =>
      exact e ▸ tmul_mem_weightSpace_tensorObj ζ (hJ ▸ Submodule.mem_top : x ∈ weightSpace ζ J t)
        (ih y trivial)

include hb hc hj ht

/-- **The parts of one weight** of polynomials on the orbit are coefficients of one power. -/
theorem regAct_antipode_orbitMap_mem_range (a : ℤ) (q : MvPolynomial I k) :
    regAct (weightFunctional ζ a) (antipode k (orbitMap c v q)) ∈ LinearMap.range (coeffMap
      (tensorPow J (a / t).toNat) (restrictedForm (functionPower _ j (a / t).toNat))) := by
  rw [q.as_sum, map_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  obtain ⟨i, y, hy⟩ := exists_antipode_orbitMap_mem hb hc hj s (q.coeff s)
  rw [← hy, ← coeffMap_act, act_weightFunctional_eq ζ _ (χ := i * t)
    (weightSpace_tensorPow hJ i ▸ Submodule.mem_top)]
  split_ifs with h
  · rw [← h, Int.mul_ediv_cancel _ ht, Int.toNat_natCast]
    exact ⟨y, rfl⟩
  · rw [map_zero]
    exact zero_mem _

include hH

/-- **A linear form with polynomial values** on the orbit is a product of coordinates. -/
theorem exists_map_comp_functionPower {N : FDComod.{u, u} k H} {a : ℤ}
    (hN : weightSpace ζ N a = ⊤) {e : (corestrict π.toCoalgHom).obj N ⟶ 𝟙_ _}
    (he : ∀ y, ∃ q, antipode k (orbitMap c v q) = coeffMap N (restrictedForm e) y) :
    ∃ (s : ℕ) (g : N ⟶ tensorPow J s),
      (corestrict π.toCoalgHom).map g ≫ functionPower _ j s = e := by
  obtain ⟨g, hg⟩ := exists_hom_of_coeffMap (hH (tensorPow J (a / t).toNat))
    (m := restrictedForm (functionPower _ j (a / t).toNat)) (e := restrictedForm e) fun n => by
      obtain ⟨q, hq⟩ := he n
      have h := regAct_antipode_orbitMap_mem_range hb hc hj ht hJ a q
      rwa [hq, ← coeffMap_act, act_weightFunctional_eq ζ N (hN ▸ Submodule.mem_top), if_pos rfl]
        at h
  exact ⟨_, g, hom_ext (LinearMap.ext hg)⟩

end Polynomials

end MainEquivalence

end
