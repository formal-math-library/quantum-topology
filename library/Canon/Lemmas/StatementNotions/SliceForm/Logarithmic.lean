/-
Logarithmic derivatives of polynomial families of points of a group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.StatementNotions.Transporter.ChainRule

/-!
# Logarithmic derivatives

Let `g v` be a family of points of an affine group that depends polynomially on a vector `v`.  Its
derivative along a vector `w` is the translate by `g v` of an element `A v w` of the Lie algebra,
which is polynomial in `v`.  The derivative of `Ad (g v) x` is the bracket of `A v w` with it.

## Main results

* `StatementNotions.differential_convMul`: the product rule for convolution products.
* `StatementNotions.exists_logarithmicDerivative`: the logarithmic derivative.
* `StatementNotions.differential_adjoint`: the derivative of the adjoint action.
-/

noncomputable section

open HopfAlgebra Module TensorProduct WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k V H : Type*} [Field k] [AddCommGroup V] [Module k V] [CommRing H] [HopfAlgebra k H]

section Convolution

variable [Infinite k] {φ ψ : V → WithConv (H →ₗ[k] k)}
  (hφ : ∀ a, (fun v ↦ (φ v).ofConv a) ∈ polynomialFunctions k V)

include hφ in
/-- The derivative of a polynomial family of linear forms. -/
theorem exists_formDerivative (v : V) : ∃ φ' : V →ₗ[k] WithConv (H →ₗ[k] k),
    ∀ w a, (φ' w).ofConv a = differential (fun u ↦ (φ u).ofConv a) v w := by
  have h := fun a ↦ isDifferential_differential (hφ a)
  let δ : H →ₗ[k] Dual k V :=
    { toFun := fun a ↦ differential (fun u ↦ (φ u).ofConv a) v
      map_add' := fun a b ↦ by
        rw [← Pi.add_apply, ← differential_eq ((h a).add (h b))]
        simp only [map_add]
        rfl
      map_smul' := fun c a ↦ by
        have h1 := congrFun (differential_eq ((isDifferential_const c).mul (h a))) v
        simp only [Pi.zero_apply, smul_zero, add_zero] at h1
        simp only [map_smul]
        exact h1 }
  exact ⟨(WithConv.linearEquiv k _).symm.toLinearMap ∘ₗ δ.flip, fun w a ↦ rfl⟩

include hφ in
/-- The product rule for the convolution. -/
theorem differential_convMul (hψ : ∀ a, (fun v ↦ (ψ v).ofConv a) ∈ polynomialFunctions k V)
    {v w : V} {φ' ψ' : WithConv (H →ₗ[k] k)}
    (hφ' : ∀ a, φ'.ofConv a = differential (fun u ↦ (φ u).ofConv a) v w)
    (hψ' : ∀ a, ψ'.ofConv a = differential (fun u ↦ (ψ u).ofConv a) v w) (a : H) :
    differential (fun u ↦ (φ u * ψ u).ofConv a) v w = (φ' * ψ v + φ v * ψ').ofConv a := by
  let F (α β : WithConv (H →ₗ[k] k)) : H ⊗[k] H →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map α.ofConv β.ofConv
  suffices h : ∀ t, (fun u ↦ F (φ u) (ψ u) t) ∈ polynomialFunctions k V ∧
      differential (fun u ↦ F (φ u) (ψ u) t) v w = F φ' (ψ v) t + F (φ v) ψ' t from (h _).2
  intro t
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact ⟨zero_mem _, by rw [differential_eq (isDifferential_const 0)]; simp⟩
  | add t t' ht ht' =>
    simp only [map_add]
    refine ⟨add_mem ht.1 ht'.1, ?_⟩
    have h := LinearMap.congr_fun (congrFun (differential_eq
      ((isDifferential_differential ht.1).add (isDifferential_differential ht'.1))) v) w
    refine h.trans ?_
    rw [Pi.add_apply, LinearMap.add_apply, ht.2, ht'.2]
    ring
  | tmul b c =>
    refine ⟨mul_mem (hφ b) (hψ c), ?_⟩
    have h := LinearMap.congr_fun (congrFun (differential_eq
      ((isDifferential_differential (hφ b)).mul (isDifferential_differential (hψ c)))) v) w
    refine h.trans ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, ← hφ', ← hψ', F, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul]
    ring

end Convolution

/-- The linear forms on the Lie algebra are the values at functions. -/
theorem surjective_flip_toForm [Algebra.FiniteType k H] :
    Function.Surjective (PointDerivation.toForm k H).flip :=
  LinearMap.flip_surjective_iff₁.2 fun _ _ h ↦ PointDerivation.ext (LinearMap.congr_fun h)

variable [Infinite k] {g : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g)

include hg

/-- **The logarithmic derivative** of a polynomial family of points. -/
theorem exists_logarithmicDerivative [Algebra.FiniteType k H] :
    ∃ A : V → V →ₗ[k] PointDerivation k H, (∀ w, IsPolynomialMap k fun v ↦ A v w) ∧
      ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
        PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ) := by
  choose δ hδ using fun v ↦
    exists_formDerivative (φ := fun v ↦ toConv (g v).ofConv.toLinearMap) hg v
  have hleib : ∀ v w a b, (δ v w).ofConv (a * b) =
      (g v).ofConv a * (δ v w).ofConv b + (g v).ofConv b * (δ v w).ofConv a := fun v w a b ↦ by
    rw [hδ, hδ, hδ]
    refine Eq.trans ?_ (LinearMap.congr_fun (congrFun (differential_eq
      ((isDifferential_differential (hg a)).mul (isDifferential_differential (hg b)))) v) w)
    simp only [AlgHom.toLinearMap_apply, map_mul]
    rfl
  let A v : V →ₗ[k] PointDerivation k H :=
    { toFun := fun w ↦ PointDerivation.mk
        ((δ v w).ofConv ∘ₗ (rightShift (g v)⁻¹.ofConv).toLinearMap) fun a b ↦ by
          have h1 : ∀ a, (g v).ofConv (rightShift (g v)⁻¹.ofConv a) =
              Coalgebra.counit (R := k) a := fun a ↦ by
            rw [apply_rightShift, toConv_ofConv, toConv_ofConv, mul_inv_cancel]
            rfl
          simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hleib, h1]
          ring
      map_add' := fun w w' ↦ PointDerivation.ext fun a ↦ by
        simp only [PointDerivation.toForm_mk, map_add]
        rfl
      map_smul' := fun c w ↦ PointDerivation.ext fun a ↦ by
        simp only [PointDerivation.toForm_mk, map_smul]
        rfl }
  refine ⟨A, fun w l ↦ ?_, fun v w φ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := surjective_flip_toForm l
    have h := convMul_mem_polynomialFunctions (φ := fun v ↦ δ v w)
      (ψ := fun v ↦ toConv (g v)⁻¹.ofConv.toLinearMap) (fun b ↦ by
        simp only [hδ]
        exact isPolynomialMap_differential (hg b) (LinearMap.applyₗ w)) hg.inv a
    convert h using 1
    exact funext fun v ↦ apply_formTranslateLinear (δ v w) (toConv (g v)⁻¹.ofConv.toLinearMap) a
  · have h1 : rightShift (g v)⁻¹.ofConv (rightShift (g v).ofConv φ) = φ := by
      have := DFunLike.congr_fun (rightShift_comp_rightShift (g v)⁻¹.ofConv (g v).ofConv) φ
      rw [toConv_ofConv, toConv_ofConv, inv_mul_cancel, rightShift_one] at this
      exact this
    rw [show PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ) = (δ v w).ofConv
      (rightShift (g v)⁻¹.ofConv (rightShift (g v).ofConv φ)) from rfl, h1, hδ]
    rfl

omit hg in
/-- The derivation along a vector is the differential. -/
theorem evalAt_derivative [FiniteDimensional k V] (p : FunctionRing k V) (v w : V) :
    evalAt v (FunctionRing.derivative k V w p) = differential p v w := by
  obtain ⟨c, hc, hc'⟩ := differential_induction (p := fun P D ↦ ∃ c : FunctionRing k V,
      (∀ v, evalAt v c = P v) ∧ ∀ v, evalAt v (FunctionRing.derivative k V w c) = D v w)
    (fun l ↦ ⟨FunctionRing.linear k V l, by simp, by simp⟩)
    (fun r ↦ ⟨algebraMap k _ r, by simp, by simp⟩)
    (fun P D P' D' ⟨c, h1, h2⟩ ⟨c', h1', h2'⟩ ↦ ⟨c + c', by simp [h1, h1'], by simp [h2, h2']⟩)
    (fun P D P' D' ⟨c, h1, h2⟩ ⟨c', h1', h2'⟩ ↦
      ⟨c * c', by simp [h1, h1'], by simp [h1, h1', h2, h2']⟩) p.2
  obtain rfl : c = p := FunctionRing.ext hc
  exact hc' v

omit hg in
/-- The derivative of a polynomial map along a vector, tested by a linear form. -/
theorem apply_valueAt_derive [FiniteDimensional k V] {L : Type*} [AddCommGroup L] [Module k L]
    (l : Dual k L) (m : FunctionRing k V ⊗[k] L) (v w : V) :
    l (valueAt v (derive L (FunctionRing.derivative k V w) m)) =
      differential (fun u ↦ l (valueAt u m)) v w := by
  let c : FunctionRing k V ⊗[k] L →ₗ[k] FunctionRing k V :=
    (TensorProduct.rid k _).toLinearMap ∘ₗ l.lTensor _
  have hc : ∀ m u, evalAt u (c m) = l (valueAt u m) := fun m u ↦ by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' h h' => simp only [map_add, h, h']
    | tmul p x => simp [c, mul_comm]
  have hD : ∀ m, c (derive L (FunctionRing.derivative k V w) m) =
      FunctionRing.derivative k V w (c m) := fun m ↦ by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' h h' => simp only [map_add, h, h']
    | tmul p x => simp [c]
  rw [← hc, hD, evalAt_derivative]
  exact congrArg (fun P ↦ differential P v w) (funext (hc m))

/-- **The derivative of the adjoint action** of a polynomial family of points is the bracket with
the logarithmic derivative. -/
theorem differential_adjoint [Algebra.FiniteType k H] {v w : V} {z : PointDerivation k H}
    (hz : ∀ φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H z (rightShift (g v).ofConv φ))
    (l : Dual k (PointDerivation k H)) (x : PointDerivation k H) :
    differential (fun u ↦ l (lieAdjointRepresentation k H (g u) x)) v w =
      l ⁅z, lieAdjointRepresentation k H (g v) x⁆ := by
  obtain ⟨b, rfl⟩ := surjective_flip_toForm l
  let γ (v : V) : WithConv (H →ₗ[k] k) := toConv (g v).ofConv.toLinearMap
  let γ' (v : V) : WithConv (H →ₗ[k] k) := toConv (g v)⁻¹.ofConv.toLinearMap
  let ξ : WithConv (H →ₗ[k] k) := toConv (PointDerivation.toForm k H x)
  let α : WithConv (H →ₗ[k] k) := toConv (PointDerivation.toForm k H z)
  have hγ : ∀ v, γ v * γ' v = 1 := fun v ↦ by
    rw [← AlgHom.toLinearMap_convMul, mul_inv_cancel, AlgHom.toLinearMap_convOne]
  have hγ' : ∀ v, γ' v * γ v = 1 := fun v ↦ by
    rw [← AlgHom.toLinearMap_convMul, inv_mul_cancel, AlgHom.toLinearMap_convOne]
  obtain ⟨δ', hδ'⟩ := exists_formDerivative (φ := γ') hg.inv v
  have h1 : ∀ a, (α * γ v).ofConv a = differential (fun u ↦ (γ u).ofConv a) v w := fun a ↦
    (apply_formTranslateLinear α (γ v) a).symm.trans (hz a).symm
  have h0 : ∀ r : k, differential (fun _ : V ↦ r) v w = 0 := fun r ↦ by
    rw [differential_eq (isDifferential_const r)]
    rfl
  have h2 : α + γ v * δ' w = 0 := WithConv.ofConv_injective (LinearMap.ext fun a ↦ by
    have h := differential_convMul (φ := γ) (ψ := γ') hg hg.inv h1 (hδ' w) a
    simp only [hγ, h0, mul_assoc, mul_one] at h
    exact h.symm)
  have h3 : γ' v * α + δ' w = 0 := by
    rw [← one_mul (δ' w), ← hγ' v, mul_assoc, ← mul_add, h2, mul_zero]
  have hξ : ∀ a, (fun _ ↦ ξ.ofConv a) ∈ polynomialFunctions k V := fun a ↦
    algebraMap_mem (polynomialFunctions k V) (ξ.ofConv a)
  have h4 : ∀ a, (α * γ v * ξ).ofConv a =
      differential (fun u ↦ (γ u * ξ).ofConv a) v w := fun a ↦ by
    rw [differential_convMul (φ := γ) (ψ := fun _ ↦ ξ) hg hξ h1 (ψ' := 0)
      (fun a ↦ (h0 (ξ.ofConv a)).symm) a, mul_zero, add_zero]
  have h5 : ∀ u, toConv (PointDerivation.toForm k H (lieAdjointRepresentation k H (g u) x)) =
      γ u * ξ * γ' u := fun u ↦ PointDerivation.toConv_toForm_adjoint _ _
  have h6 := differential_convMul (φ := fun u ↦ γ u * ξ) (ψ := γ')
    (convMul_mem_polynomialFunctions hg hξ) hg.inv h4 (hδ' w) b
  have h7 : α * γ v * ξ * γ' v + γ v * ξ * δ' w = α * (γ v * ξ * γ' v) - γ v * ξ * γ' v * α := by
    rw [eq_sub_iff_add_eq, add_assoc, mul_assoc (γ v * ξ) (γ' v) α, ← mul_add, add_comm (δ' w), h3,
      mul_zero, add_zero]
    simp only [mul_assoc]
  rw [LinearMap.flip_apply, PointDerivation.toForm_lie, h5]
  refine Eq.trans ?_ (h6.trans (congrArg (fun φ ↦ φ.ofConv b) h7))
  refine congrArg (fun P ↦ differential P v w) (funext fun u ↦ ?_)
  rw [← h5]
  rfl

/-- The derivative of the adjoint action of a polynomial family of points, as a polynomial map. -/
theorem derive_eq_lie [Algebra.FiniteType k H] [FiniteDimensional k V]
    {A : V → V →ₗ[k] PointDerivation k H}
    (hA : ∀ v w φ, differential (fun u ↦ (g u).ofConv φ) v w =
      PointDerivation.toForm k H (A v w) (rightShift (g v).ofConv φ))
    {w : V} {a m : FunctionRing k V ⊗[k] PointDerivation k H} (ha : ∀ v, valueAt v a = A v w)
    {x : PointDerivation k H} (hm : ∀ v, valueAt v m = lieAdjointRepresentation k H (g v) x) :
    derive _ (FunctionRing.derivative k V w) m = ⁅a, m⁆ :=
  ext_valueAt fun v ↦ PointDerivation.ext fun b ↦ by
    have h := apply_valueAt_derive ((PointDerivation.toForm k H).flip b) m v w
    simp only [hm] at h
    rw [differential_adjoint hg (hA v w)] at h
    rw [valueAt_lie, ha, hm]
    exact h

end StatementNotions
