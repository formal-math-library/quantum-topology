import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.Double
import Canon.Models.DrinfeldDouble.RMatrix

open TensorProduct

namespace HopfAlgebra.GroupDouble

variable {k G : Type*} [CommRing k] [Group G] [Fintype G] [DecidableEq G]

variable (k G) in
/-- The linear equivalence `D(G) ≃ D^ω G` at `ω = 1`, `δ_a b ↦ e(a, b)`. -/
noncomputable def toTwisted : GroupDouble k G ≃ₗ[k] TwistedQuantumDouble k G 1 :=
  (basis k G).equiv (TwistedQuantumDouble.e 1) (Equiv.refl _)

/-- `toTwisted (δ_a b) = e(a, b)`. -/
@[simp] theorem toTwisted_single (a b : G) :
    toTwisted k G (single k a b) = TwistedQuantumDouble.e 1 (a, b) :=
  (basis k G).equiv_apply _ _ _

/-- `toTwisted` is the identity on coefficients. -/
theorem coord_toTwisted (x : GroupDouble k G) (p : G × G) :
    (TwistedQuantumDouble.e 1).coord p (toTwisted k G x) = x p := by
  have key : (TwistedQuantumDouble.e 1).coord p ∘ₗ (toTwisted k G).toLinearMap =
      (basis k G).coord p :=
    linearMap_ext fun a b => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, toTwisted_single]
      simp [single]
  exact (congrArg (fun f => f x) key).trans (Pi.basisFun_repr (R := k) (η := G × G) x p)

omit [Fintype G] [DecidableEq G] in
/-- `θ = 1` at `ω = 1`. -/
@[simp] theorem theta_one (g x y : G) : TwistedQuantumDouble.theta (k := k) 1 g x y = 1 := by
  simp [TwistedQuantumDouble.theta]

omit [Fintype G] [DecidableEq G] in
/-- `γ = 1` at `ω = 1`. -/
@[simp] theorem gamma_one (x g h : G) : TwistedQuantumDouble.gamma (k := k) 1 x g h = 1 := by
  simp [TwistedQuantumDouble.gamma]

/-- The product of `D(G)` is `TwistedQuantumDouble.mul` at `ω = 1`. -/
theorem toTwisted_mul (x y : GroupDouble k G) :
    toTwisted k G (x * y) = TwistedQuantumDouble.mul 1 (toTwisted k G x) (toTwisted k G y) := by
  have key : (LinearMap.mul k (GroupDouble k G)).compr₂ (toTwisted k G).toLinearMap =
      (TwistedQuantumDouble.mul 1).compl₁₂ (toTwisted k G).toLinearMap
        (toTwisted k G).toLinearMap := by
    refine linearMap_ext fun a b => linearMap_ext fun c d => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', single_mul_single,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, toTwisted_single, TwistedQuantumDouble.mul,
      Module.Basis.constr_basis, theta_one, Units.val_one, one_smul]
    split_ifs <;> simp
  exact congrArg (fun f => f x y) key

/-- The unit of `D(G)` is `TwistedQuantumDouble.unit` at `ω = 1`. -/
theorem toTwisted_one : toTwisted k G 1 = TwistedQuantumDouble.unit 1 := by
  simp [one_eq_sum, TwistedQuantumDouble.unit]

/-- The coproduct of `D(G)` is `TwistedQuantumDouble.comul` at `ω = 1`. -/
theorem map_toTwisted_comul (x : GroupDouble k G) :
    map (toTwisted k G).toLinearMap (toTwisted k G).toLinearMap (Coalgebra.comul x) =
      TwistedQuantumDouble.comul 1 (toTwisted k G x) := by
  have key : map (toTwisted k G).toLinearMap (toTwisted k G).toLinearMap ∘ₗ
      Coalgebra.comul (R := k) (A := GroupDouble k G) =
      TwistedQuantumDouble.comul 1 ∘ₗ (toTwisted k G).toLinearMap :=
    linearMap_ext fun a b => by
      simp [comul_single, TwistedQuantumDouble.comul]
  exact congrArg (fun f => f x) key

/-- The counit of `D(G)` is `TwistedQuantumDouble.counit` at `ω = 1`. -/
theorem counit_toTwisted (x : GroupDouble k G) :
    TwistedQuantumDouble.counit 1 (toTwisted k G x) = Coalgebra.counit (R := k) x := by
  have key : TwistedQuantumDouble.counit 1 ∘ₗ (toTwisted k G).toLinearMap =
      Coalgebra.counit (R := k) (A := GroupDouble k G) :=
    linearMap_ext fun a b => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, toTwisted_single,
        TwistedQuantumDouble.counit, Module.Basis.constr_basis]
      exact (counitLinearMap_single a b).symm
  exact congrArg (fun f => f x) key

/-- The antipode of `D(G)` is `TwistedQuantumDouble.antipode` at `ω = 1`. -/
theorem toTwisted_antipode (x : GroupDouble k G) :
    toTwisted k G (HopfAlgebra.antipode k x) =
      TwistedQuantumDouble.antipode 1 (toTwisted k G x) := by
  have key : (toTwisted k G).toLinearMap ∘ₗ HopfAlgebra.antipode k (A := GroupDouble k G) =
      TwistedQuantumDouble.antipode 1 ∘ₗ (toTwisted k G).toLinearMap :=
    linearMap_ext fun a b => by
      change toTwisted k G (antipodeLinearMap k G (single k a b)) = _
      simp [TwistedQuantumDouble.antipode]
  exact congrArg (fun f => f x) key

/-- The R-matrix of `D(G)` is `TwistedQuantumDouble.rMatrix` at `ω = 1`. -/
theorem map_toTwisted_rMatrix :
    map (toTwisted k G).toLinearMap (toTwisted k G).toLinearMap (rMatrix k G) =
      TwistedQuantumDouble.rMatrix 1 := by
  simp [rMatrix, ofGroup, tmul_sum, TwistedQuantumDouble.rMatrix]

/-- At `ω = 1` the associator of `TwistedQuantumDouble` is `1 ⊗ 1 ⊗ 1`. -/
theorem associator_eq_toTwisted_one :
    TwistedQuantumDouble.associator (k := k) (G := G) 1 =
      toTwisted k G 1 ⊗ₜ (toTwisted k G 1 ⊗ₜ toTwisted k G 1) := by
  simp only [toTwisted_one, TwistedQuantumDouble.associator, TwistedQuantumDouble.unit, sum_tmul,
    tmul_sum, Pi.one_apply, inv_one, Units.val_one, one_smul]
  conv_rhs => enter [2, l]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, g]; rw [Finset.sum_comm]

/-- At `ω = 1` the element `β` of `TwistedQuantumDouble` is `1`. -/
theorem beta_eq_toTwisted_one :
    TwistedQuantumDouble.beta (k := k) (G := G) 1 = toTwisted k G 1 := by
  simp [toTwisted_one, TwistedQuantumDouble.beta, TwistedQuantumDouble.unit]

end HopfAlgebra.GroupDouble
