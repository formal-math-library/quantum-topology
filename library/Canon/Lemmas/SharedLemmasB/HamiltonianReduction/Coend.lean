/-
The coend algebra of the representations of a finite group.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.CategoryTheory.ModuleCatDual
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CoendAlgebra.Evaluation
import Canon.Lemmas.CoendAlgebra.GroupFunctions

/-!
# The coend algebra of the representations of a finite group

In the category of all representations of a finite group `G` over a field `k` the functions on
`G`, with conjugation and the pointwise product, are the coend algebra: a representation `V` with
a dual sends `ξ ⊗ v` to its matrix coefficient `x ↦ ξ (x v)`.

* `SharedLemmasB.HamiltonianReduction.groupCoend`: the coend algebra.
-/

universe u

open CategoryTheory MonoidalCategory MonObj CoendAlgebraLemmas

noncomputable section

namespace SharedLemmasB.HamiltonianReduction

section Coefficients

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- A representation with a dual has an underlying vector space with a dual. -/
@[instance_reducible]
def underlyingPairing (V : Action (ModuleCat.{u} k) G) [HasRightDual V] :
    ExactPairing V.V (Vᘁ : Action (ModuleCat.{u} k) G).V where
  coevaluation' := (η_ V (Vᘁ)).hom
  evaluation' := (ε_ V (Vᘁ)).hom
  coevaluation_evaluation' := by
    have h := congrArg Action.Hom.hom (ExactPairing.coevaluation_evaluation V (Vᘁ))
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
      Action.associator_inv_hom, Action.rightUnitor_hom_hom, Action.leftUnitor_inv_hom] at h
    exact h
  evaluation_coevaluation' := by
    have h := congrArg Action.Hom.hom (ExactPairing.evaluation_coevaluation V (Vᘁ))
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.whiskerRight_hom,
      Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom] at h
    exact h

/-- The vectors of the dual of a representation are the functionals on it. -/
def dualEquiv (V : Action (ModuleCat.{u} k) G) [HasRightDual V] :
    (Vᘁ : Action (ModuleCat.{u} k) G).V ≃ₗ[k] Module.Dual k V.V :=
  let _ := underlyingPairing V
  ModuleCat.exactPairingDualEquiv V.V (Vᘁ : Action (ModuleCat.{u} k) G).V

/-- The matrix coefficients of a representation with a dual: `ξ ⊗ v` goes to `x ↦ ξ (x v)`. -/
def coefficient (V : Action (ModuleCat.{u} k) G) [HasRightDual V] :
    (Vᘁ : Action (ModuleCat.{u} k) G) ⊗ V ⟶ functionRep k G where
  hom := ModuleCat.ofHom (LinearMap.pi fun x =>
    (((Vᘁ : Action (ModuleCat.{u} k) G).V ◁ V.ρ x) ≫ (ε_ V (Vᘁ)).hom).hom)
  comm g := ModuleCat.hom_ext (TensorProduct.ext' fun ξ v => funext fun x => by
    have h := congrArg (fun φ => φ.hom (ξ ⊗ₜ[k] (V.ρ (g⁻¹ * x * g)).hom v))
      ((ε_ V (Vᘁ)).comm g)
    have hv : (V.ρ g).hom ((V.ρ (g⁻¹ * x * g)).hom v) = (V.ρ x).hom ((V.ρ g).hom v) := by
      have e : ∀ a b : G, (V.ρ a).hom ((V.ρ b).hom v) = (V.ρ (a * b)).hom v := fun a b => by
        rw [map_mul]
        rfl
      rw [e, e, ← _root_.mul_assoc, mul_inv_cancel_left]
    change (ε_ V (Vᘁ)).hom.hom
      ((((Vᘁ : Action (ModuleCat.{u} k) G).ρ g).hom ξ) ⊗ₜ[k]
        (V.ρ g).hom ((V.ρ (g⁻¹ * x * g)).hom v)) = _ at h
    rw [hv] at h
    exact h)

/-- The value of the matrix coefficient map. -/
theorem coefficient_apply (V : Action (ModuleCat.{u} k) G) [HasRightDual V]
    (ξ : (Vᘁ : Action (ModuleCat.{u} k) G).V) (v : V.V) (x : G) :
    (coefficient V).hom.hom (ξ ⊗ₜ[k] v) x = dualEquiv V ξ ((V.ρ x).hom v) :=
  rfl

/-- The matrix coefficients are dinatural. -/
theorem coefficient_dinatural (V W : Action (ModuleCat.{u} k) G) [HasRightDual V]
    [HasRightDual W] (f : V ⟶ W) :
    rightAdjointMate f ▷ V ≫ coefficient V =
      (Wᘁ : Action (ModuleCat.{u} k) G) ◁ f ≫ coefficient W := by
  refine Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun ξ v => funext fun x => ?_))
  have h := congrArg (fun φ => φ.hom.hom (ξ ⊗ₜ[k] (V.ρ x).hom v))
    (rightAdjointMate_comp_evaluation f)
  have hf : f.hom.hom ((V.ρ x).hom v) = (W.ρ x).hom (f.hom.hom v) :=
    congrArg (fun φ => φ.hom v) (f.comm x)
  change (ε_ V (Vᘁ)).hom.hom ((rightAdjointMate f).hom.hom ξ ⊗ₜ[k] (V.ρ x).hom v) =
    (ε_ W (Wᘁ)).hom.hom (ξ ⊗ₜ[k] f.hom.hom ((V.ρ x).hom v)) at h
  rw [hf] at h
  exact h

end Coefficients

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]

/-- The left regular representation has a dual among all representations. -/
instance : HasRightDual ((fdInclusion k G).obj (regularRep k G)) :=
  @HasRightDual.mk _ _ _ _ ((fdInclusion k G).obj (regularRep k G)ᘁ)
    (Functor.Monoidal.mapExactPairing (fdInclusion k G) (regularRep k G) (regularRep k G)ᘁ)

/-- The functional on the regular representation that pairs with a function. -/
def pairing : (G → k) →ₗ[k] (((fdInclusion k G).obj (regularRep k G))ᘁ :
    Action (ModuleCat.{u} k) G).V :=
  let _ := Fintype.ofFinite G
  (dualEquiv ((fdInclusion k G).obj (regularRep k G))).symm.toLinearMap ∘ₗ dotProductBilin k k

variable {G} in
/-- The vector `δ_1` of the regular representation. -/
def unitVector [DecidableEq G] : ((fdInclusion k G).obj (regularRep k G)).V :=
  (Pi.single 1 1 : G → k)

variable {k G}

/-- The functional that pairs with `f` takes `b` to the sum of the products of their values. -/
theorem dualEquiv_pairing [h : Fintype G] (f b : G → k) :
    dualEquiv ((fdInclusion k G).obj (regularRep k G)) (pairing k G f) b = f ⬝ᵥ b := by
  obtain rfl : h = Fintype.ofFinite G := Subsingleton.elim _ _
  exact congrArg (fun t : Module.Dual k ((fdInclusion k G).obj (regularRep k G)).V => t b)
    ((dualEquiv ((fdInclusion k G).obj (regularRep k G))).apply_symm_apply _)

/-- Every function is a matrix coefficient of the regular representation. -/
theorem coefficient_pairing [DecidableEq G] (f : G → k) :
    (coefficient ((fdInclusion k G).obj (regularRep k G))).hom.hom
      (pairing k G f ⊗ₜ[k] unitVector k) = f := by
  have := Fintype.ofFinite G
  funext x
  have h : ((((fdInclusion k G).obj (regularRep k G)).ρ x).hom (unitVector k) : G → k) =
      Pi.single x 1 := funext fun y => by
    change (Pi.single 1 1 : G → k) (x⁻¹ * y) = _
    simp [Pi.single_apply, inv_mul_eq_one, eq_comm]
  rw [coefficient_apply, h]
  exact (dualEquiv_pairing f _).trans (by simp)

variable (k G)

/-- **The coend algebra of the representations of a finite group**: the functions on the group,
with conjugation, the matrix coefficients and the pointwise product. -/
def groupCoend : BraidedCategory.CoendAlgebra (Action (ModuleCat.{u} k) G) where
  X := functionRep k G
  ι V _ := coefficient V
  universal M g hg := by
    classical
    have := Fintype.ofFinite G
    let R := (fdInclusion k G).obj (regularRep k G)
    let h₀ : (G → k) →ₗ[k] M.V :=
      (TensorProduct.curry (g R).hom.hom).flip (unitVector k) ∘ₗ pairing k G
    have key : ∀ (V : Action (ModuleCat.{u} k) G) [HasRightDual V]
        (ζ : (Vᘁ : Action (ModuleCat.{u} k) G).V) (v : V.V),
        (g V).hom.hom (ζ ⊗ₜ[k] v) = h₀ ((coefficient V).hom.hom (ζ ⊗ₜ[k] v)) := by
      intro V _ ζ v
      let m₀ : (G → k) →ₗ[k] V.V := ∑ x : G, (LinearMap.proj x).smulRight ((V.ρ x).hom v)
      have hm₀ : ∀ b, m₀ b = ∑ x, b x • (V.ρ x).hom v := fun b => by simp [m₀]
      let m : R ⟶ V :=
        ⟨ModuleCat.ofHom m₀, fun y => ModuleCat.hom_ext (LinearMap.ext fun b => by
          change m₀ (fun x => b (y⁻¹ * x)) = (V.ρ y).hom (m₀ b)
          rw [hm₀, show m₀ b = _ from hm₀ b, map_sum]
          refine (Equiv.sum_comp (Equiv.mulLeft y) _).symm.trans
            (Finset.sum_congr rfl fun x _ => ?_)
          rw [map_smul, Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]
          rfl)⟩
      have hm : m₀ (Pi.single 1 1) = v := by
        rw [hm₀]
        simp [Pi.single_apply, ite_smul]
      have hζ : (rightAdjointMate m).hom.hom ζ =
          pairing k G ((coefficient V).hom.hom (ζ ⊗ₜ[k] v)) := by
        refine (dualEquiv R).injective (LinearMap.ext fun b => ?_)
        have h1 := congrArg (fun ψ => ψ.hom.hom (ζ ⊗ₜ[k] b)) (rightAdjointMate_comp_evaluation m)
        refine (h1.trans ?_).trans (dualEquiv_pairing _ _).symm
        change dualEquiv V ζ (m₀ b) = _
        rw [show m₀ b = _ from hm₀ b, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul]
        exact mul_comm _ _
      have h2 := congrArg (fun ψ => ψ.hom.hom (ζ ⊗ₜ[k] unitVector k)) (hg R V m)
      change (g R).hom.hom ((rightAdjointMate m).hom.hom ζ ⊗ₜ[k] unitVector k) =
        (g V).hom.hom (ζ ⊗ₜ[k] m₀ (Pi.single 1 1)) at h2
      rw [hm, hζ] at h2
      exact h2.symm
    let h : functionRep k G ⟶ M :=
      ⟨ModuleCat.ofHom h₀, fun y => ModuleCat.hom_ext (LinearMap.ext fun f => by
        have h1 := congrArg (fun ψ => ψ.hom (pairing k G f ⊗ₜ[k] unitVector k)) ((g R).comm y)
        have h2 := congrArg (fun ψ => ψ.hom (pairing k G f ⊗ₜ[k] unitVector k))
          ((coefficient R).comm y)
        refine Eq.trans ?_ ((key R _ _).symm.trans h1)
        refine congrArg h₀ (Eq.trans ?_ h2.symm)
        exact congrArg ((functionRep k G).ρ y).hom (coefficient_pairing f).symm)⟩
    refine ⟨h, fun V _ => Action.Hom.ext (ModuleCat.hom_ext
      (TensorProduct.ext' fun ζ v => (key V ζ v).symm)), fun h' hh' => ?_⟩
    refine Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun f => ?_))
    exact (congrArg h'.hom.hom (coefficient_pairing f)).symm.trans
      (congrArg (fun ψ => ψ.hom.hom (pairing k G f ⊗ₜ[k] unitVector k)) (hh' R))
  dinatural V W _ _ f := coefficient_dinatural V W f
  mul := μ[(functionMon k G).X]
  tensor_ext {M f g} h := by
    classical
    refine Action.Hom.ext (ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_))
    rw [← coefficient_pairing a, ← coefficient_pairing b]
    exact congrArg (fun φ => φ.hom.hom ((pairing k G a ⊗ₜ[k] unitVector k) ⊗ₜ[k]
      (pairing k G b ⊗ₜ[k] unitVector k))) (h _ _)
  mul_ι V W _ _ := Action.Hom.ext (ModuleCat.hom_ext
    (TensorProduct.ext_fourfold' fun ξ v ψ w => funext fun x =>
      congrArg (fun φ => φ.hom.hom ((ξ ⊗ₜ[k] (V.ρ x).hom v) ⊗ₜ[k] (ψ ⊗ₜ[k] (W.ρ x).hom w)))
        (BraidedCategory.rightEvaluation_mul V W)))
  one := η[(functionMon k G).X]
  one_eq := Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext_ring (funext fun x => by
    change (1 : k) • (1 : G → k) x = _
    rw [one_smul]
    exact (_root_.one_mul (1 : k)).symm)))
  one_mul := MonObj.one_mul (functionMon k G).X
  mul_one := MonObj.mul_one (functionMon k G).X
  mul_assoc := MonObj.mul_assoc (functionMon k G).X

end SharedLemmasB.HamiltonianReduction

end
