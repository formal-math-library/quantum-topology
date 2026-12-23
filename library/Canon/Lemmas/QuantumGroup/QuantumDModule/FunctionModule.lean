/-
The functions on a finite abelian group as a module over two crossed fusion families.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Differential operators on a finite abelian group with an R-matrix

On the functions on a finite abelian group the matrices `p ↦ ρ_W p` are a fusion family, and
they carry the translations to the diagonal action, whatever the R-matrix
(`isFusionFamily_functionMatrix`, `diagonal_functionMatrix`).
-/

noncomputable section

universe u v

open TensorProduct

namespace Hopf.RibbonCompletion

open OfRibbonElement Sanity

section Cross

variable {k : Type u} {U : Type v} [Field k] [CommRing U] [HopfAlgebra k U] {R : U ⊗[k] U} {v : U}
  (hv : IsRibbonElement k R v) {X : Type*} [Ring X] [Algebra k X] (τ : U →ₐ[k] X)

/-- An element of `U ⊗ U` with a third leg in `X`, acting on two modules. -/
private def spread (V W : FDRep k U) :
    Module.End k V.V ⊗[k] (U ⊗[k] U) →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] X :=
  (Algebra.TensorProduct.map (Module.endTensorEndAlgHom (R := k) (S := k) (A := k))
      (AlgHom.id k X)).comp
    ((Algebra.TensorProduct.assoc k k k (Module.End k V.V) (Module.End k W.V) X).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k _) (Algebra.TensorProduct.map W.ρ τ)))

end Cross

section Functions

variable (k : Type u) [Field k] (G : Type v)

/-- The translation of functions on `G` by the group elements. -/
def translation [Group G] : MonoidAlgebra k G →ₐ[k] Module.End k (G → k) :=
  MonoidAlgebra.lift k (Module.End k (G → k)) G
    { toFun := fun g => LinearMap.funLeft k k fun p => g⁻¹ * p
      map_one' := LinearMap.ext fun ψ => funext fun p => by simp
      map_mul' := fun a b => LinearMap.ext fun ψ => funext fun p => by
        simp [mul_assoc] }

/-- The translation by `g` takes `ψ` to `p ↦ ψ (g⁻¹ p)`. -/
theorem translation_of_apply [Group G] (g : G) (ψ : G → k) (p : G) :
    translation k G (MonoidAlgebra.of k G g) ψ p = ψ (g⁻¹ * p) := by
  simp [translation]

variable {k G} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The multiplication by the indicator of `p`. -/
def indicator (p : G) : Module.End k (G → k) :=
  Algebra.lmul k (G → k) (Pi.single p 1)

omit [CommGroup G] [Fintype G] in
/-- The indicators of points are orthogonal idempotents. -/
theorem indicator_mul (p q : G) :
    indicator (k := k) p * indicator q = if p = q then indicator p else 0 := by
  rw [indicator, indicator, ← map_mul]
  split_ifs with h
  · subst h
    rw [← Pi.single_mul, one_mul]
  · rw [show (Pi.single p (1 : k) : G → k) * Pi.single q 1 = 0 from funext fun x => by
      by_cases hx : x = p
      · subst hx; simp [h]
      · simp [hx], map_zero]

omit [CommGroup G] in
/-- The indicators of all points add up to `1`. -/
theorem sum_indicator : ∑ p : G, indicator (k := k) p = 1 := by
  simp only [indicator, ← map_sum, Finset.univ_sum_single (fun _ : G => (1 : k))]
  exact map_one _

omit [Fintype G] in
/-- A translation moves the indicator of `p` to that of `g * p`. -/
theorem translation_mul_indicator (g p : G) :
    translation k G (MonoidAlgebra.of k G g) * indicator p =
      indicator (g * p) * translation k G (MonoidAlgebra.of k G g) := by
  refine LinearMap.ext fun ψ => funext fun x => ?_
  simp only [Module.End.mul_apply, translation_of_apply, indicator]
  show (Pi.single p (1 : k) * ψ : G → k) (g⁻¹ * x) =
    (Pi.single (g * p) (1 : k) : G → k) x * translation k G (MonoidAlgebra.of k G g) ψ x
  rw [translation_of_apply, Pi.mul_apply]
  by_cases hx : x = g * p
  · subst hx; simp
  · have hx' : g⁻¹ * x ≠ p := fun h => hx (by rw [← h, mul_inv_cancel_left])
    simp [hx, hx']

/-- The matrix of functions `p ↦ ρ_W p`, acting by multiplication. -/
def functionMatrix (W : FDRep k (MonoidAlgebra k G)) :
    Module.End k W.V ⊗[k] Module.End k (G → k) :=
  ∑ p : G, W.ρ (MonoidAlgebra.of k G p) ⊗ₜ[k] indicator p

/-- The matrix of functions carries translations to the diagonal action. -/
theorem diagonal_functionMatrix (W : FDRep k (MonoidAlgebra k G)) (x : MonoidAlgebra k G) :
    Algebra.TensorProduct.map W.ρ (translation k G) (Coalgebra.comul (R :=
        k) x) * functionMatrix W =
      functionMatrix W * ((1 : Module.End k W.V) ⊗ₜ[k] translation k G x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [(MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self, Algebra.TensorProduct.map_tmul,
      functionMatrix, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun p => ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Equiv.coe_mulLeft, ← map_mul, mul_one,
      translation_mul_indicator]
  | add a b ha hb => simp only [map_add, add_mul, tmul_add, mul_add, ha, hb]
  | smul r a ha => simp only [map_smul, smul_mul_assoc, tmul_smul, mul_smul_comm, ha]

/-- The matrices of functions form a fusion family for every ribbon element. -/
theorem isFusionFamily_functionMatrix {R : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G}
    {v : MonoidAlgebra k G} (hv : IsRibbonElement k R v) :
    (ofRibbonElement hv).IsFusionFamily fun W _ => functionMatrix W where
  trivial := by
    have h : ∀ p : G, (FDRep.trivial k (MonoidAlgebra k G)).ρ (MonoidAlgebra.of k G p) = 1 :=
      fun p => LinearMap.ext fun c => by simp [FDRep.trivial, trivialRep]
    simp only [functionMatrix, h, ← tmul_sum, sum_indicator]
    rfl
  natural V W _ _ f hf := by
    simp only [functionMatrix, map_sum, LinearMap.rTensor_tmul]
    exact Finset.sum_congr rfl fun p _ => congrArg (· ⊗ₜ[k] indicator p) (hf _)
  fusion V W _ _ := by
    rw [(rMatrix_ofRibbonElement_eq hv V W).1]
    simp only [functionMatrix, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : ∀ q : G,
        firstLeg k V.V W.V _ (V.ρ (MonoidAlgebra.of k G q) ⊗ₜ[k] indicator (k := k) q) *
        (FDRep.tensorAction V W R ⊗ₜ[k] (1 : Module.End k (G → k))) *
        secondLeg k V.V W.V _ (W.ρ (MonoidAlgebra.of k G p) ⊗ₜ[k] indicator (k := k) p) =
        (FDRep.tensorAction V W R * FDRep.tensorAction V W
          (MonoidAlgebra.of k G q ⊗ₜ[k] MonoidAlgebra.of k G p)) ⊗ₜ[k]
          (indicator (k := k) q * indicator p) := by
      intro q
      rw [show firstLeg k V.V W.V _ (V.ρ (MonoidAlgebra.of k G q) ⊗ₜ[k] indicator (k := k) q) =
          FDRep.tensorAction V W (MonoidAlgebra.of k G q ⊗ₜ[k] 1) ⊗ₜ[k] indicator (k := k) q by
        simp [firstLeg, FDRep.tensorAction],
        show secondLeg k V.V W.V _ (W.ρ (MonoidAlgebra.of k G p) ⊗ₜ[k] indicator (k := k) p) =
          FDRep.tensorAction V W (1 ⊗ₜ[k] MonoidAlgebra.of k G p) ⊗ₜ[k] indicator (k := k) p by
        simp [secondLeg, FDRep.tensorAction], Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_comm _ R,
        mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    simp only [e, indicator_mul, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    refine congrArg (fun z => (_ * z) ⊗ₜ[k] _) ?_
    simp [tensorRep, FDRep.tensorAction]

end Functions

end Hopf.RibbonCompletion

end
