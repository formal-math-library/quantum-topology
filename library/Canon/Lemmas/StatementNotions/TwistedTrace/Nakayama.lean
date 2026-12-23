/-
The invariant functional on the algebra of a loop over a point.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre
import Canon.Lemmas.StatementNotions.TwistedTrace.InvariantValue
import Canon.Lemmas.StatementNotions.TwistedTrace.LoopReflection

/-!
# The invariant functional is a trace up to an automorphism

Let the values of a functional on the matrices of a loop family absorb the small quantum group.  By
the reflection equation the Drinfeld element exchanges its values at the two products of the
matrices of two objects.  So on the algebra of a loop over a point the functional is a trace up to
an automorphism.

## Main results

* `StatementNotions.TwistedTrace.entryValue_leftFactor_mul_rightFactor`: the two products.
* `StatementNotions.TwistedTrace.IsFibre.apply_mul_eq`: the functional on the algebra of the loop.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Factors

variable {k H P Q B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup P] [Module k P]
  [AddCommGroup Q] [Module k Q] [Ring B] [Algebra k B] (ρ : H →ₐ[k] Module.End k P)
  (ρ' : H →ₐ[k] Module.End k Q)

/-- A matrix of the first factor commutes with the second leg. -/
theorem commute_leftFactor (M : Module.End k P ⊗[k] B) (h : H) :
    Commute (leftFactor Q M) (Slot.sc B (pairRep ρ ρ' (1 ⊗ₜ[k] h))) :=
  (Slot.commute_sc_mat (p := Module.End.rTensorAlgHom k P Q) (fun e => TensorProduct.ext' fun u v =>
    show ρ 1 (e u) ⊗ₜ[k] ρ' h v = e (ρ 1 u) ⊗ₜ[k] ρ' h v by rw [map_one]; rfl) M).symm

/-- A matrix of the second factor commutes with the first leg. -/
theorem commute_rightFactor (N : Module.End k Q ⊗[k] B) (h : H) :
    Commute (rightFactor P N) (Slot.sc B (pairRep ρ ρ' (h ⊗ₜ[k] 1))) :=
  (Slot.commute_sc_mat (p := Module.End.lTensorAlgHom k Q P) (fun e => TensorProduct.ext' fun u v =>
    show ρ h u ⊗ₜ[k] ρ' 1 (e v) = ρ h u ⊗ₜ[k] e (ρ' 1 v) by rw [map_one]; rfl) N).symm

end Factors

/-- A functional of the matrices after one of the entries. -/
theorem apply_entryValue {k E B : Type*} [Field k] [Ring E] [Algebra k E] [Ring B] [Algebra k B]
    (w : Module.Dual k B) (ζ : Module.Dual k E) (m : E ⊗[k] B) :
    ζ (entryValue E w m) = w (entriesOf m ζ) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul e c => simp [entryValue, entriesOf_tmul, mul_comm]

/-- The entries of a product of matrices of the two factors, the second one on the left. -/
theorem entriesOf_rightFactor_mul_leftFactor {k P Q B : Type*} [Field k] [AddCommGroup P]
    [Module k P] [AddCommGroup Q] [Module k Q] [Ring B] [Algebra k B]
    {ξ : Module.Dual k (Module.End k P)} {η : Module.Dual k (Module.End k Q)}
    {ζ : Module.Dual k (Module.End k (P ⊗[k] Q))}
    (h : ∀ e f, ζ (TensorProduct.map e f) = ξ e * η f) (M : Module.End k P ⊗[k] B)
    (N : Module.End k Q ⊗[k] B) :
    entriesOf (rightFactor P N * leftFactor Q M) ζ = entriesOf N η * entriesOf M ξ := by
  induction M using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, LinearMap.add_apply, hx, hy]
  | tmul e b =>
    induction N using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, LinearMap.add_apply, hx, hy]
    | tmul f c =>
      have h1 : rightFactor P (f ⊗ₜ[k] c) * leftFactor Q (e ⊗ₜ[k] b) =
          TensorProduct.map e f ⊗ₜ[k] (c * b) :=
        (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
          (congrArg (· ⊗ₜ[k] (c * b)) (LinearMap.lTensor_comp_rTensor P e f))
      rw [h1, entriesOf_tmul, entriesOf_tmul, entriesOf_tmul, h, smul_mul_smul_comm, mul_comm]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
  [hq : Fact (G.IsFrobeniusOrder q)]

/-- The two products of the matrices of a loop family under an invariant functional. -/
theorem entryValue_leftFactor_mul_rightFactor (hX : IsLoopFamily (rFamily D) X)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {w : Module.Dual ℂ B}
    {ω : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hw : ∀ V, w.lTensor _ (X V) = ω V ⊗ₜ[ℂ] 1)
    (hω : ∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
      rep V h * ω V = Coalgebra.counit (R := ℂ) h • ω V ∧
        ω V * rep V h = Coalgebra.counit (R := ℂ) h • ω V)
    {γ : Multiplicative Λ →* ℂˣ} (hγ : ∀ x : Λ, γ (.ofAdd x) = D.bicharacter x G.twoRho)
    (V W : FreeLusztigRep G ℂ q) :
    entryValue _ w (leftFactor W.obj.V (X V) * rightFactor V.obj.V (X W)) =
      entryValue _ w (rightFactor V.obj.V (X W) * leftFactor W.obj.V
        ((torusScale γ⁻¹ V ⊗ₜ[ℂ] 1) * X V * (torusScale γ V ⊗ₜ[ℂ] 1))) := by
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix (G := G) (q := q) hD
  have hU := isUniversalRMatrix hR
  let σ := pairRep (rep V) (rep W)
  let u := Hopf.drinfeldElement ℂ R
  have hσ : σ R = rMatrix D V W := hR V W
  have hσ' : σ (TensorProduct.comm ℂ _ _ R) = rMatrixOp D V W := pairRep_comm_eq_rMatrixOp (hR W V)
  have hz : entryValue _ w (tensorValue X V W) = ω (V ⊗ W) :=
    (congrArg (TensorProduct.rid ℂ _) (hw (V ⊗ W))).trans (one_smul ℂ _)
  have ht (h : SmallHopf G q) : σ (Coalgebra.comul h) = rep (ModuliGenerators.tensorObj V W) h := by
    rw [rep_tensorObj]
    rfl
  have h1 := map_drinfeldElement_mul_entryValue hU σ
    (L := leftFactor W.obj.V (X V)) (N := rightFactor V.obj.V (X W)) (T := tensorValue X V W)
    (commute_leftFactor (rep V) (rep W) (X V)) (commute_rightFactor (rep V) (rep W) (X W))
    (by rw [hσ]; exact (hX.fusion V W).symm)
    (by rw [hσ, hσ']; exact rightFactor_mul_leftFactor_mul hX V W) w
    (fun h => by rw [hz, ht]; exact (hω (V ⊗ W) h).1)
    (fun h => by rw [hz, ht]; exact (hω (V ⊗ W) h).2)
  have hu : IsUnit (σ (u ⊗ₜ[ℂ] 1)) :=
    (hU.isUnit_drinfeldElement.map (Algebra.TensorProduct.includeLeft :
      SmallHopf G q →ₐ[ℂ] SmallHopf G q ⊗[ℂ] SmallHopf G q)).map σ
  have h2 : leftFactor W.obj.V (rep V u ⊗ₜ[ℂ] (1 : B)) = σ (u ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1 :=
    congrArg (· ⊗ₜ[ℂ] (1 : B)) (TensorProduct.ext' fun v w =>
      show rep V u v ⊗ₜ[ℂ] w = rep V u v ⊗ₜ[ℂ] rep W 1 w by rw [map_one]; rfl)
  have h3 : Commute (rightFactor V.obj.V (X W)) (σ (u ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) :=
    commute_rightFactor (rep V) (rep W) (X W) u
  refine hu.mul_left_cancel (h1.trans ?_)
  rw [← entryValue_mul_tmul, ← entryValue_tmul_mul, ← mul_assoc, ← h3.eq, ← h2, mul_assoc,
    mul_assoc, ← map_mul, ← map_mul, rep_drinfeldElement_mul_eq hX hR hγ V]

namespace IsFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C} (hX : IsFibre D π X)
include hX

/-- **The invariant functional is a trace up to an automorphism**: `w (c d) = w (d ν(c))`, where `ν`
conjugates the matrices of the loop by an element of the torus. -/
theorem apply_mul_eq (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {w : Module.Dual ℂ C}
    {ω : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hw : ∀ V, w.lTensor _ (X V) = ω V ⊗ₜ[ℂ] 1)
    (hω : ∀ (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
      rep V h * ω V = Coalgebra.counit (R := ℂ) h • ω V ∧
        ω V * rep V h = Coalgebra.counit (R := ℂ) h • ω V) {ν : Module.End ℂ C}
    {γ : Multiplicative Λ →* ℂˣ} (hγ : ∀ x : Λ, γ (.ofAdd x) = D.bicharacter x G.twoRho)
    (hν : ∀ V, ν.lTensor _ (X V) =
      (torusScale γ⁻¹ V ⊗ₜ[ℂ] 1) * X V * (torusScale γ V ⊗ₜ[ℂ] 1)) (c d : C) :
    w (c * d) = w (d * ν c) := by
  have htop (c : C) : c ∈ ⨆ V, LinearMap.range (entriesOf (X V)) :=
    hX.iSup_range ▸ Submodule.mem_top
  induction htop c using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, map_add, mul_add, map_add, hx, hy]
  | mem V c hc =>
    obtain ⟨ξ, rfl⟩ := hc
    induction htop d using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, add_mul, map_add, hx, hy]
    | mem W d hd =>
      obtain ⟨η, rfl⟩ := hd
      have : Module.Finite ℂ V.obj.V := V.property.1
      have : Module.Finite ℂ W.obj.V := W.property.1
      obtain ⟨ζ, hζ⟩ := exists_functional_map ξ η
      have h1 (m : Module.End ℂ V.obj.V ⊗[ℂ] C) :
          ν (entriesOf m ξ) = entriesOf (ν.lTensor _ m) ξ := by
        induction m using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
        | tmul e b => simp [entriesOf_tmul]
      rw [h1, hν, ← entriesOf_factors hζ, ← entriesOf_rightFactor_mul_leftFactor hζ,
        ← apply_entryValue, ← apply_entryValue,
        entryValue_leftFactor_mul_rightFactor hX.isLoopFamily hD hw hω hγ]

end IsFibre

end StatementNotions.TwistedTrace

end
