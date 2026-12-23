/-
Points of finite order of the torus of the group as powers of a character.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.RegularRepresentation
import Canon.Lemmas.StatementNotions.CommutingPairs.Points
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusScale

/-!
# Points of finite order of the torus of the group

Let `ℓ` be the order of `q`.  A point of the torus of the classical group whose order is finite and
prime to `ℓ` is the `ℓ`-th power of a character of the weights, which multiplies degree `x` of the
objects of `Rep_q(G)`.  On the pull-backs this character is the point.

* `StatementNotions.TwistedTrace.exists_character`
-/

open TensorProduct QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open AffineGroup ShortProofs.CharacterVariety.Model ShortProofs.GoodLocus
open StatementNotions.CommutingPairs (torusPoints)
open StatementNotions.SmallHopf
open QuantumGroup.ReductiveDatum.envelopingAlgebra (weightSpace)

noncomputable section

namespace StatementNotions.TwistedTrace

/-- The value of a product of points of a torus at a character. -/
theorem mul_hom_single {Λ : Type*} [AddCommGroup Λ] (σ τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ)
    (x : Λ) : (σ * τ).hom (AddMonoidAlgebra.single x 1) =
      σ.hom (AddMonoidAlgebra.single x 1) * τ.hom (AddMonoidAlgebra.single x 1) := by
  rw [Points.mul_hom]
  simp

/-- The values of a point of a torus at the characters. -/
def characterValue {Λ : Type*} [AddCommGroup Λ] (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) :
    Multiplicative Λ →* ℂˣ :=
  ((τ.hom : AddMonoidAlgebra ℂ Λ →* ℂ).comp (AddMonoidAlgebra.of ℂ Λ)).toHomUnits

theorem characterValue_pow {Λ : Type*} [AddCommGroup Λ] (τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ)
    (n : ℕ) : characterValue (τ ^ n) = characterValue τ ^ n := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply]
  induction n with
  | zero =>
    refine Units.ext ?_
    change (1 : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ).hom (AddMonoidAlgebra.single x.toAdd 1) = 1
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact Units.ext (mul_hom_single _ _ x.toAdd)

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}

/-- **A point of the torus of the group whose order is finite and prime to `ℓ`** is the `ℓ`-th power
of a character `c` of the weights.  On the pull-backs `c` acts as the point, also after a change of
`c` by a character `γ` that is trivial on the multiples of `ℓ`. -/
theorem exists_character {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ₀ : ∀ M (hM : isGroupRep G M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace G ℂ M.ρ x,
      φ₀ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v))
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} {m : ℕ} (hmq : m.Coprime (orderOf q)) (hτ : τ ^ m = 1)
    (hπ : Points.map π (universalPoint (ClassicalFunctions G) 1 (.inl 0)) = torusPoints φ₀ τ) :
    ∃ c : Multiplicative Λ →* ℂˣ, c ^ m = 1 ∧ ∀ γ : Multiplicative Λ →* ℂˣ,
      (∀ x : Λ, γ (.ofAdd (orderOf q • x)) = 1) → ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V],
        loopPoint hq.1 π 0 F = torusScale (c * γ) (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ) := by
  let t := characterValue τ
  have htm (x : Multiplicative Λ) : t x ^ m = 1 := by
    rw [← MonoidHom.pow_apply, ← characterValue_pow, hτ, ← pow_zero τ, characterValue_pow,
      MonoidHom.pow_apply, pow_zero]
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := t)
    (hmq.symm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (MonoidHom.ext htm)))
  refine ⟨t ^ k, MonoidHom.ext fun x => ?_, fun γ hγ F _ => ?_⟩
  · rw [MonoidHom.pow_apply, MonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, htm, one_pow,
      MonoidHom.one_apply]
  have hc (y : Λ) : (t ^ k * γ) (.ofAdd (orderOf q • y)) = t (.ofAdd y) := by
    rw [MonoidHom.mul_apply, hγ, mul_one, ofAdd_nsmul, map_pow, MonoidHom.pow_apply, ← pow_mul,
      mul_comm, pow_mul]
    exact DFunLike.congr_fun hk (.ofAdd y)
  have h1 : loopPoint hq.1 π 0 F = pointMatrix F (torusPoints φ₀ τ) := by
    rw [← hπ]
    change Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pointMatrix F _) = _
    exact (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp π
      (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom) (coeffMatrix F)).symm
  have h2 (X : Module.End ℂ F.V ⊗[ℂ] ℂ) (ξ : Module.Dual ℂ (Module.End ℂ F.V)) :
      ξ (TensorProduct.rid ℂ _ X) = entriesOf X ξ := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [entriesOf_tmul, mul_comm]
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  have h3 (φ : Module.Dual ℂ F.V) (y : Λ) (v : F.V) (hv : v ∈ weightSpace G ℂ F.ρ y) :
      entriesOf (pointMatrix F (torusPoints φ₀ τ)) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
        t (.ofAdd y) * φ v := by
    rw [pointMatrix, entriesOf_map, entriesOf_coeffMatrix_applyₗ]
    refine (congrArg τ.hom (hφ₀ _ (isGroupRep_of_classicalRep G F) φ y v hv)).trans ?_
    rw [← mul_one (φ v), ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_smul, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
    rfl
  have h4 (y : Λ) (w : F.V) (hw : w ∈ weightSpace G ℂ F.ρ y) :
      TensorProduct.rid ℂ (Module.End ℂ F.V) (loopPoint hq.1 π 0 F) w =
        (t (.ofAdd y) : ℂ) • w := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, ← h3 φ y w hw, ← h1]
    exact h2 _ (φ ∘ₗ LinearMap.applyₗ (R := ℂ) w)
  refine (TensorProduct.rid ℂ (Module.End ℂ F.V)).injective ?_
  refine (pullFree hq.1 F).obj.linearMap_ext fun x v hv => ?_
  refine ReductiveDatum.IsQuantumFrobenius.pullbackWeight_induction F.ρ (P := LinearMap.eqLocus
    (TensorProduct.rid ℂ (Module.End ℂ F.V) (loopPoint hq.1 π 0 F))
      (TensorProduct.rid ℂ (Module.End ℂ F.V)
        (torusScale (t ^ k * γ) (pullFree hq.1 F) ⊗ₜ[ℂ] (1 : ℂ)))) hv fun y hy w hw => ?_
  refine (h4 y w hw).trans ?_
  rw [← hc]
  exact ((one_smul ℂ _).trans (torusScale_of_mem _ (pullFree hq.1 F)
    (ReductiveDatum.IsQuantumFrobenius.weightSpace_le_pullbackWeight F.ρ y hw))).symm

end StatementNotions.TwistedTrace

end
