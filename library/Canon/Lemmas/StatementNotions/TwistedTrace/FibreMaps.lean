/-
Maps out of the algebra of a loop over a point, over an orbifold.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusMomentMap
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre

/-!
# Maps out of the algebra of a loop over a point over orbifolds

The algebra `C` of a loop of the torus over a point of the classical group is universal among the
point-linear families of numbers.  It is then universal among the point-linear families in any
algebra `B`: these are the images of the loop under the linear maps of `C` to `B`, and the loop
families among them are its images under the algebra maps.

* `StatementNotions.TwistedTrace.IsFibre.exists_linearMap`: the linear maps.
* `StatementNotions.TwistedTrace.IsFibre.exists_algHom`: the algebra maps.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open ChainFactorization.TorusMomentMap (entriesOf_lTensor)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

/-- A functional takes a family that is linear over a point to such a family of numbers. -/
theorem isPointLinear_lTensor {B : Type*} [Ring B] [Algebra ℂ B]
    {Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq.1 ((Algebra.ofId ℂ B).comp π) 1 Z) (φ : Module.Dual ℂ B) :
    IsPointLinear hq.1 π 1 fun V => φ.lTensor _ (Z V) where
  natural {V W} f := by
    have ha : ∀ m : Module.End ℂ V.obj.V ⊗[ℂ] B,
        afterMap ℂ f.hom.1 (φ.lTensor _ m) = φ.lTensor _ (afterMap B f.hom.1 m) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have hb : ∀ m : Module.End ℂ W.obj.V ⊗[ℂ] B,
        beforeMap ℂ f.hom.1 (φ.lTensor _ m) = φ.lTensor _ (beforeMap B f.hom.1 m) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    exact (ha _).trans ((congrArg _ (hZ.natural f)).trans (hb _).symm)
  tensor V _ W := by
    have h : ∀ (m : Module.End ℂ (pullFree hq.1 V).obj.V ⊗[ℂ] ℂ) (z : Module.End ℂ W.obj.V ⊗[ℂ] B),
        φ.lTensor _ (leftFactor W.obj.V (Algebra.TensorProduct.map (AlgHom.id ℂ _)
          (Algebra.ofId ℂ B) m) * rightFactor (pullFree hq.1 V).obj.V z) =
        leftFactor W.obj.V m * rightFactor (pullFree hq.1 V).obj.V (φ.lTensor _ z) := fun m z => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e b =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul e' b' =>
          simp [leftFactor, rightFactor, Algebra.ofId_apply, ← Algebra.smul_def,
            -TensorProduct.tmul_smul]
        | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    refine (congrArg (φ.lTensor _) (hZ.tensor V W)).trans ?_
    rw [loopPoint_comp]
    exact h _ _

namespace IsFibre

variable (hX : IsFibre D π X)

include hX

/-- Point-linear families are the images of the loop under linear maps out of the fibre. -/
theorem exists_linearMap {B : Type*} [Ring B] [Algebra ℂ B]
    {Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq.1 ((Algebra.ofId ℂ B).comp π) 1 Z) :
    ∃ ψ : C →ₗ[ℂ] B, ∀ V, ψ.lTensor _ (X V) = Z V := by
  let s : Set C := {x | ∃ (V : FreeLusztigRep G ℂ q) (ξ : _), x = entriesOf (X V) ξ}
  have hs : ⊤ ≤ Submodule.span ℂ s := hX.iSup_range.ge.trans (iSup_le fun V => by
    rintro _ ⟨ξ, rfl⟩
    exact Submodule.subset_span ⟨V, ξ, rfl⟩)
  let b := Module.Basis.ofSpan hs
  choose V ξ hb using fun i => (Module.Basis.ofSpan_subset hs ⟨i, rfl⟩ : b i ∈ s)
  let ψ : C →ₗ[ℂ] B := b.constr ℂ fun i => entriesOf (Z (V i)) (ξ i)
  refine ⟨ψ, fun W => eq_of_entriesOf fun η => ?_⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  obtain ⟨χ, hχ⟩ := hX.exists_dual _ (isPointLinear_lTensor hZ φ)
  simp only [entriesOf_lTensor] at hχ
  have h : φ ∘ₗ ψ = χ := b.ext fun i => by
    rw [LinearMap.comp_apply, b.constr_basis, hb, hχ]
  rw [map_sub, sub_eq_zero, entriesOf_lTensor, ← hχ, ← h, LinearMap.comp_apply]

/-- Point-linear loop families are the images of the loop under algebra maps. -/
theorem exists_algHom {B : Type*} [Ring B] [Algebra ℂ B]
    {Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq.1 ((Algebra.ofId ℂ B).comp π) 1 Z)
    (hZ' : IsLoopFamily (rFamily D) Z) :
    ∃ ψ : C →ₐ[ℂ] B, ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) ψ (X V) = Z V := by
  obtain ⟨ψ, hψ⟩ := hX.exists_linearMap hZ
  have hψ' : ∀ V ξ, ψ (entriesOf (X V) ξ) = entriesOf (Z V) ξ := fun V ξ => by
    rw [← entriesOf_lTensor, hψ]
  have hmul : ∀ x y, ψ (x * y) = ψ x * ψ y := fun x y => by
    have hx : x ∈ ⨆ V, LinearMap.range (entriesOf (X V)) := hX.iSup_range ▸ Submodule.mem_top
    have hy : y ∈ ⨆ V, LinearMap.range (entriesOf (X V)) := hX.iSup_range ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem V x hx =>
      obtain ⟨ξ, rfl⟩ := hx
      induction hy using Submodule.iSup_induction' with
      | mem W y hy =>
        obtain ⟨η, rfl⟩ := hy
        rw [hψ', hψ', ← entriesOf_mulFunctional hX.isLoopFamily, ← entriesOf_mulFunctional hZ']
        exact hψ' _ _
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
  have hone : ψ 1 = 1 := by
    rw [← entriesOf_unitFunctional hX.isLoopFamily.unit]
    exact (hψ' _ _).trans (entriesOf_unitFunctional hZ'.unit)
  exact ⟨AlgHom.ofLinearMap ψ hone hmul, hψ⟩

end IsFibre

end StatementNotions.TwistedTrace

end
